"""Shared proof invocation and retained diagnostics for Bend slices."""

from contextlib import contextmanager
import fcntl
import hashlib
import heapq
import itertools
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import threading


class _PrioritySemaphore:
    """Concurrency limiter that wakes highest-priority (lowest rank) waiters first."""

    def __init__(self, limit):
        self._available = limit
        self._cond = threading.Condition()
        self._waiters = []
        self._seq = itertools.count()

    @contextmanager
    def acquire(self, priority=0):
        with self._cond:
            if self._available > 0 and not self._waiters:
                self._available -= 1
            else:
                ticket = (priority, next(self._seq))
                heapq.heappush(self._waiters, ticket)
                while self._available <= 0 or self._waiters[0] != ticket:
                    self._cond.wait()
                heapq.heappop(self._waiters)
                self._available -= 1
        try:
            yield
        finally:
            with self._cond:
                self._available += 1
                self._cond.notify_all()


_STATE_LOCK = threading.Lock()
_FS_LOCK = threading.Lock()
_SEMAPHORE = None
_PROOF_CACHE = None
_CONTEXT = threading.local()


def get_slice_context():
    """Return the active thread's (priority, original_root) context."""
    return getattr(_CONTEXT, "priority", 0), getattr(_CONTEXT, "original_root", None)


@contextmanager
def slice_context(priority=0, original_root=None):
    """Bind per-slice priority and isolated original source root for this thread."""
    prev_priority = getattr(_CONTEXT, "priority", 0)
    prev_root = getattr(_CONTEXT, "original_root", None)
    _CONTEXT.priority = priority
    _CONTEXT.original_root = Path(original_root).resolve() if original_root is not None else None
    try:
        yield
    finally:
        _CONTEXT.priority = prev_priority
        _CONTEXT.original_root = prev_root


@contextmanager
def limit_concurrency(workers):
    """Bound concurrent subprocess executions without blocking orchestration pools."""
    global _SEMAPHORE
    new_sem = _PrioritySemaphore(workers) if workers and workers > 0 else None
    with _STATE_LOCK:
        previous = _SEMAPHORE
        _SEMAPHORE = new_sem
    try:
        yield
    finally:
        with _STATE_LOCK:
            _SEMAPHORE = previous


class _InRunProofCache:
    """Process- and thread-safe per-run cache for verified original-tree proofs/exports."""

    def __init__(self, cache_dir, bend_fingerprint, bendtt_fingerprint):
        self.cache_dir = Path(cache_dir)
        self.bend_fingerprint = bend_fingerprint
        self.bendtt_fingerprint = bendtt_fingerprint
        self._guard = threading.Lock()
        self._key_locks = {}

    def key_lock(self, key):
        with self._guard:
            lock = self._key_locks.get(key)
            if lock is None:
                lock = threading.Lock()
                self._key_locks[key] = lock
            return lock

    def _entry_paths(self, key):
        return (
            self.cache_dir / f"{key}.json",
            self.cache_dir / f"{key}.bendtt",
            self.cache_dir / f"{key}.lock",
        )

    def read_entry(self, key):
        meta_path, book_path, _ = self._entry_paths(key)
        if not meta_path.is_file():
            return None
        record = json.loads(meta_path.read_text())
        book = book_path if record.get("has_book") and book_path.is_file() else None
        return record["output"], book

    def write_entry(self, key, output, has_book):
        meta_path, _, _ = self._entry_paths(key)
        tmp = meta_path.with_name(f"{meta_path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
        tmp.write_text(json.dumps({"output": output, "has_book": bool(has_book)}))
        os.replace(tmp, meta_path)


@contextmanager
def run_proof_cache(cache_dir, bend_fingerprint, bendtt_fingerprint):
    """Enable live-hashed per-run deduplication for one run_slices execution only."""
    global _PROOF_CACHE
    cache = _InRunProofCache(cache_dir, bend_fingerprint, bendtt_fingerprint)
    with _STATE_LOCK:
        previous = _PROOF_CACHE
        _PROOF_CACHE = cache
    try:
        yield cache
    finally:
        with _STATE_LOCK:
            _PROOF_CACHE = previous


def _tree_digest(root):
    """Live cryptographic digest of every regular file and mode under root."""
    with _FS_LOCK:
        entries = []
        stack = [(str(root), "")]
        while stack:
            directory, prefix = stack.pop()
            with os.scandir(directory) as it:
                for entry in it:
                    rel = f"{prefix}/{entry.name}" if prefix else entry.name
                    if entry.is_dir(follow_symlinks=False):
                        stack.append((entry.path, rel))
                    elif entry.is_file(follow_symlinks=False):
                        mode = stat.S_IMODE(entry.stat(follow_symlinks=False).st_mode)
                        entries.append((rel, entry.path, mode))
        entries.sort(key=lambda item: item[0])
        hasher = hashlib.sha256()
        for rel, full_path, mode in entries:
            with open(full_path, "rb") as fh:
                file_hash = hashlib.sha256(fh.read()).digest()
            hasher.update(rel.encode("utf-8"))
            hasher.update(b"\0")
            hasher.update(str(mode).encode("ascii"))
            hasher.update(b"\0")
            hasher.update(file_hash)
        return hasher.hexdigest()


def _exec_subprocess(command, cwd, environment):
    with _STATE_LOCK:
        sem = _SEMAPHORE
    if sem is None:
        return subprocess.run(command, cwd=cwd, env=environment, text=True,
                              capture_output=True, timeout=180)
    priority, _ = get_slice_context()
    with sem.acquire(priority):
        return subprocess.run(command, cwd=cwd, env=environment, text=True,
                              capture_output=True, timeout=180)


def _cached_original_verdict(command, source, environment):
    """Run or reuse an in-run kernel verdict + captured BendTT book for an original-tree file."""
    with _STATE_LOCK:
        cache = _PROOF_CACHE
    _, original_root = get_slice_context()
    if cache is None or original_root is None:
        return None
    resolved = Path(source).resolve()
    if not resolved.is_relative_to(original_root):
        return None
    rel = resolved.relative_to(original_root).as_posix()
    tree_hash = _tree_digest(original_root)
    key = hashlib.sha256(json.dumps([
        [str(part) for part in command],
        cache.bend_fingerprint,
        cache.bendtt_fingerprint,
        tree_hash,
        rel,
    ]).encode("utf-8")).hexdigest()

    entry = cache.read_entry(key)
    if entry is not None:
        return entry

    _, capture_path, lock_path = cache._entry_paths(key)
    with cache.key_lock(key):
        with lock_path.open("a+") as lock_file:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
            entry = cache.read_entry(key)
            if entry is not None:
                return entry
            capture_env = dict(environment)
            capture_env["CLAFER_BENDTT_CAPTURE"] = str(capture_path)
            result = _exec_subprocess([*command, str(resolved), "--verdict"],
                                      resolved.parent, capture_env)
            output = result.stdout + result.stderr
            if result.returncode != 0 or output.strip() != "ALL PROOFS CHECK":
                return None, (result.returncode, output)
            has_book = capture_path.is_file()
            cache.write_entry(key, output, has_book)
            return output, (capture_path if has_book else None)


def run(command, cwd, environment, log, success=True):
    if (success and len(command) >= 4
            and str(command[-2]) == "-o"
            and str(command[-1]).endswith(".bendtt")):
        bend_cmd = list(command[:-3])
        source = Path(command[-3])
        out_book = Path(command[-1])
        if source.is_file():
            cached = _cached_original_verdict(bend_cmd, source, environment)
            if cached is not None:
                output_or_none, book_or_err = cached
                if output_or_none is not None and book_or_err is not None:
                    shutil.copyfile(book_or_err, out_book)
                    log.write_text("")
                    return ""
                if output_or_none is None:
                    _, err_output = book_or_err
                    log.write_text(err_output)
                    raise RuntimeError(f"Unexpected result for {log.name}:\n{err_output}")

    result = _exec_subprocess(command, cwd, environment)
    log.write_text(result.stdout + result.stderr)
    if (result.returncode == 0) != success:
        raise RuntimeError(f"Unexpected result for {log.name}:\n{result.stdout}{result.stderr}")
    return result.stdout + result.stderr


def verdict(command, source, environment, log):
    cached = _cached_original_verdict(command, source, environment)
    if cached is not None:
        output_or_none, book_or_err = cached
        if output_or_none is not None:
            log.write_text(output_or_none)
            return
        _, err_output = book_or_err
        log.write_text(err_output)
        raise RuntimeError(f"Unexpected result for {log.name}:\n{err_output}")
    output = run([*command, str(source), "--verdict"], source.parent, environment, log)
    if output.strip() != "ALL PROOFS CHECK":
        raise RuntimeError(f"Missing kernel proof verdict in {log.name}")


def check_only(command, source, environment, log):
    run([*command, str(source), "--check-only"], source.parent, environment, log)


# [impl->req~lean-validation~1]
def verdict_bundle(command, sources, environment, evidence, log):
    """Kernel-check every source together in one BendTT run without touching the source tree."""
    sources = tuple(sources)
    if not sources:
        raise ValueError("verdict_bundle requires at least one Bend source")
    if len(sources) == 1:
        verdict(command, sources[0], environment, log)
        return
    bundle = evidence / f".{log.stem}.bend"
    lines = ["import Base"]
    for index, source in enumerate(sources):
        rel = os.path.relpath(source, evidence).replace(os.sep, "/")
        if not rel.startswith("."):
            rel = "./" + rel
        lines.append(f"import {rel} as M{index}")
    bundle.write_text("\n".join(lines) + "\n")
    try:
        verdict(command, bundle, environment, log)
    finally:
        bundle.unlink(missing_ok=True)
