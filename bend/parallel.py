"""Isolated multi-worker execution for independent Bend validation slices."""

from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from contextlib import nullcontext
import errno
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import shutil
import sys
import threading
import time

try:
    from support import get_slice_context, limit_concurrency, run_proof_cache, slice_context
except ImportError:
    get_slice_context = lambda: (0, None)
    limit_concurrency = lambda workers: nullcontext()
    run_proof_cache = lambda *args, **kwargs: nullcontext()
    slice_context = lambda *args, **kwargs: nullcontext()


_BENDTT_SHIM = '''#!{python}
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

REAL = {real!r}
REAL_SHA = {real_sha!r}
CACHE_DIR = Path({cache_dir!r})

if len(sys.argv) != 2 or not Path(sys.argv[1]).is_file():
    os.execv(REAL, [REAL, *sys.argv[1:]])

book_bytes = Path(sys.argv[1]).read_bytes()
key = hashlib.sha256(
    REAL_SHA.encode() + b"\\0" + hashlib.sha256(book_bytes).digest()
).hexdigest()
entry = CACHE_DIR / f"{{key}}.json"
lock_path = CACHE_DIR / f"{{key}}.lock"

with lock_path.open("a+") as lock_file:
    fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
    if entry.is_file():
        record = json.loads(entry.read_text())
    else:
        proc = subprocess.run([REAL, sys.argv[1]], capture_output=True)
        record = {{
            "returncode": proc.returncode,
            "stdout": proc.stdout.decode("utf-8", errors="surrogateescape"),
            "stderr": proc.stderr.decode("utf-8", errors="surrogateescape"),
        }}
        tmp = CACHE_DIR / f"{{key}}.{{os.getpid()}}.tmp"
        tmp.write_text(json.dumps(record))
        os.replace(tmp, entry)

capture = os.environ.get("CLAFER_BENDTT_CAPTURE")
if capture and record["returncode"] == 0:
    cap_path = Path(capture)
    cap_tmp = cap_path.with_name(f"{{cap_path.name}}.{{os.getpid()}}.tmp")
    cap_tmp.write_bytes(book_bytes)
    os.replace(cap_tmp, cap_path)

if record["stdout"]:
    sys.stdout.buffer.write(record["stdout"].encode("utf-8", errors="surrogateescape"))
    sys.stdout.buffer.flush()
if record["stderr"]:
    sys.stderr.buffer.write(record["stderr"].encode("utf-8", errors="surrogateescape"))
    sys.stderr.buffer.flush()
sys.exit(record["returncode"])
'''


def _install_bendtt_dedup(worker_env, staging):
    """Deduplicate identical BendTT books within one run_slices invocation only."""
    real_raw = worker_env.get("BENDTT")
    if not real_raw:
        return None
    real_path = Path(real_raw)
    if not real_path.is_file():
        return None
    real_sha = hashlib.sha256(real_path.read_bytes()).hexdigest()
    cache_dir = staging / "_bendtt_run_cache"
    cache_dir.mkdir(parents=True, exist_ok=False)
    shim = staging / "_bendtt_shim.py"
    shim.write_text(_BENDTT_SHIM.format(
        python=sys.executable,
        real=str(real_path.resolve()),
        real_sha=real_sha,
        cache_dir=str(cache_dir),
    ))
    shim.chmod(0o755)
    worker_env["BENDTT"] = str(shim)
    return real_sha


def _command_fingerprint(command, environment):
    """Fingerprint executable/script tokens of a Bend command for in-run dedup."""
    parts = []
    path_env = environment.get("PATH")
    for token in command:
        text = str(token)
        candidate = Path(text)
        if not candidate.is_file():
            resolved = shutil.which(text, path=path_env)
            candidate = Path(resolved) if resolved else None
        if candidate is not None and candidate.is_file():
            parts.append((text, str(candidate.resolve()),
                          hashlib.sha256(candidate.read_bytes()).hexdigest()))
        else:
            parts.append((text, None, None))
    return hashlib.sha256(json.dumps(parts).encode("utf-8")).hexdigest()


_SUBTASK_LOCK = threading.Lock()
_SUBTASK_POOL = None
_SUBTASK_WORKERS = None
_COPY_LOCK = threading.Lock()
_LOCAL = threading.local()

# Forked worker state (populated in the parent before creating the fork pool).
_FORK_STATE = None


def resolve_jobs(jobs=None):
    raw = os.environ.get("CLAFER_BEND_JOBS") if jobs is None else jobs
    if raw is None:
        return max(1, os.cpu_count() or 1)
    try:
        parsed = int(raw)
    except (TypeError, ValueError) as error:
        raise ValueError(f"Bend check workers must be a positive integer: {raw}") from error
    if parsed < 1:
        raise ValueError(f"Bend check workers must be at least 1: {parsed}")
    return parsed


def _link_or_copy(src, dst):
    try:
        os.link(src, dst)
    except OSError as error:
        if error.errno not in (errno.EXDEV, errno.EPERM, errno.EMLINK, errno.EACCES):
            raise
        shutil.copy2(src, dst)


def _run_with_pool(pool, tasks):
    priority, original_root = get_slice_context()

    def wrapped(fn):
        _LOCAL.in_subtask = True
        try:
            with slice_context(priority=priority, original_root=original_root):
                return fn()
        finally:
            _LOCAL.in_subtask = False

    futures = [pool.submit(wrapped, task) for task in tasks]
    results = []
    first_error = None
    for future in futures:
        if first_error is None:
            try:
                results.append(future.result())
            except Exception as error:
                first_error = error
                for pending in futures:
                    pending.cancel()
        else:
            try:
                future.result()
            except Exception:
                pass
    if first_error is not None:
        raise first_error
    return results


# [impl->req~lean-validation~1]
def run_tasks(tasks, jobs=None):
    """Run independent intra-slice callables in parallel, preserving order and errors."""
    tasks = tuple(tasks)
    if not tasks:
        return []
    if len(tasks) == 1 or getattr(_LOCAL, "in_subtask", False):
        return [task() for task in tasks]
    if jobs is None:
        with _SUBTASK_LOCK:
            shared_pool = _SUBTASK_POOL
            shared_workers = _SUBTASK_WORKERS
        if shared_workers is not None:
            if shared_workers <= 1 or shared_pool is None:
                return [task() for task in tasks]
            return _run_with_pool(shared_pool, tasks)
    workers = resolve_jobs(jobs)
    if workers <= 1:
        return [task() for task in tasks]
    with ThreadPoolExecutor(max_workers=min(workers, len(tasks))) as local_pool:
        return _run_with_pool(local_pool, tasks)


def _can_use_fork_pool(slices, workers):
    """Use isolated forked processes for top-level slice functions to avoid Python GIL thrashing."""
    if workers <= 1 or len(slices) <= 1 or sys.platform == "win32":
        return False
    if threading.active_count() != 1:
        return False
    if "fork" not in multiprocessing.get_all_start_methods():
        return False
    for fn in slices:
        qual = getattr(fn, "__qualname__", "")
        mod = getattr(fn, "__module__", None)
        if not qual.isidentifier() or mod not in sys.modules:
            return False
    return True


def _run_forked_slice(index):
    """Execute one slice inside a dedicated forked worker process (no cross-slice GIL contention)."""
    global _SUBTASK_POOL, _SUBTASK_WORKERS
    state = _FORK_STATE
    fn = state["slices"][index]
    pristine = state["pristine"]
    staging = state["staging"]
    command = state["command"]
    worker_env = state["worker_env"]
    per_slice_subtasks = state["per_slice_subtasks"]
    proof_cache_args = state["proof_cache_args"]

    started = time.monotonic()
    work = staging / f"{index:03d}-{fn.__name__}"
    work.mkdir(parents=True, exist_ok=False)
    work_original = work / "original"
    shutil.copytree(pristine, work_original, copy_function=_link_or_copy)

    subtask_pool = ThreadPoolExecutor(max_workers=per_slice_subtasks) if per_slice_subtasks > 1 else None
    with _SUBTASK_LOCK:
        prev_pool, prev_workers = _SUBTASK_POOL, _SUBTASK_WORKERS
        _SUBTASK_POOL, _SUBTASK_WORKERS = subtask_pool, per_slice_subtasks
    cache_ctx = run_proof_cache(*proof_cache_args) if proof_cache_args is not None else nullcontext()
    try:
        with limit_concurrency(per_slice_subtasks), cache_ctx, slice_context(priority=0, original_root=work_original):
            fn(command, worker_env, work)
    finally:
        with _SUBTASK_LOCK:
            _SUBTASK_POOL, _SUBTASK_WORKERS = prev_pool, prev_workers
        if subtask_pool is not None:
            subtask_pool.shutdown(wait=True)

    created = sorted((p.name for p in work.iterdir() if p.name != "original"))
    if not created:
        raise RuntimeError(f"Bend slice {fn.__name__} produced no evidence")
    return index, fn.__name__, str(work), created, time.monotonic() - started


# [impl->req~lean-validation~1]
def run_slices(slices, command, environment, out, jobs=None):
    global _SUBTASK_POOL, _SUBTASK_WORKERS, _FORK_STATE
    workers = resolve_jobs(jobs)
    slices = tuple(slices)
    names = [fn.__name__ for fn in slices]
    if not slices or len(set(names)) != len(names):
        raise ValueError("Bend slice inventory must be nonempty and unique")
    pristine = out / "original"
    staging = out / "_slice_workers"
    staging.mkdir(parents=True, exist_ok=False)
    worker_env = dict(environment)
    worker_env.setdefault("LEAN_NUM_THREADS", "1")
    bendtt_sha = _install_bendtt_dedup(worker_env, staging)
    proof_cache_args = None
    if bendtt_sha is not None:
        proof_cache_dir = staging / "_proof_run_cache"
        proof_cache_dir.mkdir(parents=True, exist_ok=False)
        bend_fp = _command_fingerprint(command, worker_env)
        proof_cache_args = (proof_cache_dir, bend_fp, bendtt_sha)

    results = []
    if _can_use_fork_pool(slices, workers):
        slice_procs = min(workers, len(slices))
        per_slice_subtasks = max(1, workers // slice_procs)
        prev_fork_state = _FORK_STATE
        _FORK_STATE = {
            "slices": slices,
            "pristine": pristine,
            "staging": staging,
            "command": command,
            "worker_env": worker_env,
            "per_slice_subtasks": per_slice_subtasks,
            "proof_cache_args": proof_cache_args,
        }
        pool = ProcessPoolExecutor(
            max_workers=slice_procs,
            mp_context=multiprocessing.get_context("fork"),
        )
        try:
            # Later layers have deeper import graphs; schedule reverse-first so long-pole
            # FormalCD/Clafer slices start immediately while retaining canonical result order.
            scheduled = [(index, slices[index], pool.submit(_run_forked_slice, index))
                         for index in reversed(range(len(slices)))]
            for _, fn, future in sorted(scheduled, key=lambda item: item[0]):
                try:
                    index, name, work_dir, created_names, elapsed = future.result()
                    results.append((index, name, [Path(work_dir) / n for n in created_names], elapsed))
                except Exception as error:
                    pool.shutdown(wait=True, cancel_futures=True)
                    raise RuntimeError(f"Bend slice {fn.__name__} failed: {error}") from error
        finally:
            pool.shutdown(wait=True)
            _FORK_STATE = prev_fork_state
            if staging.exists() and len(results) != len(slices):
                shutil.rmtree(staging, ignore_errors=True)
    else:
        def execute(index, rank, fn):
            started = time.monotonic()
            work = staging / f"{index:03d}-{fn.__name__}"
            work.mkdir(parents=True, exist_ok=False)
            work_original = work / "original"
            with _COPY_LOCK:
                shutil.copytree(pristine, work_original, copy_function=_link_or_copy)
            with slice_context(priority=rank, original_root=work_original):
                fn(command, worker_env, work)
            created = sorted((p for p in work.iterdir() if p.name != "original"), key=lambda p: p.name)
            if not created:
                raise RuntimeError(f"Bend slice {fn.__name__} produced no evidence")
            return index, fn.__name__, created, time.monotonic() - started

        subtask_pool = ThreadPoolExecutor(max_workers=min(128, max(workers * 4, 8))) if workers > 1 else None
        with _SUBTASK_LOCK:
            prev_pool, prev_workers = _SUBTASK_POOL, _SUBTASK_WORKERS
            _SUBTASK_POOL, _SUBTASK_WORKERS = subtask_pool, workers
        pool = ThreadPoolExecutor(max_workers=min(workers, len(slices)))
        proof_cache_ctx = run_proof_cache(*proof_cache_args) if proof_cache_args is not None else nullcontext()
        try:
            with limit_concurrency(workers), proof_cache_ctx:
                scheduled = [(index, slices[index],
                              pool.submit(execute, index, len(slices) - 1 - index, slices[index]))
                             for index in reversed(range(len(slices)))]
                for _, fn, future in sorted(scheduled, key=lambda item: item[0]):
                    try:
                        results.append(future.result())
                    except Exception as error:
                        pool.shutdown(wait=True, cancel_futures=True)
                        raise RuntimeError(f"Bend slice {fn.__name__} failed: {error}") from error
        finally:
            pool.shutdown(wait=True)
            with _SUBTASK_LOCK:
                _SUBTASK_POOL, _SUBTASK_WORKERS = prev_pool, prev_workers
            if subtask_pool is not None:
                subtask_pool.shutdown(wait=True)
            if staging.exists() and len(results) != len(slices):
                shutil.rmtree(staging, ignore_errors=True)

    ordered = sorted(results, key=lambda item: item[0])
    if [name for _, name, _, _ in ordered] != names:
        shutil.rmtree(staging, ignore_errors=True)
        raise RuntimeError("Executed Bend slices did not match the declared inventory")
    try:
        for _, name, created, _ in ordered:
            for item in created:
                destination = out / item.name
                if destination.exists():
                    raise RuntimeError(f"Duplicate Bend evidence output from {name}: {item.name}")
                shutil.move(str(item), str(destination))
    finally:
        shutil.rmtree(staging, ignore_errors=True)
    return [(name, elapsed) for _, name, _, elapsed in ordered]
