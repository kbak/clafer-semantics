"""Isolated multi-worker execution for independent Bend validation slices."""

from concurrent.futures import ThreadPoolExecutor
import errno
import os
import shutil
import time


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


# [impl->req~lean-validation~1]
def run_slices(slices, command, environment, out, jobs=None):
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

    def execute(index, fn):
        started = time.monotonic()
        work = staging / f"{index:03d}-{fn.__name__}"
        work.mkdir(parents=True, exist_ok=False)
        shutil.copytree(pristine, work / "original", copy_function=_link_or_copy)
        fn(command, worker_env, work)
        created = sorted((p for p in work.iterdir() if p.name != "original"), key=lambda p: p.name)
        if not created:
            raise RuntimeError(f"Bend slice {fn.__name__} produced no evidence")
        return index, fn.__name__, created, time.monotonic() - started

    results = []
    pool = ThreadPoolExecutor(max_workers=min(workers, len(slices)))
    try:
        # Later layers have deeper import graphs; schedule reverse-first so long-pole
        # FormalCD/Clafer slices start immediately while retaining canonical result order.
        scheduled = [(index, slices[index], pool.submit(execute, index, slices[index]))
                     for index in reversed(range(len(slices)))]
        for _, fn, future in sorted(scheduled, key=lambda item: item[0]):
            try:
                results.append(future.result())
            except Exception as error:
                pool.shutdown(wait=True, cancel_futures=True)
                raise RuntimeError(f"Bend slice {fn.__name__} failed: {error}") from error
    finally:
        pool.shutdown(wait=True)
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
