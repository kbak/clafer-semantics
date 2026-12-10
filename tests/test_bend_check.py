"""Check isolated parallel Bend slice execution, source snapshots and failure propagation."""

import importlib.util
from pathlib import Path
import tempfile
import threading
import unittest

REPO = Path(__file__).resolve().parent.parent
_SPEC = importlib.util.spec_from_file_location("bend_parallel", REPO / "bend/parallel.py")
_PARALLEL = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_PARALLEL)
resolve_jobs = _PARALLEL.resolve_jobs
run_slices = _PARALLEL.run_slices


# [itest->req~lean-validation~1]
class BendParallelCheckTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name) / "evidence"
        self.original = self.out / "original"
        (self.original / "DPGraph").mkdir(parents=True)
        (self.original / "DPGraph/PROOF.bend").write_text("def main() -> Nat:\n  0n\n")

    def snapshot(self, root):
        return {p.relative_to(root).as_posix(): p.read_text()
                for p in root.rglob("*") if p.is_file()}

    def test_parallel_slices_isolate_original_tree_and_preserve_evidence_layout(self):
        barrier = threading.Barrier(3, timeout=10)
        expected_snapshot = self.snapshot(self.original)

        def check_probe_writer(command, environment, work):
            (work / "original/DPGraph/evaluate.bend").write_text("probe\n")
            barrier.wait()
            evidence = work / "probe-writer"
            evidence.mkdir()
            (evidence / "result.json").write_text('{"ok": true}\n')

        def make_observer(name):
            def observer(command, environment, work):
                before = self.snapshot(work / "original")
                barrier.wait()
                after = self.snapshot(work / "original")
                if before != expected_snapshot or after != expected_snapshot:
                    raise RuntimeError("Concurrent slice mutated another worker's original tree")
                evidence = work / name
                evidence.mkdir()
                (evidence / "result.json").write_text('{"ok": true}\n')
            observer.__name__ = f"check_{name.replace('-', '_')}"
            return observer

        slices = (check_probe_writer, make_observer("slice-a"), make_observer("slice-b"))
        run_slices(slices, ["bend"], {}, self.out, jobs=3)
        self.assertEqual(self.snapshot(self.original), expected_snapshot)
        self.assertFalse((self.out / "_slice_workers").exists())
        for folder in ("probe-writer", "slice-a", "slice-b"):
            self.assertTrue((self.out / folder / "result.json").is_file())

    def test_slice_failures_missing_evidence_duplicates_and_bad_jobs_fail_closed(self):
        for bad in (0, -2, "invalid"):
            with self.assertRaises(ValueError):
                resolve_jobs(bad)

        def check_failing(command, environment, work):
            raise RuntimeError("injected slice failure")

        with self.assertRaisesRegex(RuntimeError, "check_failing failed: injected slice failure"):
            run_slices((check_failing,), ["bend"], {}, self.out, jobs=2)
        self.assertFalse((self.out / "_slice_workers").exists())

        def check_silent(command, environment, work):
            pass

        with self.assertRaisesRegex(RuntimeError, "produced no evidence"):
            run_slices((check_silent,), ["bend"], {}, self.out, jobs=1)

        def check_dup_one(command, environment, work):
            (work / "shared").mkdir()

        def check_dup_two(command, environment, work):
            (work / "shared").mkdir()

        with self.assertRaisesRegex(RuntimeError, "Duplicate Bend evidence"):
            run_slices((check_dup_one, check_dup_two), ["bend"], {}, self.out, jobs=2)


if __name__ == "__main__":
    unittest.main()
