"""Check isolated parallel Bend slice execution, source snapshots and failure propagation."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest

REPO = Path(__file__).resolve().parent.parent


def _load_bend_modules():
    bend_dir = str(REPO / "bend")
    saved_path = list(sys.path)
    saved_runtime = sys.modules.pop("runtime", None)
    try:
        if bend_dir not in sys.path:
            sys.path.insert(0, bend_dir)
        import parallel as parallel_mod
        import runner as runner_mod
        import support as support_mod
        return parallel_mod, runner_mod, support_mod
    finally:
        sys.path[:] = saved_path
        sys.modules.pop("runtime", None)
        if saved_runtime is not None:
            sys.modules["runtime"] = saved_runtime


_PARALLEL, _RUNNER, _SUPPORT = _load_bend_modules()

resolve_jobs = _PARALLEL.resolve_jobs
run_slices = _PARALLEL.run_slices
run_tasks = _PARALLEL.run_tasks
SliceSpec = _RUNNER.SliceSpec
make_slice = _RUNNER.make_slice
run_slice = _RUNNER.run_slice
run_cmd = _SUPPORT.run
verdict = _SUPPORT.verdict
verdict_bundle = _SUPPORT.verdict_bundle


def _fork_slice_a(command, environment, work):
    ev = work / "fork-a"
    ev.mkdir()
    proof = work / "original/DPGraph/PROOF.bend"
    book = ev / "proof.bendtt"
    verdict(command, proof, environment, ev / "proof.log")
    run_cmd([*command, str(proof), "-o", str(book)], proof.parent, environment, ev / "elaboration.log")
    verdict(command, proof, environment, ev / "restored-proof.log")
    (ev / "pid.txt").write_text(f"{os.getpid()}\n")


def _fork_slice_b(command, environment, work):
    ev = work / "fork-b"
    ev.mkdir()
    proof = work / "original/DPGraph/PROOF.bend"
    verdict(command, proof, environment, ev / "proof.log")
    (ev / "pid.txt").write_text(f"{os.getpid()}\n")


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

    def test_intra_slice_run_tasks_parallelizes_preserves_order_and_propagates_errors(self):
        standalone_barrier = threading.Barrier(3, timeout=10)

        def standalone_item(value):
            standalone_barrier.wait()
            return value * 10

        self.assertEqual(
            run_tasks([lambda i=i: standalone_item(i) for i in range(3)], jobs=3),
            [0, 10, 20],
        )
        self.assertEqual(run_tasks([lambda: "only"], jobs=1), ["only"])
        self.assertEqual(run_tasks([], jobs=2), [])

        slice_barrier = threading.Barrier(3, timeout=10)

        def check_subtasks(command, environment, work):
            observed = run_tasks([
                lambda i=i: (slice_barrier.wait(), f"task-{i}")[1]
                for i in range(3)
            ])
            evidence = work / "subtasks"
            evidence.mkdir()
            (evidence / "result.json").write_text(",".join(observed) + "\n")

        run_slices((check_subtasks,), ["bend"], {}, self.out, jobs=3)
        self.assertEqual((self.out / "subtasks/result.json").read_text(), "task-0,task-1,task-2\n")

        seq_threads = []

        def check_sequential(command, environment, work):
            caller = threading.get_ident()
            observed = run_tasks([
                lambda i=i: (seq_threads.append(threading.get_ident() == caller), i)[1]
                for i in range(3)
            ])
            evidence = work / "sequential"
            evidence.mkdir()
            (evidence / "result.json").write_text(",".join(map(str, observed)) + "\n")

        run_slices((check_sequential,), ["bend"], {}, self.out, jobs=1)
        self.assertEqual(seq_threads, [True, True, True])
        self.assertEqual((self.out / "sequential/result.json").read_text(), "0,1,2\n")

        def fail_first():
            raise RuntimeError("injected subtask failure")

        with self.assertRaisesRegex(RuntimeError, "injected subtask failure"):
            run_tasks([lambda: 1, fail_first, lambda: 3], jobs=3)

    def test_in_run_bendtt_dedup_caches_identical_books_within_run_only(self):
        counter = self.out.parent / "bendtt-calls.log"
        stub = self.out.parent / "fake_bendtt.py"
        stub.write_text(f'''#!{sys.executable}
import sys
from pathlib import Path
with open({str(counter)!r}, "a") as fh:
    fh.write(Path(sys.argv[1]).name + "\\n")
text = Path(sys.argv[1]).read_text()
if "FAIL" in text:
    print("SOME PROOFS FAIL")
    sys.exit(1)
print("ALL PROOFS CHECK")
''')
        stub.chmod(0o755)

        def check_dedup(command, environment, work):
            ev = work / "dedup"
            ev.mkdir()
            b1 = ev / "a.bendtt"
            b2 = ev / "b.bendtt"
            b3 = ev / "c.bendtt"
            b4 = ev / "d.bendtt"
            b1.write_text("same book\n")
            b2.write_text("same book\n")
            b3.write_text("different book\n")
            b4.write_text("FAIL book\n")
            res = run_tasks([
                lambda: subprocess.run([environment["BENDTT"], str(b1)], capture_output=True, text=True),
                lambda: subprocess.run([environment["BENDTT"], str(b2)], capture_output=True, text=True),
                lambda: subprocess.run([environment["BENDTT"], str(b3)], capture_output=True, text=True),
                lambda: subprocess.run([environment["BENDTT"], str(b4)], capture_output=True, text=True),
            ])
            r5 = subprocess.run([environment["BENDTT"], str(b2)], capture_output=True, text=True)
            if (res[0].returncode != 0 or res[1].returncode != 0 or res[2].returncode != 0
                    or res[3].returncode != 1 or r5.returncode != 0):
                raise RuntimeError("Unexpected return codes from dedup shim")
            if res[0].stdout.strip() != "ALL PROOFS CHECK" or r5.stdout.strip() != "ALL PROOFS CHECK":
                raise RuntimeError("Unexpected stdout from dedup shim")
            if res[3].stdout.strip() != "SOME PROOFS FAIL":
                raise RuntimeError("Failure verdict not preserved by dedup shim")
            (ev / "result.json").write_text('{"ok": true}\n')

        run_slices((check_dedup,), ["bend"], {"BENDTT": str(stub)}, self.out, jobs=4)
        self.assertFalse((self.out / "_slice_workers").exists())
        self.assertEqual(len(counter.read_text().splitlines()), 3)

        # A fresh run_slices invocation must never reuse prior run state.
        out2 = self.out.parent / "evidence2"
        (out2 / "original/DPGraph").mkdir(parents=True)
        (out2 / "original/DPGraph/PROOF.bend").write_text("def main() -> Nat:\n  0n\n")
        run_slices((check_dedup,), ["bend"], {"BENDTT": str(stub)}, out2, jobs=2)
        self.assertEqual(len(counter.read_text().splitlines()), 6)

    def test_verdict_bundle_imports_all_sources_without_mutating_source_tree(self):
        ev = self.out / "bundle-ev"
        mutant = ev / "mutant/Slice"
        mutant.mkdir(parents=True)
        (mutant / "A.bend").write_text("a\n")
        (mutant / "B.bend").write_text("b\n")
        seen = self.out.parent / "seen_bundle.txt"
        fake_bend = self.out.parent / "fake_bend.py"
        fake_bend.write_text(f'''#!{sys.executable}
import sys
from pathlib import Path
Path({str(seen)!r}).write_text(Path(sys.argv[1]).read_text())
print("ALL PROOFS CHECK")
''')
        fake_bend.chmod(0o755)
        verdict_bundle([str(fake_bend)], [mutant / "A.bend", mutant / "B.bend"],
                       dict(os.environ), ev, ev / "mutant-bundle.log")
        content = seen.read_text()
        self.assertIn("import ./mutant/Slice/A.bend as M0", content)
        self.assertIn("import ./mutant/Slice/B.bend as M1", content)
        self.assertFalse((ev / ".mutant-bundle.bend").exists())
        self.assertEqual(sorted(p.name for p in mutant.iterdir()), ["A.bend", "B.bend"])

    def test_in_run_original_proof_cache_captures_book_dedups_and_invalidates_on_change(self):
        bend_calls = self.out.parent / "bend-calls.log"
        bendtt_calls = self.out.parent / "bendtt-calls2.log"
        fake_bendtt = self.out.parent / "fake_bendtt2.py"
        fake_bendtt.write_text(f'''#!{sys.executable}
import sys
from pathlib import Path
with open({str(bendtt_calls)!r}, "a") as fh:
    fh.write(repr(Path(sys.argv[1]).read_text()) + "\\n")
print("ALL PROOFS CHECK")
''')
        fake_bendtt.chmod(0o755)
        fake_bend = self.out.parent / "fake_bend2.py"
        fake_bend.write_text(f'''#!{sys.executable}
import os, subprocess, sys, tempfile
from pathlib import Path
with open({str(bend_calls)!r}, "a") as fh:
    fh.write(" ".join(sys.argv[1:]) + "\\n")
src = Path(sys.argv[1])
book_text = "BOOK:" + src.read_text().strip() + "\\n"
if "--verdict" in sys.argv:
    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / "in.bendtt"
        inp.write_text(book_text)
        p = subprocess.run([os.environ["BENDTT"], str(inp)], capture_output=True, text=True)
        sys.stdout.write(p.stdout)
        sys.stderr.write(p.stderr)
        sys.exit(p.returncode)
if "-o" in sys.argv:
    out_path = Path(sys.argv[sys.argv.index("-o") + 1])
    out_path.write_text(book_text)
    sys.exit(0)
sys.exit(2)
''')
        fake_bend.chmod(0o755)

        def check_cache_and_invalidation(command, environment, work):
            ev = work / "cached"
            ev.mkdir()
            proof = work / "original/DPGraph/PROOF.bend"
            book = ev / "proof.bendtt"
            # Concurrent proof.log + -o proof.bendtt must share ONE bend + bendtt call.
            run_tasks([
                lambda: verdict(command, proof, environment, ev / "proof.log"),
                lambda: run_cmd([*command, str(proof), "-o", str(book)],
                                proof.parent, environment, ev / "elaboration.log"),
            ])
            if book.read_text() != "BOOK:def main() -> Nat:\n  0n\n":
                raise RuntimeError(f"Unexpected captured book: {book.read_text()!r}")
            # Restored verdict on unmodified original reuses the in-run verdict.
            verdict(command, proof, environment, ev / "restored-proof.log")
            if (ev / "restored-proof.log").read_text().strip() != "ALL PROOFS CHECK":
                raise RuntimeError("Missing restored verdict")
            # Direct bendtt on captured book hits bendtt dedup.
            direct = run_cmd([environment["BENDTT"], str(book)], ev, environment, ev / "direct.log")
            if direct.strip() != "ALL PROOFS CHECK":
                raise RuntimeError("Missing direct verdict")
            # Mutating original MUST invalidate the live tree hash and invoke bend fresh.
            proof.write_text("def main() -> Nat:\n  1n\n")
            verdict(command, proof, environment, ev / "after-edit.log")
            book2 = ev / "proof2.bendtt"
            run_cmd([*command, str(proof), "-o", str(book2)],
                    proof.parent, environment, ev / "elaboration2.log")
            if book2.read_text() != "BOOK:def main() -> Nat:\n  1n\n":
                raise RuntimeError(f"Cache failed to invalidate after edit: {book2.read_text()!r}")
            (ev / "result.json").write_text('{"ok": true}\n')

        run_slices((check_cache_and_invalidation,), [str(fake_bend)],
                   {"BENDTT": str(fake_bendtt)}, self.out, jobs=2)
        # Exactly 2 bend invocations (original + edited) and 2 real bendtt calls.
        self.assertEqual(len(bend_calls.read_text().splitlines()), 2)
        self.assertEqual(len(bendtt_calls.read_text().splitlines()), 2)

    def test_priority_semaphore_respects_priority_and_cap(self):
        sem = _SUPPORT._PrioritySemaphore(1)
        order = []
        entered = threading.Event()
        release = threading.Event()

        def holder():
            with sem.acquire(priority=0):
                entered.set()
                release.wait(timeout=5)

        def waiter(prio, label):
            with sem.acquire(priority=prio):
                order.append(label)

        t0 = threading.Thread(target=holder)
        t0.start()
        self.assertTrue(entered.wait(timeout=5))
        t_low = threading.Thread(target=waiter, args=(10, "low"))
        t_high = threading.Thread(target=waiter, args=(1, "high"))
        t_low.start()
        time.sleep(0.05)
        t_high.start()
        time.sleep(0.05)
        release.set()
        for t in (t0, t_low, t_high):
            t.join(timeout=5)
        self.assertEqual(order, ["high", "low"])

    def test_fork_pool_isolates_top_level_slices_and_shares_in_run_proof_cache(self):
        bend_calls = self.out.parent / "fork-bend-calls.log"
        fake_bendtt = self.out.parent / "fork_bendtt.py"
        fake_bendtt.write_text(f'''#!{sys.executable}
print("ALL PROOFS CHECK")
''')
        fake_bendtt.chmod(0o755)
        fake_bend = self.out.parent / "fork_bend.py"
        fake_bend.write_text(f'''#!{sys.executable}
import os, subprocess, sys, tempfile
from pathlib import Path
with open({str(bend_calls)!r}, "a") as fh:
    fh.write(" ".join(sys.argv[1:]) + "\\n")
book_text = "BOOK:ok\\n"
if "--verdict" in sys.argv:
    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / "in.bendtt"
        inp.write_text(book_text)
        p = subprocess.run([os.environ["BENDTT"], str(inp)], capture_output=True, text=True)
        sys.stdout.write(p.stdout)
        sys.exit(p.returncode)
sys.exit(2)
''')
        fake_bend.chmod(0o755)
        run_slices((_fork_slice_a, _fork_slice_b), [str(fake_bend)],
                   {"BENDTT": str(fake_bendtt)}, self.out, jobs=2)
        self.assertEqual((self.out / "fork-a/proof.bendtt").read_text(), "BOOK:ok\n")
        self.assertEqual((self.out / "fork-a/restored-proof.log").read_text().strip(), "ALL PROOFS CHECK")
        self.assertEqual((self.out / "fork-b/proof.log").read_text().strip(), "ALL PROOFS CHECK")
        # Both slices checked the exact same original/DPGraph/PROOF.bend across processes -> 1 bend call.
        self.assertEqual(len(bend_calls.read_text().splitlines()), 1)
        if sys.platform != "win32":
            self.assertNotEqual(int((self.out / "fork-a/pid.txt").read_text().strip()), os.getpid())

    def test_data_driven_runner_enforces_inventory_laws_and_mutation_gates(self):
        bin_dir = self.out.parent / "fake-bin"
        bin_dir.mkdir()
        fake_bendtt = bin_dir / "fake_bendtt.py"
        fake_bendtt.write_text(f'''#!{sys.executable}
print("ALL PROOFS CHECK")
''')
        fake_bendtt.chmod(0o755)

        fake_lake = bin_dir / "lake"
        fake_lake.write_text(f'''#!{sys.executable}
import os
print(os.environ.get("FAKE_LEAN_OUT", "[1, 0, 0]"))
''')
        fake_lake.chmod(0o755)

        fake_bend = bin_dir / "fake_bend.py"
        fake_bend.write_text(f'''#!{sys.executable}
import os, re, subprocess, sys, tempfile
from pathlib import Path

src = Path(sys.argv[1])
args = sys.argv[2:]
candidate = src.parent / "Candidate.bend"
mutated = candidate.is_file() and "False{{}}" in candidate.read_text()

if "--check-only" in args:
    sys.exit(0)

def render_book():
    laws_file = src.parent / "LAWS.bend"
    lines = []
    omit = os.environ.get("FAKE_OMIT_LAW", "")
    if laws_file.is_file():
        for name in re.findall(r"^law ([A-Za-z_][A-Za-z_0-9]*):", laws_file.read_text(), re.MULTILINE):
            if name != omit:
                lines.append(f"LAWS_3a_{{name.replace('_', '__')}} : Unit = ()")
    if os.environ.get("FAKE_INCLUDE_MAIN", "1") == "1":
        lines.append("Comparison_3a_main : Unit = ()")
    return "\\n".join(lines) + "\\n"

if "--verdict" in args:
    if src.name == "PROOF.bend" and mutated:
        loc = os.environ.get("FAKE_MUTANT_LOC", "candidate_exact")
        print(f"SOME PROOFS FAIL\\nexpected: True\\nobserved: False\\nLocation: Laws.{{loc}}")
        sys.exit(1)
    book_text = render_book()
    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / "in.bendtt"
        inp.write_text(book_text)
        proc = subprocess.run([os.environ["BENDTT"], str(inp)], capture_output=True, text=True)
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        sys.exit(proc.returncode)

if "-o" in args:
    out_path = Path(args[args.index("-o") + 1])
    out_path.write_text(render_book())
    sys.exit(0)

print("[1n, 0n, 1n]" if mutated else "[1n, 0n, 0n]")
''')
        fake_bend.chmod(0o755)

        def write_demo(root):
            demo = root / "original/Demo"
            demo.mkdir(parents=True)
            (demo / "Candidate.bend").write_text("def guard() -> Bool:\n  True{}\n")
            (demo / "Comparison.bend").write_text("def main() -> List<&2, Nat>:\n  [1n, 0n, 0n]\n")
            (demo / "LAWS.bend").write_text(
                "law basic_refl:\n  0n == 0n\n"
                "law candidate_exact:\n  0n == 0n\n"
            )
            (demo / "PROOF.bend").write_text("import ./LAWS.bend as Laws\n")

        spec = SliceSpec(
            name="demo",
            label="Demo slice",
            directory="Demo",
            modules=("Candidate.bend", "Comparison.bend", "LAWS.bend", "PROOF.bend"),
            laws=("basic_refl", "candidate_exact"),
            expected=[1, 0, 0],
            mutated=[1, 0, 1],
            mutation_file="Demo/Candidate.bend",
            mutation_before="def guard() -> Bool:\n  True{}",
            mutation_after="def guard() -> Bool:\n  False{}",
            mutation_location="candidate_exact",
            lean_oracle="tests/fake_demo_comparison.lean",
            mutant_files=("Candidate.bend", "Comparison.bend"),
            correspondence="Demo.Correspondence",
        )
        base_env = dict(
            os.environ,
            PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""),
            BENDTT=str(fake_bendtt),
        )

        # Happy path via make_slice + run_slices.
        slice_fn = make_slice(spec)
        self.assertEqual(slice_fn.__name__, "check_demo")
        self.assertEqual(slice_fn.__qualname__, "check_demo")
        happy_out = self.out.parent / "runner-happy"
        write_demo(happy_out)
        run_slices((slice_fn,), [str(fake_bend)], base_env, happy_out, jobs=2)
        ev = happy_out / "demo"
        report = json.loads((ev / "result.json").read_text())
        self.assertEqual(report["slice"], "demo")
        self.assertTrue(report["laws_kernel_checked"])
        self.assertTrue(report["observations_agree"])
        self.assertTrue(report["mutation_rejected"])
        self.assertTrue(report["whole_source_mutation_guard"])
        self.assertEqual(report["original_observations"], [1, 0, 0])
        self.assertEqual(report["mutant_observations"], [1, 0, 1])
        self.assertIs(report["cross_language_equivalence_proved"], False)
        for required_log in (
            "proof.log", "comparison-proof.log", "proof.bendtt", "direct.log",
            "bend.log", "lean.log", "mutant-observations.log", "mutation-proof.log",
            "mutant-bundle.log", "restored-proof.log",
        ):
            self.assertTrue((ev / required_log).is_file(), f"Missing {required_log}")

        # Happy path with comparison_in_proof=False (runs verdict on Comparison.bend, no Comparison_3a_main required).
        standalone_spec = SliceSpec(**{**spec.__dict__, "comparison_in_proof": False})
        standalone_out = self.out.parent / "runner-standalone-comp"
        write_demo(standalone_out)
        run_slice(standalone_spec, [str(fake_bend)],
                  dict(base_env, FAKE_INCLUDE_MAIN="0"), standalone_out)
        self.assertEqual(
            (standalone_out / "demo/comparison-proof.log").read_text().strip(),
            "ALL PROOFS CHECK",
        )

        # Reject wrong mutant proof failure location.
        wrong_loc_out = self.out.parent / "runner-wrong-loc"
        write_demo(wrong_loc_out)
        with self.assertRaisesRegex(RuntimeError, r"failed outside Laws\.candidate_exact"):
            run_slice(spec, [str(fake_bend)],
                      dict(base_env, FAKE_MUTANT_LOC="other_law"), wrong_loc_out)

        # Reject missing law in LAWS.bend.
        missing_law_out = self.out.parent / "runner-missing-law"
        write_demo(missing_law_out)
        (missing_law_out / "original/Demo/LAWS.bend").write_text("law basic_refl:\n  0n == 0n\n")
        with self.assertRaisesRegex(RuntimeError, "laws differ from the checked inventory"):
            run_slice(spec, [str(fake_bend)], base_env, missing_law_out)

        # Reject law declared in LAWS.bend but absent from elaborated proof.bendtt.
        missing_export_out = self.out.parent / "runner-missing-export"
        write_demo(missing_export_out)
        with self.assertRaisesRegex(RuntimeError, "law absent from kernel input: candidate_exact"):
            run_slice(spec, [str(fake_bend)],
                      dict(base_env, FAKE_OMIT_LAW="candidate_exact"), missing_export_out)

        # Reject extra uninventoried module file.
        drift_out = self.out.parent / "runner-drift"
        write_demo(drift_out)
        (drift_out / "original/Demo/Extra.bend").write_text("def extra() -> Nat:\n  0n\n")
        with self.assertRaisesRegex(RuntimeError, "module inventory differs"):
            run_slice(spec, [str(fake_bend)], base_env, drift_out)


if __name__ == "__main__":
    unittest.main()
