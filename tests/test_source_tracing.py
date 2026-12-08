"""Guard the pinned checker's import of real Lean source annotations."""

from pathlib import Path
import tempfile
import unittest

from intentbond.oft import default_jar, export_items, validate_jar
from intentbond.snapshot import Snapshot

ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'DPGraph/Formula.lean'


class LeanSourceTracingTests(unittest.TestCase):
    def test_pinned_checker_retains_bend_artifacts_at_actual_declarations(self):
        # [itest->req~intentbond-workflow~1]
        sources = ['bend/' + name for name in
                   ('model.bend', 'checker.bend', 'PROOF.bend', 'examples.bend')]
        sources += ['bend/initializer/' + name for name in
                    ('model.bend', 'eval.bend', 'checker.bend', 'PROOF.bend', 'examples.bend')]
        sources += ['bend/DPGraph/' + name for name in
                    ('Graph.bend', 'Formula.bend', 'Semantics.bend', 'Fixture.bend', 'PROOF.bend')]
        with tempfile.TemporaryDirectory(prefix="clafer-bend-trace-") as temporary:
            root = Path(temporary)
            originals = {}
            for name in sources:
                originals[name] = (ROOT / name).read_bytes()
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(originals[name])
            output = root / 'evidence'
            output.mkdir()
            snapshot = Snapshot(root, 'bend-import-regression', 'worktree',
                                [{'path': name, 'mode': '100644'} for name in sources])
            jar = default_jar()
            validate_jar(jar)
            items, result, _ = export_items(snapshot, sources, jar, 'java', output, 'source')
            self.assertEqual(result['status'], 'passed')
            self.assertEqual({item['path'] for item in items}, set(sources))
            self.assertTrue({'proof', 'impl', 'utest'} <= {item['type'] for item in items})
            for item in items:
                line = originals[item['path']].decode().splitlines()[item['line'] - 1]
                self.assertIn('[' + item['type'] + '->req~', line)
                allowed = ({'dpgraph-core', 'formula-translation',
                            'dpgraph-interpretation'} if '/DPGraph/' in item['path'] else
                           {'behavioral-structural-compatibility', 'behavioral-integer-arithmetic',
                            'behavioral-integer-coercion'} if '/initializer/' in item['path'] else
                           {'clafer-structural-satisfaction', 'clafer-finite-checker',
                            'clafer-checker-witnesses'})
                self.assertTrue(any('->req~' + name + '~1]' in line for name in allowed))
            for name in sources:
                self.assertEqual((root / name).read_bytes(), originals[name])

    def test_pinned_checker_retains_real_lean_artifacts_and_locations(self):
        # [itest->req~intentbond-workflow~1]
        source = (ROOT / SOURCE).read_bytes()
        with tempfile.TemporaryDirectory(prefix="clafer-source-trace-") as temporary:
            root = Path(temporary)
            path = root / SOURCE
            path.parent.mkdir(parents=True)
            path.write_bytes(source)
            output = root / "evidence"
            output.mkdir()
            snapshot = Snapshot(root, "source-import-regression", "worktree",
                                [{"path": SOURCE, "mode": "100644"}])
            jar = default_jar()
            validate_jar(jar)
            items, result, _ = export_items(snapshot, [SOURCE], jar, "java", output, "source")
            self.assertEqual(result["status"], "passed")
            self.assertTrue({'proof', 'impl'} <= {item["type"] for item in items})
            lines = source.decode().splitlines()
            for item in items:
                self.assertEqual(item["path"], SOURCE)
                self.assertGreater(item["line"], 0)
                self.assertLessEqual(item["line"], len(lines))
                self.assertIn("[" + item["type"] + "->req~", lines[item["line"] - 1])
            self.assertEqual(path.read_bytes(), source)


if __name__ == "__main__":
    unittest.main()
