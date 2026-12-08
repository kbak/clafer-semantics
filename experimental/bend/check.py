"""Check Bend proofs, compare exact Lean candidates, and challenge a mutation."""

import argparse
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from runtime import HERE, ROOT, digest, prepare


def candidates():
    return [{"optional": optional, "counts": list(counts)}
            for optional in (True, False) for size in range(4)
            for counts in itertools.product(range(4), repeat=size)]


def run(command, cwd, environment, log, success=True):
    result = subprocess.run(command, cwd=cwd, env=environment, text=True,
                            capture_output=True, timeout=180)
    log.write_text(result.stdout + result.stderr)
    if (result.returncode == 0) != success:
        raise RuntimeError(f"Unexpected result for {log.name}:\n{result.stdout}{result.stderr}")
    return result.stdout + result.stderr


def verdict(command, source, environment, log):
    output = run([*command, str(source), "--verdict"], source.parent, environment, log)
    if output.strip() != "ALL PROOFS CHECK":
        raise RuntimeError(f"Missing kernel proof verdict in {log.name}")


def evaluate(command, directory, environment, cases, log):
    calls = []
    for case in cases:
        counts = ", ".join(f"{n}n" for n in case["counts"])
        mode = "Optional" if case["optional"] else "Mandatory"
        calls.append(f"Checker.check([{counts}], Model.{mode}{{}})")
    main = directory / "evaluate.bend"
    main.write_text('import Base\nimport ./checker.bend as Checker\n'
                    'import ./model.bend as Model\n\ndef main() -> List<&2, Bool>:\n  [' +
                    ",\n   ".join(calls) + "]\n")
    output = run([*command, str(main)], directory, environment, log).strip()
    if not re.fullmatch(r"\[(?:True\{\}|False\{\})(?:, (?:True\{\}|False\{\}))*\]", output):
        raise RuntimeError("Unexpected Bend result representation")
    return [value == "True{}" for value in output[1:-1].split(", ")]


def mutate(source):
    """Replace only checker code, retaining the independent meaning and laws."""
    before = source[:source.index("# [impl->req~bend-local-multiplicity~1]")]
    return before + '''def total(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{n, rest}:
      Nat.add(n, total(rest))

def global(total: Nat, parents: Nat, mode: Model.Mode) -> Bool:
  match mode:
    case Model.Optional{}:
      Nat.is_le(total, parents)
    case Model.Mandatory{}:
      Nat.is_eq(total, parents)

def check(+xs: List<&2, Nat>, mode: Model.Mode) -> Bool:
  global(total(xs), List.length(&2, Nat, xs), mode)
'''


# [itest->req~bend-local-multiplicity~1]
def check(out, cache):
    out = Path(out).resolve()
    if out.is_relative_to(ROOT):
        raise ValueError("Keep experiment evidence outside the repository")
    out.mkdir(parents=True, exist_ok=False)
    command, environment = prepare(cache)
    original = out / "original"
    original.mkdir()
    for source in HERE.glob("*.bend"):
        shutil.copyfile(source, original / source.name)
    verdict(command, original / "PROOF.bend", environment, out / "proof.log")
    verdict(command, original / "examples.bend", environment, out / "examples.log")
    # Retain the elaboration consumed by BendTT for inspection as well as its verdict.
    run([*command, str(original / "PROOF.bend"), "-o", str(out / "proof.bendtt")],
        original, environment, out / "elaboration.log")
    elaborated = (out / "proof.bendtt").read_text()
    for law in ("sound", "complete"):
        if not re.search(r"^LAWS_3a_" + law + r" :", elaborated, re.MULTILINE):
            raise RuntimeError(f"Required law absent from kernel input: {law}")
    cases = candidates()
    fixtures = out / "candidates.json"
    fixtures.write_text(json.dumps(cases) + "\n")
    bend = evaluate(command, original, environment, cases, out / "bend.log")
    lean = json.loads(run(["lake", "env", "lean", "--run", "tests/bend_comparison.lean", str(fixtures)],
                          ROOT, environment, out / "lean.log"))
    expected = [all(n <= 1 if case["optional"] else n == 1 for n in case["counts"])
                for case in cases]
    if bend != lean or bend != expected:
        raise RuntimeError("Bend, Lean and independently specified fixture outcomes disagree")
    mutant = out / "mutant"
    shutil.copytree(original, mutant)
    (mutant / "checker.bend").write_text(mutate((original / "checker.bend").read_text()))
    for name in ("model.bend", "LAWS.bend", "PROOF.bend"):
        if digest(mutant / name) != digest(original / name):
            raise RuntimeError(f"Mutation changed {name}")
    verdict(command, mutant / "checker.bend", environment, out / "mutant-checker.log")
    bad = evaluate(command, mutant, environment, cases, out / "mutant-results.log")
    witness = cases.index({"optional": False, "counts": [2, 0]})
    balanced = cases.index({"optional": False, "counts": [1, 1]})
    if not (bad[witness] and bad[balanced] and not bend[witness] and bend[balanced]):
        raise RuntimeError("Global-count mutation did not exhibit the intended defect")
    failure = run([*command, str(mutant / "PROOF.bend"), "--verdict"], mutant, environment,
                  out / "mutation-proof.log", success=False)
    if not all(token in failure for token in ("SOME PROOFS FAIL", "expected", "observed", "Location: Laws.sound")):
        raise RuntimeError("Mutation failed outside the intended soundness obligation")
    verdict(command, original / "PROOF.bend", environment, out / "restored-proof.log")
    (out / "result.json").write_text(json.dumps({
        "toolchain": json.loads((HERE / "toolchain.json").read_text()),
        "sources": {p.name: digest(p) for p in HERE.glob("*.bend")},
        "cases": len(cases), "agreement": True, "global_mutation_rejected": True,
        "cross_language_equivalence_proved": False}, indent=2) + "\n")
    print("Bend kernel proofs, Lean comparison and global-count mutation passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=os.environ.get("CLAFER_BEND_EVIDENCE"))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "CLAFER_BEND_CACHE", str(Path.home() / ".cache/clafer-bend"))))
    args = parser.parse_args()
    output = args.out or Path(tempfile.mkdtemp(prefix="clafer-bend-evidence-")) / "run"
    check(output, args.cache)
