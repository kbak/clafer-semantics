"""Compare partial observations and initializer guards, then challenge completeness."""

import itertools
import json
import re
import shutil

from runtime import HERE, ROOT, digest
from support import run, verdict


def candidates():
    leaves = [(-1,), (0,), (1,), (2,), (6,), (7,)]
    divisions = [a + b + (-2,) for a, b in itertools.product(leaves, repeat=2)]
    nested = [code for d in divisions for code in (d + (2, -2), (2,) + d + (-2,))]
    expressions = list(dict.fromkeys(leaves + divisions + nested +
        [(6, 0, -2, 7, 2, -2, -2), (7, 2, -2, 6, 0, -2, -2)]))
    return [{"code": list(code), "present": present, "target": target}
            for code in expressions for present in (False, True)
            for target in (0, 1, 2, 3, 6, 7)]


def expected(case):
    # Independent Python oracle: tag 0 undefined, 1 defined empty, 2 scalar.
    stack = []
    for token in case["code"]:
        if token == -1:
            stack.append((1, 0))
        elif token >= 0:
            stack.append((2, token))
        else:
            right, left = stack.pop(), stack.pop()
            if left[0] == 0 or right[0] == 0 or right[1] == 0:
                stack.append((0, 0))
            else:
                stack.append((2, left[1] // right[1]))
    [(tag, value)] = stack
    accepted = not case["present"] or (tag == 2 and value == case["target"])
    return [tag, value, int(accepted)]


def expression(code):
    stack = []
    for token in code:
        if token == -1:
            stack.append("Model.EmptyExpr{}")
        elif token >= 0:
            stack.append(f"Model.Literal{{{token}n}}")
        else:
            right, left = stack.pop(), stack.pop()
            stack.append(f"Model.Divide{{{left}, {right}}}")
    [expr] = stack
    return expr


def evaluate(command, directory, environment, cases, evidence, prefix):
    results = []
    # A value main uses CPU normalization, with no native/GPU launch.
    for start in range(0, len(cases), 96):
        calls = []
        for case in cases[start:start + 96]:
            expr = expression(case["code"])
            present = "True{}" if case["present"] else "False{}"
            calls.extend([f"tag(Eval.eval({expr}))", f"value(Eval.eval({expr}))",
                          f"decision(Checker.check({expr}, {present}, {case['target']}n))"])
        source = directory / "evaluate.bend"
        source.write_text('''import Base
import ./model.bend as Model
import ./eval.bend as Eval
import ./checker.bend as Checker

def tag(rhs: Model.Observation) -> Nat:
  match rhs:
    case Model.Undefined{}: 0n
    case Model.EmptyValue{}: 1n
    case Model.Scalar{n}: 2n

def value(rhs: Model.Observation) -> Nat:
  match rhs:
    case Model.Undefined{}: 0n
    case Model.EmptyValue{}: 0n
    case Model.Scalar{n}: n

def decision(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def main() -> List<&2, Nat>:
  [''' + ",\n   ".join(calls) + "]\n")
        output = run([*command, str(source)], directory, environment,
                     evidence / f"{prefix}-{start}.log").strip()
        if not re.fullmatch(r"\[\d+n(?:, \d+n)*\]", output):
            raise RuntimeError("Unexpected initializer result representation")
        values = [int(n[:-1]) for n in output[1:-1].split(", ")]
        if len(values) != len(calls):
            raise RuntimeError("Missing initializer observations")
        results.extend(values[i:i + 3] for i in range(0, len(values), 3))
    return results


def mutate(source):
    # Equivalent to requiring definedness AND the original declaration guard.
    # This overrestriction preserves soundness but violates completeness.
    before, after = source.split("def guarded(", 1)
    guard, check = after.split("\ndef check(", 1)
    guard = guard.replace("case False{}:\n      True{}", "case False{}:\n      defined(rhs)")
    return before + '''def defined(rhs: Model.Observation) -> Bool:
  match rhs:
    case Model.Undefined{}: False{}
    case Model.EmptyValue{}: True{}
    case Model.Scalar{n}: True{}

def guarded(''' + guard + "\ndef check(" + check


# [itest->req~bend-initializer-guard~1]
def check_initializers(command, environment, out):
    evidence = out / "initializer"
    evidence.mkdir()
    original = out / "original" / "initializer"
    shutil.copytree(HERE / "initializer", original)
    verdict(command, original / "PROOF.bend", environment, evidence / "proof.log")
    verdict(command, original / "examples.bend", environment, evidence / "examples.log")
    run([*command, str(original / "PROOF.bend"), "-o", str(evidence / "proof.bendtt")],
        original, environment, evidence / "elaboration.log")
    elaborated = (evidence / "proof.bendtt").read_text()
    for law in ("sound", "complete"):
        if not re.search(r"^LAWS_3a_" + law + r" :", elaborated, re.MULTILINE):
            raise RuntimeError(f"Initializer law absent from kernel input: {law}")
    cases = candidates()
    fixtures = evidence / "candidates.json"
    fixtures.write_text(json.dumps(cases) + "\n")
    bend = evaluate(command, original, environment, cases, evidence, "bend")
    lean = json.loads(run(["lake", "env", "lean", "--run",
        "tests/bend_initializer_comparison.lean", str(fixtures)], ROOT, environment, evidence / "lean.log"))
    if bend != lean or bend != [expected(case) for case in cases]:
        raise RuntimeError("Initializer observations or acceptance disagree between Bend, Lean and oracle")
    mutant = evidence / "mutant"
    shutil.copytree(out / "original", mutant)
    checker = mutant / "initializer" / "checker.bend"
    checker.write_text(mutate(checker.read_text()))
    for source in HERE.rglob("*.bend"):
        relative = source.relative_to(HERE)
        if str(relative) != "initializer/checker.bend":
            if digest(mutant / relative) != digest(out / "original" / relative):
                raise RuntimeError(f"Initializer mutation changed {relative}")
    verdict(command, checker, environment, evidence / "mutant-checker.log")
    bad = evaluate(command, checker.parent, environment, cases, evidence, "mutant")
    witness = cases.index({"code": [6, 0, -2], "present": False, "target": 3})
    if bend[witness] != [0, 0, 1] or bad[witness] != [0, 0, 0]:
        raise RuntimeError("Strict-definedness mutation missed the absent division-by-zero witness")
    if [row[:2] for row in bend] != [row[:2] for row in bad]:
        raise RuntimeError("Mutation changed expression observations")
    if bad != [[tag, value, int(tag != 0 and accepted)] for tag, value, accepted in bend]:
        raise RuntimeError("Mutant is not the intended unconditional-definedness restriction")
    failure = run([*command, str(checker.parent / "PROOF.bend"), "--verdict"],
                  checker.parent, environment, evidence / "mutation-proof.log", success=False)
    if not all(token in failure for token in
               ("SOME PROOFS FAIL", "expected", "observed", "Location: guarded_complete")):
        raise RuntimeError("Mutation failed outside the intended completeness obligation")
    verdict(command, original / "PROOF.bend", environment, evidence / "restored-proof.log")
    (evidence / "result.json").write_text(json.dumps({
        "toolchain": json.loads((HERE / "toolchain.json").read_text()),
        "sources": {str(p.relative_to(HERE)): digest(p) for p in HERE.rglob("*.bend")},
        "cases": len(cases), "observations_agree": True, "acceptance_agrees": True,
        "strict_definedness_mutation_rejected": True,
        "cross_language_equivalence_proved": False, "execution": "cpu-normalization"}, indent=2) + "\n")
    print("Bend initializer proofs, Lean observations and strict-definedness mutation passed.", flush=True)
