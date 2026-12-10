"""Check Bend proofs, compare exact Lean candidates, and challenge a mutation."""

import argparse
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from runtime import HERE, ROOT, digest, prepare
from support import run, verdict
from initializers import check_initializers
from foundation import check_foundation
from kernel_checks import check_kernel
from semantic_equality import check_semantic_equality
from model_restriction import check_model_restriction
from model_transport import check_model_transport
from spans import check_spans
from families import check_families
from composition import check_composition
from relations import check_relations
from support_spans import check_support_spans
from unary_predicates import check_unary_predicates
from isomorphisms import check_isomorphisms
from inclusions import check_inclusions
from span_predicates import check_span_predicates
from predicate_signatures import check_predicate_signatures
from cover_disjoint import check_coverage
from bag_keys import check_bag_keys
from functional_keys import check_functional_keys
from multiplicity_bounds import check_multiplicity_bounds
from ambient_graph import check_ambient_graph
from pushout_data import check_pushout_data
from predicate_interpretation import check_predicate_interpretation
from pushout_universal import check_pushout_universal
from model_amalgamation import check_model_amalgamation
from referent_image import check_referent_image
from navigation import check_navigation
from vocabulary import check_vocabulary
from structure import check_structure
from formalcd_morphism import check_formalcd_morphism
from referent_descent import check_referent_descent
from metamodel_shape import check_metamodel_shape
from formula_identity import check_formula_identity
from self_description import check_self_description
from integer_realization import check_integer_realization
from metamodel_disciplines import check_metamodel_disciplines
from guarded_vc import check_guarded_vc
from telematics import check_telematics
from effective_syntax import check_effective_syntax
from tagged_extents import check_tagged_extents
from realization_arrows import check_realization_arrows
from canonical_names import check_canonical_names
from canonical_arities import check_canonical_arities
from canonical_restrictions import check_canonical_restrictions
from canonical_builtins import check_canonical_builtins
from canonical_reflection import check_canonical_reflection
from canonical_model import check_canonical_model
from reconstruction import check_reconstruction
from semantic_views import check_semantic_views
from closed_arity import check_closed_arity
from self_inventory import check_self_inventory
from local_reconstruction import check_local_reconstruction
from self_instance import check_self_instance
from resolved_syntax import check_resolved_syntax
from input_validity import check_input_validity
from shape_roles import check_shape_roles
from shape_diagrams import check_shape_diagrams
from mcs_metamodel import check_mcs_metamodel
from mcs_families import check_mcs_families
from mcs_labels import check_mcs_labels
from mcs_formulas import check_mcs_formulas
from mcs_gluing import check_mcs_gluing
from mcs_descent import check_mcs_descent
from mcs_origins import check_mcs_origins
from compile_local import check_compile_local


def candidates():
    return [{"optional": optional, "counts": list(counts)}
            for optional in (True, False) for size in range(4)
            for counts in itertools.product(range(4), repeat=size)]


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
    marker = "def check("
    if source.count(marker) != 1:
        raise RuntimeError("Missing unique multiplicity checker mutation site")
    before = source[:source.index(marker)]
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


# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def check(out, cache):
    out = Path(out).resolve()
    if out.is_relative_to(ROOT):
        raise ValueError("Keep Bend evidence outside the repository")
    out.mkdir(parents=True, exist_ok=False)
    command, environment = prepare(cache)
    original = out / "original"
    original.mkdir()
    for source in HERE.rglob("*.bend"):
        destination = original / source.relative_to(HERE)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
    check_kernel(command, environment, out, cache)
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
    check_initializers(command, environment, out)
    check_foundation(command, environment, out)
    check_semantic_equality(command, environment, out)
    check_model_restriction(command, environment, out)
    check_model_transport(command, environment, out)
    check_spans(command, environment, out)
    check_families(command, environment, out)
    check_composition(command, environment, out)
    check_relations(command, environment, out)
    check_support_spans(command, environment, out)
    check_unary_predicates(command, environment, out)
    check_isomorphisms(command, environment, out)
    check_inclusions(command, environment, out)
    check_span_predicates(command, environment, out)
    check_predicate_signatures(command, environment, out)
    check_coverage(command, environment, out)
    check_bag_keys(command, environment, out)
    check_functional_keys(command, environment, out)
    check_multiplicity_bounds(command, environment, out)
    check_ambient_graph(command, environment, out)
    check_pushout_data(command, environment, out)
    check_predicate_interpretation(command, environment, out)
    check_pushout_universal(command, environment, out)
    check_model_amalgamation(command, environment, out)
    check_referent_image(command, environment, out)
    check_navigation(command, environment, out)
    check_vocabulary(command, environment, out)
    check_structure(command, environment, out)
    check_formalcd_morphism(command, environment, out)
    check_referent_descent(command, environment, out)
    check_metamodel_shape(command, environment, out)
    check_formula_identity(command, environment, out)
    check_self_description(command, environment, out)
    check_integer_realization(command, environment, out)
    check_metamodel_disciplines(command, environment, out)
    check_guarded_vc(command, environment, out)
    check_telematics(command, environment, out)
    check_effective_syntax(command, environment, out)
    check_tagged_extents(command, environment, out)
    check_realization_arrows(command, environment, out)
    check_canonical_names(command, environment, out)
    check_canonical_arities(command, environment, out)
    check_canonical_restrictions(command, environment, out)
    check_canonical_builtins(command, environment, out)
    check_canonical_reflection(command, environment, out)
    check_canonical_model(command, environment, out)
    check_reconstruction(command, environment, out)
    check_semantic_views(command, environment, out)
    check_closed_arity(command, environment, out)
    check_self_inventory(command, environment, out)
    check_local_reconstruction(command, environment, out)
    check_self_instance(command, environment, out)
    check_resolved_syntax(command, environment, out)
    check_input_validity(command, environment, out)
    check_shape_roles(command, environment, out)
    check_shape_diagrams(command, environment, out)
    check_mcs_metamodel(command, environment, out)
    check_mcs_families(command, environment, out)
    check_mcs_labels(command, environment, out)
    check_mcs_formulas(command, environment, out)
    check_mcs_gluing(command, environment, out)
    check_mcs_descent(command, environment, out)
    check_mcs_origins(command, environment, out)
    check_compile_local(command, environment, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=os.environ.get("CLAFER_BEND_EVIDENCE"))
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "CLAFER_BEND_CACHE", str(Path.home() / ".cache/clafer-bend"))))
    args = parser.parse_args()
    output = args.out or Path(tempfile.mkdtemp(prefix="clafer-bend-evidence-")) / "run"
    check(output, args.cache)
