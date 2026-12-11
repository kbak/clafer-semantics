import Base
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Predicate.bend as Predicate
import ../constraint_denotation/Fixture.bend as DenotFixture
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_typing/Constraint.bend as Constraint

# Executable 14-element observation vector matching
# Clafer.BendConstraintPredicatesExamples.observations for #387.
# [itest->req~clafer-integer-extraction~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2, Nat>:
  [accept(
     Fixture.RepeatedDistinctSameId(),
     Fixture.repeated_distinct_and_same_id()),
   accept(
     Fixture.RepeatedSameLinksAndMeaning(),
     Fixture.repeated_same_links_and_meaning()),
   accept(
     Fixture.RenamingPreservesShadowing(),
     Fixture.renaming_preserves_nested_shadowing()),
   accept(
     Fixture.SupportCongrIgnoresUnobserved(),
     Fixture.support_congr_ignores_unobserved_extent()),
   accept(
     Fixture.WideningPathIrrelevantAgrees(),
     Fixture.widening_path_irrelevant_agrees()),
   accept(
     Predicate.ConstraintMeaning(
       IntFixture.U(), Fragment.constraint(),
       Constraint.domains_nil(Fragment.support()),
       IntFixture.integers(),
       Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23())),
     Fixture.closed_version_predicate_greater_holds()),
   accept(
     Predicate.ConstraintMeaning(
       IntFixture.U(), Fragment.constraint(),
       Constraint.domains_nil(Fragment.support()),
       IntFixture.integers(),
       Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m22())),
     Fixture.closed_version_predicate_equal_holds()),
   reject(
     Fixture.ClosedVersionLowerHolds(),
     Fixture.closed_version_predicate_lower_rejected),
   accept(
     Predicate.ConstraintHolds(
       IntFixture.U(), Candidate.ext_constraint(),
       Candidate.domains_at(True{}),
       IntFixture.integers(), DenotFixture.m23()),
     Fixture.external_empty_domain_predicate_holds()),
   reject(
     Predicate.ConstraintHolds(
       IntFixture.U(), Candidate.ext_constraint(),
       Candidate.domains_at(False{}),
       IntFixture.integers(), DenotFixture.m23()),
     Fixture.external_live_domain_predicate_rejected),
   accept(
     Predicate.ConstraintMeaning(
       IntFixture.U(), Fragment.constraint(),
       Constraint.domains_nil(Fragment.support()),
       IntFixture.integers(),
       Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23())),
     Fixture.predicate_respects_graph_same()),
   accept(
     Fixture.CoherentSatisfiesIffHolds(),
     Fixture.coherent_model_satisfies_iff_holds()),
   accept(
     Constraint.Domains<Fragment.support(), Candidate.ext_ctx()>,
     Fixture.candidate_domains_well_typed()),
   Candidate.selected_predicate_verdict()]
