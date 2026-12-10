import Base
import ./Denotation.bend as Denotation
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Fixture.bend as IntFixture
import ../../FormalCD/integer/Integer.bend as Z

# Executable 16-element observation vector matching
# Clafer.BendConstraintDenotationExamples.observations for #385.
# [itest->req~clafer-integer-extraction~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def observe_false(-P: Type, proof: P) -> Nat:
  0n

def observe_none(-P: Type, proof: P) -> Nat:
  0n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2, Nat>:
  [accept(
     Denotation.eval_obj(IntFixture.U(), Fragment.support(), Fixture.m23(), [], Fixture.env_display(),
       Fragment.v_comp(), Fixture.q3_inter_expr(), IntFixture.display_obj()),
     Fixture.q3_intersection_has_display()),
   reject(
     Denotation.eval_obj(IntFixture.U(), Fragment.support(), Fixture.m23(), [], Fixture.env_display(),
       Fragment.v_comp(), Fixture.q3_inter_expr(), IntFixture.ecu_obj()),
     Fixture.q3_intersection_excludes_ecu),
   accept(
     Denotation.eval_obj(IntFixture.U(), Fragment.support(), Fixture.m23(), [], Fixture.env_display(),
       Fragment.v_comp(), Fixture.diff_expr(), IntFixture.ecu_obj()),
     Fixture.difference_has_ecu()),
   accept(
     Denotation.eval_obj(IntFixture.U(), Fragment.support(), Fixture.m23(), [], Fixture.env_display(),
       Fragment.v_ecu(), Fixture.joined_server_expr(), IntFixture.ecu_obj()),
     Fixture.joined_navigation_server_is_ecu()),
   accept(
     Denotation.DenotesInt(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m23(),
       [], Fixture.env_display(), Fixture.signed_sub_expr(), Some{Z.Negative{6n}}),
     Fixture.signed_arithmetic_negative()),
   accept(
     Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m23(),
       [], Fixture.env_display(), Fragment.comparison()),
     Fixture.version_greater_holds()),
   accept(
     Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m22(),
       [], Fixture.env_display(), Fragment.comparison()),
     Fixture.version_equal_holds()),
   observe_false(
     Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m32(),
       [], Fixture.env_display(), Fragment.comparison(), Some{False{}}),
     Fixture.version_lower_false()),
   accept(
     Fixture.EmptyCardNoLone(),
     Fixture.empty_cardinality_and_no_lone()),
   observe_false(
     Fixture.EmptySomeOneFalse(),
     Fixture.empty_some_one_false()),
   accept(
     Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m23(),
       [], Fixture.env_display(), Fixture.all_empty_undef_expr()),
     Fixture.all_empty_vacuous_holds()),
   observe_none(
     Fixture.UndefinedStrictPropagates(),
     Fixture.undefined_strict_propagates()),
   observe_none(
     Denotation.DenotesInt(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m23(),
       [], Fixture.env_display(), Fixture.card_int_extent_expr(), None{}),
     Fixture.infinite_extent_card_none()),
   accept(
     Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), Fixture.m23(),
       [], Fixture.env_display(), Fixture.nested_shadowing_expr()),
     Fixture.nested_shadowing_holds()),
   accept(
     Fixture.CandidateTypedAndCardOne(),
     Fixture.candidate_typed_and_card_one()),
   Candidate.selected_has_display_verdict()]
