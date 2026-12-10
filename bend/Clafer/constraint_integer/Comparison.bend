import Base
import ./Fragment.bend as Fragment
import ./Navigation.bend as Navigation
import ./Compare.bend as Compare
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../constraint_support/Resolution.bend as Resolution
import ../constraint_typing/Constraint.bend as Constraint
import ../../FormalCD/integer/Integer.bend as Z
import ../../DPGraph/navigation/Image.bend as Image

# Executable 16-element observation vector matching
# Clafer.BendConstraintIntegerExamples.observations for #383.
# [itest->req~clafer-integer-extraction~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def observe_false(-P: Type, proof: P) -> Nat:
  0n

def observe_none(-P: Type, proof: P) -> Nat:
  0n

def reject(-P: Data, proof: @+x: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(
     Fixture.FragmentValid(),
     Fixture.fragment_valid()),
   accept(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),Fixture.display_obj()),
       Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),Fixture.display_obj()),
       Some{True{}}),
     Fixture.greater_true()),
   accept(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),Fixture.display_obj()),
       Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),Fixture.display_obj()),
       Some{True{}}),
     Fixture.equal_true()),
   observe_false(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),Fixture.display_obj()),
       Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),Fixture.display_obj()),
       Some{False{}}),
     Fixture.lower_false()),
   accept(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Negative{4n},Z.Negative{4n}),Fixture.display_obj()),
       Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Negative{4n},Z.Negative{4n}),Fixture.display_obj()),
       Some{True{}}),
     Fixture.negative_five_true()),
   observe_none(
     Navigation.PredResult(Fixture.U(),Fixture.integers(),Image.EmptySet(Fixture.U()),None{}),
     Fixture.empty_display_none()),
   observe_none(
     Navigation.PredResult(Fixture.U(),Fixture.integers(),
       Navigation.version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),Image.EmptySet(Fixture.U())),
       None{}),
     Fixture.empty_navigation_none(Z.Nonnegative{2n},Z.Nonnegative{3n})),
   observe_none(
     Navigation.PredResult(Fixture.U(),Fixture.integers(),Fixture.TwoInts,None{}),
     Fixture.multiple_display_none()),
   observe_none(
     Navigation.PredResult(Fixture.U(),Fixture.integers(),Fixture.WrongAtom,None{}),
     Fixture.wrong_domain_display_none()),
   observe_none(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
       Image.EmptySet(Fixture.U()),None{}),
     Fixture.empty_server_none()),
   observe_none(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
       Fixture.TwoInts,None{}),
     Fixture.multiple_server_none()),
   observe_none(
     Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
       Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
       Fixture.WrongAtom,None{}),
     Fixture.wrong_domain_server_none()),
   reject(
     Resolution.Resolved<Fragment.fragment(),Fragment.bad_support()>,
     Fixture.forged_primitive_rejected),
   accept(
     Constraint.Input<Fragment.fragment(),Candidate.selected_constraint(),Fragment.boundary()>,
     Candidate.selected_constraint_input()),
   accept(
     {Candidate.selected_compare(Z.Nonnegative{2n},Z.Nonnegative{2n}) == True{} : Bool},
     Candidate.selected_equal_agrees()),
   Candidate.selected_direction_verdict()]
