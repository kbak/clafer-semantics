import Base
import ./SourceFixture.bend as Source
import ./BankFixture.bend as Original
import ./PositiveFixture.bend as Positive
import ./PermutationFixture.bend as Permutation
import ./ZeroFixture.bend as Zero
import ./EvaluationFixture.bend as Evaluation
import ./Fixture.bend as Fixture
import ./Arguments.bend as Arguments
import ./WellFormed.bend as WF
import ../mcs_labels/SourceFixture.bend as Host
import ../mcs_family/Occurrence.bend as Occurrence
import ../../FormalCD/vocabulary/Formula.bend as Formula

# Status values consume actual certificates or refutations, not an arbitrary
# finite approximation to the generic bank validity conditions.
def accept(-P: Type,proof: P) -> Nat:
  1n

def reject(-P: Type,proof: P -> Empty) -> Nat:
  0n

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def is_set(owner: Host.Owner) -> Bool:
  match owner:
    case Host.Root{}: False{}
    case Host.IntOwner{}: False{}
    case Host.StringOwner{}: False{}
    case Host.BoolOwner{}: False{}
    case Host.BasicOwner{}: False{}
    case Host.SetOwner{}: True{}
    case Host.BagOwner{}: False{}
    case Host.DerivedOwner{}: False{}

def main() -> List<&2,Nat>:
  [accept(WF.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code()>,Positive.valid()),
   Evaluation.count(False{}),
   bit(Bool.and(Source.is_basic(Occurrence.owner(Host.Owner,Host.family(),Evaluation.argument(False{},False{}))),Source.is_basic(Occurrence.owner(Host.Owner,Host.family(),Evaluation.argument(False{},True{}))))),
   bit(Fixture.image(Permutation.same_bag())),
   accept(Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Permutation.formula(),Permutation.swapped_formula()),Permutation.same_bag()),
   reject(WF.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Permutation.code()),Permutation.rejected),
   reject(WF.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,Zero.vertices,Zero.arrows,Zero.code()),Zero.total_rejected),
   accept(Formula.Valid(Unit,Zero.vertices,Zero.arrows,Zero.arity,Host.Owner,Host.Maps(),Source.graph(),Zero.formula()),Zero.valid()),
   bit(is_set(Evaluation.isolated_value(False{}))),bit(is_set(Evaluation.isolated_value(True{}))),
   bit(is_set(Occurrence.owner(Host.Owner,Host.family(),Evaluation.argument(True{},False{}))))]
