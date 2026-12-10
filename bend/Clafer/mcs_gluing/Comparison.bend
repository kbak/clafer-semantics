import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ./BankFixture.bend as Bank
import ./TranslationFixture.bend as Translation
import ./ImageFixture.bend as Images
import ./Fixture.bend as Fixture
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Code.bend as BankCode
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/semantic/Diagram.bend as Diagram

def accept(-P: Type,proof: P) -> Nat:
  1n

def reject(-P: Type,proof: P -> Empty) -> Nat:
  0n

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def index(ref: Labels.MapRef) -> Nat:
  match ref:
    case Labels.MergedHead{}: 0n
    case Labels.LeftParent{}: 1n
    case Labels.RightParent{}: 2n

# Each value reads the actual used image or complete translated binding;
# statuses consume the corresponding complete certificates or refutations.
def main() -> List<&2,Nat>:
  [accept(WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.code()>,Bank.valid()),
   bit(Fixture.class_value(Source.Left{})),bit(Fixture.class_value(Source.Right{})),
   index(Translation.edge(Source.left_head(),False{})),index(Translation.edge(Source.right_head(),False{})),
   index(Translation.edge(Source.left_parent(),False{})),index(Translation.edge(Source.right_parent(),False{})),
   List.length(&2,Arguments.Args(Unit,Bank.vertices,Bank.arrows,Source.Owner,Source.Maps(),Bank.formula(Source.right_head())),Bank.occurrences_at(Source.right_head())),bit(Translation.isolated(Source.right_head())),
   accept(Formula.Same(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,Translation.formula(Source.left_head()),Translation.formula(Source.right_head())),Translation.head_collision()),
   reject(Fixture.Conflict(),Fixture.source_conflict),reject(Fixture.Conflict(),Fixture.target_conflict),
   accept(Diagram.Hom<Unit,Bank.vertices,Bank.arrows,Bank.arity,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),BankCode.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.code()),BankCode.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Translation.code())>,Translation.hom()),
   index(Translation.candidate_edge(Source.right_parent(),False{}))]
