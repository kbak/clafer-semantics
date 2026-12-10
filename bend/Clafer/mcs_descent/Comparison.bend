import Base
import ./RichBankFixture.bend as RichBank
import ../mcs_labels/Fixture.bend as RolesFixture
import ../mcs_formulas/Code.bend as Bank
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Meta
import ./PositiveFixture.bend as Positive
import ./NegativeFixture.bend as Negative
import ./MetadataFixture.bend as Names
import ./ConflictFixture.bend as Conflict
import ./Fixture.bend as Fixture
import ./Metadata.bend as Metadata
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_labels/SourceFixture.bend as Rich
import ../mcs_formulas/Bundle.bend as Bundle
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity

def accept(-P: Type,proof: P) -> Nat:
  1n

def reject(-P: Type,proof: P -> Empty) -> Nat:
  0n

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def diagram() -> Nat:
  accept(Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code()>,Positive.diagram())

def structural() -> Nat:
  accept(Bundle.Model<Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape>,Positive.model(False{}))

def missing() -> Nat:
  reject(Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code(),Positive.raw(False{})),Negative.raw_rejected)

def class_conflict() -> Nat:
  reject(Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Unit,Source.family(),Source.roles(),Conflict.class_labels(),Conflict.no_annotations()>,Conflict.class_name_rejected)

def map_conflict() -> Nat:
  reject(Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Unit,Source.family(),Source.roles(),Conflict.map_labels(),Conflict.no_annotations()>,Conflict.map_name_rejected)

def optional_conflict() -> Nat:
  reject(Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Unit,Source.family(),Source.roles(),Labels.labels(),Fn.Code{Conflict.optional_annotation}>,Conflict.optional_annotation_rejected)

def predefined_conflict() -> Nat:
  reject(Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Source.family(),Source.roles(),Labels.labels(),Fn.Code{Conflict.distinct_annotation}>,Conflict.predefined_identity_rejected)

def mode_conflict() -> Nat:
  reject(Metadata.Compatible<Rich.Owner,Rich.Owner,Unit,Unit,Unit,Rich.family(),Rich.roles(),Conflict.mode_labels(),Conflict.mode_annotations()>,Conflict.mode_rejected)

def inclusion() -> Nat:
  accept(Bank.Member(Rich.Owner,Rich.Owner,Rich.Maps(),Rich.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,RichBank.code(),Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Rich.Owner,Rich.Maps(),Builtins.code(),RichBank.graph(),RolesFixture.head_inclusion())),RichBank.inclusion_present())

def bag_no_default() -> Nat:
  accept(Bank.Member(Rich.Owner,Rich.Owner,Rich.Maps(),Rich.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,RichBank.code(),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Rich.Owner,Rich.Maps(),Builtins.code(),RichBank.graph(),RichBank.bag_target())) -> Empty,RichBank.bag_set_rejected)

def mode_index(mode: Meta.Mode) -> Nat:
  match mode:
    case Meta.Ordinary{}: 0n
    case Meta.Inclusion{}: 1n
    case Meta.Bag{}: 2n

# Status fields consume actual certificates/refutations; counts enumerate actual
# source roles and used referents; the last field reads an admitted formula.
def main() -> List<&2,Nat>:
  [diagram(),structural(),List.length(&2,Source.Maps(),Fixture.originals()),List.length(&2,Labels.MapRef,Fixture.used()),
   missing(),class_conflict(),map_conflict(),optional_conflict(),predefined_conflict(),mode_conflict(),
   inclusion(),bag_no_default(),mode_index(RichBank.mode(RichBank.bag_target())),bit(Fixture.candidate_set())]
