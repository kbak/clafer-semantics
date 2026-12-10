import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Declarations.bend as Declarations
import ./Basic.bend as Basic
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ./ObservationFixture.bend as Observation
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin

def diagram_status(proof: Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Empty,MetaData.registry(),Meta.code()>) -> Nat:
  1n

def declaration_status(+item: Declarations.Declaration,proof: Declarations.Entry<Declarations.declaration(item)>) -> Nat:
  1n

def mode_number(mode: Metadata.Mode) -> Nat:
  match mode:
    case Metadata.Ordinary{}: 0n
    case Metadata.Inclusion{}: 1n
    case Metadata.Bag{}: 2n

def source_lower(p: Meta.Symbol()) -> Nat:
  match p:
    case Inr{d}: 0n
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: 0n
        case Builtin.Commutation{}: 0n
        case Builtin.KeyFamily{n}: 0n
        case Builtin.Cover{n}: 0n
        case Builtin.Disjoint{n}: 0n
        case Builtin.SetValued{}: 0n
        case Builtin.Total{}: 0n
        case Builtin.SingleValued{}: 0n
        case Builtin.Inclusion{}: 0n
        case Builtin.TargetMultiplicity{range}: 0n
        case Builtin.SourceMultiplicity{range}: Observation.lower(range)

def actual_lower(formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Nat:
  source_lower(Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,formula))

# Complete source inventories, actual declaration witnesses and original
# metadata are observed independently of the mutable source-bound formula.
# [impl->req~clafer-mcs-metamodel~1]
def main() -> List<&2,Nat>:
  [List.length(&2,Shape.Node,Fixture.nodes()),List.length(&2,Shape.Edge,Fixture.edges()),Fixture.corrected_count(Fixture.edges()),
   diagram_status(Basic.diagram()),declaration_status(Declarations.Total{Shape.Args{},{==}},Declarations.args_total_declared()),
   mode_number(Fixture.observed_mode(Shape.Args{})),declaration_status(Declarations.LiteralKey{},Declarations.literal_key_declared()),
   actual_lower(Declarations.declaration(Declarations.Owned{Shape.HeadClass{},{==}})),
   actual_lower(Declarations.declaration(Declarations.Corrected{Shape.ParentMap{},{==}})),
   actual_lower(Declarations.declaration(Declarations.Corrected{Shape.SuperH{},{==}})),
   actual_lower(Declarations.declaration(Declarations.Owned{Shape.Formulas{},{==}})),
   Fixture.bit(String.eq(Name.text(Fixture.observed_name(Shape.HeadClass{})),Name.text(Fixture.observed_name(Shape.HeadMap{})))),
   actual_lower(Candidate.formula())]
