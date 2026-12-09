import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow2
import ../../DPGraph/ambient/Binding.bend as Ambient2
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/restriction/Model.bend as DPModel
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Ambient
import ../../DPGraph/semantic_views/Equality.bend as Equality
import ../../DPGraph/semantic_views/Original.bend as Original2
import ../../DPGraph/semantic_views/Realization.bend as Realization
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Fixture.bend as Support2
import ../canonical_arities/Construct.bend as Construct2
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Structural.bend as Structural
import ../canonical_model/Fixture.bend as Previous
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_names/Context.bend as NameContext
import ../canonical_reflection/KeyFixture.bend as Original
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/LiteralKey.bend as Key
import ../canonical_restrictions/Support.bend as Support
import ../disciplines/ArityContext.bend as Arity2
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FiberArity.bend as Arity
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/NameContext.bend as Names
import ../encoding/Admission.bend as Admission
import ../encoding/Arguments.bend as Arguments
import ../encoding/Construct.bend as Encoding
import ../encoding/Functions.bend as Functions
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../realization/Arguments.bend as Exact
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ./Candidate.bend as Candidate
import ./Construct.bend as Construct
import ./Context.bend as Context
import ./Default.bend as Default
import ./Fixture.bend as Fixture
import ./Interpretation.bend as Interpretation
import ./Meaning.bend as Meaning
import ./MinimalFixture.bend as MinimalFixture
import ./MinimalViewFixture.bend as MinimalViewFixture
import ./Model.bend as Model
import ./Projection.bend as Projection
import ./Reference.bend as Reference
import ./ReferenceFixture.bend as ReferenceFixture
import ./SupportFixture.bend as SupportFixture
import ./SupportViewFixture.bend as SupportViewFixture
import ./Whole.bend as Whole

# Status values carry actual closed model witnesses or stated refutations.

def empty_status(proof: DPModel.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,Shape.shape(),Ambient.shape(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>),Declarations.declarations,Interpretation.meaning(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),Model.context(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,Fixture.empty_binding()))>) -> Nat:
  1n

def repeated_status(proof: DPModel.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Shape.shape(),Ambient.shape(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>),Declarations.declarations,Interpretation.meaning(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),Model.context(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Fixture.repeated_binding()))>) -> Nat:
  1n

def zero_status(proof: Model.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,Fixture.zero_binding()) -> Empty) -> Nat:
  0n

def collision_status(proof: Model.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,Fixture.collision_binding()) -> Empty) -> Nat:
  0n

def missing_status(proof: Meaning.Meaning(MinimalFixture.Ambient(),Empty,Unit,MinimalFixture.vertices,MinimalFixture.edges,Unit,Unit,MinimalFixture.arity,MinimalFixture.shape(),MinimalViewFixture.context(),MinimalViewFixture.binding())) -> Nat:
  1n

def duplicates_status(proof: Meaning.Meaning(SupportFixture.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),SupportViewFixture.context(),SupportViewFixture.binding())) -> Nat:
  1n

def noncanonical_status(proof: Ambient.Same(MinimalFixture.Ambient(),Shape.ArityNode,Shape.ArityEdge,MinimalViewFixture.reference(),MinimalViewFixture.binding()) -> Empty) -> Nat:
  1n

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def presence(c: Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>) -> Nat:
  match c:
    case None{}: 0n
    case Some{value}: 1n

# [itest->req~formalcd-metamodel-realization~1]
def main() -> List<&2,Nat>:
  [empty_status(Fixture.empty_model()),repeated_status(Fixture.repeated_model()),
   zero_status(Fixture.zero_rejected),collision_status(Fixture.collision_rejected),
   Original.occurrence_count(),number(Previous.repeated_targets()),
   missing_status(MinimalViewFixture.meaning()),noncanonical_status(MinimalViewFixture.noncanonical),
   presence(Candidate.choice()),duplicates_status(SupportViewFixture.meaning())]
