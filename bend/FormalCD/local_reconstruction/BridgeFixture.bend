import Base
import ./Closed.bend as Closed
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ./Fixture.bend as Fixture
import ../closed_arity/Fixture.bend as Views
import ../closed_arity/Construct.bend as ViewConstruct
import ../closed_arity/Model.bend as Model
import ../closed_arity/Default.bend as Default
import ../closed_arity/Context.bend as Context
import ../reconstruction/Representation.bend as Modes
import ../reconstruction/Same.bend as Same
import ../reconstruction/FixtureBank.bend as Bank
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_restrictions/Fixture.bend as Syntax
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../metamodel/Shape.bend as Shape
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic_views/Arrow.bend as Arrow

def context() -> Context.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Model.context(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Views.repeated_binding())

def modes() -> Modes.Modes<Syntax.Edge>:
  Modes.Modes{Metadata.modes(Bool,Syntax.Edge,Empty,Source.metadata())}

def code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Closed.canonical(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity)

# [proof->req~formalcd-realization-boundaries~1]
def valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,code()):
  Closed.canonical_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Syntax.endpoint_live())

def raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,code(),valid())

# The adapted value decodes the actual projected closed encoding. It retains
# the same local candidate and reconstructs the complete original declaration.
# [proof->req~formalcd-metamodel-realization~1]
def roundtrip() -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,raw(),Bank.raw(Unit,Syntax.positive_decode)):
  Closed.roundtrip(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Bank.member(Unit,Syntax.positive_decode),Syntax.endpoint_live(),Bank.respects(Unit,Syntax.positive_decode),Bank.repeated_exact())

# [proof->req~formalcd-formula-identity~1]
def descriptor_exact() -> {Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,code()) == Context.descriptor(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context()) : Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Context.packet(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context())>}:
  Closed.descriptor_exact(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.shape(),Views.repeated_binding(),context(),modes())
