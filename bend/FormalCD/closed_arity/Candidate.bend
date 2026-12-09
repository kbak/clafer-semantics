import Base
import ./Context.bend as Context
import ./Default.bend as Default
import ./Construct.bend as Construct
import ./Interpretation.bend as Interpretation
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic_views/Arrow.bend as ViewArrow
import ./SupportViewFixture.bend as SupportView
import ./ReferenceFixture.bend as Ref
import ../../DPGraph/semantic_views/Binding.bend as ViewBinding
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_names/Context.bend as NameContext
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/NameContext.bend as Names
import ../disciplines/ArityContext.bend as Arity
import ../reification/Tags.bend as Tags
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../encoding/Construct.bend as Encoding
import ../encoding/Admission.bend as Admission
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/restriction/Model.bend as DPModel

def full_binding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ViewArrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>>:
  Default.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

# The complete model target still admits every vertex and arrow when the
# retained arity descriptor is mutated. No satisfaction premise occurs here.
# [proof->req~setmap-semantic-graph~1]
def full_admitted() -> ViewBinding.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),full_binding()):
  Default.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Source.image_valid(),Resources.repeated_admission())

# The encoded graph and fixed source are unchanged. Only the actual retained
# descriptor selected for the canonical packet is challenged by the mutation.
# [impl->req~formalcd-metamodel-disciplines~1]
def canonical() -> Bool:
  True{}

def descriptor_at(flag: Bool) -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet()>:
  match flag:
    case False{}: FiberDescriptor.missing(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet())
    case True{}: Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

def descriptor() -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet()>:
  descriptor_at(canonical())

def context() -> Context.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Context.Code{NameContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Empty,Source.metadata()),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),Syntax.positive_packet(),descriptor(),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ViewArrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Shape.arity_binding(),full_binding())}

# [proof->req~formalcd-realization-boundaries~1]
def names_valid() -> Names.Valid<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Context.names(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context())>:
  NameContext.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Empty,Source.metadata(),Source.metadata_live())

# [proof->req~formalcd-realization-boundaries~1]
def arities_valid() -> Arity.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Bool,Syntax.Edge,Context.arities(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context())):
  ArityContext.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol)

# Full graph admission survives changing the descriptor.
# [proof->req~setmap-semantic-graph~1]
def admitted() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)):
  (Encoding.incidence(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate),
   Admission.admission(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Source.image_valid(),Resources.repeated_admission()))


def choice_at(+flag: Bool,+f: Vertex.Box<Unit>) -> Fn.RealizationAt(Vertex.Box<Unit>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,FiberDescriptor.candidates(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),descriptor_at(flag)),f):
  match flag:
    case False{}: (None{},{==})
    case True{}: (Some{Syntax.full(True{})},{==})

def choice() -> Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>:
  Fn.observe(Vertex.Box<Unit>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,FiberDescriptor.candidates(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),descriptor()),Vertex.Box{Unit{}},choice_at(canonical()))

# Descriptor choice changes no fixed source reference or admission resource.
# [proof->req~formalcd-realization-boundaries~1]
def context_valid() -> Context.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context()):
  Construct.context_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,full_binding(),full_admitted(),Default.exact(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate))

# [proof->req~setmap-semantic-graph~1]
def view_admitted() -> ViewBinding.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ViewArrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Shape.arity_binding(),full_binding())):
  Construct.restricted(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,full_binding(),full_admitted())


# Actual whole-model meaning under the candidate fixed descriptor.
def IsModel() -> Type:
  DPModel.IsModel(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,ViewArrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Shape.shape(),Declarations.declarations,Interpretation.meaning(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),context()),full_binding())
