import Base
import ./Construct.bend as Construct
import ./Inputs.bend as Inputs
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Metadata.bend as MetaData
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../self_inventory/Classifier.bend as Classifier
import ../reification/Tags.bend as Tags
import ../closed_arity/Context.bend as Context
import ../closed_arity/Default.bend as Default
import ../closed_arity/Construct.bend as ClosedConstruct
import ../closed_arity/Interpretation.bend as Interpretation
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/restriction/Model.bend as Model

# Retain every semantic reference head, encoded vertex and original link. The
# mutation changes only the actual local arity descriptor of the interpretation.
# [impl->req~formalcd-metamodel-self-instance~1]
def canonical() -> Bool:
  True{}

def descriptor_at(flag:Bool) -> Descriptor.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context())>:
  match flag:
    case False{}: Descriptor.missing(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()))
    case True{}: Context.descriptor(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context())

def context_at(+flag:Bool) -> Context.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  Context.Code{Context.names(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()),Context.arities(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()),Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()),descriptor_at(flag),Context.reference(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context())}

def context() -> Context.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  context_at(canonical())

# All vertices and arrows remain admitted independently of descriptor contents.
# [proof->req~formalcd-realization-boundaries~1]
def admitted() -> Binding.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Shape.Node,Shape.Edge,Shape.shape(),Construct.code()):
  Default.valid(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Inputs.image_valid(),Inputs.admission())

# [proof->req~formalcd-realization-boundaries~1]
def context_valid_at(+flag:Bool) -> Context.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,context_at(flag)):
  ClosedConstruct.context_valid(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Construct.code(),admitted(),Construct.raw_encoding())

# [proof->req~formalcd-realization-boundaries~1]
def context_valid() -> Context.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,context()):
  context_valid_at(canonical())

def selected_at(+flag:Bool,+f:Vertex.Box<Declarations.Declaration>) -> Fn.RealizationAt(Vertex.Box<Declarations.Declaration>,Maybe<&2,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>>,Descriptor.candidates(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()),descriptor_at(flag)),f):
  match flag:
    case False{}: (None{},{==})
    case True{}:
      match f:
        case Vertex.Box{declaration}: (Some{Declarations.declaration(declaration)},{==})

def selected_ad() -> Maybe<&2,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>>:
  Fn.observe(Vertex.Box<Declarations.Declaration>,Maybe<&2,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>>,Descriptor.candidates(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,context()),Context.descriptor(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,context())),Vertex.Box{Declarations.Ad{}},selected_at(canonical()))

# The unchanged law quantifies every declaration in the actual metamodel bank.
def IsModel() -> Type:
  Model.IsModel(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),context()),Construct.code())
