import Base
import ./Inputs.bend as Inputs
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Metadata.bend as MetaData
import ../vocabulary/Extension.bend as Extension
import ../self_inventory/Classifier.bend as Classifier
import ../reification/Tags.bend as Tags
import ../closed_arity/ClosedDefault.bend as ClosedDefault
import ../closed_arity/Default.bend as Default
import ../closed_arity/Model.bend as Closed
import ../closed_arity/Context.bend as Context
import ../closed_arity/Interpretation.bend as Interpretation
import ../closed_arity/Projection.bend as Projection
import ../encoding/Construct.bend as Encoding
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/restriction/Model.bend as Model

# The particular self-instance is interpreted in its source-dependent context.
# This is not a universe fixed point or an every-diagram model theorem.
# [impl->req~formalcd-metamodel-self-instance~1]
def code() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>>:
  Default.code(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate)

def context() -> Context.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  Closed.context(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),code())

# SoSyM §6.1.3 Figure 21c, Appendix 2 Definitions 8–10.
# [proof->req~formalcd-metamodel-self-instance~1]
def whole_model() -> Closed.IsModel(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),code()):
  ClosedDefault.of_conditions(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Inputs.references(),Inputs.source(),Inputs.conditions())

# [impl->req~formalcd-metamodel-self-instance~1]
def self_model() -> Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Binding.shape(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),context())>:
  Model.Model{code(),Default.incidence(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate),whole_model()}

# [proof->req~formalcd-metamodel-self-instance~1]
def model_code() -> Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Model.underlying(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Binding.shape(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),context()),self_model()),code()):
  Graph.refl(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,code())

# The full projected map is the original raw encoding, including its supports.
# [proof->req~formalcd-metamodel-self-instance~1]
def raw_encoding() -> Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,RawArrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Projection.binding(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Shape.Node,Shape.Edge,code()),Encoding.code(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate)):
  Default.exact(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate)
