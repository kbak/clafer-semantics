import ./Reconstruction.bend as Reconstruction
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../reconstruction/Same.bend as Same
import ../local_reconstruction/Decode.bend as Decode
import ../local_reconstruction/Representation.bend as Local
import ../local_reconstruction/Closed.bend as LocalClosed
import ../structure/Raw.bend as Raw
import ../self_inventory/Bank.bend as Bank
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
import ./Construct.bend as Construct

# [proof->req~formalcd-metamodel-self-instance~1]
def self_model() -> Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Binding.shape(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),Construct.context())>:
  Construct.self_model()


# [proof->req~formalcd-metamodel-self-instance~1]
def reconstruction() -> Same.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Unit,Reconstruction.decoded(),Reconstruction.raw()):
  Reconstruction.roundtrip()
