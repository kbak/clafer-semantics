import Base
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../closed_arity/ClosedDefault.bend as ClosedDefault
import ../closed_arity/Construct.bend as ClosedConstruct
import ../closed_arity/Context.bend as Context
import ../closed_arity/Default.bend as Default
import ../closed_arity/Interpretation.bend as Interpretation
import ../closed_arity/Model.bend as Closed
import ../closed_arity/Projection.bend as Projection
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../encoding/Construct.bend as Encoding
import ../local_reconstruction/Closed.bend as LocalClosed
import ../local_reconstruction/Decode.bend as Decode
import ../local_reconstruction/Representation.bend as Local
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Metadata.bend as MetaData
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../reconstruction/Same.bend as Same
import ../reification/Tags.bend as Tags
import ../self_inventory/Bank.bend as Bank
import ../self_inventory/Classifier.bend as Classifier
import ../structure/Raw.bend as Raw
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ./Candidate.bend as Candidate
import ./Construct.bend as Construct
import ./Counts.bend as Counts
import ./Fixture.bend as Fixture
import ./Inputs.bend as Inputs
import ./Reconstruction.bend as Reconstruction

# Status observations consume actual closed construction certificates.

def model_status(proof: Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Binding.shape(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),Construct.context())>) -> Nat:
  1n

def reconstruction_status(proof: Same.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Unit,Reconstruction.decoded(),Reconstruction.raw())) -> Nat:
  1n

def presence(value:Maybe<&2,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>>) -> Nat:
  match value:
    case None{}: 0n
    case Some{formula}: 1n

# Counts traverse actual encoded formula objects and original argument links.
# The final observation queries the actual retained descriptor at the ad object.
# [itest->req~formalcd-metamodel-self-instance~1]
def main() -> List<&2,Nat>:
  [model_status(Fixture.self_model()),Counts.formula_count(),Counts.argument_count(),
   reconstruction_status(Fixture.reconstruction()),presence(Candidate.selected_ad())]
