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

# Satisfaction of the entire original metamodel under the retained descriptor.
law candidate_model:
  (Candidate.IsModel())

law candidate_admitted:
  (Binding.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Shape.Node,Shape.Edge,Shape.shape(),Construct.code()))

law candidate_context_valid_at:
  for +flag:Bool
  (Context.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Candidate.context_at(flag)))

law candidate_context_valid:
  (Context.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Candidate.context()))

law candidate_selected_at:
  for +flag:Bool
  for +f:Vertex.Box<Declarations.Declaration>
  (Fn.RealizationAt(Vertex.Box<Declarations.Declaration>,Maybe<&2,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>>,Descriptor.candidates(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Context.packet(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Construct.context()),Candidate.descriptor_at(flag)),f))

law fixture_self_model:
  (Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Arrow.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>>,Shape.shape(),Binding.shape(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>),Declarations.declarations,Interpretation.meaning(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),MetaData.registry(),Construct.context())>)

law fixture_reconstruction:
  (Same.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Unit,Reconstruction.decoded(),Reconstruction.raw()))
