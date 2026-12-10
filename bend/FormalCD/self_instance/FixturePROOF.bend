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
import ./FixtureLAWS.bend as Laws

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_model():
  Construct.whole_model()

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_admitted():
  Candidate.admitted()

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_context_valid_at(flag):
  Candidate.context_valid_at(flag)

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_context_valid():
  Candidate.context_valid()

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_selected_at(flag,f):
  Candidate.selected_at(flag,f)

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.fixture_self_model():
  Fixture.self_model()

# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.fixture_reconstruction():
  Fixture.reconstruction()
