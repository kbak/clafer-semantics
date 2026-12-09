import Base
import ./LAWS.bend as Laws
import ./Inputs.bend as ImplInputs
import ./Construct.bend as ImplConstruct
import ./Reconstruction.bend as ImplReconstruction
import ./Carriers.bend as ImplCarriers
import ./Counts.bend as ImplCounts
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
import ./Fixture.bend as Fixture


def Laws.inputs_image_valid():
  ImplInputs.image_valid()

def Laws.inputs_source():
  ImplInputs.source()

def Laws.inputs_conditions():
  ImplInputs.conditions()

def Laws.construct_whole_model():
  ImplConstruct.whole_model()

def Laws.construct_self_model():
  ImplConstruct.self_model()

def Laws.construct_model_code():
  ImplConstruct.model_code()

def Laws.construct_raw_encoding():
  ImplConstruct.raw_encoding()

def Laws.reconstruction_valid():
  ImplReconstruction.valid()

def Laws.reconstruction_roundtrip():
  ImplReconstruction.roundtrip()



def Laws.carriers_vertex_action(n):
  ImplCarriers.vertex_action(n)

def Laws.carriers_arrow_action(e):
  ImplCarriers.arrow_action(e)

def Laws.carriers_args_action():
  ImplCarriers.args_action()

def Laws.carriers_formula_index_formula(i):
  ImplCarriers.formula_index_formula(i)

def Laws.carriers_formula_formula_index(f):
  ImplCarriers.formula_formula_index(f)

def Laws.carriers_formula_embedding(d):
  ImplCarriers.formula_embedding(d)

def Laws.carriers_occurrence_from(h):
  ImplCarriers.occurrence_from(h)

def Laws.carriers_from_occurrence_roundtrip(h):
  ImplCarriers.from_occurrence_roundtrip(h)

def Laws.carriers_argument_owner(d,a):
  ImplCarriers.argument_owner(d,a)

def Laws.carriers_argument_target(d,a):
  ImplCarriers.argument_target(d,a)

def Laws.carriers_argument_identity(h):
  ImplCarriers.argument_identity(h)

def Laws.carriers_so_source(e):
  ImplCarriers.so_source(e)

def Laws.carriers_so_target(e):
  ImplCarriers.so_target(e)

def Laws.carriers_ta_source(e):
  ImplCarriers.ta_source(e)

def Laws.carriers_ta_target(e):
  ImplCarriers.ta_target(e)

def Laws.carriers_formula_surjective(f):
  ImplCarriers.formula_surjective(f)

def Laws.carriers_formula_injective(i,j,same):
  ImplCarriers.formula_injective(i,j,same)

def Laws.counts_position_from(p):
  ImplCounts.position_from(p)

def Laws.counts_from_position_roundtrip(h):
  ImplCounts.from_position_roundtrip(h)

def Laws.counts_position_index_position(i):
  ImplCounts.position_index_position(i)

def Laws.counts_position_position_index(p):
  ImplCounts.position_position_index(p)

def Laws.counts_argument_index_argument(i):
  ImplCounts.argument_index_argument(i)

def Laws.counts_argument_argument_index(h):
  ImplCounts.argument_argument_index(h)

def Laws.counts_thirty_formulas():
  ImplCounts.thirty_formulas()

def Laws.counts_forty_six_arguments():
  ImplCounts.forty_six_arguments()

def Laws.counts_argument_surjective(h):
  ImplCounts.argument_surjective(h)

def Laws.counts_argument_injective(i,j,same):
  ImplCounts.argument_injective(i,j,same)

def Laws.counts_formula_at(i):
  ImplCounts.formula_at(i)

def Laws.counts_argument_at(i):
  ImplCounts.argument_at(i)



# [proof->req~formalcd-metamodel-self-instance~1]
def Laws.candidate_model():
  ImplConstruct.whole_model()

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
