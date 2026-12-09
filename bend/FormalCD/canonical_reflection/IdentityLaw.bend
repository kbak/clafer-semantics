import Base
import ./Candidate.bend as Candidate
import ./CandidateAdmission.bend as Admission
import ./Total.bend as Total
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# [proof->req~predicate-unary-maps~1]
def source_witness(+f: Vertex.Box<Bool>) -> &h: Vertex.Box<Bool> -> {Vertex.Box{Candidate.source(Vertex.unbox(Bool,h))} == f : Vertex.Box<Bool>}:
  match f:
    case Vertex.Box{x}: (Vertex.Box{x},{==})

# [proof->req~predicate-unary-maps~1]
def candidate_total() -> Dispatch.total(Candidate.Ambient(),Candidate.packet()):
  source_witness

# The fixed law constructs actual satisfaction, then uses the public reflection.
# [proof->req~predicate-interpretation~1]
def actual_meaning() -> Concrete.Meaning(Candidate.Ambient(),Builtin.Total{},Packet.unary_code(Candidate.Ambient(),Candidate.packet())):
  Concrete.introduce(Candidate.Ambient(),Builtin.Total{},Candidate.packet(),Admission.admitted(),candidate_total())

# [proof->req~predicate-interpretation~1]
def reflected() -> Total.ArrowTotal(Candidate.Ambient(),Candidate.arrow()):
  Total.reflect(Candidate.Ambient(),Packet.unary_code(Candidate.Ambient(),Candidate.packet()),Candidate.arrow(),{==},actual_meaning())
