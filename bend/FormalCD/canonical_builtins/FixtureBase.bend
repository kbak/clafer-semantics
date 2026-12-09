import Base
import ./Candidate.bend as Candidate
import ./Unary.bend as Unary
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../encoding/Spans.bend as Spans
import ../reification/Basic.bend as Basic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity

# Admission is independent of literal ambient identity, including for the mutant.
def arrow() -> Arrow.Code<Candidate.Ambient()>:
  Packet.unary_edge(Candidate.Ambient(),Candidate.packet(),Unit{})

# [proof->req~predicate-interpretation~1]
def arrow_valid() -> Arrow.Valid(Candidate.Ambient(),arrow()):
  Spans.function_valid(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Fn.Code{Candidate.action},
    Basic.classes_valid(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers_valid(Bool,Empty,Empty,Symbol.Symbol),x => (Candidate.action(x),{==}))

def vertex_valid(+v: Arity.Unary) -> Vertex.Valid(Candidate.Ambient(),Packet.unary_vertex(Candidate.Ambient(),Candidate.packet(),v)):
  match v:
    case Arity.Source{}: Basic.classes_valid(Bool,Empty,Empty,Symbol.Symbol)
    case Arity.Target{}: Basic.classifiers_valid(Bool,Empty,Empty,Symbol.Symbol)

# [proof->req~predicate-interpretation~1]
def admitted() -> Ambient.Valid(Candidate.Ambient(),Arity.Unary,Unit,Arity.unary(),Packet.unary_code(Candidate.Ambient(),Candidate.packet())):
  ((v => (Packet.unary_vertex(Candidate.Ambient(),Candidate.packet(),v),{==}),u => (arrow(),({==},({==},{==})))),
   (v => (Packet.unary_vertex(Candidate.Ambient(),Candidate.packet(),v),({==},vertex_valid(v))),u => (arrow(),({==},arrow_valid()))))

# [proof->req~predicate-unary-maps~1]
def candidate_total() -> Dispatch.total(Candidate.Ambient(),Candidate.packet()):
  Unary.function_total(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Fn.Code{Candidate.action})

# [proof->req~predicate-unary-maps~1]
def candidate_single() -> Dispatch.single_valued(Candidate.Ambient(),Candidate.packet()):
  Unary.function_single(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Fn.Code{Candidate.action})

# [proof->req~predicate-unary-maps~1]
def candidate_set() -> Dispatch.set_valued(Candidate.Ambient(),Candidate.packet()):
  Unary.function_set(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Fn.Code{Candidate.action})
