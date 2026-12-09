import Base
import ./Candidate.bend as Candidate
import ../canonical_builtins/Packet.bend as Complete
import ../encoding/Spans.bend as Spans
import ../reification/Basic.bend as Basic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# No totality hypothesis is used for admission, including for the mutant.
# [proof->req~predicate-interpretation~1]
def arrow_valid() -> Arrow.Valid(Candidate.Ambient(),Candidate.arrow()):
  Spans.original_valid(Candidate.Ambient(),Basic.formulas(Empty,Unit,Bool,Builtin.Symbol),Basic.maps(Empty,Unit,Bool,Builtin.Symbol),Bool,Candidate.span(),Basic.formulas_valid(Empty,Unit,Bool,Builtin.Symbol),Basic.maps_valid(Empty,Unit,Bool,Builtin.Symbol),
    (h => (Vertex.Box{Candidate.source(h)},{==}),h => (Vertex.Box{Unit{}},{==})))

# [proof->req~predicate-interpretation~1]
def admitted() -> Ambient.Valid(Candidate.Ambient(),Arity.Unary,Unit,Arity.unary(),Packet.unary_code(Candidate.Ambient(),Candidate.packet())):
  Complete.admitted(Candidate.Ambient(),Candidate.arrow(),(Basic.formulas_valid(Empty,Unit,Bool,Builtin.Symbol),Basic.maps_valid(Empty,Unit,Bool,Builtin.Symbol)),arrow_valid())
