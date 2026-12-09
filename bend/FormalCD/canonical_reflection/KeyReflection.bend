import Base
import ./KeyTransport.bend as Transport
import ../disciplines/Envelope.bend as Envelope
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete

# Compose the primitive's literal binding equality with its outer full-map
# equality. The single affine callback is consumed once, not replicated.
def compose_equality(-U: Data, -n: Nat, +p: Packet.FanOut<U,n>,
    -diagram: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>,
    -binding: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>,
    same: {Packet.fan_out_code(U,n,p) == diagram : Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>}) ->
    Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,diagram,binding) ->
    Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,n,p),binding):
  %same : Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,_,binding) ->
    Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,n,p),binding)
  equal => equal

def primitive(-U: Data, +n: Nat, +q: Packet.FanOut<U,n>,
    +diagram: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Concrete.Primitive<U,Vocabulary.KeyFamily{n},diagram>,
    equal: Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,diagram,Packet.fan_out_code(U,n,q))) -> Dispatch.key(U,n,q):
  match primitive:
    case Concrete.Primitive{p,same,(map,admitted),proof}:
      Transport.forward(U,n,p,q,admitted,compose_equality(U,n,p,diagram,Packet.fan_out_code(U,n,q),same)(equal),proof)

# SoSyM Table 3/Figure 21c: direct elimination of the existing concrete meaning,
# including both key components and their common source identity. No extra
# extraction certificate or packet-equality principle is supplied by the caller.
# [proof->req~predicate-key~1]
# [proof->req~predicate-interpretation~1]
def reflect(-U: Data, +n: Nat, +q: Packet.FanOut<U,n>,
    evidence: Concrete.Meaning(U,Vocabulary.KeyFamily{n},Packet.fan_out_code(U,n,q))) -> Dispatch.key(U,n,q):
  Envelope.fold(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.primitive(U),Dispatch.key(U,n,q),Vocabulary.KeyFamily{n},Packet.fan_out_code(U,n,q),
    diagram => proof => same => primitive(U,n,q,diagram,proof,same),evidence)
