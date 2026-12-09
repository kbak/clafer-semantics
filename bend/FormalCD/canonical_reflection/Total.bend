import Base
import ../disciplines/Envelope.bend as Envelope
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/predicates/Unary.bend as Unary

# The full arrow descriptor contains its actual source, target, support and key.
# [impl->req~predicate-unary-maps~1]
def ArrowTotal(-U: Data, arrow: Arrow.Code<U>) -> Type:
  match arrow:
    case Arrow.Code{s,t,H,I,q,key}:
      Unary.Total(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q))

# The selected arrow is a live description of the same fixed binding edge.
# Canonical restrictions supply this equality by computation, not a target law.
def arrow_transport(-U: Data, +before: Arrow.Code<U>, -after: Arrow.Code<U>, same: {before == after : Arrow.Code<U>}, proof: ArrowTotal(U,before)) -> ArrowTotal(U,after):
  %same : ArrowTotal(U,_)
  proof

def packet_total(-U: Data, +packet: Packet.Unary<U>, proof: Dispatch.total(U,packet)) -> ArrowTotal(U,Packet.unary_edge(U,packet,Unit{})):
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,key}}: proof

def packet_equal(-U: Data, +packet: Packet.Unary<U>, -diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    same: {Packet.unary_code(U,packet) == diagram : Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>}) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),diagram):
  %same : Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),_)
  Graph.refl(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet))

def selected_equal(-U: Data, +packet: Packet.Unary<U>, +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>, +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    same: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),binding)) ->
    {Packet.unary_edge(U,packet,Unit{}) == target : Arrow.Code<U>}:
  match packet binding:
    case Packet.Unary{s,t,e} Graph.Code{v,Fn.Code{f}}:
      match same:
        case (vertices,edges):
          Equal.trans(Arrow.Code<U>,Packet.edge(U,s,t,e),f(Unit{}),target,edges(Unit{}),Equal.sym(Arrow.Code<U>,target,f(Unit{}),selected))

def primitive(-U: Data, +diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>, +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>, +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    equal: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,diagram,binding), evidence: Concrete.Primitive<U,Builtin.Total{},diagram>) -> ArrowTotal(U,target):
  match evidence:
    case Concrete.Primitive{packet,same,admission,proof}:
      arrow_transport(U,Packet.unary_edge(U,packet,Unit{}),target,
        selected_equal(U,packet,binding,target,selected,Graph.trans(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),diagram,binding,packet_equal(U,packet,diagram,same),equal)),packet_total(U,packet,proof))

# A single ordinary Concrete witness is consumed directly: precisely one edge query.
# [proof->req~predicate-interpretation~1]
# [proof->req~predicate-unary-maps~1]
def reflect(-U: Data, +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>, +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    evidence: Concrete.Meaning(U,Builtin.Total{},binding)) -> ArrowTotal(U,target):
  Envelope.fold(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.primitive(U),ArrowTotal(U,target),Builtin.Total{},binding,
    diagram => original => equal => primitive(U,diagram,binding,target,selected,equal,original),evidence)
