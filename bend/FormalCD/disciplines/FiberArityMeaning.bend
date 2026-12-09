import Base
import ./Envelope.bend as Envelope
import ./FiberContext.bend as Context
import ./ArityContext.bend as External
import ./ArityPacket.bend as Packet
import ./FiberDescriptor.bend as Descriptor
import ./FiberArity.bend as Arity
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Witness.bend as Witness

# A primitive proves the discipline for this context's actual selected data.
# The outer witness may retain an equal full binding, never a new descriptor.
# [impl->req~formalcd-metamodel-disciplines~1]
type Primitive<-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -target: Graph.Shape<V,E>, -c: Context.Code<U,Id,S,A,R,V,E>,
               -binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Primitive{+packet: Packet.Code<U>,
    +same: {Packet.binding(U,packet) == binding : Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>},
    +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>, +selected: Context.Selected(U,Id,S,A,R,V,E,c,packet,descriptor),
    context: External.Valid(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,c)),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,descriptor>}

def vertices(p: Unit) -> Data: Shape.ArityNode

def edges(p: Unit) -> Data: Shape.ArityEdge

def primitive(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>, p: Unit,
              binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Primitive<U,Id,S,A,R,V,E,arity,target,c,binding>

# [impl->req~formalcd-metamodel-disciplines~1]
def Meaning(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>,
            binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding>

# [proof->req~formalcd-metamodel-disciplines~1]
def introduce(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>,
              +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,
              +selected: Context.Selected(U,Id,S,A,R,V,E,c,packet,descriptor),
              context: External.Valid(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,c)),
              proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,descriptor>) ->
    Meaning(U,Id,S,A,R,V,E,arity,target,c,Packet.binding(U,packet)):
  Witness.introduce(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},Packet.binding(U,packet),
    Primitive{packet,{==},descriptor,selected,context,proof})

# [proof->req~formalcd-metamodel-disciplines~1]
def transport(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>,
              +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
              +next: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
              same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next),
              proof: Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)) -> Meaning(U,Id,S,A,R,V,E,arity,target,c,next):
  Witness.transport(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding,next,same,proof)

# This extraction exposes the actual retained descriptor. It does not claim a
# native packet-equality eliminator from arbitrary pointwise map equality.
type SelectedWitness<-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -target: Graph.Shape<V,E>, -c: Context.Code<U,Id,S,A,R,V,E>,
                     -binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  SelectedWitness{+packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,
    +selected: Context.Selected(U,Id,S,A,R,V,E,c,packet,descriptor),
    context: External.Valid(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,c)),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,descriptor>,
    equal: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,packet),binding)}

def compose_equality(-U: Data, +packet: Packet.Code<U>, -diagram: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
                     -binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
                     +same: {Packet.binding(U,packet) == diagram : Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>}) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,diagram,binding) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,packet),binding):
  %same : Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,_,binding) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,packet),binding)
  equal => equal

def selected_primitive(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                       -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>,
                       +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
                       +diagram: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
                       primitive: Primitive<U,Id,S,A,R,V,E,arity,target,c,diagram>,
                       equal: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,diagram,binding)) -> SelectedWitness<U,Id,S,A,R,V,E,arity,target,c,binding>:
  match primitive:
    case Primitive{packet,same,descriptor,selected,context,proof}:
      SelectedWitness{packet,descriptor,selected,context,proof,compose_equality(U,packet,diagram,binding,same,equal)}

# [proof->req~formalcd-metamodel-disciplines~1]
def selected_witness(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +c: Context.Code<U,Id,S,A,R,V,E>,
                     +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
                     evidence: Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)) -> SelectedWitness<U,Id,S,A,R,V,E,arity,target,c,binding>:
  Envelope.fold(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),
    SelectedWitness<U,Id,S,A,R,V,E,arity,target,c,binding>,Unit{},binding,
    diagram => proof => same => selected_primitive(U,Id,S,A,R,V,E,arity,target,c,binding,diagram,proof,same),evidence)
