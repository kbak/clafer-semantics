import Base
import ./Context.bend as Context
import ./Projection.bend as Projection
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/FiberArity.bend as Arity
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/interpretation/Witness.bend as Witness

# Both alternatives retain actual view admission and every original arity
# obligation. Canonical recognition uses exact semantic full-binding equality,
# including original heads and isolated vertices, never arbitrary span Iso.
# [impl->req~formalcd-metamodel-disciplines~1]
type Primitive<-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,-target: Graph.Shape<V,E>,-c: Context.Code<U,Id,S,A,R,V,E>,
    -binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Canonical{context: Context.Valid(U,Id,S,A,R,V,E,c),
    admitted: Binding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding),
    same: Binding.Same(U,Shape.ArityNode,Shape.ArityEdge,Context.reference(U,Id,S,A,R,V,E,c),binding),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),Context.packet(U,Id,S,A,R,V,E,c),Context.descriptor(U,Id,S,A,R,V,E,c)>}
  Missing{+packet: Packet.Code<U>,context: Context.Valid(U,Id,S,A,R,V,E,c),
    admitted: Binding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding),
    same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,binding),Packet.binding(U,packet)),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,Descriptor.missing(U,S,A,R,V,E,packet)>}

def vertices(p: Unit) -> Data: Shape.ArityNode

def edges(p: Unit) -> Data: Shape.ArityEdge

def primitive(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,+target: Graph.Shape<V,E>,+c: Context.Code<U,Id,S,A,R,V,E>,p: Unit,
    binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Primitive<U,Id,S,A,R,V,E,arity,target,c,binding>

# [impl->req~formalcd-metamodel-disciplines~1]
def Meaning(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,+target: Graph.Shape<V,E>,+c: Context.Code<U,Id,S,A,R,V,E>,
    binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding>

# [proof->req~formalcd-metamodel-disciplines~1]
def canonical(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,+target: Graph.Shape<V,E>,+c: Context.Code<U,Id,S,A,R,V,E>,
    +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
    context: Context.Valid(U,Id,S,A,R,V,E,c),admitted: Binding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding),
    same: Binding.Same(U,Shape.ArityNode,Shape.ArityEdge,Context.reference(U,Id,S,A,R,V,E,c),binding),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),Context.packet(U,Id,S,A,R,V,E,c),Context.descriptor(U,Id,S,A,R,V,E,c)>) -> Meaning(U,Id,S,A,R,V,E,arity,target,c,binding):
  Witness.introduce(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding,Canonical{context,admitted,same,proof})

# [proof->req~formalcd-metamodel-disciplines~1]
def missing(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,+target: Graph.Shape<V,E>,+c: Context.Code<U,Id,S,A,R,V,E>,
    +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,+packet: Packet.Code<U>,
    context: Context.Valid(U,Id,S,A,R,V,E,c),admitted: Binding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding),
    same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,binding),Packet.binding(U,packet)),
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,Descriptor.missing(U,S,A,R,V,E,packet)>) -> Meaning(U,Id,S,A,R,V,E,arity,target,c,binding):
  Witness.introduce(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding,Missing{packet,context,admitted,same,proof})

# [proof->req~dpgraph-interpretation~1]
def transport(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>,+target: Graph.Shape<V,E>,+c: Context.Code<U,Id,S,A,R,V,E>,
    +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,+next: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next),proof: Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)) -> Meaning(U,Id,S,A,R,V,E,arity,target,c,next):
  Witness.transport(Unit,vertices,edges,Vertex.Code<U>,Arrow.Code<U>,primitive(U,Id,S,A,R,V,E,arity,target,c),Unit{},binding,next,same,proof)
