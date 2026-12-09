import Base
import ./Projection.bend as Projection
import ../disciplines/NameContext.bend as Names
import ../disciplines/ArityContext.bend as Arity
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

# Every semantic head and realization is fixed reference data. There is no
# global descriptor selector or convenient view chosen by a meaning witness.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data> is Data:
  Code{+names: Names.Code<U,Id>,+arities: Arity.Code<U,S,V,E>,
    +packet: Packet.Code<U>,+descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,
    +reference: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>}

def names(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,c: Code<U,Id,S,A,R,V,E>) -> Names.Code<U,Id>:
  match c:
    case Code{n,a,p,d,r}: n

def arities(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,c: Code<U,Id,S,A,R,V,E>) -> Arity.Code<U,S,V,E>:
  match c:
    case Code{n,a,p,d,r}: a

def packet(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,c: Code<U,Id,S,A,R,V,E>) -> Packet.Code<U>:
  match c:
    case Code{n,a,p,d,r}: p

def descriptor(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+c: Code<U,Id,S,A,R,V,E>) -> Descriptor.Code<U,S,A,R,V,E,packet(U,Id,S,A,R,V,E,c)>:
  match c:
    case Code{n,a,p,d,r}: d

def reference(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,c: Code<U,Id,S,A,R,V,E>) -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>:
  match c:
    case Code{n,a,p,d,r}: r

# The reference is admitted and realizes exactly the fixed raw canonical packet.
# These are source representation facts, not target discipline/model premises.
# [impl->req~formalcd-realization-boundaries~1]
def Valid(-U: Data,-Id: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+c: Code<U,Id,S,A,R,V,E>) -> Type:
  Arity.Valid(U,S,V,E,arities(U,Id,S,A,R,V,E,c)) &
  (Binding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),reference(U,Id,S,A,R,V,E,c)) &
   Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,Shape.ArityNode,Shape.ArityEdge,reference(U,Id,S,A,R,V,E,c)),Packet.binding(U,packet(U,Id,S,A,R,V,E,c))))
