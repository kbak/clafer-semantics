import Base
import ../reconstruction/Representation.bend as Original
import ../disciplines/NameContext.bend as Names
import ../disciplines/ArityContext.bend as Arity
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as Packet
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Graph.bend as Graph

# Fixed local observations only. Modes remain explicit because inclusion and
# set-valued declarations cannot recover authored Ordinary/Bag modes.
# [impl->req~formalcd-metamodel-realization~1]
type Code<-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data> is Data:
  Code{+carrier: Graph.Shape<V,E>,+encoded: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
    +names: Names.Code<U,Id>,+arities: Arity.Code<U,S,V,E>,
    +packet: Packet.Code<U>,+descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,+mode: Original.Modes<E>}

def carrier(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Graph.Shape<V,E>:
  match c:
    case Code{g,m,n,a,p,d,mode}: g

def encoded(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>:
  match c:
    case Code{g,m,n,a,p,d,mode}: m

def names(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Names.Code<U,Id>:
  match c:
    case Code{g,m,n,a,p,d,mode}: n

def arities(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Arity.Code<U,S,V,E>:
  match c:
    case Code{g,m,n,a,p,d,mode}: a

def packet(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Packet.Code<U>:
  match c:
    case Code{g,m,n,a,p,d,mode}: p

def descriptor(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,+c:Code<U,Id,S,A,R,V,E>) -> Descriptor.Code<U,S,A,R,V,E,packet(U,Id,S,A,R,V,E,c)>:
  match c:
    case Code{g,m,n,a,p,d,mode}: d

def mode(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Original.Modes<E>:
  match c:
    case Code{g,m,n,a,p,d,mode}: mode

# No descriptor contents, selector alignment, candidate admission or model law
# occurs in representation validity. Entire map/packet agreement is retained.
# [impl->req~formalcd-realization-boundaries~1]
def Valid(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,c:Code<U,Id,S,A,R,V,E>) -> Type:
  match c:
    case Code{g,m,n,a,p,d,mode}:
      Graph.ShapeValid(V,E,g) & Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),m))

# [proof->req~formalcd-realization-boundaries~1]
def restriction(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,+c:Code<U,Id,S,A,R,V,E>,valid:Valid(U,Id,S,A,R,V,E,c)) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,packet(U,Id,S,A,R,V,E,c)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),encoded(U,Id,S,A,R,V,E,c))):
  match c:
    case Code{g,m,n,a,p,d,mode}:
      match valid:
        case (endpoints,same): same
