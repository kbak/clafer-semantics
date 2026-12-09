import Base
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as Packet
import ../metamodel/Shape.bend as Shape
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Mode is explicit side data: Incl membership cannot distinguish Ordinary/Bag.
# [impl->req~formalcd-metamodel-realization~1]
type Modes<-E: Data> is Data:
  Modes{+values: Fn.Code<E,Metadata.Mode>}

def modes(-E: Data, m: Modes<E>) -> Fn.Code<E,Metadata.Mode>:
  match m:
    case Modes{values}: values

# These fields expose only the represented graph, context, local descriptor and
# mode side data. No source diagram or original declaration predicate is stored.
# [impl->req~formalcd-metamodel-realization~1]
type Code<-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data> is Data:
  Code{+carrier: Graph.Shape<V,E>,
    +encoded: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>,
    +context: Context.Code<U,Id,S,A,R,V,E>,
    +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>, +mode: Modes<E>}

def carrier(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, c: Code<U,Id,S,A,R,V,E>) -> Graph.Shape<V,E>:
  match c:
    case Code{g,m,c,p,d,mode}: g

# Only this packet is queried. Local alignment does not imply a globally live
# descriptor selector, and no arity discipline or model is assumed.
# [impl->req~formalcd-realization-boundaries~1]
def Valid(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, c: Code<U,Id,S,A,R,V,E>) -> Type:
  match c:
    case Code{g,m,c,p,d,mode}:
      Graph.ShapeValid(V,E,g) & (Context.Selected(U,Id,S,A,R,V,E,c,p,d) &
        Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),m)))

# [proof->req~formalcd-metamodel-realization~1]
def restriction(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +g: Graph.Shape<V,E>, +m: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, +c: Context.Code<U,Id,S,A,R,V,E>,
    +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, +mode: Modes<E>, valid: Valid(U,Id,S,A,R,V,E,Code{g,m,c,p,d,mode})) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),m)):
  match valid:
    case (endpoints,(selected,same)): same
