import Base
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ./FiberDescriptor.bend as Descriptor
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Arrow.bend as Arrow

def Sources(-U: Data, -S: Data, -V: Data, -E: Data, target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>) -> Type:
  match target:
    case Graph.Shape{src,trg}:
      @+e: E -> @+l: Packet.so_Head(U,p) ->
      Ambient.Equal(Packet.so_Head(U,p),E,U,
        Fn.compose(Packet.so_Head(U,p),Packet.Maps(U,p),U,Raw.source(Packet.Maps(U,p),Packet.Classes(U,p),Packet.so_Head(U,p),Packet.so_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AMap{}))),
        Context.arrows(U,S,V,E,context),l,e) ->
      Ambient.Equal(Packet.so_Head(U,p),E,U,
        Fn.compose(Packet.so_Head(U,p),Packet.Classes(U,p),U,Raw.target(Packet.Maps(U,p),Packet.Classes(U,p),Packet.so_Head(U,p),Packet.so_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AClass{}))),
        Fn.compose(E,V,U,src,Context.vertices(U,S,V,E,context)),l,e)

def Targets(-U: Data, -S: Data, -V: Data, -E: Data, target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>) -> Type:
  match target:
    case Graph.Shape{src,trg}:
      @+e: E -> @+l: Packet.ta_Head(U,p) ->
      Ambient.Equal(Packet.ta_Head(U,p),E,U,
        Fn.compose(Packet.ta_Head(U,p),Packet.Maps(U,p),U,Raw.source(Packet.Maps(U,p),Packet.Classes(U,p),Packet.ta_Head(U,p),Packet.ta_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AMap{}))),
        Context.arrows(U,S,V,E,context),l,e) ->
      Ambient.Equal(Packet.ta_Head(U,p),E,U,
        Fn.compose(Packet.ta_Head(U,p),Packet.Classes(U,p),U,Raw.target(Packet.Maps(U,p),Packet.Classes(U,p),Packet.ta_Head(U,p),Packet.ta_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AClass{}))),
        Fn.compose(E,V,U,trg,Context.vertices(U,S,V,E,context)),l,e)

# The six ordinary arity obligations use explicit occurrence identities, on an admitted whole
# packet. Context.Valid supplies only the fixed external encodings' admission.
# There is no total-args premise; the optional descriptor remains separate data.
# [impl->req~formalcd-metamodel-disciplines~1]
type Meaning<-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -target: Graph.Shape<V,E>,
             -context: Context.Code<U,S,V,E>, -p: Packet.Code<U>, -d: Descriptor.Code<U,S,A,R,V,E,p>> is Type:
  Meaning{admitted: Packet.Admitted(U,p),
    classes: Vertex.SameExtent(U,Packet.vertex(U,p,Shape.AClass{}),Context.vertex_extent(U,S,V,E,context)),
    maps: Vertex.SameExtent(U,Packet.vertex(U,p,Shape.AMap{}),Context.arrow_extent(U,S,V,E,context)),
    symbols: Vertex.SameExtent(U,Packet.vertex(U,p,Shape.ASignature{}),Context.symbol_extent(U,S,V,E,context)),
    sources: Sources(U,S,V,E,target,context,p), targets: Targets(U,S,V,E,target,context,p),
    formulas: @+f: Packet.Formulas(U,p) -> Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>}

# [proof->req~formalcd-metamodel-disciplines~1]
def admitted(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
    +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, meaning: Meaning<U,S,A,R,V,E,arity,target,context,p,d>) ->
    AmbientBinding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Packet.binding(U,p)):
  match meaning:
    case Meaning{admission,classes,maps,symbols,sources,targets,formulas}: Packet.admitted_binding(U,p,admission)

# [proof->req~formalcd-formula-identity~1]
def formula(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
    +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, +f: Packet.Formulas(U,p), meaning: Meaning<U,S,A,R,V,E,arity,target,context,p,d>) ->
    Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>:
  match meaning:
    case Meaning{admission,classes,maps,symbols,sources,targets,formulas}: formulas(f)
