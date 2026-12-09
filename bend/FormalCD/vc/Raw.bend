import Base
import ./Shape.bend as Shape
import ./Packet.bend as Packet
import ./Inherited.bend as Inherited
import ../integer/Integer.bend as Z
import ../integer/Realization.bend as Realization
import ../integer/Order.bend as Order
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Edge

# These aliases expose the original ambient identities and semantic link keys.
def Carrier(-U: Data, +p: Packet.Code<U>, n: Shape.Node) -> Data:
  Vertex.Carrier(U,Packet.vertex(U,p,n))

def Head(-U: Data, +p: Packet.Code<U>, e: Shape.Edge) -> Data:
  Arrow.Head(U,Packet.edge(U,p,e))

def Identity(-U: Data, +p: Packet.Code<U>, e: Shape.Edge) -> Data:
  Arrow.Identity(U,Packet.edge(U,p,e))

def key(-U: Data, +p: Packet.Code<U>, +e: Shape.Edge) -> Fn.Code<Head(U,p,e),Identity(U,p,e)>:
  Arrow.key(U,Packet.edge(U,p,e))

def span(-U: Data, +p: Packet.Code<U>, +e: Shape.Edge) -> Span.Code<Carrier(U,p,Shape.source(e)),Carrier(U,p,Shape.target(e)),Head(U,p,e)>:
  match p:
    case Packet.Code{comp,ecu,display,integers,Edge.Edge{HS,IS,s,sk},Edge.Edge{HE,IE,i1,i1k},Edge.Edge{HD,ID,i2,i2k},Edge.Edge{HV,IV,v,vk}}:
      match e:
        case Shape.Server{}: Arrow.wrap_span(Vertex.Carrier(U,display),Vertex.Carrier(U,ecu),HS,s)
        case Shape.I1{}: Arrow.wrap_span(Vertex.Carrier(U,ecu),Vertex.Carrier(U,comp),HE,i1)
        case Shape.I2{}: Arrow.wrap_span(Vertex.Carrier(U,display),Vertex.Carrier(U,comp),HD,i2)
        case Shape.Version{}: Arrow.wrap_span(Vertex.Carrier(U,comp),Vertex.Carrier(U,integers),HV,v)

def decoder(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Fn.Code<Carrier(U,p,Shape.Int{}),Z.Integer>:
  Fn.compose(Carrier(U,p,Shape.Int{}),U,Z.Integer,Vertex.embedding(U,Packet.vertex(U,p,Shape.Int{})),Realization.decoding(U,r))

def display(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Inherited.Code<Carrier(U,p,Shape.Display{}),Carrier(U,p,Shape.Comp{}),Carrier(U,p,Shape.Int{}),Head(U,p,Shape.I2{}),Head(U,p,Shape.Version{})>:
  Inherited.Code{span(U,p,Shape.I2{}),span(U,p,Shape.Version{}),decoder(U,r,p)}

def ecu(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Inherited.Code<Carrier(U,p,Shape.ECU{}),Carrier(U,p,Shape.Comp{}),Carrier(U,p,Shape.Int{}),Head(U,p,Shape.I1{}),Head(U,p,Shape.Version{})>:
  Inherited.Code{span(U,p,Shape.I1{}),span(U,p,Shape.Version{}),decoder(U,r,p)}

# Q7 / Figure 21: comparison is link quantified, including parallel links.
# [impl->req~formalcd-vc-semantics~1]
def LinkComparison(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Span.Code<D,E,S>, +d: Inherited.Code<D,C,B,HD,V>, +e: Inherited.Code<E,C,B,HE,V>) -> Type:
  match q:
    case Span.Code{Fn.Code{source},Fn.Code{target}}:
      @+s: S -> @+nd: Z.Integer -> @+ne: Z.Integer ->
        Inherited.Witness<D,C,B,HD,V,d,source(s),nd> ->
        Inherited.Witness<E,C,B,HE,V,e,target(s),ne> -> Order.Leq(ne,nd)

def Comparison(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Type:
  LinkComparison(Carrier(U,p,Shape.Display{}),Carrier(U,p,Shape.ECU{}),Carrier(U,p,Shape.Comp{}),Carrier(U,p,Shape.Int{}),Head(U,p,Shape.Server{}),Head(U,p,Shape.I2{}),Head(U,p,Shape.I1{}),Head(U,p,Shape.Version{}),span(U,p,Shape.Server{}),display(U,r,p),ecu(U,r,p))

# The integer-domain clause remains required when the server span is empty.
# [impl->req~formalcd-vc-semantics~1]
def Meaning(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>) -> Type:
  Vertex.SameExtent(U,Packet.vertex(U,p,Shape.Int{}),Realization.domain(U,r)) & Comparison(U,r,p)
