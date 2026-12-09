import Base
import ./Observation.bend as Observation
import ./Packet.bend as Packet
import ./Shape.bend as Shape
import ./Raw.bend as VC
import ./Inherited.bend as Inherited
import ./Guarded.bend as Guarded
import ../integer/Order.bend as Order
import ./AmbientWitness.bend as Ambient
import ../integer/Realization.bend as Realization
import ../integer/Integer.bend as Z
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw

def arrow(-U: Data, +e: Arrow.Code<U>) -> Raw.Code<U,U,Arrow.Head(U,e)>:
  Ambient.span(Vertex.Carrier(U,Arrow.source(U,e)),Vertex.Carrier(U,Arrow.target(U,e)),Arrow.Head(U,e),U,Arrow.span(U,e),Vertex.embedding(U,Arrow.source(U,e)),Vertex.embedding(U,Arrow.target(U,e)))

def inherited(-U: Data, +r: Realization.Code<U>, +i: Arrow.Code<U>, +v: Arrow.Code<U>) -> Inherited.Code<U,U,U,Arrow.Head(U,i),Arrow.Head(U,v)>:
  Inherited.Code{arrow(U,i),arrow(U,v),Realization.decoding(U,r)}

# [impl->req~formalcd-vc-semantics~1]
def Meaning(-U: Data, +r: Realization.Code<U>, o: Observation.Code<U>) -> Type:
  match o:
    case Observation.Code{comp,ecu,display,integers,s,i1,i2,v}:
      Vertex.SameExtent(U,integers,Realization.domain(U,r)) & VC.LinkComparison(U,U,U,U,Arrow.Head(U,s),Arrow.Head(U,i2),Arrow.Head(U,i1),Arrow.Head(U,v),arrow(U,s),inherited(U,r,i2,v),inherited(U,r,i1,v))

# Independent live evidence concerns only the same admitted endpoints/embeddings.
def Reflection(-U: Data, +p: Packet.Code<U>) -> Type:
  Raw.Valid(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Head(U,p,Shape.Server{}),VC.span(U,p,Shape.Server{})) &
  (Ambient.Reflection<U,VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.I2{}),VC.span(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.Display{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{}))> &
   Ambient.Reflection<U,VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.I1{}),VC.span(U,p,Shape.Version{}),Vertex.embedding(U,Packet.vertex(U,p,Shape.ECU{})),Vertex.embedding(U,Packet.vertex(U,p,Shape.Comp{}))>)

def comparison_observe(-U: Data, -D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +s: Raw.Code<D,E,S>, +d: Raw.Code<D,C,HD>, +e: Raw.Code<E,C,HE>, +v: Raw.Code<C,B,V>,
  +fd: Fn.Code<D,U>, +fe: Fn.Code<E,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, +h: S, +nd: Z.Integer, +ne: Z.Integer,
  di: Ambient.Reflection<U,D,C,B,HD,V,d,v,fd,fc>, ei: Ambient.Reflection<U,E,C,B,HE,V,e,v,fe,fc>, proof: VC.LinkComparison(D,E,C,B,S,HD,HE,V,s,Ambient.typed(U,D,C,B,HD,V,d,v,fb,decode),Ambient.typed(U,E,C,B,HE,V,e,v,fb,decode)),
  dw: Guarded.DisplayAt(U,U,U,U,S,HD,V,Ambient.span(D,E,S,U,s,fd,fe),Ambient.code(U,D,C,B,HD,V,d,v,fd,fc,fb,decode),h,nd), ew: Guarded.ECUAt(U,U,U,U,S,HE,V,Ambient.span(D,E,S,U,s,fd,fe),Ambient.code(U,E,C,B,HE,V,e,v,fe,fc,fb,decode),h,ne),
  first: Fn.RealizationAt(S,D,Raw.source(D,E,S,s),h), second: Fn.RealizationAt(S,E,Raw.target(D,E,S,s),h)) -> Order.Leq(ne,nd):
  match s fd fe:
    case Raw.Code{Fn.Code{source},Fn.Code{target}} Fn.Code{dv} Fn.Code{ev}:
      match first:
        case (da,de):
          match second:
            case (ea,ee):
              proof(h,nd,ne,Ambient.reflect_source(U,D,C,B,HD,V,d,v,fd,fc,fb,decode,source(h),da,de,nd,di,dw),
                Ambient.reflect_source(U,E,C,B,HE,V,e,v,fe,fc,fb,decode,target(h),ea,ee,ne,ei,ew))

def comparison_forward(-U: Data, -D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +s: Raw.Code<D,E,S>, +d: Raw.Code<D,C,HD>, +e: Raw.Code<E,C,HE>, +v: Raw.Code<C,B,V>,
  +fd: Fn.Code<D,U>, +fe: Fn.Code<E,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, valid: Raw.Valid(D,E,S,s), di: Ambient.Reflection<U,D,C,B,HD,V,d,v,fd,fc>, ei: Ambient.Reflection<U,E,C,B,HE,V,e,v,fe,fc>, proof: VC.LinkComparison(D,E,C,B,S,HD,HE,V,s,Ambient.typed(U,D,C,B,HD,V,d,v,fb,decode),Ambient.typed(U,E,C,B,HE,V,e,v,fb,decode))) -> VC.LinkComparison(U,U,U,U,S,HD,HE,V,Ambient.span(D,E,S,U,s,fd,fe),Ambient.code(U,D,C,B,HD,V,d,v,fd,fc,fb,decode),Ambient.code(U,E,C,B,HE,V,e,v,fe,fc,fb,decode)):
  match s fd fe:
    case Raw.Code{Fn.Code{source},Fn.Code{target}} Fn.Code{dv} Fn.Code{ev}:
      match valid:
        case (source_live,target_live):
          h => nd => ne => dw => ew => comparison_observe(U,D,E,C,B,S,HD,HE,V,s,d,e,v,fd,fe,fc,fb,decode,h,nd,ne,di,ei,proof,dw,ew,source_live(h),target_live(h))

def comparison_backward(-U: Data, -D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +s: Raw.Code<D,E,S>, +d: Raw.Code<D,C,HD>, +e: Raw.Code<E,C,HE>, +v: Raw.Code<C,B,V>,
  +fd: Fn.Code<D,U>, +fe: Fn.Code<E,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>,
  proof: VC.LinkComparison(U,U,U,U,S,HD,HE,V,Ambient.span(D,E,S,U,s,fd,fe),Ambient.code(U,D,C,B,HD,V,d,v,fd,fc,fb,decode),Ambient.code(U,E,C,B,HE,V,e,v,fe,fc,fb,decode))) ->
  VC.LinkComparison(D,E,C,B,S,HD,HE,V,s,Ambient.typed(U,D,C,B,HD,V,d,v,fb,decode),Ambient.typed(U,E,C,B,HE,V,e,v,fb,decode)):
  match s fd fe:
    case Raw.Code{Fn.Code{source},Fn.Code{target}} Fn.Code{dv} Fn.Code{ev}:
      h => nd => ne => dw => ew => proof(h,nd,ne,
        Ambient.forward(U,D,C,B,HD,V,d,v,fd,fc,fb,decode,source(h),nd,dw),
        Ambient.forward(U,E,C,B,HE,V,e,v,fe,fc,fb,decode,target(h),ne,ew))

# [proof->req~formalcd-vc-semantics~1]
def forward(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, reflection: Reflection(U,p), proof: VC.Meaning(U,r,p)) -> Meaning(U,r,Observation.packet(U,p)):
  match p:
    case Packet.Code{comp,ecu,display,integers,Edge.Edge{HS,IS,server,sk},Edge.Edge{HE,IE,i1,ek},Edge.Edge{HD,ID,i2,dk},Edge.Edge{HV,IV,version,vk}}:
      match reflection:
        case (valid,(di,ei)):
          match proof:
            case (domain,comparison):
              (domain,comparison_forward(U,VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.Server{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.Server{}),VC.span(U,p,Shape.I2{}),VC.span(U,p,Shape.I1{}),VC.span(U,p,Shape.Version{}),Vertex.embedding(U,display),Vertex.embedding(U,ecu),Vertex.embedding(U,comp),Vertex.embedding(U,integers),Realization.decoding(U,r),valid,di,ei,comparison))

# [proof->req~formalcd-vc-semantics~1]
def backward(-U: Data, +r: Realization.Code<U>, +p: Packet.Code<U>, proof: Meaning(U,r,Observation.packet(U,p))) -> VC.Meaning(U,r,p):
  match p:
    case Packet.Code{comp,ecu,display,integers,Edge.Edge{HS,IS,server,sk},Edge.Edge{HE,IE,i1,ek},Edge.Edge{HD,ID,i2,dk},Edge.Edge{HV,IV,version,vk}}:
      match proof:
        case (domain,comparison):
          (domain,comparison_backward(U,VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Carrier(U,p,Shape.Comp{}),VC.Carrier(U,p,Shape.Int{}),VC.Head(U,p,Shape.Server{}),VC.Head(U,p,Shape.I2{}),VC.Head(U,p,Shape.I1{}),VC.Head(U,p,Shape.Version{}),VC.span(U,p,Shape.Server{}),VC.span(U,p,Shape.I2{}),VC.span(U,p,Shape.I1{}),VC.span(U,p,Shape.Version{}),Vertex.embedding(U,display),Vertex.embedding(U,ecu),Vertex.embedding(U,comp),Vertex.embedding(U,integers),Realization.decoding(U,r),comparison))

# Literal observation equality transports meaning without packet equality or UIP.
# [proof->req~formalcd-vc-semantics~1]
def transport(-U: Data, +r: Realization.Code<U>, -p: Observation.Code<U>, -q: Observation.Code<U>, same: {p == q : Observation.Code<U>}, proof: Meaning(U,r,p)) -> Meaning(U,r,q):
  %same : Meaning(U,r,_)
  proof
