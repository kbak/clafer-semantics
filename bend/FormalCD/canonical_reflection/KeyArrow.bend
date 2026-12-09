import Base
import ./KeyCast.bend as Cast
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/bagkeys/Bag.bend as Bag

# The whole arrow description retains endpoints, support and identity key.
# [impl->req~predicate-key~1]
def Bags(-U: Data, +arrow: Arrow.Code<U>, -x: Vertex.Carrier(U,Arrow.source(U,arrow)), -y: Vertex.Carrier(U,Arrow.source(U,arrow))) -> Type:
  Bag.BagEquiv(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.Head(U,arrow),Arrow.Identity(U,arrow),Arrow.Identity(U,arrow),Arrow.span(U,arrow),Arrow.span(U,arrow),Arrow.key(U,arrow),Arrow.key(U,arrow),x,y)

def source_path(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>, same: {a == b : Arrow.Code<U>}) ->
    {Arrow.source(U,a) == Arrow.source(U,b) : Vertex.Code<U>}:
  Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.source(U),a,b,same)

# Equality induction transports all original link witnesses, not a reduction.
# [proof->req~predicate-key~1]
def transport(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>, +same: {a == b : Arrow.Code<U>},
    +x: Vertex.Carrier(U,Arrow.source(U,a)), +y: Vertex.Carrier(U,Arrow.source(U,a))) ->
    Bags(U,a,x,y) -> Bags(U,b,Cast.cast(U,Arrow.source(U,a),Arrow.source(U,b),source_path(U,a,b,same),x),Cast.cast(U,Arrow.source(U,a),Arrow.source(U,b),source_path(U,a,b,same),y)):
  %h@same : Bags(U,a,x,y) -> Bags(U,_,Cast.cast(U,Arrow.source(U,a),Arrow.source(U,_),source_path(U,a,_,h),x),Cast.cast(U,Arrow.source(U,a),Arrow.source(U,_),source_path(U,a,_,h),y))
  bags => bags

def change_points(-U: Data, -a: Arrow.Code<U>, -x: Vertex.Carrier(U,Arrow.source(U,a)), -y: Vertex.Carrier(U,Arrow.source(U,a)),
    -x2: Vertex.Carrier(U,Arrow.source(U,a)), -y2: Vertex.Carrier(U,Arrow.source(U,a)),
    ex: {x == x2 : Vertex.Carrier(U,Arrow.source(U,a))}, ey: {y == y2 : Vertex.Carrier(U,Arrow.source(U,a))}, bags: Bags(U,a,x,y)) -> Bags(U,a,x2,y2):
  %ex : Bags(U,a,_,y2)
  %ey : Bags(U,a,x,_)
  bags

# Two independent admission observations align the two chosen source values.
# The two equality paths need not be equal; ambient injectivity suffices.
# [proof->req~predicate-key~1]
def aligned(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, -a: Vertex.Code<U>, -b: Vertex.Code<U>,
    -H: Data, -I: Data, -K: Data, -J: Data,
    -q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,a),H>, -r: Raw.Code<Vertex.Carrier(U,t),Vertex.Carrier(U,b),K>,
    -qi: Fn.Code<H,I>, -ri: Fn.Code<K,J>,
    +center: {t == s : Vertex.Code<U>},
    +same: {Arrow.Code{t,b,K,J,r,ri} == Arrow.Code{s,a,H,I,q,qi} : Arrow.Code<U>},
    +x: Vertex.Carrier(U,t), +y: Vertex.Carrier(U,t),
    first: Ambient.Injective(Vertex.Carrier(U,s),U,Vertex.embedding(U,s)),
    second: Ambient.Injective(Vertex.Carrier(U,s),U,Vertex.embedding(U,s)),
    bags: Bags(U,Arrow.Code{t,b,K,J,r,ri},x,y)) ->
    Bags(U,Arrow.Code{s,a,H,I,q,qi},Cast.cast(U,t,s,center,x),Cast.cast(U,t,s,center,y)):
  change_points(U,Arrow.Code{s,a,H,I,q,qi},
    Cast.cast(U,t,s,source_path(U,Arrow.Code{t,b,K,J,r,ri},Arrow.Code{s,a,H,I,q,qi},same),x),
    Cast.cast(U,t,s,source_path(U,Arrow.Code{t,b,K,J,r,ri},Arrow.Code{s,a,H,I,q,qi},same),y),
    Cast.cast(U,t,s,center,x),Cast.cast(U,t,s,center,y),
    Cast.align(U,t,s,source_path(U,Arrow.Code{t,b,K,J,r,ri},Arrow.Code{s,a,H,I,q,qi},same),center,x,first),
    Cast.align(U,t,s,source_path(U,Arrow.Code{t,b,K,J,r,ri},Arrow.Code{s,a,H,I,q,qi},same),center,y,second),
    transport(U,Arrow.Code{t,b,K,J,r,ri},Arrow.Code{s,a,H,I,q,qi},same,x,y)(bags))
