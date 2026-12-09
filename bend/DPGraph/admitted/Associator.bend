import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Functional.bend as Fun
import ./Pair.bend as Pair
import ./Composition.bend as Comp

def left_code(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
              q: Raw.Code<A,B,L>, r: Raw.Code<B,C,K>, s: Raw.Code<C,D,M>) -> Raw.Code<A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>>:
  Comp.code(A,C,D,Pair.LinkPair<L,K>,M,Comp.code(A,B,C,L,K,q,r),s)

def right_code(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
               q: Raw.Code<A,B,L>, r: Raw.Code<B,C,K>, s: Raw.Code<C,D,M>) -> Raw.Code<A,D,Pair.LinkPair<L,Pair.LinkPair<K,M>>>:
  Comp.code(A,B,D,L,Pair.LinkPair<K,M>,q,Comp.code(B,C,D,K,M,r,s))

def Left(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
         -P: L -> Type, -Q: K -> Type, -T: M -> Type,
         +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, s: Raw.Code<C,D,M>, p: Pair.LinkPair<Pair.LinkPair<L,K>,M>) -> Type:
  Comp.Member(A,C,D,Pair.LinkPair<L,K>,M,x => Comp.Member(A,B,C,L,K,P,Q,q,r,x),T,Comp.code(A,B,C,L,K,q,r),s,p)

def Right(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
          -P: L -> Type, -Q: K -> Type, -T: M -> Type,
          q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, +s: Raw.Code<C,D,M>, p: Pair.LinkPair<L,Pair.LinkPair<K,M>>) -> Type:
  Comp.Member(A,B,D,L,Pair.LinkPair<K,M>,P,x => Comp.Member(B,C,D,K,M,Q,T,r,s,x),q,Comp.code(B,C,D,K,M,r,s),p)

def forward(-L: Data, -K: Data, -M: Data, p: Pair.LinkPair<Pair.LinkPair<L,K>,M>) -> Pair.LinkPair<L,Pair.LinkPair<K,M>>:
  match p:
    case Pair.LinkPair{Pair.LinkPair{l,k},m}:
      Pair.LinkPair{l,Pair.LinkPair{k,m}}

def backward(-L: Data, -K: Data, -M: Data, p: Pair.LinkPair<L,Pair.LinkPair<K,M>>) -> Pair.LinkPair<Pair.LinkPair<L,K>,M>:
  match p:
    case Pair.LinkPair{l,Pair.LinkPair{k,m}}:
      Pair.LinkPair{Pair.LinkPair{l,k},m}

def graph(-L: Data, -K: Data, -M: Data) -> Bij.Code<Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>>:
  Fun.graph(Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
    Fn.Code{p => forward(L,K,M,p)},Fn.Code{p => backward(L,K,M,p)})

def forth(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
          -P: L -> Type, -Q: K -> Type, -T: M -> Type,
          +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, +s: Raw.Code<C,D,M>, +p: Pair.LinkPair<Pair.LinkPair<L,K>,M>,
          member: Left(A,B,C,D,L,K,M,P,Q,T,q,r,s,p)) ->
    &z: Pair.LinkPair<L,Pair.LinkPair<K,M>> -> (Right(A,B,C,D,L,K,M,P,Q,T,q,r,s,z) &
      Bij.Rel(A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
        left_code(A,B,C,D,L,K,M,q,r,s),right_code(A,B,C,D,L,K,M,q,r,s),graph(L,K,M),p,z)):
  match q r s p:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Raw.Code{Fn.Code{ss},Fn.Code{st}} Pair.LinkPair{Pair.LinkPair{l,k},m}:
      match member:
        case ((pl,(qk,eq)),(tm,eq2)):
          (Pair.LinkPair{l,Pair.LinkPair{k,m}},((pl,((qk,(tm,eq2)),eq)),(Bij.Witness{({==},{==})},Span.Ends{{==},{==}})))

def back(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
         -P: L -> Type, -Q: K -> Type, -T: M -> Type,
         +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, +s: Raw.Code<C,D,M>, +z: Pair.LinkPair<L,Pair.LinkPair<K,M>>,
         member: Right(A,B,C,D,L,K,M,P,Q,T,q,r,s,z)) ->
    &p: Pair.LinkPair<Pair.LinkPair<L,K>,M> -> (Left(A,B,C,D,L,K,M,P,Q,T,q,r,s,p) &
      Bij.Rel(A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
        left_code(A,B,C,D,L,K,M,q,r,s),right_code(A,B,C,D,L,K,M,q,r,s),graph(L,K,M),p,z)):
  match q r s z:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Raw.Code{Fn.Code{ss},Fn.Code{st}} Pair.LinkPair{l,Pair.LinkPair{k,m}}:
      match member:
        case (pl,((qk,(tm,eq2)),eq)):
          (Pair.LinkPair{Pair.LinkPair{l,k},m},(((pl,(qk,eq)),(tm,eq2)),(Bij.Witness{({==},{==})},Span.Ends{{==},{==}})))

# SoSyM B.2.1 canonical reassociation preserves each original link.
# [proof->req~span-composition~1]
def associator(-A: Data, -B: Data, -C: Data, -D: Data, -L: Data, -K: Data, -M: Data,
               -P: L -> Type, -Q: K -> Type, -T: M -> Type,
               +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, +s: Raw.Code<C,D,M>) ->
    Bij.Bijection<A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
      left_code(A,B,C,D,L,K,M,q,r,s),right_code(A,B,C,D,L,K,M,q,r,s),
      p => Left(A,B,C,D,L,K,M,P,Q,T,q,r,s,p),z => Right(A,B,C,D,L,K,M,P,Q,T,q,r,s,z)>:
  Fun.build(A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
    left_code(A,B,C,D,L,K,M,q,r,s),right_code(A,B,C,D,L,K,M,q,r,s),
    p => Left(A,B,C,D,L,K,M,P,Q,T,q,r,s,p),z => Right(A,B,C,D,L,K,M,P,Q,T,q,r,s,z),
    Fn.Code{p => forward(L,K,M,p)},Fn.Code{p => backward(L,K,M,p)},
    p => member => forth(A,B,C,D,L,K,M,P,Q,T,q,r,s,p,member),
    z => member => back(A,B,C,D,L,K,M,P,Q,T,q,r,s,z,member))
