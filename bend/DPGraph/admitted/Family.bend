import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Pair.bend as Pair
import ./Composition.bend as Comp

# The source fiber of a pullback, retaining its raw pair of indices.
def Fiber(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
          -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, -a: A, +p: Pair.LinkPair<L,K>) -> Type:
  Comp.Member(A,B,C,L,K,P,Q,q,r,p) & Family.Member(A,C,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),a,p)

# An index i over a, then an index j over the actual evaluation of i.
# This is the total-index presentation of Sigma i : I(a), J(eval(a,i)).
# [impl->req~span-family-correspondence~1]
def Indices(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
            -P: L -> Type, -Q: K -> Type, q: Raw.Code<A,B,L>, r: Raw.Code<B,C,K>, -a: A, p: Pair.LinkPair<L,K>) -> Type:
  match q r p:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt} Pair.LinkPair{l,k}:
      (P(l) & {qs(l) == a : A}) & (Q(k) & {rs(k) == qt(l) : B})

def forth(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
          -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, -a: A, +p: Pair.LinkPair<L,K>,
          member: Fiber(A,B,C,L,K,P,Q,q,r,a,p)) -> Indices(A,B,C,L,K,P,Q,q,r,a,p):
  match q r p:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Pair.LinkPair{l,k}:
      match member:
        case ((pl,(qk,eq)),owner):
          ((pl,owner),(qk,Equal.sym(B,qt(l),rs(k),eq)))

def back(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
         -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, -a: A, +p: Pair.LinkPair<L,K>,
         member: Indices(A,B,C,L,K,P,Q,q,r,a,p)) -> Fiber(A,B,C,L,K,P,Q,q,r,a,p):
  match q r p:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}} Pair.LinkPair{l,k}:
      match member:
        case ((pl,owner),(qk,eq)):
          ((pl,(qk,Equal.sym(B,rs(k),qt(l),eq))),owner)

# Both directions retain exactly the raw pair, and therefore its evaluation.
# [proof->req~span-composition~1]
# [proof->req~span-family-correspondence~1]
def equivalence(-A: Data, -B: Data, -C: Data, -L: Data, -K: Data,
                -P: L -> Type, -Q: K -> Type, +q: Raw.Code<A,B,L>, +r: Raw.Code<B,C,K>, -a: A) ->
    Bij.Bijection<A,C,Pair.LinkPair<L,K>,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),Comp.code(A,B,C,L,K,q,r),
      p => Fiber(A,B,C,L,K,P,Q,q,r,a,p),p => Indices(A,B,C,L,K,P,Q,q,r,a,p)>:
  Bij.Bijection{Bij.identity_code(Pair.LinkPair<L,K>),
    p => member => (p,(forth(A,B,C,L,K,P,Q,q,r,a,p,member),(Bij.Witness{{==}},Span.ends_refl(A,C,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),p)))),
    p => member => (p,(back(A,B,C,L,K,P,Q,q,r,a,p,member),(Bij.Witness{{==}},Span.ends_refl(A,C,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),p)))),
    p => z => w => pz => pw => Bij.identity_out(A,C,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),p,z,w,pz,pw),
    p => z => w => pw => zw => Bij.identity_in(A,C,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),p,z,w,pw,zw)}
