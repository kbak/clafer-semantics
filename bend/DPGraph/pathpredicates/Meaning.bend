import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ./Inverse.bend as Inv
import ./Composition.bend as Comp

# SoSyM Table 3: opposite spans agree after leg swapping, not categorical inversion.
# [impl->req~predicate-inverse~1]
def Inverse(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<B,A,K>, +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>) -> Type:
  Iso.Iso<B,A,H,K,I,J,Raw.inverse(A,B,H,q),r,qi,ri>

# Table 3 and B.2.1: commutation retains every composable link pair and its keys.
# [impl->req~predicate-commutation~1]
def Commutation(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +s: Raw.Code<A,C,M>,
                 +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +si: Fn.Code<M,N>) -> Type:
  Iso.Iso<A,C,Comp.Head(A,B,C,H,K,q,r),M,Pair.LinkPair<I,J>,N,Key.composition(A,B,C,H,K,q,r),s,Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),si>

# [proof->req~predicate-inverse~1]
def inverse_symmetry(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<B,A,K>, +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, h: Inverse(A,B,H,K,I,J,q,r,qi,ri)) ->
    Inverse(B,A,K,H,J,I,r,q,ri,qi):
  match q:
    case Raw.Code{qs,qt}:
      Iso.symm(A,B,H,K,I,J,q,Raw.inverse(B,A,K,r),qi,ri,Inv.lift(B,A,H,K,I,J,Raw.inverse(A,B,H,q),r,qi,ri,h))

# [proof->req~predicate-inverse~1]
def inverse_forward(-A: Data, -B: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
                     +q: Raw.Code<A,B,H>, +r: Raw.Code<B,A,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,A,K2>,
                     +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>,
                     e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>, f: Iso.Iso<B,A,K,K2,J,J2,r,r2,ri,ri2>, h: Inverse(A,B,H,K,I,J,q,r,qi,ri)) ->
    Inverse(A,B,H2,K2,I2,J2,q2,r2,qi2,ri2):
  Iso.trans(B,A,H2,H,K2,I2,I,J2,Raw.inverse(A,B,H2,q2),Raw.inverse(A,B,H,q),r2,qi2,qi,ri2,
    Iso.symm(B,A,H,H2,I,I2,Raw.inverse(A,B,H,q),Raw.inverse(A,B,H2,q2),qi,qi2,Inv.lift(A,B,H,H2,I,I2,q,q2,qi,qi2,e)),
    Iso.trans(B,A,H,K,K2,I,J,J2,Raw.inverse(A,B,H,q),r,r2,qi,ri,ri2,h,f))

# [proof->req~predicate-inverse~1]
def inverse_backward(-A: Data, -B: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<B,A,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,A,K2>,
                      +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>,
                      e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>, f: Iso.Iso<B,A,K,K2,J,J2,r,r2,ri,ri2>, h: Inverse(A,B,H2,K2,I2,J2,q2,r2,qi2,ri2)) ->
    Inverse(A,B,H,K,I,J,q,r,qi,ri):
  inverse_forward(A,B,H2,K2,H,K,I2,J2,I,J,q2,r2,q,r,qi2,ri2,qi,ri,
    Iso.symm(A,B,H,H2,I,I2,q,q2,qi,qi2,e),Iso.symm(B,A,K,K2,J,J2,r,r2,ri,ri2,f),h)

# [proof->req~predicate-commutation~1]
def commutation_forward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -M: Data, -H2: Data, -K2: Data, -M2: Data,
                         -I: Data, -J: Data, -N: Data, -I2: Data, -J2: Data, -N2: Data,
                         +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +s: Raw.Code<A,C,M>,
                         +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +s2: Raw.Code<A,C,M2>,
                         +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +si: Fn.Code<M,N>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +si2: Fn.Code<M2,N2>,
                         e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>, f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>, g: Iso.Iso<A,C,M,M2,N,N2,s,s2,si,si2>,
                         h: Commutation(A,B,C,H,K,M,I,J,N,q,r,s,qi,ri,si)) -> Commutation(A,B,C,H2,K2,M2,I2,J2,N2,q2,r2,s2,qi2,ri2,si2):
  Iso.trans(A,C,Comp.Head(A,B,C,H2,K2,q2,r2),Comp.Head(A,B,C,H,K,q,r),M2,Pair.LinkPair<I2,J2>,Pair.LinkPair<I,J>,N2,
    Key.composition(A,B,C,H2,K2,q2,r2),Key.composition(A,B,C,H,K,q,r),s2,
    Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2),Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),si2,
    Iso.symm(A,C,Comp.Head(A,B,C,H,K,q,r),Comp.Head(A,B,C,H2,K2,q2,r2),Pair.LinkPair<I,J>,Pair.LinkPair<I2,J2>,
      Key.composition(A,B,C,H,K,q,r),Key.composition(A,B,C,H2,K2,q2,r2),Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2),
      Comp.lift(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f)),
    Iso.trans(A,C,Comp.Head(A,B,C,H,K,q,r),M,M2,Pair.LinkPair<I,J>,N,N2,Key.composition(A,B,C,H,K,q,r),s,s2,
      Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),si,si2,h,g))

# [proof->req~predicate-commutation~1]
def commutation_backward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -M: Data, -H2: Data, -K2: Data, -M2: Data,
                          -I: Data, -J: Data, -N: Data, -I2: Data, -J2: Data, -N2: Data,
                          +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +s: Raw.Code<A,C,M>,
                          +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +s2: Raw.Code<A,C,M2>,
                          +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +si: Fn.Code<M,N>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +si2: Fn.Code<M2,N2>,
                          e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>, f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>, g: Iso.Iso<A,C,M,M2,N,N2,s,s2,si,si2>,
                          h: Commutation(A,B,C,H2,K2,M2,I2,J2,N2,q2,r2,s2,qi2,ri2,si2)) -> Commutation(A,B,C,H,K,M,I,J,N,q,r,s,qi,ri,si):
  commutation_forward(A,B,C,H2,K2,M2,H,K,M,I2,J2,N2,I,J,N,q2,r2,s2,q,r,s,qi2,ri2,si2,qi,ri,si,
    Iso.symm(A,B,H,H2,I,I2,q,q2,qi,qi2,e),Iso.symm(B,C,K,K2,J,J2,r,r2,ri,ri2,f),Iso.symm(A,C,M,M2,N,N2,s,s2,si,si2,g),h)
