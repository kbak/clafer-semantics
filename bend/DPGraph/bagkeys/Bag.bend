import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ./Fiber.bend as Fiber
import ./Lift.bend as Lift

# SoSyM Table 3 key: output bags agree through a target-preserving bijection
# of represented link identities, not just equality of reduced target sets.
# [impl->req~predicate-key~1]
def BagEquiv(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A) -> Type:
  Iso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,b)>

# [proof->req~predicate-key~1]
def refl(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A) -> BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,a):
  Iso.refl(Unit,B,Family.Fiber<A,B,H,q,a>,I,Fiber.span(A,B,H,q,a),Fiber.key(A,B,H,I,q,fi,a))

# [proof->req~predicate-key~1]
def symm(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A,
           e: BagEquiv(A,B,H,K,I,J,q,r,fi,gi,a,b)) -> BagEquiv(A,B,K,H,J,I,r,q,gi,fi,b,a):
  Iso.symm(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,b),e)

# [proof->req~predicate-key~1]
def trans(-A: Data, -B: Data, -H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
            +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +s: Raw.Code<A,B,M>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +hi: Fn.Code<M,N>, -a: A, -b: A, -c: A,
            e: BagEquiv(A,B,H,K,I,J,q,r,fi,gi,a,b), f: BagEquiv(A,B,K,M,J,N,r,s,gi,hi,b,c)) -> BagEquiv(A,B,H,M,I,N,q,s,fi,hi,a,c):
  Iso.trans(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,b>,Family.Fiber<A,B,M,s,c>,I,J,N,
    Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,b),Fiber.span(A,B,M,s,c),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,b),Fiber.key(A,B,M,N,s,hi,c),e,f)

# Separate isomorphism witnesses may act on the two fibers independently.
# [proof->req~predicate-key~1]
def forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A,
              first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
              e: BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,b)) -> BagEquiv(A,B,K,K,J,J,r,r,gi,gi,a,b):
  trans(A,B,K,H,K,J,I,J,r,q,r,gi,fi,gi,a,a,b,
    symm(A,B,H,K,I,J,q,r,fi,gi,a,a,Lift.lift(A,B,H,K,I,J,q,r,fi,gi,a,first)),
    trans(A,B,H,H,K,I,I,J,q,q,r,fi,fi,gi,a,b,b,e,Lift.lift(A,B,H,K,I,J,q,r,fi,gi,b,second)))

# [proof->req~predicate-key~1]
def backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A, -b: A,
               first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>, second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>,
               e: BagEquiv(A,B,K,K,J,J,r,r,gi,gi,a,b)) -> BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,b):
  trans(A,B,H,K,H,I,J,I,q,r,q,fi,gi,fi,a,a,b,Lift.lift(A,B,H,K,I,J,q,r,fi,gi,a,first),
    trans(A,B,K,K,H,J,J,I,r,r,q,gi,gi,fi,a,b,b,e,
      symm(A,B,H,K,I,J,q,r,fi,gi,b,b,Lift.lift(A,B,H,K,I,J,q,r,fi,gi,b,second))))
