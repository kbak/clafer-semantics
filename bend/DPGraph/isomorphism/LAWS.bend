import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../span/Fixture.bend as Old
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Predicate
import ./Iso.bend as Iso
import ./Unary.bend as Unary
import ./Fixture.bend as Fixture

law refl:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  Iso.Iso<A,B,H,H,I,I,q,q,key,key>

law symm:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  Iso.Iso<A,B,K,H,J,I,r,q,gi,fi>

law trans:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -M: Data
  for -I: Data
  for -J: Data
  for -N: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +s: Raw.Code<A,B,M>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +hi: Fn.Code<M,N>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for h: Iso.Iso<A,B,K,M,J,N,r,s,gi,hi>
  Iso.Iso<A,B,H,M,I,N,q,s,fi,hi>

law forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +x: H
  Iso.ForwardAt(A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x)

law backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +y: K
  Iso.BackwardAt(A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),y)

law roundtrip_forth:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +x: H
  Iso.RoundtripForth(A,B,H,K,I,q,r,fi,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x)

law roundtrip_back:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +y: K
  Iso.RoundtripBack(A,B,H,K,J,q,r,gi,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),y)

law same_out:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +x: H
  for +x2: H
  for +y: K
  for +y2: K
  for same: Key.Same(H,I,fi,x,x2)
  for first: Iso.Rel<A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x,y>
  for second: Iso.Rel<A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x2,y2>
  Key.Same(K,J,gi,y,y2)

law same_in:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +x: H
  for +x2: H
  for +y: K
  for +y2: K
  for same: Key.Same(K,J,gi,y,y2)
  for first: Iso.Rel<A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x,y>
  for second: Iso.Rel<A,B,H,K,q,r,Iso.code(A,B,H,K,I,J,q,r,fi,gi,e),x2,y2>
  Key.Same(H,I,fi,x,x2)

law red_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -a: A
  for -b: B
  for red: Raw.Red(A,B,H,q,a,b)
  Raw.Red(A,B,K,r,a,b)

law red_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -a: A
  for -b: B
  for red: Raw.Red(A,B,K,r,a,b)
  Raw.Red(A,B,H,q,a,b)

law total_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for total: Predicate.Total(A,B,H,q)
  Predicate.Total(A,B,K,r)

law total_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for total: Predicate.Total(A,B,K,r)
  Predicate.Total(A,B,H,q)

law single_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for single: Predicate.SingleValued(A,B,H,I,q,fi)
  Predicate.SingleValued(A,B,K,J,r,gi)

law single_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for single: Predicate.SingleValued(A,B,K,J,r,gi)
  Predicate.SingleValued(A,B,H,I,q,fi)

law set_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for set: Predicate.SetValued(A,B,H,I,q,fi)
  Predicate.SetValued(A,B,K,J,r,gi)

law set_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for set: Predicate.SetValued(A,B,K,J,r,gi)
  Predicate.SetValued(A,B,H,I,q,fi)

law singleton:
  for -H: Data
  for -I: Data
  for +support: H
  for +key: I
  Iso.Iso<Unit,Unit,H,Unit,I,Unit,Fixture.parallel(H),Fixture.parallel(Unit),Fixture.constant_key(H,I,key),Fn.identity(Unit)>

law duplicate:
  Iso.Iso<Unit,Unit,Bool,Unit,Unit,Unit,Fixture.parallel(Bool),Fixture.parallel(Unit),Fixture.constant_key(Bool,Unit,Unit{}),Fn.identity(Unit)>

law unused:
  Iso.Iso<Unit,Unit,Bool,Unit,Nat,Unit,Fixture.parallel(Bool),Fixture.parallel(Unit),Fixture.constant_key(Bool,Nat,0n),Fn.identity(Unit)>

law swap:
  Iso.Iso<Unit,Unit,Bool,Bool,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool),Fn.identity(Bool),Fn.identity(Bool)>

law twice:
  Iso.Iso<Unit,Unit,Bool,Bool,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool),Fn.identity(Bool),Fn.identity(Bool)>

law no_singleton:
  for e: Iso.Iso<Unit,Unit,Bool,Unit,Bool,Unit,Fixture.parallel(Bool),Fixture.parallel(Unit),Fn.identity(Bool),Fn.identity(Unit)>
  Empty

law no_duplicate_parallel:
  for e: Iso.Iso<Unit,Unit,Bool,Bool,Unit,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool),Fixture.constant_key(Bool,Unit,Unit{}),Fn.identity(Bool)>
  Empty

law empty:
  Iso.Iso<Unit,Unit,Empty,Empty,Empty,Empty,Fixture.parallel(Empty),Fixture.parallel(Empty),Fn.identity(Empty),Fn.identity(Empty)>

law infinite:
  Iso.Iso<Unit,Unit,Nat,Nat,Nat,Nat,Fixture.parallel(Nat),Fixture.parallel(Nat),Fn.identity(Nat),Fn.identity(Nat)>

law candidate_live:
  Fn.Realizes(Bool,Bool,Fn.Code{Fixture.candidate})

law candidate_endpoints:
  for +x: Bool
  Ends.Ends<Unit,Unit,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool),x,Fixture.candidate(x)>

law candidate_reflects:
  for +x: Bool
  for +y: Bool
  for same: {Fixture.candidate(x) == Fixture.candidate(y) : Bool}
  {x == y : Bool}

law candidate_roundtrip:
  for +x: Bool
  {Fixture.candidate(Fixture.candidate(x)) == x : Bool}

law infinite_action:
  for +n: Nat
  {Fixture.observe(Nat,Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),Fixture.infinite(),n) == n : Nat}

law observations:
  {Fixture.main() == [1n,0n,1n,1n,5n,1n,0n] : List<&2,Nat>}
