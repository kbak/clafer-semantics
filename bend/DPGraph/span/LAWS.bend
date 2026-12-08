import Base
import ../semantic/Function.bend as Fn
import ./Span.bend as Span
import ./Iso.bend as Iso
import ./Fixture.bend as Fixture

law refl:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  Iso.Iso<A,B,L,L,q,q>

law symm:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for e: Iso.Iso<A,B,L,K,q,r>
  Iso.Iso<A,B,K,L,r,q>

law trans:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for -M: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for +s: Span.Code<A,B,M>
  for e: Iso.Iso<A,B,L,K,q,r>
  for h: Iso.Iso<A,B,K,M,r,s>
  Iso.Iso<A,B,L,M,q,s>

law certified_refl:
  for -A: Data
  for -B: Data
  for -L: Data
  for q: Span.Span<A,B,L>
  Iso.Between(A,B,L,L,q,q)

law red_forward:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for -a: A
  for -b: B
  for e: Iso.Iso<A,B,L,K,q,r>
  for red: Span.Red(A,B,L,q,a,b)
  Span.Red(A,B,K,r,a,b)

law red_backward:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for -a: A
  for -b: B
  for e: Iso.Iso<A,B,L,K,q,r>
  for red: Span.Red(A,B,K,r,a,b)
  Span.Red(A,B,L,q,a,b)

law inverse_inverse:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  {Span.inverse(B,A,L,Span.inverse(A,B,L,q)) == q : Span.Code<A,B,L>}

law red_inverse:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for -b: B
  for red: Span.Red(B,A,L,Span.inverse(A,B,L,q),b,a)
  Span.Red(A,B,L,q,a,b)

law inverse_red:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for -b: B
  for red: Span.Red(A,B,L,q,a,b)
  Span.Red(B,A,L,Span.inverse(A,B,L,q),b,a)

law inverse_iso:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for e: Iso.Iso<A,B,L,K,q,r>
  Iso.Iso<B,A,L,K,Span.inverse(A,B,L,q),Span.inverse(A,B,K,r)>

law certified_inverse:
  for -A: Data
  for -B: Data
  for -L: Data
  for q: Span.Span<A,B,L>
  Span.Span<B,A,L>

law inverse_map:
  for -A: Data
  for -B: Data
  for -L: Data
  for q: Span.Span<A,B,L>
  {Span.underlying(B,A,L,Span.inverse_span(A,B,L,q)) == Span.inverse(A,B,L,Span.underlying(A,B,L,q)) : Span.Code<B,A,L>}

law function_span:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for rf: Fn.Realizes(A,B,f)
  Span.Span<A,B,A>

law parallel_span:
  Span.Span<Bool,Bool,Bool>

law empty_span:
  Span.Span<Bool,Bool,Empty>

law parallel_red:
  for +x: Bool
  Span.Red(Bool,Bool,Bool,Fixture.parallel(Bool),False{},True{})

law parallel_not_singleton:
  for e: Iso.Iso<Bool,Bool,Bool,Unit,Fixture.parallel(Bool),Fixture.parallel(Unit)>
  Empty

law empty_red:
  for red: Span.Red(Bool,Bool,Empty,Fixture.parallel(Empty),False{},True{})
  Empty

law swap:
  Iso.Iso<Bool,Bool,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool)>

law twice:
  Iso.Iso<Bool,Bool,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool)>

law candidate_roundtrip:
  for +x: Bool
  {Fixture.candidate(Fixture.candidate(x)) == x : Bool}

law candidate_endpoints:
  for +x: Bool
  Span.Endpoints(Bool,Bool,Bool,Bool,Fixture.parallel(Bool),Fixture.parallel(Bool),x,Fixture.candidate(x))

law infinite_head:
  for +x: Nat
  {Fixture.observe(Nat,Nat,Iso.refl(Bool,Bool,Nat,Fixture.parallel(Nat)),x) == x : Nat}

law observations:
  {Fixture.main() == [1n,0n,1n,1n,5n] : List<&2,Nat>}

