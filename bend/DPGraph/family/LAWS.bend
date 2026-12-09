import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Span
import ../span/Iso.bend as Iso
import ../span/Fixture.bend as SpanFixture
import ./Family.bend as Family
import ./Equivalence.bend as Equivalence
import ./Dependent.bend as Dependent
import ./Fixture.bend as Fixture

law span_roundtrip:
  for -A: Data
  for -B: Data
  for -L: Data
  for q: Span.Span<A,B,L>
  Iso.Between(A,B,L,L,Family.to_span(A,B,L,Family.from_span(A,B,L,q)),q)

law family_roundtrip:
  for -A: Data
  for -B: Data
  for -L: Data
  for q: Family.Family<A,B,L>
  Equivalence.Between(A,B,L,L,Family.from_span(A,B,L,Family.to_span(A,B,L,q)),q)

law fibers:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for e: Iso.Iso<A,B,L,K,q,r>
  Equivalence.Equivalence<A,B,L,K,q,r>

law assemble:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for oq: Fn.Realizes(L,A,Span.source(A,B,L,q))
  for orr: Fn.Realizes(K,A,Span.source(A,B,K,r))
  for e: Equivalence.Equivalence<A,B,L,K,q,r>
  Iso.Iso<A,B,L,K,q,r>

law assemble_families:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for q: Family.Family<A,B,L>
  for r: Family.Family<A,B,K>
  for e: Equivalence.Between(A,B,L,K,q,r)
  Iso.Between(A,B,L,K,Family.to_span(A,B,L,q),Family.to_span(A,B,K,r))

law red_from_span:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for -b: B
  for red: Span.Red(A,B,L,q,a,b)
  Family.Red(A,B,L,q,a,b)

law red_to_span:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for -b: B
  for red: Family.Red(A,B,L,q,a,b)
  Span.Red(A,B,L,q,a,b)

law fiber_refl:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for i: Family.Fiber<A,B,L,q,a>
  Family.SameIndex(A,B,L,q,a,i,i)

law fiber_sym:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for i: Family.Fiber<A,B,L,q,a>
  for j: Family.Fiber<A,B,L,q,a>
  for eq: Family.SameIndex(A,B,L,q,a,i,j)
  Family.SameIndex(A,B,L,q,a,j,i)

law fiber_trans:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for i: Family.Fiber<A,B,L,q,a>
  for j: Family.Fiber<A,B,L,q,a>
  for k: Family.Fiber<A,B,L,q,a>
  for ij: Family.SameIndex(A,B,L,q,a,i,j)
  for jk: Family.SameIndex(A,B,L,q,a,j,k)
  Family.SameIndex(A,B,L,q,a,i,k)

law certificate_independent:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for +x: L
  for p: Family.Member(A,B,L,q,a,x)
  for h: Family.Member(A,B,L,q,a,x)
  Family.SameIndex(A,B,L,q,a,Family.Fiber{x,p},Family.Fiber{x,h})

law eval_respects:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Span.Code<A,B,L>
  for -a: A
  for i: Family.Fiber<A,B,L,q,a>
  for j: Family.Fiber<A,B,L,q,a>
  for eq: Family.SameIndex(A,B,L,q,a,i,j)
  Family.EvalSame(A,B,L,q,Family.index(A,B,L,q,a,i),Family.index(A,B,L,q,a,j))

law dependent_sum:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +f: Dependent.Code<A,B,I>
  for rf: Dependent.Realizes(A,B,I,f)
  Family.Family<A,B,Dependent.Head<A,I>>

law dependent_member:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +f: Dependent.Code<A,B,I>
  for +a: A
  for +i: I(a)
  Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,f),a>

law parallel_distinct:
  for eq: Family.SameIndex(Bool,Bool,Bool,SpanFixture.parallel(Bool),False{},Fixture.parallel_member(False{}),Fixture.parallel_member(True{}))
  Empty

law empty_fiber:
  for i: Family.Fiber<Bool,Nat,Nat,Span.Code{Fn.Code{x => True{}},Fn.Code{x => x}},False{}>
  Empty

law nonconstant_family:
  Family.Family<Bool,Nat,Dependent.Head<Bool,Fixture.Index>>

law infinite_indices:
  for +n: Nat
  {Fixture.dependent_value(True{},n) == n : Nat}

law candidate_indices:
  Fn.Same(Bool,Bool,Fixture.candidate_code(),Fn.identity(Bool))

law observations:
  {Fixture.main() == [0n,1n,0n,5n,1n] : List<&2,Nat>}

law head_actions:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for oq: Fn.Realizes(L,A,Span.source(A,B,L,q))
  for orr: Fn.Realizes(K,A,Span.source(A,B,K,r))
  for e: Iso.Iso<A,B,L,K,q,r>
  (Fn.Same(L,K,Equivalence.iso_forward(A,B,L,K,q,r,Equivalence.assemble(A,B,L,K,q,r,oq,orr,Equivalence.fibers(A,B,L,K,q,r,e))),Equivalence.iso_forward(A,B,L,K,q,r,e)) & Fn.Same(K,L,Equivalence.iso_backward(A,B,L,K,q,r,Equivalence.assemble(A,B,L,K,q,r,oq,orr,Equivalence.fibers(A,B,L,K,q,r,e))),Equivalence.iso_backward(A,B,L,K,q,r,e)))

law fiber_forward_action:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for oq: Fn.Realizes(L,A,Span.source(A,B,L,q))
  for orr: Fn.Realizes(K,A,Span.source(A,B,K,r))
  for e: Equivalence.Equivalence<A,B,L,K,q,r>
  for -a: A
  for -x: L
  for member: Family.Member(A,B,L,q,a,x)
  Equivalence.SameAt(A,L,K,Equivalence.forward(A,B,L,K,q,r,Equivalence.fibers(A,B,L,K,q,r,Equivalence.assemble(A,B,L,K,q,r,oq,orr,e))),Equivalence.forward(A,B,L,K,q,r,e),a,x)

law fiber_backward_action:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Span.Code<A,B,L>
  for +r: Span.Code<A,B,K>
  for oq: Fn.Realizes(L,A,Span.source(A,B,L,q))
  for orr: Fn.Realizes(K,A,Span.source(A,B,K,r))
  for e: Equivalence.Equivalence<A,B,L,K,q,r>
  for -a: A
  for -x: K
  for member: Family.Member(A,B,K,r,a,x)
  Equivalence.SameAt(A,K,L,Equivalence.backward(A,B,L,K,q,r,Equivalence.fibers(A,B,L,K,q,r,Equivalence.assemble(A,B,L,K,q,r,oq,orr,e))),Equivalence.backward(A,B,L,K,q,r,e),a,x)

