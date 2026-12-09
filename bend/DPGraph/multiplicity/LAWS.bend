import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Lift.bend as Lift
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./BatchedIso.bend as BatchedIso
import ./Embedding.bend as Embedding
import ./Range.bend as Range
import ./Meaning.bend as Meaning
import ./FiberLift.bend as FiberLift
import ./Transport.bend as Transport
import ./Distinct.bend as Distinct
import ./ConstantFiber.bend as ConstantFiber
import ./ConstantFiber.bend as Constant
import ./Obstruction.bend as Obstruction
import ./Natural.bend as Natural
import ./TwoSupport.bend as Two
import ./Fixture.bend as Fixture

law checker_sound:
  for +two: Bool
  for accepted: {Two.candidate(two) == True{} : Bool}
  Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Two.span(),Two.key(two),Fixture.upper_one())

law checker_complete:
  for +two: Bool
  for multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Two.span(),Two.key(two),Fixture.upper_one())
  {Two.candidate(two) == True{} : Bool}

law finite_collision:
  for +n: Nat
  for +values: Finite.Vec(Index.At(n),1n+n)
  Finite.Collision<1n+n,n,values>

law finite_no_injection:
  for +n: Nat
  for +values: Finite.Vec(Index.At(n),1n+n)
  for injective: @+i: Index.At(1n+n) -> @+j: Index.At(1n+n) ->
                     {Finite.get(Index.At(n),1n+n,values,i) == Finite.get(Index.At(n),1n+n,values,j) : Index.At(n)} -> {i == j : Index.At(1n+n)}
  Empty

law finite_get_naturals:
  for +n: Nat
  for +i: Index.At(n)
  {Finite.get(Nat,n,Finite.naturals(n),i) == Index.value(n,i) : Nat}

law finite_index_value_injective:
  for +n: Nat
  for +i: Index.At(n)
  for +j: Index.At(n)
  for same: {Index.value(n,i) == Index.value(n,j) : Nat}
  {i == j : Index.At(n)}

law finite_naturals_injective:
  for +n: Nat
  for +i: Index.At(n)
  for +j: Index.At(n)
  for same: {Finite.get(Nat,n,Finite.naturals(n),i) == Finite.get(Nat,n,Finite.naturals(n),j) : Nat}
  {i == j : Index.At(n)}

law batch_forth_pair:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -code: Iso.Code<H,K>
  for forth: Batch.Forth(A,B,H,K,q,r,code)
  for +x: H
  for +x2: H
  Iso.PairAt(A,B,H,K,q,r,code,x,x2)

law batch_back_pair:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -code: Iso.Code<H,K>
  for back: Batch.Back(A,B,H,K,q,r,code)
  for +y: K
  for +y2: K
  Iso.BackAt(A,B,H,K,q,r,code,y,y2)

law batch_identity:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  Batch.Related(A,B,H,H,q,q,Iso.identity_code(H,I,key),n,xs,xs)

law batch_joined:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -M: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +s: Raw.Code<A,B,M>
  for +f: Iso.Code<H,K>
  for +g: Iso.Code<K,M>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  for +ys: Finite.Vec(K,n)
  for +zs: Finite.Vec(M,n)
  for first: Batch.Related(A,B,H,K,q,r,f,n,xs,ys)
  for second: Batch.Related(A,B,K,M,r,s,g,n,ys,zs)
  Batch.Related(A,B,H,M,q,s,Iso.compose_code(A,B,H,K,M,q,r,s,f,g),n,xs,zs)

law batch_flipped:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +f: Iso.Code<H,K>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  for +ys: Finite.Vec(K,n)
  for rels: Batch.Related(A,B,H,K,q,r,f,n,xs,ys)
  Batch.Related(A,B,K,H,r,q,Iso.flip(A,B,H,K,q,r,f),n,ys,xs)

law batch_get:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -code: Iso.Code<H,K>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  for +ys: Finite.Vec(K,n)
  for +rels: Batch.Related(A,B,H,K,q,r,code,n,xs,ys)
  for +i: Index.At(n)
  Iso.Rel<A,B,H,K,q,r,code,Finite.get(H,n,xs,i),Finite.get(K,n,ys,i)>

law batched_iso_to_paired:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -fi: Fn.Code<H,I>
  for -gi: Fn.Code<K,J>
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>

law batched_iso_refl:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  BatchedIso.Iso<A,B,H,H,I,I,q,q,key,key>

law batched_iso_symm:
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
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  BatchedIso.Iso<A,B,K,H,J,I,r,q,gi,fi>

law batched_iso_inverse:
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
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  BatchedIso.Iso<B,A,H,K,I,J,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),fi,gi>

law batched_iso_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -fi: Fn.Code<H,I>
  for -gi: Fn.Code<K,J>
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  Batch.ForwardAt(A,B,H,K,q,r,BatchedIso.code(A,B,H,K,I,J,q,r,fi,gi,e),n,xs)

law batched_iso_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -fi: Fn.Code<H,I>
  for -gi: Fn.Code<K,J>
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for +n: Nat
  for +ys: Finite.Vec(K,n)
  Batch.BackwardAt(A,B,H,K,q,r,BatchedIso.code(A,B,H,K,I,J,q,r,fi,gi,e),n,ys)

law embedding_of_iso:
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
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  Embedding.Embedding<H,K,I,J,fi,gi>

law embedding_refl:
  for -H: Data
  for -I: Data
  for +fi: Fn.Code<H,I>
  Embedding.Embedding<H,H,I,I,fi,fi>

law embedding_trans:
  for -H: Data
  for -K: Data
  for -M: Data
  for -I: Data
  for -J: Data
  for -N: Data
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +hi: Fn.Code<M,N>
  for e: Embedding.Embedding<H,K,I,J,fi,gi>
  for f: Embedding.Embedding<K,M,J,N,gi,hi>
  Embedding.Embedding<H,M,I,N,fi,hi>

law embedding_forward:
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for -fi: Fn.Code<H,I>
  for -gi: Fn.Code<K,J>
  for e: Embedding.Embedding<H,K,I,J,fi,gi>
  for +x: H
  Iso.ForwardAt(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),Embedding.code(H,K,I,J,fi,gi,e),x)

law embedding_empty:
  for -K: Data
  for -J: Data
  for +gi: Fn.Code<K,J>
  Embedding.Embedding<Empty,K,Empty,J,Fn.identity(Empty),gi>

law embedding_forward_batch:
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for -fi: Fn.Code<H,I>
  for -gi: Fn.Code<K,J>
  for e: Embedding.Embedding<H,K,I,J,fi,gi>
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  Batch.ForwardAt(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),Embedding.code(H,K,I,J,fi,gi,e),n,xs)

law range_transport:
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +range: Vocabulary.Range
  for forth: Embedding.Embedding<H,K,I,J,fi,gi>
  for back: Embedding.Embedding<K,H,J,I,gi,fi>
  for bounds: Range.InRange(H,I,fi,range)
  Range.InRange(K,J,gi,range)

law range_iso_forward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for bounds: Range.InRange(H,I,fi,range)
  Range.InRange(K,J,gi,range)

law range_iso_backward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for bounds: Range.InRange(K,J,gi,range)
  Range.InRange(H,I,fi,range)

law range_zero_unbounded:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  Range.InRange(H,I,key,Vocabulary.Range{0n,Vocabulary.Unbounded{}})

law range_exact_finite:
  for +n: Nat
  Range.InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),Vocabulary.Range{n,Vocabulary.Finite{n}})

law meaning_source_to_target_inverse:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for multiplicity: Meaning.SourceMultiplicity(A,B,H,I,q,key,range)
  Meaning.TargetMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)

law meaning_source_of_target_inverse:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for multiplicity: Meaning.TargetMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)
  Meaning.SourceMultiplicity(A,B,H,I,q,key,range)

law meaning_target_to_source_inverse:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for multiplicity: Meaning.TargetMultiplicity(A,B,H,I,q,key,range)
  Meaning.SourceMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)

law meaning_target_of_source_inverse:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for multiplicity: Meaning.SourceMultiplicity(B,A,H,I,Raw.inverse(A,B,H,q),key,range)
  Meaning.TargetMultiplicity(A,B,H,I,q,key,range)

law fiber_lift_forward_vector:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +original: Iso.Code<H,K>
  for -a: A
  for +n: Nat
  for +xs: Finite.Vec(Family.Fiber<A,B,H,q,a>,n)
  for +ys: Finite.Vec(K,n)
  for rels: Batch.Related(A,B,H,K,q,r,original,n,FiberLift.indices(A,B,H,q,a,n,xs),ys)
  Batch.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,xs)

law fiber_lift_backward_vector:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +original: Iso.Code<H,K>
  for -a: A
  for +n: Nat
  for +xs: Finite.Vec(H,n)
  for +ys: Finite.Vec(Family.Fiber<A,B,K,r,a>,n)
  for rels: Batch.Related(A,B,H,K,q,r,original,n,xs,FiberLift.indices(A,B,K,r,a,n,ys))
  Batch.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),n,ys)

law fiber_lift_lift:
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
  for -a: A
  for e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  BatchedIso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,a)>

law transport_target_forward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for multiplicity: Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)
  Meaning.TargetMultiplicity(A,B,K,J,r,gi,range)

law transport_target_backward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for multiplicity: Meaning.TargetMultiplicity(A,B,K,J,r,gi,range)
  Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)

law transport_source_forward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for multiplicity: Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)
  Meaning.SourceMultiplicity(A,B,K,J,r,gi,range)

law transport_source_backward:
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
  for +range: Vocabulary.Range
  for first: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for multiplicity: Meaning.SourceMultiplicity(A,B,K,J,r,gi,range)
  Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)

law distinct_values_to_keys:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for set: Key.Injective(A,B,H,I,q,fi)
  for +x: Family.Fiber<A,B,H,q,a>
  for +y: Family.Fiber<A,B,H,q,a>
  for same: Key.Same(Family.Fiber<A,B,H,q,a>,B,Distinct.values(A,B,H,q,a),x,y)
  Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y)

law distinct_keys_to_values:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for respect: Key.Respect(A,B,H,I,q,fi)
  for +x: Family.Fiber<A,B,H,q,a>
  for +y: Family.Fiber<A,B,H,q,a>
  for same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y)
  Key.Same(Family.Fiber<A,B,H,q,a>,B,Distinct.values(A,B,H,q,a),x,y)

law distinct_iso:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for respect: Key.Respect(A,B,H,I,q,fi)
  for set: Key.Injective(A,B,H,I,q,fi)
  BatchedIso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,I,B,Fiber.span(A,B,H,q,a),Fiber.span(A,B,H,q,a),Fiber.key(A,B,H,I,q,fi,a),Distinct.values(A,B,H,q,a)>

law distinct_target_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for set1: Key.Injective(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for set2: Key.Injective(A,B,H,I,q,fi)
  for multiplicity: Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)
  Distinct.TargetDistinct(A,B,H,q,range)

law distinct_target_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for set1: Key.Injective(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for set2: Key.Injective(A,B,H,I,q,fi)
  for multiplicity: Distinct.TargetDistinct(A,B,H,q,range)
  Meaning.TargetMultiplicity(A,B,H,I,q,fi,range)

law distinct_inverse_respect:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for respect: Key.Respect(A,B,H,I,q,fi)
  Key.Respect(B,A,H,I,Raw.inverse(A,B,H,q),fi)

law distinct_inverse_set:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for set: Key.Injective(A,B,H,I,q,fi)
  Key.Injective(B,A,H,I,Raw.inverse(A,B,H,q),fi)

law distinct_source_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for set1: Key.Injective(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for set2: Key.Injective(A,B,H,I,q,fi)
  for multiplicity: Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)
  Distinct.SourceDistinct(A,B,H,q,range)

law distinct_source_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for set1: Key.Injective(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for set2: Key.Injective(A,B,H,I,q,fi)
  for multiplicity: Distinct.SourceDistinct(A,B,H,q,range)
  Meaning.SourceMultiplicity(A,B,H,I,q,fi,range)

law constant_fiber_iso:
  for -B: Data
  for -H: Data
  for -I: Data
  for +target: Fn.Code<H,B>
  for +key: Fn.Code<H,I>
  BatchedIso.Iso<Unit,B,H,Family.Fiber<Unit,B,H,ConstantFiber.span(B,H,target),Unit{}>,I,I,ConstantFiber.span(B,H,target),Fiber.span(Unit,B,H,ConstantFiber.span(B,H,target),Unit{}),key,Fiber.key(Unit,B,H,I,ConstantFiber.span(B,H,target),key,Unit{})>

law natural_lower:
  for +n: Nat
  Embedding.Embedding<Index.At(n),Nat,Index.At(n),Nat,Fn.identity(Index.At(n)),Fn.identity(Nat)>

law natural_unbounded:
  for +n: Nat
  Range.InRange(Nat,Nat,Fn.identity(Nat),Vocabulary.Range{n,Vocabulary.Unbounded{}})

law natural_no_finite:
  for +lo: Nat
  for +hi: Nat
  for bounds: Range.InRange(Nat,Nat,Fn.identity(Nat),Vocabulary.Range{lo,Vocabulary.Finite{hi}})
  Empty

law obstruction_nat_no_finite:
  for +n: Nat
  for e: Embedding.Embedding<Nat,Index.At(n),Nat,Index.At(n),Fn.identity(Nat),Fn.identity(Index.At(n))>
  Empty

law fixture_parallel_valid:
  for +two: Bool
  Key.Valid(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,Fixture.unit_target(Bool)),Fixture.key(two))

law fixture_one_raw:
  Range.InRange(Bool,Bool,Fixture.key(False{}),Fixture.upper_one())

law fixture_one_multiplicity:
  Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,Fixture.unit_target(Bool)),Fixture.key(False{}),Fixture.upper_one())

law fixture_two_no_upper:
  for e: Embedding.Embedding<Bool,Index.At(1n),Bool,Index.At(1n),Fixture.key(True{}),Fn.identity(Index.At(1n))>
  Empty

law fixture_two_no_raw:
  for bounds: Range.InRange(Bool,Bool,Fixture.key(True{}),Fixture.upper_one())
  Empty

law fixture_two_no_multiplicity:
  for multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Bool,Bool,Constant.span(Unit,Bool,Fixture.unit_target(Bool)),Fixture.key(True{}),Fixture.upper_one())
  Empty

law fixture_exact_finite:
  for +n: Nat
  Meaning.TargetMultiplicity(Unit,Unit,Index.At(n),Index.At(n),Constant.span(Unit,Index.At(n),Fixture.unit_target(Index.At(n))),Fn.identity(Index.At(n)),Vocabulary.Range{n,Vocabulary.Finite{n}})

law fixture_reversal_target:
  Meaning.TargetMultiplicity(Bool,Unit,Bool,Bool,Fixture.reversal(),Fn.identity(Bool),Fixture.upper_one())

law fixture_reversal_no_source:
  for multiplicity: Meaning.SourceMultiplicity(Bool,Unit,Bool,Bool,Fixture.reversal(),Fn.identity(Bool),Fixture.upper_one())
  Empty

law fixture_infinite_unbounded:
  for +lower: Nat
  Meaning.TargetMultiplicity(Unit,Unit,Nat,Nat,Constant.span(Unit,Nat,Fixture.unit_target(Nat)),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Unbounded{}})

law fixture_infinite_no_finite:
  for +lower: Nat
  for +upper: Nat
  for multiplicity: Meaning.TargetMultiplicity(Unit,Unit,Nat,Nat,Constant.span(Unit,Nat,Fixture.unit_target(Nat)),Fn.identity(Nat),Vocabulary.Range{lower,Vocabulary.Finite{upper}})
  Empty

law observations:
  {Fixture.main() == [1n,0n,0n,1n,0n,1n,5n] : List<&2,Nat>}
