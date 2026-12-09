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
import ./LAWS.bend as Laws

# [proof->req~predicate-multiplicity~1]
def Laws.checker_sound(two,accepted):
  Fixture.condition_sound(two,accepted)

# [proof->req~predicate-multiplicity~1]
def Laws.checker_complete(two,multiplicity):
  Fixture.condition_complete(two,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.finite_collision(n,values):
  Finite.collision(n,values)

# [proof->req~predicate-multiplicity~1]
def Laws.finite_no_injection(n,values,injective):
  Finite.no_injection(n,values,injective)

# [proof->req~predicate-multiplicity~1]
def Laws.finite_get_naturals(n,i):
  Finite.get_naturals(n,i)

# [proof->req~predicate-multiplicity~1]
def Laws.finite_index_value_injective(n,i,j,same):
  Finite.index_value_injective(n,i,j,same)

# [proof->req~predicate-multiplicity~1]
def Laws.finite_naturals_injective(n,i,j,same):
  Finite.naturals_injective(n,i,j,same)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_forth_pair(A,B,H,K,q,r,code,forth,x,x2):
  Batch.forth_pair(A,B,H,K,q,r,code,forth,x,x2)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_back_pair(A,B,H,K,q,r,code,back,y,y2):
  Batch.back_pair(A,B,H,K,q,r,code,back,y,y2)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_identity(A,B,H,I,q,key,n,xs):
  Batch.identity(A,B,H,I,q,key,n,xs)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_joined(A,B,H,K,M,q,r,s,f,g,n,xs,ys,zs,first,second):
  Batch.joined(A,B,H,K,M,q,r,s,f,g,n,xs,ys,zs,first,second)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_flipped(A,B,H,K,q,r,f,n,xs,ys,rels):
  Batch.flipped(A,B,H,K,q,r,f,n,xs,ys,rels)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batch_get(A,B,H,K,q,r,code,n,xs,ys,rels,i):
  Batch.get(A,B,H,K,q,r,code,n,xs,ys,rels,i)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_to_paired(A,B,H,K,I,J,q,r,fi,gi,e):
  BatchedIso.to_paired(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_refl(A,B,H,I,q,key):
  BatchedIso.refl(A,B,H,I,q,key)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_symm(A,B,H,K,I,J,q,r,fi,gi,e):
  BatchedIso.symm(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_inverse(A,B,H,K,I,J,q,r,fi,gi,e):
  BatchedIso.inverse(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_forward(A,B,H,K,I,J,q,r,fi,gi,e,n,xs):
  BatchedIso.forward(A,B,H,K,I,J,q,r,fi,gi,e,n,xs)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.batched_iso_backward(A,B,H,K,I,J,q,r,fi,gi,e,n,ys):
  BatchedIso.backward(A,B,H,K,I,J,q,r,fi,gi,e,n,ys)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_of_iso(A,B,H,K,I,J,q,r,fi,gi,e):
  Embedding.of_iso(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_refl(H,I,fi):
  Embedding.refl(H,I,fi)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_trans(H,K,M,I,J,N,fi,gi,hi,e,f):
  Embedding.trans(H,K,M,I,J,N,fi,gi,hi,e,f)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_forward(H,K,I,J,fi,gi,e,x):
  Embedding.forward(H,K,I,J,fi,gi,e,x)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_empty(K,J,gi):
  Embedding.empty(K,J,gi)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-representation~1]
def Laws.embedding_forward_batch(H,K,I,J,fi,gi,e,n,xs):
  Embedding.forward_batch(H,K,I,J,fi,gi,e,n,xs)

# [proof->req~predicate-multiplicity~1]
def Laws.range_transport(H,K,I,J,fi,gi,range,forth,back,bounds):
  Range.transport(H,K,I,J,fi,gi,range,forth,back,bounds)

# [proof->req~predicate-multiplicity~1]
def Laws.range_iso_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,bounds):
  Range.iso_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,bounds)

# [proof->req~predicate-multiplicity~1]
def Laws.range_iso_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,bounds):
  Range.iso_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,bounds)

# [proof->req~predicate-multiplicity~1]
def Laws.range_zero_unbounded(H,I,key):
  Range.zero_unbounded(H,I,key)

# [proof->req~predicate-multiplicity~1]
def Laws.range_exact_finite(n):
  Range.exact_finite(n)

# [proof->req~predicate-multiplicity~1]
def Laws.meaning_source_to_target_inverse(A,B,H,I,q,key,range,multiplicity):
  Meaning.source_to_target_inverse(A,B,H,I,q,key,range,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.meaning_source_of_target_inverse(A,B,H,I,q,key,range,multiplicity):
  Meaning.source_of_target_inverse(A,B,H,I,q,key,range,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.meaning_target_to_source_inverse(A,B,H,I,q,key,range,multiplicity):
  Meaning.target_to_source_inverse(A,B,H,I,q,key,range,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.meaning_target_of_source_inverse(A,B,H,I,q,key,range,multiplicity):
  Meaning.target_of_source_inverse(A,B,H,I,q,key,range,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-family-correspondence~1]
def Laws.fiber_lift_forward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels):
  FiberLift.forward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-family-correspondence~1]
def Laws.fiber_lift_backward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels):
  FiberLift.backward_vector(A,B,H,K,q,r,original,a,n,xs,ys,rels)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-family-correspondence~1]
def Laws.fiber_lift_lift(A,B,H,K,I,J,q,r,fi,gi,a,e):
  FiberLift.lift(A,B,H,K,I,J,q,r,fi,gi,a,e)

# [proof->req~predicate-multiplicity~1]
def Laws.transport_target_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity):
  Transport.target_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.transport_target_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity):
  Transport.target_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.transport_source_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity):
  Transport.source_forward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity)

# [proof->req~predicate-multiplicity~1]
def Laws.transport_source_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity):
  Transport.source_backward(A,B,H,K,I,J,q,r,fi,gi,range,first,second,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_values_to_keys(A,B,H,I,q,fi,a,set,x,y,same):
  Distinct.values_to_keys(A,B,H,I,q,fi,a,set,x,y,same)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_keys_to_values(A,B,H,I,q,fi,a,respect,x,y,same):
  Distinct.keys_to_values(A,B,H,I,q,fi,a,respect,x,y,same)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_iso(A,B,H,I,q,fi,a,respect,set):
  Distinct.iso(A,B,H,I,q,fi,a,respect,set)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_target_forward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity):
  Distinct.target_forward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_target_backward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity):
  Distinct.target_backward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_inverse_respect(A,B,H,I,q,fi,respect):
  Distinct.inverse_respect(A,B,H,I,q,fi,respect)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_inverse_set(A,B,H,I,q,fi,set):
  Distinct.inverse_set(A,B,H,I,q,fi,set)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_source_forward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity):
  Distinct.source_forward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-set-valuedness~1]
def Laws.distinct_source_backward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity):
  Distinct.source_backward(A,B,H,I,q,fi,range,respect1,set1,respect2,set2,multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~span-family-correspondence~1]
def Laws.constant_fiber_iso(B,H,I,target,key):
  ConstantFiber.iso(B,H,I,target,key)

# [proof->req~predicate-multiplicity~1]
def Laws.natural_lower(n):
  Natural.lower(n)

# [proof->req~predicate-multiplicity~1]
def Laws.natural_unbounded(n):
  Natural.unbounded(n)

# [proof->req~predicate-multiplicity~1]
def Laws.natural_no_finite(lo,hi,bounds):
  Natural.no_finite(lo,hi,bounds)

# [proof->req~predicate-multiplicity~1]
def Laws.obstruction_nat_no_finite(n,e):
  Obstruction.nat_no_finite(n,e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_parallel_valid(two):
  Fixture.parallel_valid(two)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_one_raw():
  Fixture.one_raw()

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_one_multiplicity():
  Fixture.one_multiplicity()

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_two_no_upper(e):
  Fixture.two_no_upper(e)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_two_no_raw(bounds):
  Fixture.two_no_raw(bounds)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_two_no_multiplicity(multiplicity):
  Fixture.two_no_multiplicity(multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_exact_finite(n):
  Fixture.exact_finite(n)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_reversal_target():
  Fixture.reversal_target()

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_reversal_no_source(multiplicity):
  Fixture.reversal_no_source(multiplicity)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_infinite_unbounded(lower):
  Fixture.infinite_unbounded(lower)

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-examples~1]
def Laws.fixture_infinite_no_finite(lower,upper,multiplicity):
  Fixture.infinite_no_finite(lower,upper,multiplicity)

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
