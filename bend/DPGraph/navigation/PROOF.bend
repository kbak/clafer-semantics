import Base
import ../admitted/Pair.bend as Pair
import ../admitted/Span.bend as Ends
import ../bagkeys/Bag.bend as Bag
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Lift.bend as Lift
import ../bagkeys/Meaning.bend as Meaning
import ../bagkeys/Members.bend as Members
import ../family/Family.bend as Family
import ../functionalkeys/Function.bend as Function
import ../functionalkeys/Selection.bend as Selection
import ../inclusion/Ambient.bend as Ambient
import ../inclusion/Inclusion.bend as Inclusion
import ../isomorphism/Iso.bend as Iso
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/BatchedIso.bend as BatchedIso
import ../multiplicity/Embedding.bend as Embedding
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Fixture.bend as BoundsFixture
import ../multiplicity/Meaning.bend as Multiplicity
import ../multiplicity/Range.bend as Range
import ../predicates/Unary.bend as Unary
import ../semantic/Fixture.bend as Logic
import ../semantic/Function.bend as Fn
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../span/Span.bend as Raw
import ../support/Core.bend as Key
import ./Candidate.bend as Candidate
import ./CompositeFiber.bend as CompositeFiber
import ./CompositeFixture.bend as CompositeFixture
import ./FiniteCount.bend as FiniteCount
import ./FiniteEmbedding.bend as FiniteEmbedding
import ./FiniteFixture.bend as FiniteFixture
import ./FiniteOrder.bend as FiniteOrder
import ./Fixture.bend as Fixture
import ./Image.bend as Image
import ./InclusionNormalization.bend as InclusionNormalization
import ./Invariance.bend as Invariance
import ./Join.bend as Join
import ./NormalizationFixture.bend as NormalizationFixture
import ./One.bend as One
import ./OneSpan.bend as OneSpan
import ./PairKey.bend as PairKey
import ./Singleton.bend as Singleton
import ./Unique.bend as Unique
import ./LAWS.bend as Laws

# [proof->req~reusable-span-laws~1]
def Laws.checker_complete(y,value):
  match y:
    case False{}:
      Logic.absurd({Candidate.check(False{}) == True{} : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},Fixture.image_target(False{},value))))
    case True{}:
      {==}

# [proof->req~reusable-span-laws~1]
def Laws.checker_sound(y,accepted):
  match y:
    case False{}:
      Logic.absurd(Fixture.image(False{}),Logic.false_true(accepted))
    case True{}:
      Fixture.repeated(False{})

# [proof->req~reusable-span-laws~1]
def Laws.image_image_span_forward(U,A,B,H,q,fa,fb,P,y,image):
  Image.image_span_forward(U,A,B,H,q,fa,fb,P,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.image_image_span_backward(U,A,B,H,q,fa,fb,P,y,image):
  Image.image_span_backward(U,A,B,H,q,fa,fb,P,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.image_empty(U,A,B,H,q,fa,fb,y,image):
  Image.empty(U,A,B,H,q,fa,fb,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.image_subset(U,A,B,H,q,fa,fb,P,y,image):
  Image.subset(U,A,B,H,q,fa,fb,P,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.image_singleton_forward(U,A,B,H,I,q,key,fa,fb,single,respect,injective,x,z,y,known,image):
  Image.singleton_forward(U,A,B,H,I,q,key,fa,fb,single,respect,injective,x,z,y,known,image)

# [proof->req~reusable-span-laws~1]
def Laws.image_singleton_backward(U,A,B,H,q,fa,fb,x,z,y,known,same):
  Image.singleton_backward(U,A,B,H,q,fa,fb,x,z,y,known,same)

# [proof->req~reusable-span-laws~1]
def Laws.image_walk(U,A,B,H,q,fa,fb,valid,left,right,h):
  Image.walk(U,A,B,H,q,fa,fb,valid,left,right,h)

# [proof->req~reusable-span-laws~1]
def Laws.join_forward(U,A,B,C,H,K,q,r,fa,fb,fc,injective,x,z,joined):
  Join.forward(U,A,B,C,H,K,q,r,fa,fb,fc,injective,x,z,joined)

# [proof->req~reusable-span-laws~1]
def Laws.join_backward(U,A,B,C,H,K,q,r,fa,fb,fc,target,ambient,x,z,path):
  Join.backward(U,A,B,C,H,K,q,r,fa,fb,fc,target,ambient,x,z,path)

# [proof->req~reusable-span-laws~1]
def Laws.invariance_relation_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,x,y,path):
  Invariance.relation_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,x,y,path)

# [proof->req~reusable-span-laws~1]
def Laws.invariance_relation_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,x,y,path):
  Invariance.relation_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,x,y,path)

# [proof->req~reusable-span-laws~1]
def Laws.invariance_image_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,P,y,image):
  Invariance.image_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,P,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.invariance_image_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,P,y,image):
  Invariance.image_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,P,y,image)

# [proof->req~reusable-span-laws~1]
def Laws.one_characterize(H,I,key,bounds):
  One.characterize(H,I,key,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.one_to_inhabited(H,I,key,bounds):
  One.to_inhabited(H,I,key,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.one_to_single(H,I,key,bounds):
  One.to_single(H,I,key,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.one_of_inhabited_single(H,I,key,h,single):
  One.of_inhabited_single(H,I,key,h,single)

# [proof->req~reusable-span-laws~1]
def Laws.onespan_to_total(A,B,H,I,q,key,one):
  OneSpan.to_total(A,B,H,I,q,key,one)

# [proof->req~reusable-span-laws~1]
def Laws.onespan_to_single(A,B,H,I,q,key,source,one):
  OneSpan.to_single(A,B,H,I,q,key,source,one)

# [proof->req~reusable-span-laws~1]
def Laws.onespan_of_total_single(A,B,H,I,q,key,total,single):
  OneSpan.of_total_single(A,B,H,I,q,key,total,single)

# [proof->req~reusable-span-laws~1]
def Laws.onespan_function_one(A,B,f):
  OneSpan.function_one(A,B,f)

# [proof->req~reusable-span-laws~1]
def Laws.unique_of_one(A,B,H,I,q,key,target,respect,one):
  Unique.of_one(A,B,H,I,q,key,target,respect,one)

# [proof->req~reusable-span-laws~1]
def Laws.unique_to_one(A,B,H,I,q,key,first,second,set,unique):
  Unique.to_one(A,B,H,I,q,key,first,second,set,unique)

# [proof->req~reusable-span-laws~1]
def Laws.unique_to_total(A,B,H,q,unique):
  Unique.to_total(A,B,H,q,unique)

# [proof->req~reusable-span-laws~1]
def Laws.singleton_of_path(U,A,B,H,I,q,key,fa,fb,x,z,path,single,respect,injective):
  Singleton.of_path(U,A,B,H,I,q,key,fa,fb,x,z,path,single,respect,injective)

# [proof->req~reusable-span-laws~1]
def Laws.singleton_one(U,A,B,H,I,q,key,fa,fb,a,x,from,source,target,ambient,first,second,respect,injective):
  Singleton.one(U,A,B,H,I,q,key,fa,fb,a,x,from,source,target,ambient,first,second,respect,injective)

# [proof->req~reusable-span-laws~1]
def Laws.singleton_function(U,A,B,f,fa,fb,a,x,from,live,ambient,injective):
  Singleton.function(U,A,B,f,fa,fb,a,x,from,live,ambient,injective)

# [proof->req~reusable-span-laws~1]
def Laws.compositefiber_projected(A,B,C,H,K,q,r,a,x):
  CompositeFiber.projected(A,B,C,H,K,q,r,a,x)

# [proof->req~reusable-span-laws~1]
def Laws.compositefiber_lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect,functional):
  CompositeFiber.lift(A,B,C,H,K,I,J,q,r,fi,gi,a,respect,functional)

# [proof->req~reusable-span-laws~1]
def Laws.compositefiber_multiplicity_forward(A,B,C,H,K,I,J,q,r,fi,gi,range,respect1,respect2,first,second,bounds):
  CompositeFiber.multiplicity_forward(A,B,C,H,K,I,J,q,r,fi,gi,range,respect1,respect2,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.compositefiber_multiplicity_backward(A,B,C,H,K,I,J,q,r,fi,gi,range,respect1,respect2,first,second,bounds):
  CompositeFiber.multiplicity_backward(A,B,C,H,K,I,J,q,r,fi,gi,range,respect1,respect2,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finiteorder_compare(m,n):
  FiniteOrder.compare(m,n)

# [proof->req~reusable-span-laws~1]
def Laws.finiteorder_widen_value(m,n,proof,i):
  FiniteOrder.widen_value(m,n,proof,i)

# [proof->req~reusable-span-laws~1]
def Laws.finiteembedding_of_le(m,n,proof):
  FiniteEmbedding.of_le(m,n,proof)

# [proof->req~reusable-span-laws~1]
def Laws.finiteembedding_to_le(m,n,e):
  FiniteEmbedding.to_le(m,n,e)

# [proof->req~reusable-span-laws~1]
def Laws.finiteembedding_no_successor(n,e):
  FiniteEmbedding.no_successor(n,e)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_index_forward(n,range,bounds):
  FiniteCount.index_forward(n,range,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_index_backward(n,range,bounds):
  FiniteCount.index_backward(n,range,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_forward(H,I,key,n,range,first,second,bounds):
  FiniteCount.forward(H,I,key,n,range,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_backward(H,I,key,n,range,first,second,bounds):
  FiniteCount.backward(H,I,key,n,range,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_fiber_forward(A,B,H,I,q,key,a,n,range,first,second,bounds):
  FiniteCount.fiber_forward(A,B,H,I,q,key,a,n,range,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_fiber_backward(A,B,H,I,q,key,a,n,range,first,second,bounds):
  FiniteCount.fiber_backward(A,B,H,I,q,key,a,n,range,first,second,bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_zero_unbounded(n):
  FiniteCount.zero_unbounded(n)

# [proof->req~reusable-span-laws~1]
def Laws.finitecount_exact(n):
  FiniteCount.exact(n)

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_singleton(H,chosen):
  FiniteFixture.singleton(H,chosen)

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_fiber_presentation():
  FiniteFixture.fiber_presentation()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_fiber_exact():
  FiniteFixture.fiber_exact()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_fiber_count():
  FiniteFixture.fiber_count()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_infinite_supports():
  FiniteFixture.infinite_supports()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_empty():
  FiniteFixture.empty()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_finite():
  FiniteFixture.finite()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_unbounded():
  FiniteFixture.unbounded()

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_lower_rejected(bounds):
  FiniteFixture.lower_rejected(bounds)

# [proof->req~reusable-span-laws~1]
def Laws.finitefixture_upper_rejected(bounds):
  FiniteFixture.upper_rejected(bounds)

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_functional():
  CompositeFixture.functional()

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_exact_two():
  CompositeFixture.exact_two()

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_first_action(h):
  CompositeFixture.first_action(h)

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_joined(h,k):
  CompositeFixture.joined(h,k)

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_joined_first(h,k):
  CompositeFixture.joined_first(h,k)

# [proof->req~reusable-span-laws~1]
def Laws.compositefixture_joined_second(h,k):
  CompositeFixture.joined_second(h,k)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_repeated(link):
  Fixture.repeated(link)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_image_target(y,value):
  Fixture.image_target(y,value)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_parallel_not_single(single):
  Fixture.parallel_not_single(single)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_parallel_not_one(one):
  Fixture.parallel_not_one(one)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_unique_values():
  Fixture.unique_values()

# [proof->req~reusable-span-laws~1]
def Laws.fixture_branching_image(b):
  Fixture.branching_image(b)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_branching_not_singleton(claim):
  Fixture.branching_not_singleton(claim)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_empty_not_singleton(value):
  Fixture.empty_not_singleton(value)

# [proof->req~reusable-span-laws~1]
def Laws.fixture_nat_function():
  Fixture.nat_function()

# [proof->req~reusable-span-laws~1]
def Laws.fixture_nat_one():
  Fixture.nat_one()

# [proof->req~reusable-span-laws~1]
def Laws.inclusionnormalization_valid(U,A,B,fa,fb):
  InclusionNormalization.valid(U,A,B,fa,fb)

# [proof->req~reusable-span-laws~1]
def Laws.inclusionnormalization_link_key(U,A,B,fa,fb,x,y,es,et):
  InclusionNormalization.link_key(U,A,B,fa,fb,x,y,es,et)

# [proof->req~reusable-span-laws~1]
def Laws.inclusionnormalization_of_subset(U,A,B,fa,fb,injective,subset):
  InclusionNormalization.of_subset(U,A,B,fa,fb,injective,subset)

# [proof->req~reusable-span-laws~1]
def Laws.inclusionnormalization_to_subset(U,A,B,fa,fb,inclusion):
  InclusionNormalization.to_subset(U,A,B,fa,fb,inclusion)

# [proof->req~reusable-span-laws~1]
def Laws.inclusionnormalization_normalize(U,A,B,H,I,q,fi,fa,fb,inputs):
  InclusionNormalization.normalize(U,A,B,H,I,q,fi,fa,fb,inputs)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_bag_of_shared(A,B,H,I,q,key,a,a2,b,inputs,left,right):
  PairKey.bag_of_shared(A,B,H,I,q,key,a,a2,b,inputs,left,right)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_to_criterion(A,B,C,H,K,I,J,q,r,fi,gi,qinputs,rinputs,key):
  PairKey.to_criterion(A,B,C,H,K,I,J,q,r,fi,gi,qinputs,rinputs,key)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_shared(A,B,H,I,q,key,a,a2,total,target,bag):
  PairKey.shared(A,B,H,I,q,key,a,a2,total,target,bag)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_of_criterion(A,B,C,H,K,I,J,q,r,fi,gi,qt,rt,qtarget,rtarget,criterion):
  PairKey.of_criterion(A,B,C,H,K,I,J,q,r,fi,gi,qt,rt,qtarget,rtarget,criterion)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_indexed_bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2,bags):
  PairKey.indexed_bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2,bags)

# [proof->req~reusable-span-laws~1]
def Laws.pairkey_from_family_key(A,B,C,H,K,I,J,q,r,fi,gi,key):
  PairKey.from_family_key(A,B,C,H,K,I,J,q,r,fi,gi,key)

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_normalized():
  NormalizationFixture.normalized()

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_source_action(n):
  NormalizationFixture.source_action(n)

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_pair_key():
  NormalizationFixture.pair_key()

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_pair_criterion():
  NormalizationFixture.pair_criterion()

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_constants_rejected(key):
  NormalizationFixture.constants_rejected(key)

# [proof->req~reusable-span-laws~1]
def Laws.normalizationfixture_literal_relation():
  NormalizationFixture.literal_relation()

# [proof->req~reusable-span-laws~1]
def Laws.observations():
  {==}
