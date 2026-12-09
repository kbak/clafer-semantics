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

law checker_complete:
  for +y: Bool
  for value: Fixture.image(y)
  ({Candidate.check(y) == True{} : Bool})

law checker_sound:
  for +y: Bool
  for accepted: {Candidate.check(y) == True{} : Bool}
  (Fixture.image(y))

law image_image_span_forward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -q: Raw.Code<A,B,H>
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for -P: U -> Type
  for -y: U
  for image: Image.RelationalImage(U,P,Image.Relation(U,A,B,H,q,fa,fb),y)
  (Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>)

law image_image_span_backward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -q: Raw.Code<A,B,H>
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for -P: U -> Type
  for -y: U
  for image: Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>
  (Image.RelationalImage(U,P,Image.Relation(U,A,B,H,q,fa,fb),y))

law image_empty:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -q: Raw.Code<A,B,H>
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for -y: U
  for image: Image.NavigationImage<U,A,B,H,q,fa,fb,Image.EmptySet(U),y>
  (Empty)

law image_subset:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -q: Raw.Code<A,B,H>
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for -P: U -> Type
  for -y: U
  for image: Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>
  ((&b: B -> Ambient.Equal(B,U,U,fb,Fn.identity(U),b,y)))

law image_singleton_forward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for single: Unary.SingleValued(A,B,H,I,q,key)
  for respect: Key.Respect(A,B,H,I,q,key)
  for injective: Ambient.Injective(A,U,fa)
  for -x: U
  for -z: U
  for -y: U
  for known: Image.Traversal<U,A,B,H,q,fa,fb,x,z>
  for image: Image.NavigationImage<U,A,B,H,q,fa,fb,Image.Singleton(U,x),y>
  ({y == z : U})

law image_singleton_backward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +x: U
  for -z: U
  for -y: U
  for known: Image.Traversal<U,A,B,H,q,fa,fb,x,z>
  for same: {y == z : U}
  (Image.NavigationImage<U,A,B,H,q,fa,fb,Image.Singleton(U,x),y>)

law image_walk:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for valid: Raw.Valid(A,B,H,q)
  for left: Fn.Realizes(A,U,fa)
  for right: Fn.Realizes(B,U,fb)
  for +h: H
  (&x: U -> (&y: U -> Image.Traversal<U,A,B,H,q,fa,fb,x,y>))

law join_forward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +fc: Fn.Code<C,U>
  for injective: Ambient.Injective(B,U,fb)
  for -x: U
  for -z: U
  for joined: Image.RelationalJoin(U,Image.Relation(U,A,B,H,q,fa,fb),Image.Relation(U,B,C,K,r,fb,fc),x,z)
  (Image.Relation(U,A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),fa,fc,x,z))

law join_backward:
  for -U: Data
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +fc: Fn.Code<C,U>
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for ambient: Fn.Realizes(B,U,fb)
  for -x: U
  for -z: U
  for path: Image.Relation(U,A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),fa,fc,x,z)
  (Image.RelationalJoin(U,Image.Relation(U,A,B,H,q,fa,fb),Image.Relation(U,B,C,K,r,fb,fc),x,z))

law invariance_relation_forward:
  for -U: Data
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
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -x: U
  for -y: U
  for path: Image.Traversal<U,A,B,H,q,fa,fb,x,y>
  (Image.Traversal<U,A,B,K,r,fa,fb,x,y>)

law invariance_relation_backward:
  for -U: Data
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
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -x: U
  for -y: U
  for path: Image.Traversal<U,A,B,K,r,fa,fb,x,y>
  (Image.Traversal<U,A,B,H,q,fa,fb,x,y>)

law invariance_image_forward:
  for -U: Data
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
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -P: U -> Type
  for -y: U
  for image: Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>
  (Image.NavigationImage<U,A,B,K,r,fa,fb,P,y>)

law invariance_image_backward:
  for -U: Data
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
  for -fa: Fn.Code<A,U>
  for -fb: Fn.Code<B,U>
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for -P: U -> Type
  for -y: U
  for image: Image.NavigationImage<U,A,B,K,r,fa,fb,P,y>
  (Image.NavigationImage<U,A,B,H,q,fa,fb,P,y>)

law one_characterize:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for bounds: Range.InRange(H,I,key,One.range())
  (H & One.Single(H,I,key))

law one_to_inhabited:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for bounds: Range.InRange(H,I,key,One.range())
  (H)

law one_to_single:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for bounds: Range.InRange(H,I,key,One.range())
  (One.Single(H,I,key))

law one_of_inhabited_single:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for +h: H
  for single: One.Single(H,I,key)
  (Range.InRange(H,I,key,One.range()))

law onespan_to_total:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for one: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())
  (Unary.Total(A,B,H,q))

law onespan_to_single:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for one: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())
  (Unary.SingleValued(A,B,H,I,q,key))

law onespan_of_total_single:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for total: Unary.Total(A,B,H,q)
  for single: Unary.SingleValued(A,B,H,I,q,key)
  (Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range()))

law onespan_function_one:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  (Multiplicity.TargetMultiplicity(A,B,A,A,Function.span(A,B,f),Fn.identity(A),One.range()))

law unique_of_one:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for respect: Key.Respect(A,B,H,I,q,key)
  for one: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())
  (Unique.Meaning(A,B,H,q))

law unique_to_one:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for first: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for second: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for set: Unary.SetValued(A,B,H,I,q,key)
  for unique: Unique.Meaning(A,B,H,q)
  (Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range()))

law unique_to_total:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for unique: Unique.Meaning(A,B,H,q)
  (Unary.Total(A,B,H,q))

law singleton_of_path:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +x: U
  for +z: U
  for +path: Image.Traversal<U,A,B,H,q,fa,fb,x,z>
  for single: Unary.SingleValued(A,B,H,I,q,key)
  for respect: Key.Respect(A,B,H,I,q,key)
  for injective: Ambient.Injective(A,U,fa)
  (Singleton.SingletonImage<U,A,B,H,q,fa,fb,x>)

law singleton_one:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +a: A
  for +x: U
  for from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x)
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for ambient: Fn.Realizes(B,U,fb)
  for first: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())
  for second: Multiplicity.TargetMultiplicity(A,B,H,I,q,key,One.range())
  for respect: Key.Respect(A,B,H,I,q,key)
  for injective: Ambient.Injective(A,U,fa)
  (Singleton.SingletonImage<U,A,B,H,q,fa,fb,x>)

law singleton_function:
  for -U: Data
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +a: A
  for +x: U
  for from: Ambient.Equal(A,U,U,fa,Fn.identity(U),a,x)
  for live: Fn.Realizes(A,B,f)
  for ambient: Fn.Realizes(B,U,fb)
  for injective: Ambient.Injective(A,U,fa)
  (Singleton.SingletonImage<U,A,B,A,Function.span(A,B,f),fa,fb,x>)

law compositefiber_projected:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for -a: A
  for +x: Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>
  ({Key.first(A,B,C,H,K,q,r,Family.index(A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a,x)) == Family.index(A,B,H,q,a,CompositeFiber.project(A,B,C,H,K,q,r,a,x)) : H})

law compositefiber_lift:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +a: A
  for respect: Key.Respect(A,B,H,I,q,fi)
  for functional: CompositeFiber.Functional<A,B,C,H,K,J,q,r,gi>
  (BatchedIso.Iso<Unit,Unit,Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>,Family.Fiber<A,B,H,q,a>,Pair.LinkPair<I,J>,I,Embedding.point(Family.Fiber<A,C,Key.Pullback<A,B,C,H,K,q,r>,Key.composition(A,B,C,H,K,q,r),a>),Embedding.point(Family.Fiber<A,B,H,q,a>),Fiber.key(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),a),Fiber.key(A,B,H,I,q,fi,a)>)

law compositefiber_multiplicity_forward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for first: CompositeFiber.Functional<A,B,C,H,K,J,q,r,gi>
  for second: CompositeFiber.Functional<A,B,C,H,K,J,q,r,gi>
  for bounds: Multiplicity.TargetMultiplicity(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),range)
  (Multiplicity.TargetMultiplicity(A,B,H,I,q,fi,range))

law compositefiber_multiplicity_backward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for +range: Vocabulary.Range
  for respect1: Key.Respect(A,B,H,I,q,fi)
  for respect2: Key.Respect(A,B,H,I,q,fi)
  for first: CompositeFiber.Functional<A,B,C,H,K,J,q,r,gi>
  for second: CompositeFiber.Functional<A,B,C,H,K,J,q,r,gi>
  for bounds: Multiplicity.TargetMultiplicity(A,B,H,I,q,fi,range)
  (Multiplicity.TargetMultiplicity(A,C,Key.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Key.composition(A,B,C,H,K,q,r),Key.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),range))

law finiteorder_compare:
  for +m: Nat
  for +n: Nat
  (FiniteOrder.Order<m,n>)

law finiteorder_widen_value:
  for +m: Nat
  for +n: Nat
  for +proof: FiniteOrder.LE(m,n)
  for +i: Index.At(m)
  ({Index.value(n,FiniteOrder.widen(m,n,proof,i)) == Index.value(m,i) : Nat})

law finiteembedding_of_le:
  for +m: Nat
  for +n: Nat
  for +proof: FiniteOrder.LE(m,n)
  (Embedding.Embedding<Index.At(m),Index.At(n),Index.At(m),Index.At(n),Fn.identity(Index.At(m)),Fn.identity(Index.At(n))>)

law finiteembedding_to_le:
  for +m: Nat
  for +n: Nat
  for e: Embedding.Embedding<Index.At(m),Index.At(n),Index.At(m),Index.At(n),Fn.identity(Index.At(m)),Fn.identity(Index.At(n))>
  (FiniteOrder.LE(m,n))

law finiteembedding_no_successor:
  for +n: Nat
  for e: Embedding.Embedding<Index.At(1n+n),Index.At(n),Index.At(1n+n),Index.At(n),Fn.identity(Index.At(1n+n)),Fn.identity(Index.At(n))>
  (Empty)

law finitecount_index_forward:
  for +n: Nat
  for +range: Vocabulary.Range
  for bounds: Range.InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),range)
  (FiniteCount.CountInRange(range,n))

law finitecount_index_backward:
  for +n: Nat
  for +range: Vocabulary.Range
  for bounds: FiniteCount.CountInRange(range,n)
  (Range.InRange(Index.At(n),Index.At(n),Fn.identity(Index.At(n)),range))

law finitecount_forward:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for +n: Nat
  for +range: Vocabulary.Range
  for first: FiniteCount.Presentation(H,I,key,n)
  for second: FiniteCount.Presentation(H,I,key,n)
  for bounds: Range.InRange(H,I,key,range)
  (FiniteCount.CountInRange(range,n))

law finitecount_backward:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for +n: Nat
  for +range: Vocabulary.Range
  for first: FiniteCount.Presentation(H,I,key,n)
  for second: FiniteCount.Presentation(H,I,key,n)
  for bounds: FiniteCount.CountInRange(range,n)
  (Range.InRange(H,I,key,range))

law finitecount_fiber_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for -a: A
  for +n: Nat
  for +range: Vocabulary.Range
  for first: FiniteCount.Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n)
  for second: FiniteCount.Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n)
  for bounds: Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),range)
  (FiniteCount.CountInRange(range,n))

law finitecount_fiber_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for -a: A
  for +n: Nat
  for +range: Vocabulary.Range
  for first: FiniteCount.Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n)
  for second: FiniteCount.Presentation(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),n)
  for bounds: FiniteCount.CountInRange(range,n)
  (Range.InRange(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),range))

law finitecount_zero_unbounded:
  for +n: Nat
  (FiniteCount.CountInRange(Vocabulary.Range{0n,Vocabulary.Unbounded{}},n))

law finitecount_exact:
  for +n: Nat
  (FiniteCount.CountInRange(Vocabulary.Range{n,Vocabulary.Finite{n}},n))

law finitefixture_singleton:
  for -H: Data
  for +chosen: H
  (FiniteCount.Presentation(H,Unit,FiniteFixture.constant(H),1n))

law finitefixture_fiber_presentation:
  (FiniteCount.Presentation(Family.Fiber<Nat,Nat,Bool,FiniteFixture.raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,FiniteFixture.raw(),FiniteFixture.key(),0n),1n))

law finitefixture_fiber_exact:
  (Range.InRange(Family.Fiber<Nat,Nat,Bool,FiniteFixture.raw(),0n>,Unit,Fiber.key(Nat,Nat,Bool,Unit,FiniteFixture.raw(),FiniteFixture.key(),0n),Vocabulary.Range{1n,Vocabulary.Finite{1n}}))

law finitefixture_fiber_count:
  (FiniteCount.CountInRange(Vocabulary.Range{1n,Vocabulary.Finite{1n}},1n))

law finitefixture_infinite_supports:
  (Range.InRange(Nat,Unit,FiniteFixture.constant(Nat),Vocabulary.Range{1n,Vocabulary.Finite{1n}}))

law finitefixture_empty:
  (Range.InRange(Index.At(0n),Index.At(0n),Fn.identity(Index.At(0n)),Vocabulary.Range{0n,Vocabulary.Finite{0n}}))

law finitefixture_finite:
  (Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{2n,Vocabulary.Finite{9n}}))

law finitefixture_unbounded:
  (Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{4n,Vocabulary.Unbounded{}}))

law finitefixture_lower_rejected:
  for bounds: Range.InRange(Index.At(4n),Index.At(4n),Fn.identity(Index.At(4n)),Vocabulary.Range{5n,Vocabulary.Unbounded{}})
  (Empty)

law finitefixture_upper_rejected:
  for bounds: Range.InRange(Index.At(5n),Index.At(5n),Fn.identity(Index.At(5n)),Vocabulary.Range{0n,Vocabulary.Finite{2n}})
  (Empty)

law compositefixture_functional:
  (CompositeFiber.Functional<Unit,Unit,Unit,Index.At(2n),Unit,Unit,CompositeFixture.q(),CompositeFixture.r(),Fn.identity(Unit)>)

law compositefixture_exact_two:
  (Multiplicity.TargetMultiplicity(Unit,Unit,CompositeFixture.Head(),Pair.LinkPair<Index.At(2n),Unit>,CompositeFixture.composed(),Key.pullback_key(Unit,Unit,Unit,Index.At(2n),Unit,Index.At(2n),Unit,CompositeFixture.q(),CompositeFixture.r(),Fn.identity(Index.At(2n)),Fn.identity(Unit)),Vocabulary.Range{2n,Vocabulary.Finite{2n}}))

law compositefixture_first_action:
  for +h: Index.At(2n)
  ({Family.index(Unit,Unit,Index.At(2n),CompositeFixture.q(),Unit{},CompositeFiber.project(Unit,Unit,Unit,Index.At(2n),Unit,CompositeFixture.q(),CompositeFixture.r(),Unit{},Family.Fiber{Key.Pullback{h,Unit{},{==}},{==}})) == h : Index.At(2n)})

law compositefixture_joined:
  for +h: Index.At(2n)
  for +k: Bool
  (Image.Relation(Bool,Unit,Bool,Key.Pullback<Unit,Unit,Bool,Index.At(2n),Bool,CompositeFixture.q(),CompositeFixture.branching_right()>,Key.composition(Unit,Unit,Bool,Index.At(2n),Bool,CompositeFixture.q(),CompositeFixture.branching_right()),CompositeFixture.embed(),Fn.identity(Bool),False{},True{}))

law compositefixture_joined_first:
  for +h: Index.At(2n)
  for +k: Bool
  ({Key.first(Unit,Unit,Bool,Index.At(2n),Bool,CompositeFixture.q(),CompositeFixture.branching_right(),CompositeFixture.joined_support(h,k)) == h : Index.At(2n)})

law compositefixture_joined_second:
  for +h: Index.At(2n)
  for +k: Bool
  ({Key.second(Unit,Unit,Bool,Index.At(2n),Bool,CompositeFixture.q(),CompositeFixture.branching_right(),CompositeFixture.joined_support(h,k)) == k : Bool})

law fixture_repeated:
  for +link: Bool
  (Fixture.image(True{}))

law fixture_image_target:
  for -y: Bool
  for value: Fixture.image(y)
  ({True{} == y : Bool})

law fixture_parallel_not_single:
  for single: Unary.SingleValued(Unit,Bool,Bool,Bool,Fixture.parallel(),Fn.identity(Bool))
  (Empty)

law fixture_parallel_not_one:
  for one: Multiplicity.TargetMultiplicity(Unit,Bool,Bool,Bool,Fixture.parallel(),Fn.identity(Bool),One.range())
  (Empty)

law fixture_unique_values:
  (Unique.Meaning(Unit,Bool,Bool,Fixture.parallel()))

law fixture_branching_image:
  for +b: Bool
  (Image.NavigationImage<Bool,Unit,Bool,Bool,Fixture.branching(),Fixture.source(),Fn.identity(Bool),Image.Singleton(Bool,False{}),b>)

law fixture_branching_not_singleton:
  for claim: @+y: Bool -> Image.NavigationImage<Bool,Unit,Bool,Bool,Fixture.branching(),Fixture.source(),Fn.identity(Bool),Image.Singleton(Bool,False{}),y> -> {y == False{} : Bool}
  (Empty)

law fixture_empty_not_singleton:
  for value: Singleton.SingletonImage<Bool,Unit,Bool,Empty,Fixture.empty_span(),Fixture.source(),Fn.identity(Bool),False{}>
  (Empty)

law fixture_nat_function:
  (Singleton.SingletonImage<Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{Fixture.plus_five}),Fn.identity(Nat),Fn.identity(Nat),7n>)

law fixture_nat_one:
  (Singleton.SingletonImage<Nat,Nat,Nat,Nat,Function.span(Nat,Nat,Fn.Code{Fixture.plus_five}),Fn.identity(Nat),Fn.identity(Nat),7n>)

law inclusionnormalization_valid:
  for -U: Data
  for -A: Data
  for -B: Data
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  (Raw.Valid(A,B,InclusionNormalization.Link<U,A,B,fa,fb>,InclusionNormalization.span(U,A,B,fa,fb)))

law inclusionnormalization_link_key:
  for -U: Data
  for -A: Data
  for -B: Data
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for +x: InclusionNormalization.Link<U,A,B,fa,fb>
  for +y: InclusionNormalization.Link<U,A,B,fa,fb>
  for es: {InclusionNormalization.source(U,A,B,fa,fb,x) == InclusionNormalization.source(U,A,B,fa,fb,y) : A}
  for et: {InclusionNormalization.target(U,A,B,fa,fb,x) == InclusionNormalization.target(U,A,B,fa,fb,y) : B}
  (Key.Same(InclusionNormalization.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,InclusionNormalization.key(U,A,B,fa,fb),x,y))

law inclusionnormalization_of_subset:
  for -U: Data
  for -A: Data
  for -B: Data
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for injective: Ambient.Injective(B,U,fb)
  for subset: Inclusion.Subset(U,A,B,fa,fb)
  (Inclusion.Inclusion(U,A,B,InclusionNormalization.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,InclusionNormalization.span(U,A,B,fa,fb),InclusionNormalization.key(U,A,B,fa,fb),fa,fb))

law inclusionnormalization_to_subset:
  for -U: Data
  for -A: Data
  for -B: Data
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for inclusion: Inclusion.Inclusion(U,A,B,InclusionNormalization.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,InclusionNormalization.span(U,A,B,fa,fb),InclusionNormalization.key(U,A,B,fa,fb),fa,fb)
  (Inclusion.Subset(U,A,B,fa,fb))

law inclusionnormalization_normalize:
  for -U: Data
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for +fa: Fn.Code<A,U>
  for +fb: Fn.Code<B,U>
  for inputs: InclusionNormalization.Inputs<U,A,B,H,I,q,fi,fa,fb>
  (Iso.Iso<A,B,H,InclusionNormalization.Link<U,A,B,fa,fb>,I,Pair.LinkPair<A,B>,q,InclusionNormalization.span(U,A,B,fa,fb),fi,InclusionNormalization.key(U,A,B,fa,fb)>)

law pairkey_bag_of_shared:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for -a: A
  for -a2: A
  for +b: B
  for inputs: PairKey.Inputs<A,B,H,I,q,key>
  for +left: PairKey.Point<A,B,H,q,a,b>
  for +right: PairKey.Point<A,B,H,q,a2,b>
  (PairKey.BagAt(A,B,H,I,q,key,a,a2))

law pairkey_to_criterion:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for qinputs: PairKey.Inputs<A,B,H,I,q,fi>
  for rinputs: PairKey.Inputs<A,C,K,J,r,gi>
  for key: PairKey.PairKey(A,B,C,H,K,I,J,q,r,fi,gi)
  (PairKey.Criterion(A,B,C,H,K,q,r))

law pairkey_shared:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for +a: A
  for -a2: A
  for total: Unary.Total(A,B,H,q)
  for target: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for bag: PairKey.BagAt(A,B,H,I,q,key,a,a2)
  (PairKey.Shared<A,B,H,q,a,a2>)

law pairkey_of_criterion:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for qt: Unary.Total(A,B,H,q)
  for rt: Unary.Total(A,C,K,r)
  for qtarget: Fn.Realizes(H,B,Raw.target(A,B,H,q))
  for rtarget: Fn.Realizes(K,C,Raw.target(A,C,K,r))
  for criterion: PairKey.Criterion(A,B,C,H,K,q,r)
  (PairKey.PairKey(A,B,C,H,K,I,J,q,r,fi,gi))

law pairkey_indexed_bags:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for -a: A
  for -a2: A
  for bags: PairKey.Bags(A,B,C,H,K,I,J,q,r,fi,gi,a,a2)
  (Meaning.AllBags(Bool,A,PairKey.Choice(B,C),PairKey.Choice(H,K),PairKey.Choice(I,J),PairKey.members(A,B,C,H,K,I,J,q,r,fi,gi),a,a2))

law pairkey_from_family_key:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,C,K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for key: Meaning.KeyLaw(Bool,A,PairKey.Choice(B,C),PairKey.Choice(H,K),PairKey.Choice(I,J),PairKey.members(A,B,C,H,K,I,J,q,r,fi,gi))
  (PairKey.PairKey(A,B,C,H,K,I,J,q,r,fi,gi))

law normalizationfixture_normalized:
  (Iso.Iso<Nat,Nat,Nat,NormalizationFixture.Link(),Nat,Pair.LinkPair<Nat,Nat>,NormalizationFixture.identity(),NormalizationFixture.normalized_span(),Fn.identity(Nat),NormalizationFixture.normalized_key()>)

law normalizationfixture_source_action:
  for +n: Nat
  (&link: NormalizationFixture.Link() -> {InclusionNormalization.source(Nat,Nat,Nat,Fn.identity(Nat),Fn.identity(Nat),link) == n : Nat})

law normalizationfixture_pair_key:
  (PairKey.PairKey(Nat,Nat,Unit,Nat,Nat,Nat,Nat,NormalizationFixture.identity(),NormalizationFixture.unit_span(),Fn.identity(Nat),Fn.identity(Nat)))

law normalizationfixture_pair_criterion:
  (PairKey.Criterion(Nat,Nat,Unit,Nat,Nat,NormalizationFixture.identity(),NormalizationFixture.unit_span()))

law normalizationfixture_constants_rejected:
  for key: PairKey.PairKey(Nat,Unit,Unit,Nat,Nat,Nat,Nat,NormalizationFixture.unit_span(),NormalizationFixture.unit_span(),Fn.identity(Nat),Fn.identity(Nat))
  (Empty)

law normalizationfixture_literal_relation:
  (Inclusion.Inclusion(Nat,Nat,Nat,NormalizationFixture.Link(),Pair.LinkPair<Nat,Nat>,NormalizationFixture.normalized_span(),NormalizationFixture.normalized_key(),Fn.identity(Nat),Fn.identity(Nat)))

law observations:
  ({Fixture.main() == [1n,0n,12n,1n,3n,3n,0n] : List<&2,Nat>})
