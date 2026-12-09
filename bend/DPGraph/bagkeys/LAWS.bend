import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../predicates/TwoSupport.bend as Two
import ../signature/Index.bend as Index
import ./Fiber.bend as Fiber
import ./Lift.bend as Lift
import ./Bag.bend as Bag
import ./Members.bend as Members
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport
import ./Fixture.bend as Fixture

law fiber_same_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for -q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for -x: Family.Fiber<A,B,H,q,a>
  for -y: Family.Fiber<A,B,H,q,a>
  for same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y)
  Key.Same(H,I,fi,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y))

law fiber_same_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for -q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for -x: Family.Fiber<A,B,H,q,a>
  for -y: Family.Fiber<A,B,H,q,a>
  for same: Key.Same(H,I,fi,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y))
  Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,y)

law fiber_valid:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  for validity: Key.Valid(A,B,H,I,q,fi)
  Key.Valid(Unit,B,Family.Fiber<A,B,H,q,a>,I,Fiber.span(A,B,H,q,a),Fiber.key(A,B,H,I,q,fi,a))

law lift_unrel:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -original: Iso.Code<H,K>
  for -a: A
  for -x: Family.Fiber<A,B,H,q,a>
  for -y: Family.Fiber<A,B,K,r,a>
  for rel: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x,y>
  Iso.Rel<A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y)>

law lift_forward_at:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +original: Iso.Code<H,K>
  for -a: A
  for +x: Family.Fiber<A,B,H,q,a>
  for +y: K
  for +rel: Iso.Rel<A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),y>
  Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x)

law lift_backward_at:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<A,B,K>
  for +original: Iso.Code<H,K>
  for -a: A
  for +x: H
  for +y: Family.Fiber<A,B,K,r,a>
  for +rel: Iso.Rel<A,B,H,K,q,r,original,x,Family.index(A,B,K,r,a,y)>
  Iso.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),y)

law lift_out:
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
  for +original: Iso.Code<H,K>
  for -a: A
  for preserves: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,original)
  for +x: Family.Fiber<A,B,H,q,a>
  for +x2: Family.Fiber<A,B,H,q,a>
  for +y: Family.Fiber<A,B,K,r,a>
  for +y2: Family.Fiber<A,B,K,r,a>
  for same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,x2)
  for first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x,y>
  for second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x2,y2>
  Key.Same(Family.Fiber<A,B,K,r,a>,J,Fiber.key(A,B,K,J,r,gi,a),y,y2)

law lift_into:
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
  for +original: Iso.Code<H,K>
  for -a: A
  for reflects: Iso.Into(A,B,H,K,I,J,q,r,fi,gi,original)
  for +x: Family.Fiber<A,B,H,q,a>
  for +x2: Family.Fiber<A,B,H,q,a>
  for +y: Family.Fiber<A,B,K,r,a>
  for +y2: Family.Fiber<A,B,K,r,a>
  for same: Key.Same(Family.Fiber<A,B,K,r,a>,J,Fiber.key(A,B,K,J,r,gi,a),y,y2)
  for first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x,y>
  for second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x2,y2>
  Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,x2)

law lift_lift:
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
  for e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  Iso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,a)>

law lift_target_action:
  for -A: Data
  for -B: Data
  for -H: Data
  for -K: Data
  for -q: Raw.Code<A,B,H>
  for -r: Raw.Code<A,B,K>
  for -original: Iso.Code<H,K>
  for -a: A
  for -x: Family.Fiber<A,B,H,q,a>
  for -y: Family.Fiber<A,B,K,r,a>
  for rel: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Lift.relation(A,B,H,K,q,r,original,a),x,y>
  Ends.EqAt(H,K,B,Raw.target(A,B,H,q),Raw.target(A,B,K,r),Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y))

law bag_refl:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +fi: Fn.Code<H,I>
  for -a: A
  Bag.BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,a)

law bag_symm:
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
  for -b: A
  for e: Bag.BagEquiv(A,B,H,K,I,J,q,r,fi,gi,a,b)
  Bag.BagEquiv(A,B,K,H,J,I,r,q,gi,fi,b,a)

law bag_trans:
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
  for -a: A
  for -b: A
  for -c: A
  for e: Bag.BagEquiv(A,B,H,K,I,J,q,r,fi,gi,a,b)
  for f: Bag.BagEquiv(A,B,K,M,J,N,r,s,gi,hi,b,c)
  Bag.BagEquiv(A,B,H,M,I,N,q,s,fi,hi,a,c)

law bag_forward:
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
  for -b: A
  for first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for e: Bag.BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,b)
  Bag.BagEquiv(A,B,K,K,J,J,r,r,gi,gi,a,b)

law bag_backward:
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
  for -b: A
  for first: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for second: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>
  for e: Bag.BagEquiv(A,B,K,K,J,J,r,r,gi,gi,a,b)
  Bag.BagEquiv(A,B,H,H,I,I,q,q,fi,fi,a,b)

law meaning_zero_to_subsingleton:
  for -A: Data
  for -B: Index.At(0n) -> Data
  for -H: Index.At(0n) -> Data
  for -I: Index.At(0n) -> Data
  for +family: Members.Code<Index.At(0n),A,B,H,I>
  for key: Meaning.KeyLaw(Index.At(0n),A,B,H,I,family)
  Meaning.SourceSubsingleton(A)

law meaning_of_subsingleton:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +family: Members.Code<N,A,B,H,I>
  for single: Meaning.SourceSubsingleton(A)
  Meaning.KeyLaw(N,A,B,H,I,family)

law meaning_zero_of_subsingleton:
  for -A: Data
  for -B: Index.At(0n) -> Data
  for -H: Index.At(0n) -> Data
  for -I: Index.At(0n) -> Data
  for +family: Members.Code<Index.At(0n),A,B,H,I>
  for single: Meaning.SourceSubsingleton(A)
  Meaning.KeyLaw(Index.At(0n),A,B,H,I,family)

law transport_bags_forward:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Members.Code<N,A,B,H,I>
  for +g: Members.Code<N,A,B,K,J>
  for isos: Transport.Isos(N,A,B,H,K,I,J,f,g)
  for -a: A
  for -b: A
  for bags: Meaning.AllBags(N,A,B,H,I,f,a,b)
  Meaning.AllBags(N,A,B,K,J,g,a,b)

law transport_bags_backward:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Members.Code<N,A,B,H,I>
  for +g: Members.Code<N,A,B,K,J>
  for isos: Transport.Isos(N,A,B,H,K,I,J,f,g)
  for -a: A
  for -b: A
  for bags: Meaning.AllBags(N,A,B,K,J,g,a,b)
  Meaning.AllBags(N,A,B,H,I,f,a,b)

law transport_key_forward:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Members.Code<N,A,B,H,I>
  for +g: Members.Code<N,A,B,K,J>
  for isos: Transport.Isos(N,A,B,H,K,I,J,f,g)
  for key: Meaning.KeyLaw(N,A,B,H,I,f)
  Meaning.KeyLaw(N,A,B,K,J,g)

law transport_key_backward:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -K: N -> Data
  for -I: N -> Data
  for -J: N -> Data
  for +f: Members.Code<N,A,B,H,I>
  for +g: Members.Code<N,A,B,K,J>
  for isos: Transport.Isos(N,A,B,H,K,I,J,f,g)
  for key: Meaning.KeyLaw(N,A,B,K,J,g)
  Meaning.KeyLaw(N,A,B,H,I,f)

law transport_refl:
  for -N: Data
  for -A: Data
  for -B: N -> Data
  for -H: N -> Data
  for -I: N -> Data
  for +f: Members.Code<N,A,B,H,I>
  Transport.Isos(N,A,B,H,H,I,I,f,f)

law source_value:
  for +c0: Bool
  for +c1: Bool
  for +h: Fixture.Link
  {Fixture.source(Fixture.value(c0,c1,h)) == Fixture.source(h) : Bool}

law valid:
  for +c0: Bool
  for +c1: Bool
  Key.Valid(Bool,Unit,Fixture.Link,Fixture.Link,Fixture.span(),Fixture.keys(c0,c1))

law members_valid:
  for +c0: Bool
  for +c1: Bool
  Members.Valid(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(c0,c1))

law bags_differ:
  for +c0: Bool
  for +c1: Bool
  for different: {c0 == c1 : Bool} -> Empty
  for e: Bag.BagEquiv(Bool,Unit,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.span(),Fixture.span(),Fixture.keys(c0,c1),Fixture.keys(c0,c1),False{},True{})
  Empty

law key_for:
  for +c0: Bool
  for +c1: Bool
  for different: {c0 == c1 : Bool} -> Empty
  Meaning.KeyLaw(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(c0,c1))

law bag_key:
  Meaning.KeyLaw(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(False{},True{}))

law false_red:
  Raw.Red(Bool,Unit,Fixture.Link,Fixture.span(),False{},Unit{})

law true_red:
  Raw.Red(Bool,Unit,Fixture.Link,Fixture.span(),True{},Unit{})

law not_set:
  for injective: Key.Injective(Bool,Unit,Fixture.Link,Fixture.Link,Fixture.span(),Fixture.keys(False{},True{}))
  Empty

law collapsed_bags:
  Bag.BagEquiv(Bool,Unit,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.span(),Fixture.span(),Fixture.keys(False{},False{}),Fixture.keys(False{},False{}),False{},True{})

law collapsed_not_key:
  for key: Meaning.KeyLaw(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(False{},False{}))
  Empty

law constant_bags:
  for -A: Data
  for +a: A
  for +b: A
  Bag.BagEquiv(A,Unit,A,A,A,A,Fixture.constant(A),Fixture.constant(A),Fn.identity(A),Fn.identity(A),a,b)

law constant_valid:
  Members.Valid(Bool,Bool,Fixture.BoolUnits,Fixture.BoolBools,Fixture.BoolBools,Fixture.constant_members())

law equal_tuple:
  Meaning.AllBags(Bool,Bool,Fixture.BoolUnits,Fixture.BoolBools,Fixture.BoolBools,Fixture.constant_members(),False{},True{})

law equal_tuple_rejected:
  for key: Meaning.KeyLaw(Bool,Bool,Fixture.BoolUnits,Fixture.BoolBools,Fixture.BoolBools,Fixture.constant_members())
  Empty

law zero_unit:
  Meaning.KeyLaw(Empty,Unit,Fixture.NoUnits,Fixture.NoLinks,Fixture.NoLinks,Fixture.zero_members(Unit))

law zero_empty:
  Meaning.KeyLaw(Empty,Empty,Fixture.NoUnits,Fixture.NoLinks,Fixture.NoLinks,Fixture.zero_members(Empty))

law zero_bool_rejected:
  for key: Meaning.KeyLaw(Empty,Bool,Fixture.NoUnits,Fixture.NoLinks,Fixture.NoLinks,Fixture.zero_members(Bool))
  Empty

law natural_valid:
  Members.Valid(Unit,Nat,Fixture.Nats,Fixture.Nats,Fixture.Nats,Fixture.natural_members())

law natural_key:
  Meaning.KeyLaw(Unit,Nat,Fixture.Nats,Fixture.Nats,Fixture.Nats,Fixture.natural_members())

law transported_natural_key:
  Meaning.KeyLaw(Unit,Nat,Fixture.Nats,Fixture.Nats,Fixture.Nats,Fixture.natural_members())

law empty_key:
  Meaning.KeyLaw(Unit,Unit,Fixture.Units,Fixture.EmptyLinks,Fixture.EmptyLinks,Fixture.empty_members())

law empty_bags:
  Bag.BagEquiv(Unit,Unit,Empty,Empty,Empty,Empty,Fixture.empty_span(),Fixture.empty_span(),Fn.identity(Empty),Fn.identity(Empty),Unit{},Unit{})

law empty_missing:
  for red: Raw.Red(Unit,Unit,Empty,Fixture.empty_span(),Unit{},Unit{})
  Empty

law candidate_key:
  Meaning.KeyLaw(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(Fixture.candidate_copy(False{}),Fixture.candidate_copy(True{})))

law candidate_valid:
  Members.Valid(Unit,Bool,Fixture.Units,Fixture.Links,Fixture.Links,Fixture.members(Fixture.candidate_copy(False{}),Fixture.candidate_copy(True{})))

law lifted_copy:
  for +a: Bool
  Bag.BagEquiv(Bool,Unit,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.Link,Fixture.span(),Fixture.span(),Fixture.keys(Fixture.candidate_copy(False{}),Fixture.candidate_copy(True{})),Fixture.keys(Fixture.candidate_copy(False{}),Fixture.candidate_copy(True{})),a,a)

law candidate_first_image:
  {Fixture.candidate_image(False{}) == Fixture.ExtraCopy{False{}} : Fixture.Link}

law candidate_second_image:
  {Fixture.candidate_image(True{}) == Fixture.ExtraCopy{True{}} : Fixture.Link}

law first_image:
  {Fixture.first_image() == Fixture.FirstCopy{} : Fixture.Link}

law constant_image:
  {Fixture.constant_image() == True{} : Bool}

law natural_image:
  for +n: Nat
  {Fixture.natural_image(n) == n : Nat}

law observations:
  {Fixture.main() == [1n,2n,0n,1n,5n] : List<&2,Nat>}
