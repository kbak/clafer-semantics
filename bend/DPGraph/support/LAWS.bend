import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Core.bend as Core
import ./Relational.bend as Rel
import ./Fixture.bend as Fixture

law same_refl:
  for -H: Data
  for -I: Data
  for key: Fn.Code<H,I>
  for -x: H
  Core.Same(H,I,key,x,x)

law same_sym:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for -x: H
  for -y: H
  for eq: Core.Same(H,I,key,x,y)
  Core.Same(H,I,key,y,x)

law same_trans:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for -x: H
  for -y: H
  for -z: H
  for xy: Core.Same(H,I,key,x,y)
  for yz: Core.Same(H,I,key,y,z)
  Core.Same(H,I,key,x,z)

law pullback_valid:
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
  for qv: Core.Valid(A,B,H,I,q,fi)
  for rv: Core.Valid(B,C,K,J,r,gi)
  Core.Valid(A,C,Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.composition(A,B,C,H,K,q,r),Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))

law certificate_independent:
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
  for +h: H
  for +k: K
  for m: Core.Matching(A,B,C,H,K,q,r,h,k)
  for m2: Core.Matching(A,B,C,H,K,q,r,h,k)
  Core.Same(Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),Core.Pullback{h,k,m},Core.Pullback{h,k,m2})

law injective_of_unique:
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
  for qv: Core.Valid(A,B,H,I,q,fi)
  for rv: Core.Valid(B,C,K,J,r,gi)
  for hq: Core.Injective(A,B,H,I,q,fi)
  for hr: Core.Injective(B,C,K,J,r,gi)
  for unique: Core.UniqueIntermediate(A,B,C,H,K,q,r)
  Core.Injective(A,C,Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.composition(A,B,C,H,K,q,r),Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))

law unique_of_injective:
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
  for qv: Core.Valid(A,B,H,I,q,fi)
  for rv: Core.Valid(B,C,K,J,r,gi)
  for injective: Core.Injective(A,C,Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.composition(A,B,C,H,K,q,r),Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi))
  Core.UniqueIntermediate(A,B,C,H,K,q,r)

law paths_to_unique:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for unique: Core.UniquePaths(A,B,C,H,K,q,r)
  for +a: A
  for +c: C
  for +b: B
  for +b2: B
  for q1: Raw.Red(A,B,H,q,a,b)
  for r1: Raw.Red(B,C,K,r,b,c)
  for q2: Raw.Red(A,B,H,q,a,b2)
  for r2: Raw.Red(B,C,K,r,b2,c)
  {b == b2 : B}

law unique_to_paths:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for qv: Raw.Valid(A,B,H,q)
  for rv: Raw.Valid(B,C,K,r)
  for unique: Core.UniqueIntermediate(A,B,C,H,K,q,r)
  for +h: H
  for +k: K
  for +h2: H
  for +k2: K
  for +m: Core.Matching(A,B,C,H,K,q,r,h,k)
  for +m2: Core.Matching(A,B,C,H,K,q,r,h2,k2)
  for es: Ends.EqAt(H,H,A,Raw.source(A,B,H,q),Raw.source(A,B,H,q),h,h2)
  for et: Ends.EqAt(K,K,C,Raw.target(B,C,K,r),Raw.target(B,C,K,r),k,k2)
  Ends.EqAt(H,H,B,Raw.target(A,B,H,q),Raw.target(A,B,H,q),h,h2)

law relation_injective:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +x: H
  for +y: H
  for ends: Ends.Ends<A,B,H,H,q,q,x,y>
  Core.Same(H,Pair.LinkPair<A,B>,Rel.key(A,B,H,q),x,y)

law relation_respects:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for +x: H
  for +y: H
  for +eq: Core.Same(H,Pair.LinkPair<A,B>,Rel.key(A,B,H,q),x,y)
  Ends.Ends<A,B,H,H,q,q,x,y>

law relation_key_live:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for valid: Raw.Valid(A,B,H,q)
  Fn.Realizes(H,Pair.LinkPair<A,B>,Rel.key(A,B,H,q))

law relation_injective_of_unique:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,Rel.key(A,B,H,q))
  for rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,Rel.key(B,C,K,r))
  for unique: Core.UniqueIntermediate(A,B,C,H,K,q,r)
  Rel.CompositeInjective(A,B,C,H,K,q,r)

law relation_unique_of_injective:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,Rel.key(A,B,H,q))
  for rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,Rel.key(B,C,K,r))
  for inj: Rel.CompositeInjective(A,B,C,H,K,q,r)
  Core.UniqueIntermediate(A,B,C,H,K,q,r)

law relation_of_first_single:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,Rel.key(A,B,H,q))
  for rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,Rel.key(B,C,K,r))
  for single: Rel.SingleValued(A,B,H,q)
  Rel.CompositeInjective(A,B,C,H,K,q,r)

law relation_of_converse_second_single:
  for -A: Data
  for -B: Data
  for -C: Data
  for -H: Data
  for -K: Data
  for +q: Raw.Code<A,B,H>
  for +r: Raw.Code<B,C,K>
  for qv: Core.Valid(A,B,H,Pair.LinkPair<A,B>,q,Rel.key(A,B,H,q))
  for rv: Core.Valid(B,C,K,Pair.LinkPair<B,C>,r,Rel.key(B,C,K,r))
  for single: Rel.ConverseSingleValued(B,C,K,r)
  Rel.CompositeInjective(A,B,C,H,K,q,r)

law same_link:
  Core.Same(Bool,Unit,Fixture.duplicate_key(),False{},True{})

law inconsistent_key_rejected:
  for valid: Core.Valid(Unit,Bool,Bool,Unit,Paths.incoming(),Fixture.duplicate_key())
  Empty

law duplicate_valid:
  Core.Valid(Unit,Unit,Bool,Unit,Paths.first(),Fixture.duplicate_key())

law parallel_not_injective:
  for h: Core.Injective(Unit,Unit,Bool,Bool,Paths.first(),Fn.identity(Bool))
  Empty

law two_paths_not_unique:
  for h: Core.UniquePaths(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing())
  Empty

law second_single:
  Rel.SingleValued(Bool,Unit,Bool,Paths.outgoing())

law one_intermediate:
  Core.UniquePaths(Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit))

law parallel_composite_not_injective:
  for h: Core.Injective(Unit,Unit, Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>, Core.composition(Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)), Core.pullback_key(Unit,Unit,Unit,Bool,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit),Fn.identity(Bool),Fn.identity(Unit)))
  Empty

law two_paths_composite_not_injective:
  for h: Core.Injective(Unit,Unit, Core.Pullback<Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing()>,Pair.LinkPair<Bool,Bool>, Core.composition(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing()), Core.pullback_key(Unit,Bool,Unit,Bool,Bool,Bool,Bool,Paths.incoming(),Paths.outgoing(),Fn.identity(Bool),Fn.identity(Bool)))
  Empty

law nested_same:
  for +x: Bool
  for +y: Bool
  Core.Same( Core.Pullback<Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Fixture.duplicate_composition(),Comp.identity(Unit)>, Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>, Core.pullback_key(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Pair.LinkPair<Unit,Unit>,Unit, Fixture.duplicate_composition(),Comp.identity(Unit),Fixture.duplicate_composite_key(),Fn.identity(Unit)), Core.Pullback{Core.Pullback{x,Unit{},{==}},Unit{},{==}},Core.Pullback{Core.Pullback{y,Unit{},{==}},Unit{},{==}})

law nested_valid:
  Core.Valid(Unit,Unit, Core.Pullback<Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Fixture.duplicate_composition(),Comp.identity(Unit)>, Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>, Core.composition(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Fixture.duplicate_composition(),Comp.identity(Unit)), Core.pullback_key(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Pair.LinkPair<Unit,Unit>,Unit, Fixture.duplicate_composition(),Comp.identity(Unit),Fixture.duplicate_composite_key(),Fn.identity(Unit)))

law first_sufficient:
  Rel.CompositeInjective(Bool,Bool,Nat,Unit,Nat,Fixture.partial_first(),Fixture.infinite_second())

law converse_sufficient:
  Rel.CompositeInjective(Bool,Bool,Nat,Unit,Nat,Fixture.partial_first(),Fixture.infinite_second())

law recovered_unique:
  Core.UniqueIntermediate(Bool,Bool,Nat,Unit,Nat,Fixture.partial_first(),Fixture.infinite_second())

law no_true_source:
  for +b: Bool
  for red: Raw.Red(Bool,Bool,Unit,Fixture.partial_first(),True{},b)
  Empty

law empty_composite:
  for p: Core.Pullback<Unit,Bool,Unit,Unit,Unit,Paths.empty_first(),Paths.empty_second()>
  Empty

law infinite_indices:
  for +n: Nat
  {Fixture.infinite_index(n) == n : Nat}

law candidate_indices:
  Fn.Same(Bool,Bool,Fn.Code{x => Fixture.candidate_value(x)},Fn.identity(Bool))

law observations:
  {Fixture.main() == [0n,1n,5n] : List<&2,Nat>}

law keys_forward:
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
  for +p: Core.Pullback<A,B,C,H,K,q,r>
  for +p2: Core.Pullback<A,B,C,H,K,q,r>
  for eq: Core.Same(Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2)
  (Core.Same(H,I,fi,Core.first(A,B,C,H,K,q,r,p),Core.first(A,B,C,H,K,q,r,p2)) & Core.Same(K,J,gi,Core.second(A,B,C,H,K,q,r,p),Core.second(A,B,C,H,K,q,r,p2)))

law keys_backward:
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
  for +p: Core.Pullback<A,B,C,H,K,q,r>
  for +p2: Core.Pullback<A,B,C,H,K,q,r>
  for left: Core.Same(H,I,fi,Core.first(A,B,C,H,K,q,r,p),Core.first(A,B,C,H,K,q,r,p2))
  for right: Core.Same(K,J,gi,Core.second(A,B,C,H,K,q,r,p),Core.second(A,B,C,H,K,q,r,p2))
  Core.Same(Core.Pullback<A,B,C,H,K,q,r>,Pair.LinkPair<I,J>,Core.pullback_key(A,B,C,H,K,I,J,q,r,fi,gi),p,p2)
