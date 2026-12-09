import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../span/Iso.bend as Iso
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Functional.bend as Fun
import ./Pair.bend as Pair
import ./Composition.bend as Comp
import ./Units.bend as Units
import ./Associator.bend as Assoc
import ./Family.bend as Family
import ./Fixture.bend as Fixture

law iso_identity:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Raw.Code<A,B,L>
  for -P: L -> Type
  Bij.Bijection<A,B,L,L,q,q,P,P>

law iso_symm:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<A,B,K>
  for -P: L -> Type
  for -Q: K -> Type
  for e: Bij.Bijection<A,B,L,K,q,r,P,Q>
  Bij.Bijection<A,B,K,L,r,q,Q,P>

law iso_trans:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for -M: Data
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<A,B,K>
  for +s: Raw.Code<A,B,M>
  for -P: L -> Type
  for -Q: K -> Type
  for -T: M -> Type
  for e: Bij.Bijection<A,B,L,K,q,r,P,Q>
  for h: Bij.Bijection<A,B,K,M,r,s,Q,T>
  Bij.Bijection<A,B,L,M,q,s,P,T>

law old_iso:
  for -A: Data
  for -B: Data
  for -L: Data
  for -K: Data
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<A,B,K>
  for e: Iso.Iso<A,B,L,K,q,r>
  Bij.Bijection<A,B,L,K,q,r,x => Unit,y => Unit>

law compose:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for qv: Raw.Valid(A,B,L,q)
  for rv: Raw.Valid(B,C,K,r)
  Span.Span<A,C,Pair.LinkPair<L,K>,p => Comp.Member(A,B,C,L,K,P,Q,q,r,p)>

law red_forward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for qt_live: Fn.Realizes(L,B,Raw.target(A,B,L,q))
  for -a: A
  for -c: C
  for red: Span.Red(A,C,Pair.LinkPair<L,K>,p => Comp.Member(A,B,C,L,K,P,Q,q,r,p),Comp.code(A,B,C,L,K,q,r),a,c)
  Comp.RelComp(A,B,C,L,K,P,Q,q,r,a,c)

law red_backward:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for -a: A
  for -c: C
  for red: Comp.RelComp(A,B,C,L,K,P,Q,q,r,a,c)
  Span.Red(A,C,Pair.LinkPair<L,K>,p => Comp.Member(A,B,C,L,K,P,Q,q,r,p),Comp.code(A,B,C,L,K,q,r),a,c)

law certificate_independent:
  for -L: Data
  for -K: Data
  for -P: Pair.LinkPair<L,K> -> Type
  for +p: Pair.LinkPair<L,K>
  for h: P(p)
  for h2: P(p)
  Span.Same(Pair.LinkPair<L,K>,P,Span.Element{p,h},Span.Element{p,h2})

law left_unit:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for live: Fn.Realizes(L,A,Raw.source(A,B,L,q))
  Bij.Bijection<A,B,Pair.LinkPair<A,L>,L,Comp.code(A,A,B,A,L,Comp.identity(A),q),q,
    p => Comp.Member(A,A,B,A,L,x => Unit,P,Comp.identity(A),q,p),P>

law right_unit:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for live: Fn.Realizes(L,B,Raw.target(A,B,L,q))
  Bij.Bijection<A,B,Pair.LinkPair<L,B>,L,Comp.code(A,B,B,L,B,q,Comp.identity(B)),q,
    p => Comp.Member(A,B,B,L,B,P,x => Unit,q,Comp.identity(B),p),P>

law associator:
  for -A: Data
  for -B: Data
  for -C: Data
  for -D: Data
  for -L: Data
  for -K: Data
  for -M: Data
  for -P: L -> Type
  for -Q: K -> Type
  for -T: M -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for +s: Raw.Code<C,D,M>
  Bij.Bijection<A,D,Pair.LinkPair<Pair.LinkPair<L,K>,M>,Pair.LinkPair<L,Pair.LinkPair<K,M>>,
    Assoc.left_code(A,B,C,D,L,K,M,q,r,s),Assoc.right_code(A,B,C,D,L,K,M,q,r,s),
    p => Assoc.Left(A,B,C,D,L,K,M,P,Q,T,q,r,s,p),z => Assoc.Right(A,B,C,D,L,K,M,P,Q,T,q,r,s,z)>

law family_equivalence:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for -a: A
  Bij.Bijection<A,C,Pair.LinkPair<L,K>,Pair.LinkPair<L,K>,Comp.code(A,B,C,L,K,q,r),Comp.code(A,B,C,L,K,q,r),
    p => Family.Fiber(A,B,C,L,K,P,Q,q,r,a,p),p => Family.Indices(A,B,C,L,K,P,Q,q,r,a,p)>

law two_paths:
  for +x: Bool
  Span.Red(Unit,Unit,Pair.LinkPair<Bool,Bool>,
    p => Comp.Member(Unit,Bool,Unit,Bool,Bool,l => Unit,k => Unit,Fixture.incoming(),Fixture.outgoing(),p),
    Comp.code(Unit,Bool,Unit,Bool,Bool,Fixture.incoming(),Fixture.outgoing()),Unit{},Unit{})

law two_paths_distinct:
  for eq: {Pair.LinkPair{False{},False{}} == Pair.LinkPair{True{},True{}} : Pair.LinkPair<Bool,Bool>}
  Empty

law parallel_distinct:
  for eq: {Pair.LinkPair{False{},Unit{}} == Pair.LinkPair{True{},Unit{}} : Pair.LinkPair<Bool,Unit>}
  Empty

law empty_composite:
  for +p: Pair.LinkPair<Unit,Unit>
  for member: Comp.Member(Unit,Bool,Unit,Unit,Unit,l => Unit,k => Unit,Fixture.empty_first(),Fixture.empty_second(),p)
  Empty

law infinite_indices:
  for +n: Nat
  {Fixture.infinite_index(n) == n : Nat}

law candidate_indices:
  Fn.Same(Bool,Bool,Fn.Code{x => Fixture.candidate_index(x)},Fn.identity(Bool))

law observations:
  {Fixture.main() == [0n,1n,0n,1n,5n,1n,1n] : List<&2,Nat>}

law compose_code:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for qv: Raw.Valid(A,B,L,q)
  for rv: Raw.Valid(B,C,K,r)
  {Span.underlying(A,C,Pair.LinkPair<L,K>,p => Comp.Member(A,B,C,L,K,P,Q,q,r,p),
    Comp.compose(A,B,C,L,K,P,Q,q,r,qv,rv)) == Comp.code(A,B,C,L,K,q,r) : Raw.Code<A,C,Pair.LinkPair<L,K>>}

law associator_action:
  for -L: Data
  for -K: Data
  for -M: Data
  for +l: L
  for +k: K
  for +m: M
  {Assoc.forward(L,K,M,Pair.LinkPair{Pair.LinkPair{l,k},m}) == Pair.LinkPair{l,Pair.LinkPair{k,m}} : Pair.LinkPair<L,Pair.LinkPair<K,M>>}

law joined_indices:
  for -A: Data
  for -B: Data
  for -C: Data
  for -L: Data
  for -K: Data
  for -P: L -> Type
  for -Q: K -> Type
  for +q: Raw.Code<A,B,L>
  for +r: Raw.Code<B,C,K>
  for +l: L
  for +k: K
  for member: Comp.Member(A,B,C,L,K,P,Q,q,r,Pair.LinkPair{l,k})
  {Fixture.index(Pair.LinkPair<L,K>,p => Comp.Member(A,B,C,L,K,P,Q,q,r,p),
    Comp.join(A,B,C,L,K,P,Q,q,r,l,k,member)) == Pair.LinkPair{l,k} : Pair.LinkPair<L,K>}
