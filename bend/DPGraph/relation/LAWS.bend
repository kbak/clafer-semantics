import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Relation.bend as Relation
import ./Reduction.bend as Reduction
import ./Fiber.bend as Fiber
import ./Fixture.bend as Fixture

law of_relation:
  for -A: Data
  for -B: Data
  for -R: A -> B -> Type
  Span.Span<A,B,Pair.LinkPair<A,B>,p => Relation.Member(A,B,R,p)>

law red_forward:
  for -A: Data
  for -B: Data
  for -R: A -> B -> Type
  for -a: A
  for -b: B
  for red: Span.Red(A,B,Pair.LinkPair<A,B>,p => Relation.Member(A,B,R,p),Relation.code(A,B),a,b)
  R(a,b)

law red_backward:
  for -A: Data
  for -B: Data
  for -R: A -> B -> Type
  for +a: A
  for +b: B
  for member: R(a,b)
  Span.Red(A,B,Pair.LinkPair<A,B>,p => Relation.Member(A,B,R,p),Relation.code(A,B),a,b)

law injective:
  for -A: Data
  for -B: Data
  for -R: A -> B -> Type
  for +x: Pair.LinkPair<A,B>
  for xm: Relation.Member(A,B,R,x)
  for +y: Pair.LinkPair<A,B>
  for ym: Relation.Member(A,B,R,y)
  for ends: Span.Ends<A,B,Pair.LinkPair<A,B>,Pair.LinkPair<A,B>,Relation.code(A,B),Relation.code(A,B),x,y>
  {x == y : Pair.LinkPair<A,B>}

law injective_respects:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for inj: Relation.Injective(A,B,L,P,q)
  for +p: Pair.LinkPair<A,B>
  for +p2: Pair.LinkPair<A,B>
  for red: Reduction.Member(A,B,L,P,q,p)
  for red2: Reduction.Member(A,B,L,P,q,p2)
  for eq: {p == p2 : Pair.LinkPair<A,B>}
  {Reduction.witness(A,B,L,P,q,p,red) == Reduction.witness(A,B,L,P,q,p2,red2) : L}

law respects_injective:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for respects: Reduction.Respects(A,B,L,P,q)
  Relation.Injective(A,B,L,P,q)

law forward_respects:
  for -A: Data
  for -B: Data
  for -L: Data
  for +q: Raw.Code<A,B,L>
  for -x: L
  for -y: L
  for eq: {x == y : L}
  Span.EqAt(L,L,Pair.LinkPair<A,B>,Reduction.forward_code(A,B,L,q),Reduction.forward_code(A,B,L,q),x,y)

law inverse_forward:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for x: Span.Element<L,P>
  {Reduction.index(L,P,Reduction.backward(A,B,L,P,q,Reduction.forward(A,B,L,P,q,valid,x))) == Reduction.index(L,P,x) : L}

law forward_inverse:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for y: Span.Element<Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p)>
  {Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),Reduction.forward(A,B,L,P,q,valid,Reduction.backward(A,B,L,P,q,y))) ==       Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),y) : Pair.LinkPair<A,B>}

law of_injective:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for inj: Relation.Injective(A,B,L,P,q)
  Reduction.CanonicalIso<A,B,L,P,q>

law to_injective:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for e: Reduction.CanonicalIso<A,B,L,P,q>
  Relation.Injective(A,B,L,P,q)

law forward_value:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for x: Span.Element<L,P>
  Fn.At(L,Pair.LinkPair<A,B>,Reduction.forward_code(A,B,L,q),Reduction.index(L,P,x),
    Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),Reduction.forward(A,B,L,P,q,valid,x)))

law preimage:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for y: Span.Element<Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p)>
  (&x: Span.Element<L,P> -> Fn.At(L,Pair.LinkPair<A,B>,Reduction.forward_code(A,B,L,q),Reduction.index(L,P,x),
    Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),y)))

law of_joint:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for inj: Relation.Injective(A,B,L,P,q)
  Fiber.Injective(A,B,L,P,q)

law to_joint:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for live: Fn.Realizes(L,A,Raw.source(A,B,L,q))
  for inj: Fiber.Injective(A,B,L,P,q)
  Relation.Injective(A,B,L,P,q)

law no_parallel:
  for e: Reduction.CanonicalIso<Unit,Unit,Bool,x => Unit,Paths.first()>
  Empty

law no_two_paths:
  for e: Reduction.CanonicalIso<Unit,Unit,Pair.LinkPair<Bool,Bool>,
    p => Comp.Member(Unit,Bool,Unit,Bool,Bool,x => Unit,y => Unit,Paths.incoming(),Paths.outgoing(),p),
    Comp.code(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing())>
  Empty

law subset_iso:
  Reduction.CanonicalIso<Unit,Unit,Bool,Fixture.OnlyFalse,Paths.first()>

law infinite_iso:
  Reduction.CanonicalIso<Nat,Nat,Nat,x => Unit,Comp.identity(Nat)>

law empty_relation:
  for red: Span.Red(Unit,Unit,Pair.LinkPair<Unit,Unit>,p => Relation.Member(Unit,Unit,a => b => Empty,p),Relation.code(Unit,Unit),Unit{},Unit{})
  Empty

law forward_endpoints:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for valid: Raw.Valid(A,B,L,q)
  for x: Span.Element<L,P>
  Span.Ends<A,B,L,Pair.LinkPair<A,B>,q,Relation.code(A,B),Reduction.index(L,P,x),
    Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),Reduction.forward(A,B,L,P,q,valid,x))>

law backward_endpoints:
  for -A: Data
  for -B: Data
  for -L: Data
  for -P: L -> Type
  for +q: Raw.Code<A,B,L>
  for y: Span.Element<Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p)>
  Span.Ends<A,B,L,Pair.LinkPair<A,B>,q,Relation.code(A,B),Reduction.index(L,P,Reduction.backward(A,B,L,P,q,y)),
    Reduction.index(Pair.LinkPair<A,B>,p => Reduction.Member(A,B,L,P,q,p),y)>

law infinite_indices:
  for +n: Nat
  {Fixture.nat_roundtrip(n) == n : Nat}

law candidate_indices:
  Fn.Same(Bool,Bool,Fn.Code{x => Fixture.candidate_index(x)},Fn.identity(Bool))

law observations:
  {Fixture.main() == [0n,1n,5n,0n] : List<&2,Nat>}

law relation_code:
  for -A: Data
  for -B: Data
  for -R: A -> B -> Type
  {Span.underlying(A,B,Pair.LinkPair<A,B>,p => Relation.Member(A,B,R,p),Relation.of_relation(A,B,R)) == Relation.code(A,B) : Raw.Code<A,B,Pair.LinkPair<A,B>>}
