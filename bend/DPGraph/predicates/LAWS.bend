import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ../family/Family.bend as Family
import ../support/Core.bend as Core
import ../support/Fixture.bend as Support
import ../support/Relational.bend as Relation
import ./Unary.bend as Unary
import ./TwoSupport.bend as Two
import ./Fixture.bend as Fixture

law checker_sound:
  for +s0: Bool
  for +s1: Bool
  for +t0: Bool
  for +t1: Bool
  for +k0: Bool
  for +k1: Bool
  for accepted: {Two.check(s0,s1,t0,t1,k0,k1) == True{} : Bool}
  Unary.SingleValued(Bool,Bool,Bool,Bool,Two.endpoints(s0,s1,t0,t1),Two.keys(k0,k1))

law checker_complete:
  for +s0: Bool
  for +s1: Bool
  for +t0: Bool
  for +t1: Bool
  for +k0: Bool
  for +k1: Bool
  for single: Unary.SingleValued(Bool,Bool,Bool,Bool,Two.endpoints(s0,s1,t0,t1),Two.keys(k0,k1))
  {Two.check(s0,s1,t0,t1,k0,k1) == True{} : Bool}

law total_to_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for total: Unary.Total(A,B,H,q)
  Unary.FiberNonempty(A,B,H,q)

law total_of_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for +q: Raw.Code<A,B,H>
  for fibers: Unary.FiberNonempty(A,B,H,q)
  Unary.Total(A,B,H,q)

law single_to_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for single: Unary.SingleValued(A,B,H,I,q,key)
  Unary.FiberSingle(A,B,H,I,q,key)

law single_of_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for fibers: Unary.FiberSingle(A,B,H,I,q,key)
  Unary.SingleValued(A,B,H,I,q,key)

law set_to_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for set: Unary.SetValued(A,B,H,I,q,key)
  Unary.FiberSet(A,B,H,I,q,key)

law set_of_fibers:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for source: Fn.Realizes(H,A,Raw.source(A,B,H,q))
  for fibers: Unary.FiberSet(A,B,H,I,q,key)
  Unary.SetValued(A,B,H,I,q,key)

law single_to_set:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for single: Unary.SingleValued(A,B,H,I,q,key)
  Unary.SetValued(A,B,H,I,q,key)

law fiber_eval_respects:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for respect: Core.Respect(A,B,H,I,q,key)
  for -a: A
  for +i: Family.Fiber<A,B,H,q,a>
  for +j: Family.Fiber<A,B,H,q,a>
  for same: Unary.FiberSame(A,B,H,I,q,key,a,i,j)
  Family.EvalSame(A,B,H,q,Family.index(A,B,H,q,a,i),Family.index(A,B,H,q,a,j))

law duplicate_single:
  Unary.SingleValued(Unit,Unit,Bool,Unit,Paths.first(),Support.duplicate_key())

law unit_total:
  for +a: Unit
  (&h: Bool -> Family.Member(Unit,Unit,Bool,Paths.first(),a,h))

law duplicate_fibers:
  Unary.FiberSingle(Unit,Unit,Bool,Unit,Paths.first(),Support.duplicate_key())

law parallel_not_single:
  for single: Unary.SingleValued(Unit,Unit,Bool,Bool,Paths.first(),Fn.identity(Bool))
  Empty

law parallel_target_unique:
  Relation.SingleValued(Unit,Unit,Bool,Paths.first())

law two_targets_set:
  Unary.SetValued(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool))

law two_targets_not_single:
  for single: Unary.SingleValued(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool))
  Empty

law two_targets_fibers:
  Unary.FiberSet(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool))

law empty_valid:
  Core.Valid(Unit,Unit,Empty,Empty,Fixture.empty(),Fn.identity(Empty))

law empty_single:
  Unary.SingleValued(Unit,Unit,Empty,Empty,Fixture.empty(),Fn.identity(Empty))

law empty_not_total:
  for total: Unary.Total(Unit,Unit,Empty,Fixture.empty())
  Empty

law empty_source_total:
  for +a: Empty
  (&h: Empty -> Family.Member(Empty,Unit,Empty,Fixture.empty_source(),a,h))

law infinite_total:
  for +n: Nat
  (&h: Nat -> Family.Member(Nat,Nat,Nat,Comp.identity(Nat),n,h))

law infinite_single:
  Unary.SingleValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat))

law infinite_valid:
  Core.Valid(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat))

law infinite_single_from_fibers:
  Unary.SingleValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat))

law infinite_set_from_fibers:
  Unary.SetValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat))

law infinite_indices:
  for +n: Nat
  {Fixture.infinite_index(n) == n : Nat}

law observations:
  {Fixture.main() == [0n,1n,0n,1n,5n] : List<&2,Nat>}
