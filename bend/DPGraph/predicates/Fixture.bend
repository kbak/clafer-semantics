import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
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

# All Bool support pairs are checked, including the reverse ordered pair.
def pair_to_single(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool, +k0: Bool, +k1: Bool,
                   rule: Two.PairLaw(s0,s1,k0,k1), +x: Bool, +y: Bool,
                   sources: {Two.pick(s0,s1,x) == Two.pick(s0,s1,y) : Bool}) ->
    {Two.pick(k0,k1,x) == Two.pick(k0,k1,y) : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      rule(sources)
    case True{} False{}:
      Equal.sym(Bool,k0,k1,rule(Equal.sym(Bool,s1,s0,sources)))
    case True{} True{}:
      {==}

def single_to_pair(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool, +k0: Bool, +k1: Bool,
                   single: Unary.SingleValued(Bool,Bool,Bool,Bool,Two.endpoints(s0,s1,t0,t1),Two.keys(k0,k1))) -> Two.PairLaw(s0,s1,k0,k1):
  single(False{},True{})

# Two support values witness one link when they have the same identity key.
def duplicate_single() -> Unary.SingleValued(Unit,Unit,Bool,Unit,Paths.first(),Support.duplicate_key()):
  x => y => same_source => {==}

def unit_total(+a: Unit) -> &h: Bool -> Family.Member(Unit,Unit,Bool,Paths.first(),a,h):
  match a:
    case Unit{}:
      (False{},{==})

# [proof->req~predicate-unary-maps~1]
def duplicate_fibers() -> Unary.FiberSingle(Unit,Unit,Bool,Unit,Paths.first(),Support.duplicate_key()):
  Unary.single_to_fibers(Unit,Unit,Bool,Unit,Paths.first(),Support.duplicate_key(),duplicate_single())

# Distinct keys at the same source fail even if their target values agree.
# [proof->req~predicate-unary-maps~1]
def parallel_not_single(single: Unary.SingleValued(Unit,Unit,Bool,Bool,Paths.first(),Fn.identity(Bool))) -> Empty:
  Logic.false_true(single(False{},True{},{==}))

# Uniqueness of the reachable target value is strictly weaker.
def parallel_target_unique() -> Relation.SingleValued(Unit,Unit,Bool,Paths.first()):
  a => b => b2 => first => second => Support.unit_equal(b,b2)

# This span is set-valued despite two different targets at its only source.
def two_targets_set() -> Unary.SetValued(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool)):
  Support.incoming_injective

# [proof->req~predicate-unary-maps~1]
def two_targets_not_single(single: Unary.SingleValued(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool))) -> Empty:
  Logic.false_true(single(False{},True{},{==}))

# [proof->req~predicate-unary-maps~1]
def two_targets_fibers() -> Unary.FiberSet(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool)):
  Unary.set_to_fibers(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool),two_targets_set())

def void_unit(e: Empty) -> Unit:
  match e:

def empty() -> Raw.Code<Unit,Unit,Empty>:
  Raw.Code{Fn.Code{void_unit},Fn.Code{void_unit}}

def empty_valid() -> Core.Valid(Unit,Unit,Empty,Empty,empty(),Fn.identity(Empty)):
  ((e => Logic.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{void_unit},e),e),
    e => Logic.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{void_unit},e),e)),
   (Fn.realize_identity(Empty),x => y => eq => Logic.absurd(Ends.Ends<Unit,Unit,Empty,Empty,empty(),empty(),x,y>,x)))

def empty_single() -> Unary.SingleValued(Unit,Unit,Empty,Empty,empty(),Fn.identity(Empty)):
  x => y => eq => Logic.absurd({x == y : Empty},x)

def empty_witness(result: &h: Empty -> Family.Member(Unit,Unit,Empty,empty(),Unit{},h)) -> Empty:
  match result:
    case (h,owned):
      h

# [proof->req~predicate-unary-maps~1]
def empty_not_total(total: Unary.Total(Unit,Unit,Empty,empty())) -> Empty:
  empty_witness(total(Unit{}))


def empty_source() -> Raw.Code<Empty,Unit,Empty>:
  Raw.Code{Fn.identity(Empty),Fn.Code{void_unit}}

def empty_source_total(+a: Empty) -> (&h: Empty -> Family.Member(Empty,Unit,Empty,empty_source(),a,h)):
  match a:

def infinite_total(+n: Nat) -> (&h: Nat -> Family.Member(Nat,Nat,Nat,Comp.identity(Nat),n,h)):
  (n,{==})

def infinite_single() -> Unary.SingleValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat)):
  x => y => eq => eq

def infinite_ends(-x: Nat, -y: Nat, +eq: {x == y : Nat}) -> Ends.Ends<Nat,Nat,Nat,Nat,Comp.identity(Nat),Comp.identity(Nat),x,y>:
  Ends.Ends{eq,eq}

def infinite_valid() -> Core.Valid(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat)):
  ((Fn.realize_identity(Nat),Fn.realize_identity(Nat)),
   (Fn.realize_identity(Nat),x => y => eq => infinite_ends(x,y,eq)))


# Both reverse fiber laws consume actual source realization evidence.
def infinite_single_from_fibers() -> Unary.SingleValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat)):
  Unary.single_of_fibers(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),Fn.realize_identity(Nat),
    Unary.single_to_fibers(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),infinite_single()))

def infinite_set_from_fibers() -> Unary.SetValued(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat)):
  Unary.set_of_fibers(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),Fn.realize_identity(Nat),
    Unary.set_to_fibers(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),
      Unary.single_to_set(Nat,Nat,Nat,Nat,Comp.identity(Nat),Fn.identity(Nat),infinite_single())))

def infinite_index(+n: Nat) -> Nat:
  Family.index(Nat,Nat,Nat,Comp.identity(Nat),n,
    Unary.total_to_fibers(Nat,Nat,Nat,Comp.identity(Nat),infinite_total,n))

def main() -> List<&2,Nat>:
  [Logic.bool_tag(Two.check(False{},False{},False{},False{},False{},True{})),
   Logic.bool_tag(Two.check(False{},False{},False{},False{},False{},False{})),
   Logic.bool_tag(Two.check(False{},False{},False{},True{},False{},True{})),
   Logic.bool_tag(Two.check(False{},True{},False{},False{},False{},True{})),infinite_index(5n)]
