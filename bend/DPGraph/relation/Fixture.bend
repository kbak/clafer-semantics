import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as GraphFixture
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Relation.bend as Relation
import ./Reduction.bend as Reduction

def parallel_witness(+x: Bool) -> Reduction.Member(Unit,Unit,Bool,y => Unit,Paths.first(),Pair.LinkPair{Unit{},Unit{}}):
  (x,(Unit{},({==},{==})))

# This wrapper exercises the actual witness-extraction action.
def candidate(red: Reduction.Member(Unit,Unit,Bool,y => Unit,Paths.first(),Pair.LinkPair{Unit{},Unit{}})) -> Bool:
  Reduction.witness(Unit,Unit,Bool,y => Unit,Paths.first(),Pair.LinkPair{Unit{},Unit{}},red)

def candidate_index(+x: Bool) -> Bool:
  candidate(parallel_witness(x))

# Equal endpoints do not identify the two original parallel links.
# [proof->req~span-examples~1]
def no_parallel(e: Reduction.CanonicalIso<Unit,Unit,Bool,x => Unit,Paths.first()>) -> Empty:
  match e:
    case Reduction.CanonicalIso{valid,respects}:
      GraphFixture.false_true(respects(Pair.LinkPair{Unit{},Unit{}},Pair.LinkPair{Unit{},Unit{}},parallel_witness(False{}),parallel_witness(True{}),{==}))

# [proof->req~span-examples~1]
def no_two_paths(e: Reduction.CanonicalIso<Unit,Unit,Pair.LinkPair<Bool,Bool>,
    p => Comp.Member(Unit,Bool,Unit,Bool,Bool,x => Unit,y => Unit,Paths.incoming(),Paths.outgoing(),p),
    Comp.code(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing())>) -> Empty:
  match e:
    case Reduction.CanonicalIso{valid,respects}:
      Paths.distinct(respects(Pair.LinkPair{Unit{},Unit{}},Pair.LinkPair{Unit{},Unit{}},Paths.two_paths(False{}),Paths.two_paths(True{}),{==}))

def OnlyFalse(x: Bool) -> Type:
  Relation.Evidence<{x == False{} : Bool}>

def subset_injective(+x: Bool, px: OnlyFalse(x), +y: Bool, py: OnlyFalse(y),
                     ends: Span.Ends<Unit,Unit,Bool,Bool,Paths.first(),Paths.first(),x,y>) -> {x == y : Bool}:
  match px:
    case Relation.Evidence{hx}:
      match py:
        case Relation.Evidence{hy}:
          Equal.trans(Bool,x,False{},y,hx,Equal.sym(Bool,y,False{},hy))

# Admitted injectivity suffices even though the raw endpoint map is not injective.
# [proof->req~span-examples~1]
def subset_iso() -> Reduction.CanonicalIso<Unit,Unit,Bool,OnlyFalse,Paths.first()>:
  Reduction.of_injective(Unit,Unit,Bool,OnlyFalse,Paths.first(),(x => (Unit{},{==}),x => (Unit{},{==})),subset_injective)

def nat_injective(+x: Nat, px: Unit, +y: Nat, py: Unit,
                  ends: Span.Ends<Nat,Nat,Nat,Nat,Comp.identity(Nat),Comp.identity(Nat),x,y>) -> {x == y : Nat}:
  match ends:
    case Span.Ends{es,et}:
      es

# [proof->req~span-examples~1]
def infinite_iso() -> Reduction.CanonicalIso<Nat,Nat,Nat,x => Unit,Comp.identity(Nat)>:
  Reduction.of_injective(Nat,Nat,Nat,x => Unit,Comp.identity(Nat),(Fn.realize_identity(Nat),Fn.realize_identity(Nat)),nat_injective)

def nat_roundtrip(+n: Nat) -> Nat:
  Reduction.index(Nat,x => Unit,Reduction.backward(Nat,Nat,Nat,x => Unit,Comp.identity(Nat),
    Reduction.forward(Nat,Nat,Nat,x => Unit,Comp.identity(Nat),(Fn.realize_identity(Nat),Fn.realize_identity(Nat)),Span.Element{n,Unit{}})))

def subset_roundtrip() -> Bool:
  Reduction.index(Bool,OnlyFalse,Reduction.backward(Unit,Unit,Bool,OnlyFalse,Paths.first(),
    Reduction.forward(Unit,Unit,Bool,OnlyFalse,Paths.first(),(x => (Unit{},{==}),x => (Unit{},{==})),Span.Element{False{},Relation.Evidence{{==}}})))

# [proof->req~span-examples~1]
def empty_relation(red: Span.Red(Unit,Unit,Pair.LinkPair<Unit,Unit>,p => Relation.Member(Unit,Unit,a => b => Empty,p),Relation.code(Unit,Unit),Unit{},Unit{})) -> Empty:
  Relation.red_forward(Unit,Unit,a => b => Empty,Unit{},Unit{},red)

def main() -> List<&2,Nat>:
  [GraphFixture.bool_tag(candidate_index(False{})),GraphFixture.bool_tag(candidate_index(True{})),
   nat_roundtrip(5n),GraphFixture.bool_tag(subset_roundtrip())]
