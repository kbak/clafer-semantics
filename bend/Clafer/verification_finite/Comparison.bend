import Base
import ./Checker.bend as Checker
import ./Fixture.bend as Fixture

# Executable 29-element observation vector mirroring
# Clafer.BendVerificationFiniteExamples.observations.
# Every checker entry calls Checker.check so single-site mutation of
# Checker.check to Checker.check_collapsed preserves entries 0..26 while
# flipping entries 27 (1 -> 0, completeness) and 28 (0 -> 1, soundness).

def b2n(+b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def tag_len(xs: List<&2,Checker.PredicateTag>) -> Nat:
  match xs:
    case []: 0n
    case x <> rest: 1n+tag_len(rest)

def obs_00() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(True{},Fixture.range23(),Fixture.unrestricted()),Fixture.bag()))

def obs_01() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.unrestricted(),Fixture.unrestricted()),Fixture.bag()))

def obs_02() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.unrestricted(),Fixture.range33()),Fixture.bag()))

def obs_03() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.unrestricted(),Fixture.range22()),Fixture.bag()))

def obs_04() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.range00(),Fixture.unrestricted()),Fixture.bag()))

def obs_05() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.range3u(),Fixture.unrestricted()),Fixture.bag()))

def obs_06() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.range23(),Fixture.unrestricted()),Fixture.missing_target()))

def obs_07() -> Nat:
  b2n(Checker.check(3n,3n,Fixture.refs(False{},Fixture.range23(),Fixture.unrestricted()),Fixture.collapsed()))

def obs_08() -> Nat:
  b2n(Checker.check(3n,3n,Fixture.refs(True{},Fixture.range01(),Fixture.unrestricted()),Fixture.collapsed()))

def obs_09() -> Nat:
  b2n(Checker.check(3n,2n,Fixture.refs(False{},Fixture.range00(),Fixture.unrestricted()),Fixture.no_occurrences()))

def obs_10() -> Nat:
  b2n(Checker.check(3n,2n,Fixture.refs(True{},Fixture.range01(),Fixture.unrestricted()),Fixture.no_occurrences()))

def obs_11() -> Nat:
  b2n(Checker.check(3n,3n,Fixture.refs(False{},Fixture.range22(),Fixture.range22()),Fixture.overlapping()))

def obs_12() -> Nat:
  tag_len(Checker.failed_predicates(3n,3n,Fixture.refs(False{},Fixture.range22(),Fixture.range22()),Fixture.overlapping()))

def obs_13() -> Nat:
  b2n(Checker.check(6n,4n,Fixture.inheritance(),Fixture.nested()))

def obs_14() -> Nat:
  b2n(Checker.check(6n,4n,Fixture.inheritance(),Fixture.sibling_overlap()))

def obs_15() -> Nat:
  b2n(Checker.check(6n,3n,Fixture.inheritance(),Fixture.nested_overlap()))

def obs_16() -> Nat:
  b2n(Checker.check(6n,4n,Fixture.inheritance(),Fixture.uncovered()))

def obs_17() -> Nat:
  b2n(Checker.check(6n,1n,Fixture.inheritance(),Fixture.empty_classes()))

def obs_18() -> Nat:
  b2n(Checker.check(6n,3n,Fixture.inheritance(),Fixture.missing_child()))

def obs_19() -> Nat:
  b2n(Checker.check(6n,3n,Fixture.relaxed_group(),Fixture.missing_child()))

def obs_20() -> Nat:
  b2n(Checker.check(5n,2n,Fixture.separate_trees(),Fixture.tree_overlap_cand()))

def obs_21() -> Nat:
  b2n(Checker.check(5n,3n,Fixture.separate_trees(),Fixture.distinct_trees_cand()))

def obs_22() -> Nat:
  b2n(Checker.check(3n,3n,Fixture.cyclic(),Fixture.cycle()))

def obs_23() -> Nat:
  b2n(Checker.check(3n,5n,Fixture.two_parents(),Fixture.shared_target()))

def obs_24() -> Nat:
  b2n(Checker.check(3n,5n,Fixture.two_parents(),Fixture.multiple_parents()))

def obs_25() -> Nat:
  b2n(Checker.check(3n,5n,Fixture.two_parents(),Fixture.multiple_targets()))

def obs_26() -> Nat:
  b2n(Checker.check(3n,1n,Fixture.unused_chain(),Fixture.only_root()))

def obs_27() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.range23(),Fixture.unrestricted()),Fixture.bag()))

def obs_28() -> Nat:
  b2n(Checker.check(3n,4n,Fixture.refs(False{},Fixture.range01(),Fixture.unrestricted()),Fixture.bag()))

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
def main() -> List<&2,Nat>:
  [obs_00(),obs_01(),obs_02(),obs_03(),obs_04(),obs_05(),obs_06(),obs_07(),
   obs_08(),obs_09(),obs_10(),obs_11(),obs_12(),obs_13(),obs_14(),obs_15(),
   obs_16(),obs_17(),obs_18(),obs_19(),obs_20(),obs_21(),obs_22(),obs_23(),
   obs_24(),obs_25(),obs_26(),obs_27(),obs_28()]
