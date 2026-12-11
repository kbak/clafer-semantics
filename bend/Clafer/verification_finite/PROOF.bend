import Base
import ./LAWS.bend as Laws
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ./Correctness.bend as Correctness
import ./Representation.bend as Representation
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison

def Laws.realize_admitted(n, size, c):
  Candidate.realize_admitted(n, size, c)

def Laws.count_in_range_sound(r, k, h):
  Count.count_in_range_sound(r, k, h)

def Laws.count_in_range_complete(r, k, cr):
  Count.count_in_range_complete(r, k, cr)

def Laws.contains_fiber_in_range_to(n, size, c, d, p, r, bounds):
  Count.contains_fiber_in_range_to(n, size, c, d, p, r, bounds)

def Laws.contains_fiber_in_range_of(n, size, c, d, p, r, cr):
  Count.contains_fiber_in_range_of(n, size, c, d, p, r, cr)

def Laws.child_fiber_in_range_to(n, size, m, c, d, p, r, bounds):
  Count.child_fiber_in_range_to(n, size, m, c, d, p, r, bounds)

def Laws.child_fiber_in_range_of(n, size, m, c, d, p, r, cr):
  Count.child_fiber_in_range_of(n, size, m, c, d, p, r, cr)

def Laws.checks_sound(n, size, m, c, hok):
  Correctness.checks_sound(n, size, m, c, hok)

def Laws.checks_complete(n, size, m, c, sat):
  Correctness.checks_complete(n, size, m, c, sat)

def Laws.check_sound(n, size, m, c, wf, sup, hok):
  Correctness.checks_sound(n, size, m, c, hok)

def Laws.check_complete(n, size, m, c, wf, sup, sat):
  Correctness.checks_complete(n, size, m, c, sat)

def Laws.malformed_rejected(n, size, m, c, ntyped):
  Correctness.malformed_rejected(n, size, m, c, ntyped)

def Laws.failed_predicates_nil_to(n, size, m, c, hnil):
  Correctness.failed_predicates_nil_to(n, size, m, c, hnil)

def Laws.failed_predicates_nil_of(n, size, m, c, hok):
  Correctness.failed_predicates_nil_of(n, size, m, c, hok)

def Laws.supported_checker_compatibility_to(ast, rf, size, c, selected, sup, hok):
  Correctness.supported_checker_compatibility_to(ast, rf, size, c, selected, sup, hok)

def Laws.supported_checker_compatibility_of(ast, rf, size, c, selected, sup, sat):
  Correctness.supported_checker_compatibility_of(ast, rf, size, c, selected, sup, sat)

def Laws.realize_encode_equiv(n, size, U, s, bij, root_v, tables, dec):
  Representation.realize_encode_equiv(n, size, U, s, bij, root_v, tables, dec)

def Laws.representable_to(n, size, U, m, s, bij, root_v, hroot, tables, bvs, decs, sat_c):
  Representation.representable_to(n, size, U, m, s, bij, root_v, hroot, tables, bvs, decs, sat_c)

def Laws.representable_of(n, size, U, m, s, bij, root_v, hroot, tables, bvs, dec, sat):
  Representation.representable_of(n, size, U, m, s, bij, root_v, hroot, tables, bvs, dec, sat)

def Laws.finite_model_representable(n, size, U, m, wf, sup, g, tab, root, aligned, glob, adms, bti1, bti2, models, iws, bij, root_v, hroot, tables, bvs, dec_equiv, dec_sat):
  Representation.finite_model_representable(n, size, U, m, wf, sup, g, tab, root, aligned, glob, adms, bti1, bti2, models, iws, bij, root_v, hroot, tables, bvs, dec_equiv, dec_sat)

def Laws.fixture_bag_satisfies():
  Fixture.fixture_bag_satisfies()

def Laws.fixture_set_not_satisfies(sat):
  Fixture.fixture_set_not_satisfies(sat)

def Laws.fixture_nested_satisfies():
  Fixture.fixture_nested_satisfies()

def Laws.fixture_nested_reachable(x):
  Fixture.fixture_nested_reachable(x)

def Laws.fixture_unused_chain_satisfies():
  Fixture.fixture_unused_chain_satisfies()

def Laws.fixture_overlapping_failed_predicates():
  Fixture.fixture_overlapping_failed_predicates()

def Laws.fixture_collapse_mutant_killed():
  Fixture.fixture_collapse_mutant_killed()

def Laws.fixture_upper_bound_mutant_killed():
  Fixture.fixture_upper_bound_mutant_killed()

def Laws.fixture_supported_checker_compat():
  Fixture.fixture_supported_checker_compat()

def Laws.fixture_finite_model_representable():
  Fixture.fixture_finite_model_representable()

def cons_eq(-x1: Nat, -x2: Nat, -xs1: List<&2,Nat>, -xs2: List<&2,Nat>,
    hx: {x1 == x2 : Nat}, hxs: {xs1 == xs2 : List<&2,Nat>}) ->
    {x1 <> xs1 == x2 <> xs2 : List<&2,Nat>}:
  %hx : {x1 <> xs1 == _ <> xs2 : List<&2,Nat>}
  %hxs : {x1 <> xs1 == x1 <> _ : List<&2,Nat>}
  {==}

def obs_00_eq() -> {Comparison.obs_00() == 0n : Nat}: {==}
def obs_01_eq() -> {Comparison.obs_01() == 1n : Nat}: {==}
def obs_02_eq() -> {Comparison.obs_02() == 1n : Nat}: {==}
def obs_03_eq() -> {Comparison.obs_03() == 0n : Nat}: {==}
def obs_04_eq() -> {Comparison.obs_04() == 0n : Nat}: {==}
def obs_05_eq() -> {Comparison.obs_05() == 0n : Nat}: {==}
def obs_06_eq() -> {Comparison.obs_06() == 0n : Nat}: {==}
def obs_07_eq() -> {Comparison.obs_07() == 0n : Nat}: {==}
def obs_08_eq() -> {Comparison.obs_08() == 1n : Nat}: {==}
def obs_09_eq() -> {Comparison.obs_09() == 1n : Nat}: {==}
def obs_10_eq() -> {Comparison.obs_10() == 1n : Nat}: {==}
def obs_11_eq() -> {Comparison.obs_11() == 0n : Nat}: {==}
def obs_12_eq() -> {Comparison.obs_12() == 1n : Nat}: {==}
def obs_13_eq() -> {Comparison.obs_13() == 1n : Nat}: {==}
def obs_14_eq() -> {Comparison.obs_14() == 0n : Nat}: {==}
def obs_15_eq() -> {Comparison.obs_15() == 0n : Nat}: {==}
def obs_16_eq() -> {Comparison.obs_16() == 0n : Nat}: {==}
def obs_17_eq() -> {Comparison.obs_17() == 1n : Nat}: {==}
def obs_18_eq() -> {Comparison.obs_18() == 0n : Nat}: {==}
def obs_19_eq() -> {Comparison.obs_19() == 1n : Nat}: {==}
def obs_20_eq() -> {Comparison.obs_20() == 0n : Nat}: {==}
def obs_21_eq() -> {Comparison.obs_21() == 1n : Nat}: {==}
def obs_22_eq() -> {Comparison.obs_22() == 1n : Nat}: {==}
def obs_23_eq() -> {Comparison.obs_23() == 1n : Nat}: {==}
def obs_24_eq() -> {Comparison.obs_24() == 0n : Nat}: {==}
def obs_25_eq() -> {Comparison.obs_25() == 0n : Nat}: {==}
def obs_26_eq() -> {Comparison.obs_26() == 1n : Nat}: {==}
def obs_27_eq() -> {Comparison.obs_27() == 1n : Nat}: {==}
def obs_28_eq() -> {Comparison.obs_28() == 0n : Nat}: {==}

def Laws.observations():
  cons_eq(Comparison.obs_00(),0n,
    [Comparison.obs_01(),Comparison.obs_02(),Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),
     Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),
     Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),
     Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),
     Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,0n,0n,0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_00_eq(),
  cons_eq(Comparison.obs_01(),1n,
    [Comparison.obs_02(),Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),
     Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),
     Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),
     Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),
     Comparison.obs_27(),Comparison.obs_28()],
    [1n,0n,0n,0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_01_eq(),
  cons_eq(Comparison.obs_02(),1n,
    [Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),
     Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),
     Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),
     Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),
     Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),
     Comparison.obs_28()],
    [0n,0n,0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_02_eq(),
  cons_eq(Comparison.obs_03(),0n,
    [Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),
     Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),
     Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),
     Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),
     Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_03_eq(),
  cons_eq(Comparison.obs_04(),0n,
    [Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),
     Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),
     Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),
     Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),
     Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_04_eq(),
  cons_eq(Comparison.obs_05(),0n,
    [Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),
     Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),
     Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),
     Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_05_eq(),
  cons_eq(Comparison.obs_06(),0n,
    [Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),
     Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),
     Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),
     Comparison.obs_27(),Comparison.obs_28()],
    [0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_06_eq(),
  cons_eq(Comparison.obs_07(),0n,
    [Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),
     Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),
     Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),
     Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),
     Comparison.obs_28()],
    [1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_07_eq(),
  cons_eq(Comparison.obs_08(),1n,
    [Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),
     Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),
     Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),
     Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_08_eq(),
  cons_eq(Comparison.obs_09(),1n,
    [Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),
     Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),
     Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),
     Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_09_eq(),
  cons_eq(Comparison.obs_10(),1n,
    [Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),
     Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),
     Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_10_eq(),
  cons_eq(Comparison.obs_11(),0n,
    [Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),
     Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),
     Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_11_eq(),
  cons_eq(Comparison.obs_12(),1n,
    [Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),
     Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),
     Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),
     Comparison.obs_28()],
    [1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_12_eq(),
  cons_eq(Comparison.obs_13(),1n,
    [Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),
     Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),
     Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_13_eq(),
  cons_eq(Comparison.obs_14(),0n,
    [Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),
     Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),
     Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_14_eq(),
  cons_eq(Comparison.obs_15(),0n,
    [Comparison.obs_16(),Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),
     Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),
     Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_15_eq(),
  cons_eq(Comparison.obs_16(),0n,
    [Comparison.obs_17(),Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),
     Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),
     Comparison.obs_27(),Comparison.obs_28()],
    [1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_16_eq(),
  cons_eq(Comparison.obs_17(),1n,
    [Comparison.obs_18(),Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),
     Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),
     Comparison.obs_28()],
    [0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_17_eq(),
  cons_eq(Comparison.obs_18(),0n,
    [Comparison.obs_19(),Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),
     Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_18_eq(),
  cons_eq(Comparison.obs_19(),1n,
    [Comparison.obs_20(),Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),
     Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,1n,1n,1n,0n,0n,1n,1n,0n],
    obs_19_eq(),
  cons_eq(Comparison.obs_20(),0n,
    [Comparison.obs_21(),Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),
     Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,1n,0n,0n,1n,1n,0n],
    obs_20_eq(),
  cons_eq(Comparison.obs_21(),1n,
    [Comparison.obs_22(),Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),
     Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,0n,0n,1n,1n,0n],
    obs_21_eq(),
  cons_eq(Comparison.obs_22(),1n,
    [Comparison.obs_23(),Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),
     Comparison.obs_28()],
    [1n,0n,0n,1n,1n,0n],
    obs_22_eq(),
  cons_eq(Comparison.obs_23(),1n,
    [Comparison.obs_24(),Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,0n,1n,1n,0n],
    obs_23_eq(),
  cons_eq(Comparison.obs_24(),0n,
    [Comparison.obs_25(),Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [0n,1n,1n,0n],
    obs_24_eq(),
  cons_eq(Comparison.obs_25(),0n,
    [Comparison.obs_26(),Comparison.obs_27(),Comparison.obs_28()],
    [1n,1n,0n],
    obs_25_eq(),
  cons_eq(Comparison.obs_26(),1n,
    [Comparison.obs_27(),Comparison.obs_28()],
    [1n,0n],
    obs_26_eq(),
  cons_eq(Comparison.obs_27(),1n,
    [Comparison.obs_28()],
    [0n],
    obs_27_eq(),
  cons_eq(Comparison.obs_28(),0n,[],[],obs_28_eq(),{==})))))))))))))))))))))))))))))
