import Base
import ../../../Common/Logic.bend as Logic
import ./LAWS.bend as Laws
import ./Lasso.bend as Lasso
import ./Orbit.bend as Orbit
import ./Machine.bend as Machine
import ./FiniteEval.bend as FiniteEval
import ./Composition.bend as Composition
import ./Comparison.bend as Comparison

def Laws.loop_index_none_iff(nstates, i):
  Lasso.loop_index_none_iff(nstates, i)

def Laws.raw_admit_none_iff(nc, nu, last, r):
  Lasso.raw_admit_none_iff(nc, nu, last, r)

def Laws.lasso_clock_first(last, loop, i):
  Lasso.lasso_clock_first(last, loop, i)

def Laws.lasso_clock_add(last, loop, t, k):
  Lasso.lasso_clock_add(last, loop, t, k)

def Laws.lasso_starts_ends_parent_agree(nc, nu, last, tr, t, x):
  Lasso.lasso_starts_ends_parent_agree(nc, nu, last, tr, t, x)

def Laws.lasso_valid_iff_unfold(nc, nu, last, core, tr, t):
  Lasso.lasso_valid_iff_unfold(nc, nu, last, core, tr, t)

def Laws.orbit_until_step(N, tbl, s, w):
  Orbit.orbit_until_step(N, tbl, s, w)

def Laws.orbit_no_goal_of_closed(N, step, b, seen, k, s, hs, hcl, hno):
  Orbit.orbit_no_goal_of_closed(N, step, b, seen, k, s, hs, hcl, hno)

def Laws.orbit_scan_agrees(N, tbl, fuel, seen, s, hcl, hno, hbud):
  Orbit.orbit_scan_agrees(N, tbl, fuel, seen, s, hcl, hno, hbud)

def Laws.orbit_representative(N, step, m, s):
  Orbit.orbit_representative(N, step, m, s)

def Laws.mstate_encode_inj(last, h, s1, s2, heq):
  Machine.mstate_encode_inj(last, h, s1, s2, heq)

def Laws.machine_previous_agrees(last, loop, m, t):
  Machine.machine_previous_agrees(last, loop, m, t)

def Laws.machine_since_agrees(last, loop, a, b, t):
  Machine.machine_since_agrees(last, loop, a, b, t)

def Laws.machine_search_until_agrees(last, loop, a, b, st):
  Machine.machine_search_until_agrees(last, loop, a, b, st)

def Laws.quant_finite_agrees(nu, dom, pred):
  FiniteEval.quant_finite_agrees(nu, dom, pred)

def Laws.core_finite_agrees(nc, nu, last, ctx, env, c, t):
  FiniteEval.core_finite_agrees(nc, nu, last, ctx, env, c, t)

def Laws.equal_clock_different_past():
  Machine.equal_clock_different_past()

def Laws.check_at_correct_and_missing_adapter(nc, nu, last, core, tr, raw, m_obs, ctx, env, c, t, hv, hnone):
  FiniteEval.check_at_correct_and_missing_adapter(nc, nu, last, core, tr, raw, m_obs, ctx, env, c, t, hv, hnone)

def Laws.checked_obs_and_program_agrees(nc, nu, last, ctx, pctx, prog, val, env, id, t):
  Composition.checked_obs_and_program_agrees(nc, nu, last, ctx, pctx, prog, val, env, id, t)

def Laws.body_check_and_common_check_correct(nc, nu, last, m, pctx, xs, ys, ctx_f, ch, pat, sc, env, t):
  Composition.body_check_and_common_check_correct(nc, nu, last, m, pctx, xs, ys, ctx_f, ch, pat, sc, env, t)

def Laws.strict_domain_guards_partial_check():
  {==}

# ---------------------------------------------------------------------------
# Modular per-observation kernel-checked reductions for Laws.observations
# ---------------------------------------------------------------------------

def cons_nat_congr(+x1: Nat, +x2: Nat, +xs1: List<&2, Nat>, +xs2: List<&2, Nat>,
    ex: {x1 == x2 : Nat}, et: {xs1 == xs2 : List<&2, Nat>}) ->
    {x1 <> xs1 == x2 <> xs2 : List<&2, Nat>}:
  %ex : {x1 <> xs1 == _ <> xs2 : List<&2, Nat>}
  %et : {x1 <> xs1 == x1 <> _ : List<&2, Nat>}
  {==}

def bool_and_true(+a: Bool, +b: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def bool_to_nat_true(+a: Bool, ha: {a == True{} : Bool}) -> {Logic.bool_to_nat(a) == 1n : Nat}:
  %Equal.sym(Bool, a, True{}, ha) : {Logic.bool_to_nat(_) == 1n : Nat}
  {==}

def bool_to_nat_and2_true(+a: Bool, +b: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, b)) == 1n : Nat}:
  bool_to_nat_true(Bool.and(a, b), bool_and_true(a, b, ha, hb))

def bool_to_nat_or2_false(+a: Bool, +b: Bool,
    ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) ->
    {Logic.bool_to_nat(Bool.or(a, b)) == 0n : Nat}:
  %Equal.sym(Bool, a, False{}, ha) : {Logic.bool_to_nat(Bool.or(_, b)) == 0n : Nat}
  %Equal.sym(Bool, b, False{}, hb) : {Logic.bool_to_nat(Bool.or(False{}, _)) == 0n : Nat}
  {==}

def p_obs_00_a() -> {Comparison.obs_00_a() == True{} : Bool}:
  {==}

def p_obs_00_b() -> {Comparison.obs_00_b() == True{} : Bool}:
  {==}

def p_obs_00() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_00_a(), Comparison.obs_00_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_00_a(), Comparison.obs_00_b(), p_obs_00_a(), p_obs_00_b())

def p_obs_01() -> {Comparison.obs_01() == 0n : Nat}:
  {==}

def p_obs_02() -> {Comparison.obs_02() == 0n : Nat}:
  {==}

def p_obs_03_a() -> {Comparison.obs_03_a() == True{} : Bool}:
  {==}

def p_obs_03_b() -> {Comparison.obs_03_b() == True{} : Bool}:
  {==}

def p_obs_03() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_03_a(), Comparison.obs_03_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_03_a(), Comparison.obs_03_b(), p_obs_03_a(), p_obs_03_b())

def p_obs_04_a() -> {Comparison.obs_04_a() == True{} : Bool}:
  {==}

def p_obs_04_b() -> {Comparison.obs_04_b() == True{} : Bool}:
  {==}

def p_obs_04() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_04_a(), Comparison.obs_04_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_04_a(), Comparison.obs_04_b(), p_obs_04_a(), p_obs_04_b())

def p_obs_05() -> {Comparison.obs_05() == 1n : Nat}:
  {==}

def p_obs_06_a() -> {Comparison.obs_06_a() == False{} : Bool}:
  {==}

def p_obs_06_b() -> {Comparison.obs_06_b() == False{} : Bool}:
  {==}

def p_obs_06() -> {Logic.bool_to_nat(Bool.or(Comparison.obs_06_a(), Comparison.obs_06_b())) == 0n : Nat}:
  bool_to_nat_or2_false(Comparison.obs_06_a(), Comparison.obs_06_b(), p_obs_06_a(), p_obs_06_b())

def p_obs_07() -> {Comparison.obs_07() == 1n : Nat}:
  {==}

def p_obs_08_a() -> {Comparison.obs_08_a() == True{} : Bool}:
  {==}

def p_obs_08_b() -> {Comparison.obs_08_b() == True{} : Bool}:
  {==}

def p_obs_08() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_08_a(), Comparison.obs_08_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_08_a(), Comparison.obs_08_b(), p_obs_08_a(), p_obs_08_b())

def p_obs_09_a() -> {Comparison.obs_09_a() == True{} : Bool}:
  {==}

def p_obs_09_b() -> {Comparison.obs_09_b() == True{} : Bool}:
  {==}

def p_obs_09() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_09_a(), Comparison.obs_09_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_09_a(), Comparison.obs_09_b(), p_obs_09_a(), p_obs_09_b())

def p_obs_10_a() -> {Comparison.obs_10_a() == True{} : Bool}:
  {==}

def p_obs_10_b() -> {Comparison.obs_10_b() == True{} : Bool}:
  {==}

def p_obs_10() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_10_a(), Comparison.obs_10_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_10_a(), Comparison.obs_10_b(), p_obs_10_a(), p_obs_10_b())

def p_obs_11_a() -> {Comparison.obs_11_a() == True{} : Bool}:
  {==}

def p_obs_11_b() -> {Comparison.obs_11_b() == True{} : Bool}:
  {==}

def p_obs_11() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_11_a(), Comparison.obs_11_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_11_a(), Comparison.obs_11_b(), p_obs_11_a(), p_obs_11_b())

def p_obs_12_a() -> {Comparison.obs_12_a() == True{} : Bool}:
  {==}

def p_obs_12_b() -> {Comparison.obs_12_b() == True{} : Bool}:
  {==}

def p_obs_12() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_12_a(), Comparison.obs_12_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_12_a(), Comparison.obs_12_b(), p_obs_12_a(), p_obs_12_b())

def p_obs_13() -> {Comparison.obs_13() == 1n : Nat}:
  {==}

def p_obs_14() -> {Comparison.obs_14() == 1n : Nat}:
  {==}

def p_obs_15() -> {Comparison.obs_15() == 1n : Nat}:
  {==}

def p_obs_16() -> {Comparison.obs_16() == 1n : Nat}:
  {==}

def p_obs_17() -> {Comparison.obs_17() == 0n : Nat}:
  {==}

def p_obs_18_a() -> {Comparison.obs_18_a() == True{} : Bool}:
  {==}

def p_obs_18_b() -> {Comparison.obs_18_b() == True{} : Bool}:
  {==}

def p_obs_18() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_18_a(), Comparison.obs_18_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_18_a(), Comparison.obs_18_b(), p_obs_18_a(), p_obs_18_b())

def p_obs_19() -> {Comparison.obs_19() == 0n : Nat}:
  {==}

def p_obs_20_a() -> {Comparison.obs_20_a() == True{} : Bool}:
  {==}

def p_obs_20_b() -> {Comparison.obs_20_b() == True{} : Bool}:
  {==}

def p_obs_20() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_20_a(), Comparison.obs_20_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_20_a(), Comparison.obs_20_b(), p_obs_20_a(), p_obs_20_b())

def p_obs_21() -> {Comparison.obs_21() == 1n : Nat}:
  {==}

def Laws.observations():
  +e00: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_00_a(), Comparison.obs_00_b()))
  +e03: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_03_a(), Comparison.obs_03_b()))
  +e04: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_04_a(), Comparison.obs_04_b()))
  +e06: Nat = Logic.bool_to_nat(Bool.or(Comparison.obs_06_a(), Comparison.obs_06_b()))
  +e08: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_08_a(), Comparison.obs_08_b()))
  +e09: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_09_a(), Comparison.obs_09_b()))
  +e10: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_10_a(), Comparison.obs_10_b()))
  +e11: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_11_a(), Comparison.obs_11_b()))
  +e12: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_12_a(), Comparison.obs_12_b()))
  +e18: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_18_a(), Comparison.obs_18_b()))
  +e20: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_20_a(), Comparison.obs_20_b()))
  cons_nat_congr(e00, 1n,
    [Comparison.obs_01(), Comparison.obs_02(), e03, e04, Comparison.obs_05(),
     e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_00(),
  cons_nat_congr(Comparison.obs_01(), 0n,
    [Comparison.obs_02(), e03, e04, Comparison.obs_05(),
     e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [0n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_01(),
  cons_nat_congr(Comparison.obs_02(), 0n,
    [e03, e04, Comparison.obs_05(),
     e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_02(),
  cons_nat_congr(e03, 1n,
    [e04, Comparison.obs_05(),
     e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_03(),
  cons_nat_congr(e04, 1n,
    [Comparison.obs_05(),
     e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_04(),
  cons_nat_congr(Comparison.obs_05(), 1n,
    [e06, Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_05(),
  cons_nat_congr(e06, 0n,
    [Comparison.obs_07(), e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_06(),
  cons_nat_congr(Comparison.obs_07(), 1n,
    [e08, e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_07(),
  cons_nat_congr(e08, 1n,
    [e09, e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_08(),
  cons_nat_congr(e09, 1n,
    [e10, e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_09(),
  cons_nat_congr(e10, 1n,
    [e11, e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_10(),
  cons_nat_congr(e11, 1n,
    [e12,
     Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_11(),
  cons_nat_congr(e12, 1n,
    [Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_12(),
  cons_nat_congr(Comparison.obs_13(), 1n,
    [Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_13(),
  cons_nat_congr(Comparison.obs_14(), 1n,
    [Comparison.obs_15(), Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_14(),
  cons_nat_congr(Comparison.obs_15(), 1n,
    [Comparison.obs_16(),
     Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 0n, 1n, 0n, 1n, 1n],
    p_obs_15(),
  cons_nat_congr(Comparison.obs_16(), 1n,
    [Comparison.obs_17(), e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [0n, 1n, 0n, 1n, 1n],
    p_obs_16(),
  cons_nat_congr(Comparison.obs_17(), 0n,
    [e18, Comparison.obs_19(), e20, Comparison.obs_21()],
    [1n, 0n, 1n, 1n],
    p_obs_17(),
  cons_nat_congr(e18, 1n,
    [Comparison.obs_19(), e20, Comparison.obs_21()],
    [0n, 1n, 1n],
    p_obs_18(),
  cons_nat_congr(Comparison.obs_19(), 0n,
    [e20, Comparison.obs_21()],
    [1n, 1n],
    p_obs_19(),
  cons_nat_congr(e20, 1n,
    [Comparison.obs_21()],
    [1n],
    p_obs_20(),
  cons_nat_congr(Comparison.obs_21(), 1n,
    Nil{}, Nil{},
    p_obs_21(), {==}))))))))))))))))))))))
