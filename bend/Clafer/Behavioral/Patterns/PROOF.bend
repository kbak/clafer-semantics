import Base
import ../../../Common/Logic.bend as Logic
import ./LAWS.bend as Laws
import ./Modifiers.bend as Modifiers
import ./Transitions.bend as Transitions
import ./Patterns.bend as Patterns
import ./Properties.bend as Properties
import ./AbstractMult.bend as AbstractMult
import ./Comparison.bend as Comparison

def Laws.stable_iff_adjacent(nu, last, loop, P, obs, fuel, t):
  Modifiers.stable_iff_adjacent(nu, last, loop, P, obs, fuel, t)

def Laws.effective_modifier_monotone(nc, fam, authored, d, s, m):
  Modifiers.effective_modifier_monotone(nc, fam, authored, d, s, m)

def Laws.final_implies_final_target(nc, nu, last, core, tr, d, hf):
  Modifiers.final_implies_final_target(nc, nu, last, core, tr, d, hf)

def Laws.modifier_expand_agrees(n, nu, last, ctx, env, dom_id):
  Modifiers.modifier_expand_agrees(n, nu, last, ctx, env, dom_id)

def Laws.transition_precondition_step_agrees(n, nu, last, ctx, sign, env, ctx_f, src, guard, arr, next_f):
  Transitions.transition_precondition_step_agrees(n, nu, last, ctx, sign, env, ctx_f, src, guard, arr, next_f)

def Laws.transition_chain_sequence_agrees(n, nu, last, ctx, sign, env, ctx_f, ch):
  Transitions.transition_chain_sequence_agrees(n, nu, last, ctx, sign, env, ctx_f, ch)

def Laws.transition_chain_expand_agrees(n, nu, last, ctx, sign, env, ctx_f, ch):
  Transitions.transition_chain_expand_agrees(n, nu, last, ctx, sign, env, ctx_f, ch)

def Laws.pattern_expand_agrees_all_30(n, nu, last, ctx, sign, env, pat, sc):
  Patterns.pattern_expand_agrees_all_30(n, nu, last, ctx, sign, env, pat, sc)

def Laws.pattern_response_interval_and_first_opener(n, nu, last, ctx, env,
    aq_between, ar, ap, as, aq_after, dr, dq, t,
    hp, hdr, hq_b, hr_close, hr_first, hunresp, hdq, hq_a_open, hq_a_first):
  Patterns.pattern_response_interval_and_first_opener(n, nu, last, ctx, env,
    aq_between, ar, ap, as, aq_after, dr, dq, t,
    hp, hdr, hq_b, hr_close, hr_first, hunresp, hdq, hq_a_open, hq_a_first)

def Laws.d2_pattern_regressions():
  ({==}, {==})

def Laws.counterexample_iff_not_asserts(nc, nu, last, m, prop):
  Properties.counterexample_iff_not_asserts(nc, nu, last, m, prop)

def Laws.possible_iff_with_scenario(nc, nu, last, m, prop):
  Properties.possible_iff_with_scenario(nc, nu, last, m, prop)

def Laws.constraint_root_and_nested_holds(nc, nu, last, pctx, decl, body, s, u):
  Properties.constraint_root_and_nested_holds(nc, nu, last, pctx, decl, body, s, u)

def Laws.absent_deref_and_capture_empty(nc, nu, fam, cfg, d, h, v, habs):
  Properties.absent_deref_and_capture_empty(nc, nu, fam, cfg, d, h, v, habs)

def Laws.next_equal_value_requires_live(nc, nu, last, core, tr, d, h, v, t):
  Properties.next_equal_value_requires_live(nc, nu, last, core, tr, d, h, v, t)

def Laws.next_distinct_and_disappearance_contradiction(nc, nu, last, core, tr, d, h, v, w, t, hpar, hfunc):
  Properties.next_distinct_and_disappearance_contradiction(nc, nu, last, core, tr, d, h, v, w, t, hpar, hfunc)

def Laws.absent_arithmetic_vs_value_transition(nc, nu, last, core, tr, tags, a, d, h, v, w, t):
  Properties.absent_arithmetic_vs_value_transition(nc, nu, last, core, tr, tags, a, d, h, v, w, t)

def Laws.abstract_mult_source_and_omitted(nc, nu, ac, cand, d, r):
  AbstractMult.abstract_mult_source_and_omitted(nc, nu, ac, cand, d, r)

def Laws.abstract_mult_valid_iff_global_and_snapshot(nc, nu, ac, cand, halign, hwf, hsupp, hchk):
  AbstractMult.abstract_mult_valid_iff_global_and_snapshot(nc, nu, ac, cand, halign, hwf, hsupp, hchk)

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

def bool_to_nat_and2_false(+a: Bool, +b: Bool,
    ha: {a == True{} : Bool}, hb: {b == False{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, b)) == 0n : Nat}:
  %Equal.sym(Bool, a, True{}, ha) : {Logic.bool_to_nat(Bool.and(_, b)) == 0n : Nat}
  %Equal.sym(Bool, b, False{}, hb) : {Logic.bool_to_nat(Bool.and(True{}, _)) == 0n : Nat}
  {==}

def bool_and3_true(+a: Bool, +b: Bool, +c: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) ->
    {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  bool_and_true(a, Bool.and(b, c), ha, bool_and_true(b, c, hb, hc))

def bool_and5_true(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool},
    hd: {d == True{} : Bool}, he: {e == True{} : Bool}) ->
    {Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, e)))) == True{} : Bool}:
  bool_and_true(a, Bool.and(b, Bool.and(c, Bool.and(d, e))), ha,
    bool_and_true(b, Bool.and(c, Bool.and(d, e)), hb,
      bool_and3_true(c, d, e, hc, hd, he)))

def bool_to_nat_and6_true(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool},
    hd: {d == True{} : Bool}, he: {e == True{} : Bool}, hf: {f == True{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, f)))))) == 1n : Nat}:
  bool_to_nat_true(Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, f))))),
    bool_and_true(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, f)))), ha,
      bool_and5_true(b, c, d, e, f, hb, hc, hd, he, hf)))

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

def p_obs_03() -> {Comparison.obs_03() == 0n : Nat}:
  {==}

def p_obs_04_eff() -> {Comparison.obs_04_eff() == True{} : Bool}:
  {==}

def p_obs_04_rep_refs() -> {Comparison.obs_04_rep_refs() == True{} : Bool}:
  {==}

def p_obs_04_rep_ft2() -> {Comparison.obs_04_rep_ft2() == True{} : Bool}:
  {==}

def p_obs_04_rep_ft4() -> {Comparison.obs_04_rep_ft4() == True{} : Bool}:
  {==}

def p_obs_04_bag() -> {Comparison.obs_04_bag() == True{} : Bool}:
  {==}

def p_obs_04_hg_refs() -> {Comparison.obs_04_hg_refs() == True{} : Bool}:
  {==}

def p_obs_04_hg_ft2() -> {Comparison.obs_04_hg_ft2() == True{} : Bool}:
  {==}

def p_obs_04_hg_ft4() -> {Comparison.obs_04_hg_ft4() == True{} : Bool}:
  {==}

def p_obs_04_pg_refs() -> {Comparison.obs_04_pg_refs() == True{} : Bool}:
  {==}

def p_obs_04_pg_ft2() -> {Comparison.obs_04_pg_ft2() == True{} : Bool}:
  {==}

def p_obs_04_pg_ft4() -> {Comparison.obs_04_pg_ft4() == True{} : Bool}:
  {==}

def p_obs_04() ->
    {Logic.bool_to_nat(
       Bool.and(Comparison.obs_04_eff(),
         Bool.and(Bool.and(Comparison.obs_04_rep_refs(), Bool.and(Comparison.obs_04_rep_ft2(), Comparison.obs_04_rep_ft4())),
           Bool.and(Comparison.obs_04_bag(),
             Bool.and(Bool.and(Comparison.obs_04_hg_refs(), Bool.and(Comparison.obs_04_hg_ft2(), Comparison.obs_04_hg_ft4())),
               Bool.and(Comparison.obs_04_pg_refs(), Bool.and(Comparison.obs_04_pg_ft2(), Comparison.obs_04_pg_ft4()))))))) == 1n : Nat}:
  +rep: Bool = Bool.and(Comparison.obs_04_rep_refs(), Bool.and(Comparison.obs_04_rep_ft2(), Comparison.obs_04_rep_ft4()))
  +hg: Bool = Bool.and(Comparison.obs_04_hg_refs(), Bool.and(Comparison.obs_04_hg_ft2(), Comparison.obs_04_hg_ft4()))
  +pg: Bool = Bool.and(Comparison.obs_04_pg_refs(), Bool.and(Comparison.obs_04_pg_ft2(), Comparison.obs_04_pg_ft4()))
  bool_to_nat_true(
    Bool.and(Comparison.obs_04_eff(), Bool.and(rep, Bool.and(Comparison.obs_04_bag(), Bool.and(hg, pg)))),
    bool_and5_true(Comparison.obs_04_eff(), rep, Comparison.obs_04_bag(), hg, pg,
      p_obs_04_eff(),
      bool_and3_true(Comparison.obs_04_rep_refs(), Comparison.obs_04_rep_ft2(), Comparison.obs_04_rep_ft4(),
        p_obs_04_rep_refs(), p_obs_04_rep_ft2(), p_obs_04_rep_ft4()),
      p_obs_04_bag(),
      bool_and3_true(Comparison.obs_04_hg_refs(), Comparison.obs_04_hg_ft2(), Comparison.obs_04_hg_ft4(),
        p_obs_04_hg_refs(), p_obs_04_hg_ft2(), p_obs_04_hg_ft4()),
      bool_and3_true(Comparison.obs_04_pg_refs(), Comparison.obs_04_pg_ft2(), Comparison.obs_04_pg_ft4(),
        p_obs_04_pg_refs(), p_obs_04_pg_ft2(), p_obs_04_pg_ft4())))

def p_obs_05() -> {Comparison.obs_05() == 0n : Nat}:
  {==}

def p_obs_06() -> {Comparison.obs_06() == 0n : Nat}:
  {==}

def p_obs_07_a() -> {Comparison.obs_07_a() == True{} : Bool}:
  {==}

def p_obs_07_b() -> {Comparison.obs_07_b() == True{} : Bool}:
  {==}

def p_obs_07() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_07_a(), Comparison.obs_07_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_07_a(), Comparison.obs_07_b(), p_obs_07_a(), p_obs_07_b())

def p_obs_08() -> {Comparison.obs_08() == 0n : Nat}:
  {==}

def p_obs_09_a() -> {Comparison.obs_09_a() == True{} : Bool}:
  {==}

def p_obs_09_b() -> {Comparison.obs_09_b() == True{} : Bool}:
  {==}

def p_obs_09() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_09_a(), Comparison.obs_09_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_09_a(), Comparison.obs_09_b(), p_obs_09_a(), p_obs_09_b())

def p_obs_10() -> {Comparison.obs_10() == 0n : Nat}:
  {==}

def p_obs_11() -> {Comparison.obs_11() == 0n : Nat}:
  {==}

def p_obs_12_r0() -> {Comparison.obs_12_r0() == True{} : Bool}:
  {==}

def p_obs_12_r1() -> {Comparison.obs_12_r1() == True{} : Bool}:
  {==}

def p_obs_12_r2() -> {Comparison.obs_12_r2() == True{} : Bool}:
  {==}

def p_obs_12_r3() -> {Comparison.obs_12_r3() == True{} : Bool}:
  {==}

def p_obs_12_r4() -> {Comparison.obs_12_r4() == True{} : Bool}:
  {==}

def p_obs_12_r5() -> {Comparison.obs_12_r5() == True{} : Bool}:
  {==}

def p_obs_12() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_12_r0(),
    Bool.and(Comparison.obs_12_r1(),
      Bool.and(Comparison.obs_12_r2(),
        Bool.and(Comparison.obs_12_r3(),
          Bool.and(Comparison.obs_12_r4(), Comparison.obs_12_r5())))))) == 1n : Nat}:
  bool_to_nat_and6_true(Comparison.obs_12_r0(), Comparison.obs_12_r1(), Comparison.obs_12_r2(),
    Comparison.obs_12_r3(), Comparison.obs_12_r4(), Comparison.obs_12_r5(),
    p_obs_12_r0(), p_obs_12_r1(), p_obs_12_r2(), p_obs_12_r3(), p_obs_12_r4(), p_obs_12_r5())

def p_obs_13() -> {Comparison.obs_13() == 0n : Nat}:
  {==}

def p_obs_14() -> {Comparison.obs_14() == 0n : Nat}:
  {==}

def p_obs_15_a() -> {Comparison.obs_15_a() == True{} : Bool}:
  {==}

def p_obs_15_b() -> {Comparison.obs_15_b() == True{} : Bool}:
  {==}

def p_obs_15() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_15_a(), Comparison.obs_15_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_15_a(), Comparison.obs_15_b(), p_obs_15_a(), p_obs_15_b())

def p_obs_16_a() -> {Comparison.obs_16_a() == True{} : Bool}:
  {==}

def p_obs_16_b() -> {Comparison.obs_16_b() == True{} : Bool}:
  {==}

def p_obs_16() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_16_a(), Comparison.obs_16_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_16_a(), Comparison.obs_16_b(), p_obs_16_a(), p_obs_16_b())

def p_obs_17_a() -> {Comparison.obs_17_a() == True{} : Bool}:
  {==}

def p_obs_17_b() -> {Comparison.obs_17_b() == True{} : Bool}:
  {==}

def p_obs_17() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_17_a(), Comparison.obs_17_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_17_a(), Comparison.obs_17_b(), p_obs_17_a(), p_obs_17_b())

def p_obs_18() -> {Comparison.obs_18() == 0n : Nat}:
  {==}

def p_obs_19_a() -> {Comparison.obs_19_a() == True{} : Bool}:
  {==}

def p_obs_19_b() -> {Comparison.obs_19_b() == True{} : Bool}:
  {==}

def p_obs_19() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_19_a(), Comparison.obs_19_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_19_a(), Comparison.obs_19_b(), p_obs_19_a(), p_obs_19_b())

def p_obs_20_opt() -> {Comparison.obs_20_opt() == True{} : Bool}:
  {==}

def p_obs_20_nested() -> {Comparison.obs_20_nested() == True{} : Bool}:
  {==}

def p_obs_20() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_20_opt(), Comparison.obs_20_nested())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_20_opt(), Comparison.obs_20_nested(),
    p_obs_20_opt(), p_obs_20_nested())

def p_obs_21() -> {Comparison.obs_21() == 0n : Nat}:
  {==}

def p_obs_22() -> {Comparison.obs_22() == 0n : Nat}:
  {==}

def p_obs_23_s0() -> {Comparison.obs_23_s0() == True{} : Bool}:
  {==}

def p_obs_23_s1() -> {Comparison.obs_23_s1() == False{} : Bool}:
  {==}

def p_obs_23() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_23_s0(), Comparison.obs_23_s1())) == 0n : Nat}:
  bool_to_nat_and2_false(Comparison.obs_23_s0(), Comparison.obs_23_s1(),
    p_obs_23_s0(), p_obs_23_s1())

def Laws.observations():
  +e00: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_00_a(), Comparison.obs_00_b()))
  +e04: Nat = Logic.bool_to_nat(
    Bool.and(Comparison.obs_04_eff(),
      Bool.and(Bool.and(Comparison.obs_04_rep_refs(), Bool.and(Comparison.obs_04_rep_ft2(), Comparison.obs_04_rep_ft4())),
        Bool.and(Comparison.obs_04_bag(),
          Bool.and(Bool.and(Comparison.obs_04_hg_refs(), Bool.and(Comparison.obs_04_hg_ft2(), Comparison.obs_04_hg_ft4())),
            Bool.and(Comparison.obs_04_pg_refs(), Bool.and(Comparison.obs_04_pg_ft2(), Comparison.obs_04_pg_ft4())))))))
  +e07: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_07_a(), Comparison.obs_07_b()))
  +e09: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_09_a(), Comparison.obs_09_b()))
  +e12: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_12_r0(),
    Bool.and(Comparison.obs_12_r1(),
      Bool.and(Comparison.obs_12_r2(),
        Bool.and(Comparison.obs_12_r3(),
          Bool.and(Comparison.obs_12_r4(), Comparison.obs_12_r5()))))))
  +e15: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_15_a(), Comparison.obs_15_b()))
  +e16: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_16_a(), Comparison.obs_16_b()))
  +e17: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_17_a(), Comparison.obs_17_b()))
  +e19: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_19_a(), Comparison.obs_19_b()))
  +e20: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_20_opt(), Comparison.obs_20_nested()))
  +e23: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_23_s0(), Comparison.obs_23_s1()))
  cons_nat_congr(e00, 1n,
    [Comparison.obs_01(), Comparison.obs_02(), Comparison.obs_03(), e04,
     Comparison.obs_05(), Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_00(),
  cons_nat_congr(Comparison.obs_01(), 0n,
    [Comparison.obs_02(), Comparison.obs_03(), e04,
     Comparison.obs_05(), Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_01(),
  cons_nat_congr(Comparison.obs_02(), 0n,
    [Comparison.obs_03(), e04,
     Comparison.obs_05(), Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_02(),
  cons_nat_congr(Comparison.obs_03(), 0n,
    [e04,
     Comparison.obs_05(), Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_03(),
  cons_nat_congr(e04, 1n,
    [Comparison.obs_05(), Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_04(),
  cons_nat_congr(Comparison.obs_05(), 0n,
    [Comparison.obs_06(), e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_05(),
  cons_nat_congr(Comparison.obs_06(), 0n,
    [e07, Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_06(),
  cons_nat_congr(e07, 1n,
    [Comparison.obs_08(),
     e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_07(),
  cons_nat_congr(Comparison.obs_08(), 0n,
    [e09, Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_08(),
  cons_nat_congr(e09, 1n,
    [Comparison.obs_10(), Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_09(),
  cons_nat_congr(Comparison.obs_10(), 0n,
    [Comparison.obs_11(), e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_10(),
  cons_nat_congr(Comparison.obs_11(), 0n,
    [e12,
     Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_11(),
  cons_nat_congr(e12, 1n,
    [Comparison.obs_13(), Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_12(),
  cons_nat_congr(Comparison.obs_13(), 0n,
    [Comparison.obs_14(), e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_13(),
  cons_nat_congr(Comparison.obs_14(), 0n,
    [e15, e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_14(),
  cons_nat_congr(e15, 1n,
    [e16,
     e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_15(),
  cons_nat_congr(e16, 1n,
    [e17, Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_16(),
  cons_nat_congr(e17, 1n,
    [Comparison.obs_18(), e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 1n, 1n, 0n, 0n, 0n],
    p_obs_17(),
  cons_nat_congr(Comparison.obs_18(), 0n,
    [e19, e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 1n, 0n, 0n, 0n],
    p_obs_18(),
  cons_nat_congr(e19, 1n,
    [e20,
     Comparison.obs_21(), Comparison.obs_22(), e23],
    [1n, 0n, 0n, 0n],
    p_obs_19(),
  cons_nat_congr(e20, 1n,
    [Comparison.obs_21(), Comparison.obs_22(), e23],
    [0n, 0n, 0n],
    p_obs_20(),
  cons_nat_congr(Comparison.obs_21(), 0n,
    [Comparison.obs_22(), e23],
    [0n, 0n],
    p_obs_21(),
  cons_nat_congr(Comparison.obs_22(), 0n,
    [e23],
    [0n],
    p_obs_22(),
  cons_nat_congr(e23, 0n,
    Nil{}, Nil{},
    p_obs_23(), {==}))))))))))))))))))))))))
