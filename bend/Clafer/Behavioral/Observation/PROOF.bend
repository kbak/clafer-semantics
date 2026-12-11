import Base
import ../../../Common/Logic.bend as Logic
import ./LAWS.bend as Laws
import ./References.bend as Refs
import ./Structural.bend as Structural
import ./Primitives.bend as Primitives
import ./Partial.bend as Partial
import ./Comparison.bend as Comparison

def Laws.group_live_count_agrees(nc, nu, fam, cfg, p, x, hlive):
  Refs.group_live_count_agrees(nc, nu, fam, cfg, p, x, hlive)

def Laws.absent_parent_heads_empty(nc, nu, cfg, d, p, habs):
  Refs.absent_parent_heads_empty(nc, nu, cfg, d, p, habs)

def Laws.absent_head_no_deref(nc, nu, fam, cfg, d, h, t, habs):
  Refs.absent_head_no_deref(nc, nu, fam, cfg, d, h, t, habs)

def Laws.owner_unique(nc, fam, d, o1, t1, s1, o2, t2, s2, h1, h2):
  Refs.owner_unique(nc, fam, d, o1, t1, s1, o2, t2, s2, h1, h2)

def Laws.owner_declared_own(k, fam, d, t, is_set, hr):
  Refs.owner_declared_own(k, fam, d, t, is_set, hr)

def Laws.shared_head_views_agree(nc, nu, fam, cfg, d1, d2, ow, tgt, s1, s2, h, t, ho1, ho2, hh1, hh2):
  Refs.shared_head_views_agree(nc, nu, fam, cfg, d1, d2, ow, tgt, s1, s2, h, t, ho1, ho2, hh1, hh2)

def Laws.of_effective_preserves_wf(nc, core, hwf, hsupp):
  Structural.of_effective_preserves_wf(nc, core, hwf, hsupp)

def Laws.common_fragment_valid_agrees(nc, nu, core, cand, hwf, hsupp):
  Structural.common_fragment_valid_agrees(nc, nu, core, cand, hwf, hsupp)

def Laws.refined_reference_coherent(nc, nu, sc, cand, d, s, h, t, hv, hsup, hd_nb, hs_nb, hh):
  Structural.refined_reference_coherent(nc, nu, sc, cand, d, s, h, t, hv, hsup, hd_nb, hs_nb, hh)

def Laws.target_link_retains_head(nu, p, h1, h2, y, heq):
  Structural.target_link_retains_head(nu, p, h1, h2, y, heq)

def Laws.captured_static_agrees_singleton(nu, st, senv, a):
  Primitives.captured_static_agrees_singleton(nu, st, senv, a)

def Laws.coerce_empty_zero_vs_extract_none(nu, st, cenv):
  Primitives.coerce_empty_zero_vs_extract_none(nu, st, cenv)

def Laws.division_zero_none(nu, st, cenv, e):
  Primitives.division_zero_none(nu, st, cenv, e)

def Laws.fold_empty_identities(nu, tags, sets, cenv):
  Primitives.fold_empty_identities(nu, tags, sets, cenv)

def Laws.undefined_neither_sign(n, nu, last, pctx, env, f, t, hundef):
  Partial.undefined_neither_sign(n, nu, last, pctx, env, f, t, hundef)

def Laws.total_agrees_partial(n, nu, last, ctx, sign, env, f):
  Partial.total_agrees_partial(n, nu, last, ctx, sign, env, f)

def Laws.completion_independence(n, nu, last, pctx, b1, b2, sign, env, f, t, hdef):
  Partial.completion_independence(n, nu, last, pctx, b1, b2, sign, env, f, t, hdef)

def Laws.checked_core_agrees(n, nu, last, pctx, env, f):
  Partial.checked_core_agrees(n, nu, last, pctx, env, f)

def Laws.let_set_next_of_stable(n, nu, last, ctx, dom, body, sign, env, t, hstable):
  Partial.let_set_next_of_stable(n, nu, last, ctx, dom, body, sign, env, t, hstable)

def Laws.anchors_births_deaths_iff(n, nu, last, ctx, sign, env, p):
  Partial.anchors_births_deaths_iff(n, nu, last, ctx, sign, env, p)

def Laws.strict_boolean_defined_exact():
  {==}

# ---------------------------------------------------------------------------
# Per-observation kernel-checked reductions for Laws.observations
# ---------------------------------------------------------------------------

def cons_nat_congr(+x1: Nat, +x2: Nat, +xs1: List<&2, Nat>, +xs2: List<&2, Nat>,
    ex: {x1 == x2 : Nat}, et: {xs1 == xs2 : List<&2, Nat>}) ->
    {x1 <> xs1 == x2 <> xs2 : List<&2, Nat>}:
  %ex : {x1 <> xs1 == _ <> xs2 : List<&2, Nat>}
  %et : {x1 <> xs1 == x1 <> _ : List<&2, Nat>}
  {==}

def bool_to_nat_and_true(+a: Bool, +b: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, b)) == 1n : Nat}:
  %Equal.sym(Bool, a, True{}, ha) : {Logic.bool_to_nat(Bool.and(_, b)) == 1n : Nat}
  %Equal.sym(Bool, b, True{}, hb) : {Logic.bool_to_nat(Bool.and(True{}, _)) == 1n : Nat}
  {==}

def p_obs_00() -> {Comparison.obs_00() == 1n : Nat}:
  {==}

def p_obs_01() -> {Comparison.obs_01() == 1n : Nat}:
  {==}

def p_obs_02() -> {Comparison.obs_02() == 0n : Nat}:
  {==}

def p_obs_03() -> {Comparison.obs_03() == 1n : Nat}:
  {==}

def p_obs_04() -> {Comparison.obs_04() == 0n : Nat}:
  {==}

def p_obs_05() -> {Comparison.obs_05() == 1n : Nat}:
  {==}

def p_obs_06_ff() -> {Comparison.obs_06_ff() == True{} : Bool}:
  {==}

def p_obs_06_tt() -> {Comparison.obs_06_tt() == True{} : Bool}:
  {==}

def p_obs_06() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())) == 1n : Nat}:
  bool_to_nat_and_true(Comparison.obs_06_ff(), Comparison.obs_06_tt(), p_obs_06_ff(), p_obs_06_tt())

def p_obs_07() -> {Comparison.obs_07() == 0n : Nat}:
  {==}

def p_obs_08() -> {Comparison.obs_08() == 0n : Nat}:
  {==}

def p_obs_09() -> {Comparison.obs_09() == 0n : Nat}:
  {==}

def p_obs_10() -> {Comparison.obs_10() == 0n : Nat}:
  {==}

def p_obs_11() -> {Comparison.obs_11() == 1n : Nat}:
  {==}

def p_obs_12() -> {Comparison.obs_12() == 1n : Nat}:
  {==}

def p_obs_13() -> {Comparison.obs_13() == 1n : Nat}:
  {==}

def p_obs_14() -> {Comparison.obs_14() == 1n : Nat}:
  {==}

def p_obs_15() -> {Comparison.obs_15() == 0n : Nat}:
  {==}

def p_obs_16() -> {Comparison.obs_16() == 0n : Nat}:
  {==}

def p_obs_17() -> {Comparison.obs_17() == 0n : Nat}:
  {==}

def p_obs_18() -> {Comparison.obs_18() == 1n : Nat}:
  {==}

def p_obs_19() -> {Comparison.obs_19() == 0n : Nat}:
  {==}

def p_obs_20() -> {Comparison.obs_20() == 1n : Nat}:
  {==}

def p_obs_21() -> {Comparison.obs_21() == 1n : Nat}:
  {==}

def p_obs_22() -> {Comparison.obs_22() == 0n : Nat}:
  {==}

def p_obs_23() -> {Comparison.obs_23() == 0n : Nat}:
  {==}

def Laws.observations():
  cons_nat_congr(Comparison.obs_00(), 1n,
    [Comparison.obs_01(), Comparison.obs_02(), Comparison.obs_03(), Comparison.obs_04(), Comparison.obs_05(),
     Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 1n, 0n, 1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_00(),
  cons_nat_congr(Comparison.obs_01(), 1n,
    [Comparison.obs_02(), Comparison.obs_03(), Comparison.obs_04(), Comparison.obs_05(),
     Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 1n, 0n, 1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_01(),
  cons_nat_congr(Comparison.obs_02(), 0n,
    [Comparison.obs_03(), Comparison.obs_04(), Comparison.obs_05(),
     Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_02(),
  cons_nat_congr(Comparison.obs_03(), 1n,
    [Comparison.obs_04(), Comparison.obs_05(),
     Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_03(),
  cons_nat_congr(Comparison.obs_04(), 0n,
    [Comparison.obs_05(),
     Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_04(),
  cons_nat_congr(Comparison.obs_05(), 1n,
    [Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())),
     Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_05(),
  cons_nat_congr(Logic.bool_to_nat(Bool.and(Comparison.obs_06_ff(), Comparison.obs_06_tt())), 1n,
    [Comparison.obs_07(), Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_06(),
  cons_nat_congr(Comparison.obs_07(), 0n,
    [Comparison.obs_08(), Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_07(),
  cons_nat_congr(Comparison.obs_08(), 0n,
    [Comparison.obs_09(), Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_08(),
  cons_nat_congr(Comparison.obs_09(), 0n,
    [Comparison.obs_10(),
     Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_09(),
  cons_nat_congr(Comparison.obs_10(), 0n,
    [Comparison.obs_11(), Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_10(),
  cons_nat_congr(Comparison.obs_11(), 1n,
    [Comparison.obs_12(), Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_11(),
  cons_nat_congr(Comparison.obs_12(), 1n,
    [Comparison.obs_13(), Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_12(),
  cons_nat_congr(Comparison.obs_13(), 1n,
    [Comparison.obs_14(), Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_13(),
  cons_nat_congr(Comparison.obs_14(), 1n,
    [Comparison.obs_15(),
     Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_14(),
  cons_nat_congr(Comparison.obs_15(), 0n,
    [Comparison.obs_16(), Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_15(),
  cons_nat_congr(Comparison.obs_16(), 0n,
    [Comparison.obs_17(), Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_16(),
  cons_nat_congr(Comparison.obs_17(), 0n,
    [Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 1n, 1n, 0n, 0n],
    p_obs_17(),
  cons_nat_congr(Comparison.obs_18(), 1n,
    [Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [0n, 1n, 1n, 0n, 0n],
    p_obs_18(),
  cons_nat_congr(Comparison.obs_19(), 0n,
    [Comparison.obs_20(), Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 1n, 0n, 0n],
    p_obs_19(),
  cons_nat_congr(Comparison.obs_20(), 1n,
    [Comparison.obs_21(), Comparison.obs_22(), Comparison.obs_23()],
    [1n, 0n, 0n],
    p_obs_20(),
  cons_nat_congr(Comparison.obs_21(), 1n,
    [Comparison.obs_22(), Comparison.obs_23()],
    [0n, 0n],
    p_obs_21(),
  cons_nat_congr(Comparison.obs_22(), 0n,
    [Comparison.obs_23()],
    [0n],
    p_obs_22(),
  cons_nat_congr(Comparison.obs_23(), 0n,
    Nil{}, Nil{},
    p_obs_23(), {==}))))))))))))))))))))))))
