import Base
import ../../../Common/Logic.bend as Logic
import ./LAWS.bend as Laws
import ./Transport.bend as Transport
import ./Bounds.bend as Bounds
import ./Classification.bend as Classification
import ./Lowering.bend as Lowering
import ./Comparison.bend as Comparison

def Laws.transport_restore_move(nu, depth, env, x):
  Transport.transport_restore_move(nu, depth, env, x)

def Laws.transport_restore_push(nu, depth, f, s):
  Transport.transport_restore_push(nu, depth, f, s)

def Laws.transport_choose_defined_iff(A, c, yes, no):
  Transport.transport_choose_defined_iff(A, c, yes, no)

def Laws.transport_attach_parent_root(nc, nu, depth, ids, caps, x, p, hpar):
  Transport.transport_attach_parent_root(nc, nu, depth, ids, caps, x, p, hpar)

def Laws.legacy_default_rejected(nu, heads, targets):
  Bounds.legacy_default_rejected(nu, heads, targets)

def Laws.guarded_empty_and_undefined(nu, heads, targets, rhs):
  Bounds.guarded_empty_and_undefined(nu, heads, targets, rhs)

def Laws.guarded_empty_rhs_rejected(nu, heads, targets, hh, ht):
  Bounds.guarded_empty_rhs_rejected(nu, heads, targets, hh, ht)

def Laws.birth_iff_not_previous(last, loop, P, H, t, henc):
  Bounds.birth_iff_not_previous(last, loop, P, H, t, henc)

def Laws.past_enclosing_guard_agrees(last, loop, P, Q, H, t, hp, hq):
  Bounds.past_enclosing_guard_agrees(last, loop, P, Q, H, t, hp, hq)

def Laws.scalar_sound(nu, leaf_scalar, leaves, conds, e, m, hs, he, hv):
  Bounds.scalar_sound(nu, leaf_scalar, leaves, conds, e, m, hs, he, hv)

def Laws.aggregate_iff_singletons_scalar(nu, heads, head_tgt, rhs, hscalar):
  Bounds.aggregate_iff_singletons_scalar(nu, heads, head_tgt, rhs, hscalar)

def Laws.aggregate_iff_singletons_head_bound(nu, heads, head_tgt, rhs, hcard):
  Bounds.aggregate_iff_singletons_head_bound(nu, heads, head_tgt, rhs, hcard)

def Laws.choose_preserves_scalar(nu, c, yes, no, m, hy, hn, hch):
  Bounds.choose_preserves_scalar(nu, c, yes, no, m, hy, hn, hch)

def Laws.classification_ordinary_default_single(g):
  Classification.classification_ordinary_default_single(g)

def Laws.classification_explicit_bound_independent(is_abs, parented, g, a, b, scalar_rhs, ch, ha, hb):
  Classification.classification_explicit_bound_independent(is_abs, parented, g, a, b, scalar_rhs, ch, ha, hb)

def Laws.classification_explicit_collection_and_constant(d, meta, scalar_rhs, rhs_id, ch1, ch2, hv):
  Classification.classification_explicit_collection_and_constant(d, meta, scalar_rhs, rhs_id, ch1, ch2, hv)

def Laws.bundle_append_iff(nu, last, loop, view, xs, ys):
  Lowering.bundle_append_iff(nu, last, loop, view, xs, ys)

def Laws.constant_trace_compatibility(nu, view, o):
  Lowering.constant_trace_compatibility(nu, view, o)

def Laws.finalref_births_iff_every(nu, last, loop, H, val, rhs, t, hval, hrhs):
  Bounds.finalref_births_iff_every(nu, last, loop, H, val, rhs, t, hval, hrhs)

def Laws.anchor_and_modifier_lowering_free(f, m, heads_dom, ref_dom, targets_dom):
  Lowering.anchor_and_modifier_lowering_free(f, m, heads_dom, ref_dom, targets_dom)

def Laws.explicit_clock_overrides_shorthand():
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

def bool_and3_true(+a: Bool, +b: Bool, +c: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) ->
    {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  bool_and_true(a, Bool.and(b, c), ha, bool_and_true(b, c, hb, hc))

def bool_and4_true(+a: Bool, +b: Bool, +c: Bool, +d: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool},
    hc: {c == True{} : Bool}, hd: {d == True{} : Bool}) ->
    {Bool.and(a, Bool.and(b, Bool.and(c, d))) == True{} : Bool}:
  bool_and_true(a, Bool.and(b, Bool.and(c, d)), ha, bool_and3_true(b, c, d, hb, hc, hd))

def bool_to_nat_and3_true(+a: Bool, +b: Bool, +c: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, Bool.and(b, c))) == 1n : Nat}:
  bool_to_nat_true(Bool.and(a, Bool.and(b, c)), bool_and3_true(a, b, c, ha, hb, hc))

def bool_to_nat_and2_ff(+a: Bool, +b: Bool,
    ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) ->
    {Logic.bool_to_nat(Bool.and(a, b)) == 0n : Nat}:
  %Equal.sym(Bool, a, False{}, ha) : {Logic.bool_to_nat(Bool.and(_, b)) == 0n : Nat}
  %Equal.sym(Bool, b, False{}, hb) : {Logic.bool_to_nat(Bool.and(False{}, _)) == 0n : Nat}
  {==}

def p_obs_00() -> {Comparison.obs_00() == 1n : Nat}:
  {==}

def p_obs_01() -> {Comparison.obs_01() == 0n : Nat}:
  {==}

def p_obs_02() -> {Comparison.obs_02() == 1n : Nat}:
  {==}

def p_obs_03() -> {Comparison.obs_03() == 0n : Nat}:
  {==}

def p_obs_04() -> {Comparison.obs_04() == 1n : Nat}:
  {==}

def p_obs_05() -> {Comparison.obs_05() == 0n : Nat}:
  {==}

def p_obs_06() -> {Comparison.obs_06() == 0n : Nat}:
  {==}

def p_obs_07() -> {Comparison.obs_07() == 1n : Nat}:
  {==}

def p_obs_08() -> {Comparison.obs_08() == 0n : Nat}:
  {==}

def p_obs_09() -> {Comparison.obs_09() == 1n : Nat}:
  {==}

def p_obs_10() -> {Comparison.obs_10() == 0n : Nat}:
  {==}

def p_obs_11() -> {Comparison.obs_11() == 1n : Nat}:
  {==}

def p_obs_12() -> {Comparison.obs_12() == 0n : Nat}:
  {==}

def p_obs_13_a() -> {Comparison.obs_13_a() == True{} : Bool}:
  {==}

def p_obs_13_b() -> {Comparison.obs_13_b() == True{} : Bool}:
  {==}

def p_obs_13() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_13_a(), Comparison.obs_13_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_13_a(), Comparison.obs_13_b(), p_obs_13_a(), p_obs_13_b())

def p_obs_14() -> {Comparison.obs_14() == 0n : Nat}:
  {==}

def p_obs_15() -> {Comparison.obs_15() == 0n : Nat}:
  {==}

def p_obs_16() -> {Comparison.obs_16() == 1n : Nat}:
  {==}

def p_obs_17_a() -> {Comparison.obs_17_a() == True{} : Bool}:
  {==}

def p_obs_17_b() -> {Comparison.obs_17_b() == True{} : Bool}:
  {==}

def p_obs_17() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_17_a(), Comparison.obs_17_b())) == 1n : Nat}:
  bool_to_nat_and2_true(Comparison.obs_17_a(), Comparison.obs_17_b(), p_obs_17_a(), p_obs_17_b())

def p_obs_18() -> {Comparison.obs_18() == 1n : Nat}:
  {==}

def p_obs_19() -> {Comparison.obs_19() == 1n : Nat}:
  {==}

def p_obs_20() -> {Comparison.obs_20() == 0n : Nat}:
  {==}

def p_obs_21() -> {Comparison.obs_21() == 0n : Nat}:
  {==}

def p_obs_22_a() -> {Comparison.obs_22_a() == True{} : Bool}:
  {==}

def p_obs_22_b_ref() -> {Comparison.obs_22_b_ref() == True{} : Bool}:
  {==}

def p_obs_22_b_ft() -> {Comparison.obs_22_b_ft() == True{} : Bool}:
  {==}

def p_obs_22_b_nfin() -> {Comparison.obs_22_b_nfin() == True{} : Bool}:
  {==}

def p_obs_22_b_core() -> {Comparison.obs_22_b_core() == True{} : Bool}:
  {==}

def p_obs_22_c_hg_ref() -> {Comparison.obs_22_c_hg_ref() == True{} : Bool}:
  {==}

def p_obs_22_c_hg_ft2() -> {Comparison.obs_22_c_hg_ft2() == True{} : Bool}:
  {==}

def p_obs_22_c_hg_ft4() -> {Comparison.obs_22_c_hg_ft4() == True{} : Bool}:
  {==}

def p_obs_22_c_pg_ref() -> {Comparison.obs_22_c_pg_ref() == True{} : Bool}:
  {==}

def p_obs_22_c_pg_ft2() -> {Comparison.obs_22_c_pg_ft2() == True{} : Bool}:
  {==}

def p_obs_22_c_pg_ft4() -> {Comparison.obs_22_c_pg_ft4() == True{} : Bool}:
  {==}

def p_obs_22_c_core() -> {Comparison.obs_22_c_core() == True{} : Bool}:
  {==}

def p_obs_22() ->
    {Logic.bool_to_nat(
       Bool.and(Comparison.obs_22_a(),
         Bool.and(
           Bool.and(Comparison.obs_22_b_ref(),
             Bool.and(Comparison.obs_22_b_ft(),
               Bool.and(Comparison.obs_22_b_nfin(), Comparison.obs_22_b_core()))),
           Bool.and(
             Bool.and(Comparison.obs_22_c_hg_ref(),
               Bool.and(Comparison.obs_22_c_hg_ft2(), Comparison.obs_22_c_hg_ft4())),
             Bool.and(Comparison.obs_22_c_pg_ref(),
               Bool.and(Comparison.obs_22_c_pg_ft2(),
                 Bool.and(Comparison.obs_22_c_pg_ft4(), Comparison.obs_22_c_core()))))))) == 1n : Nat}:
  +rep: Bool =
    Bool.and(Comparison.obs_22_b_ref(),
      Bool.and(Comparison.obs_22_b_ft(),
        Bool.and(Comparison.obs_22_b_nfin(), Comparison.obs_22_b_core())))
  +hg: Bool =
    Bool.and(Comparison.obs_22_c_hg_ref(),
      Bool.and(Comparison.obs_22_c_hg_ft2(), Comparison.obs_22_c_hg_ft4()))
  +pg: Bool =
    Bool.and(Comparison.obs_22_c_pg_ref(),
      Bool.and(Comparison.obs_22_c_pg_ft2(),
        Bool.and(Comparison.obs_22_c_pg_ft4(), Comparison.obs_22_c_core())))
  bool_to_nat_and3_true(Comparison.obs_22_a(), rep, Bool.and(hg, pg),
    p_obs_22_a(),
    bool_and4_true(Comparison.obs_22_b_ref(), Comparison.obs_22_b_ft(),
      Comparison.obs_22_b_nfin(), Comparison.obs_22_b_core(),
      p_obs_22_b_ref(), p_obs_22_b_ft(), p_obs_22_b_nfin(), p_obs_22_b_core()),
    bool_and_true(hg, pg,
      bool_and3_true(Comparison.obs_22_c_hg_ref(), Comparison.obs_22_c_hg_ft2(),
        Comparison.obs_22_c_hg_ft4(),
        p_obs_22_c_hg_ref(), p_obs_22_c_hg_ft2(), p_obs_22_c_hg_ft4()),
      bool_and4_true(Comparison.obs_22_c_pg_ref(), Comparison.obs_22_c_pg_ft2(),
        Comparison.obs_22_c_pg_ft4(), Comparison.obs_22_c_core(),
        p_obs_22_c_pg_ref(), p_obs_22_c_pg_ft2(), p_obs_22_c_pg_ft4(), p_obs_22_c_core())))

def p_obs_23_a() -> {Comparison.obs_23_a() == False{} : Bool}:
  {==}

def p_obs_23_b() -> {Comparison.obs_23_b() == False{} : Bool}:
  {==}

def p_obs_23() -> {Logic.bool_to_nat(Bool.and(Comparison.obs_23_a(), Comparison.obs_23_b())) == 0n : Nat}:
  bool_to_nat_and2_ff(Comparison.obs_23_a(), Comparison.obs_23_b(), p_obs_23_a(), p_obs_23_b())

def Laws.observations():
  +e13: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_13_a(), Comparison.obs_13_b()))
  +e17: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_17_a(), Comparison.obs_17_b()))
  +e22: Nat = Logic.bool_to_nat(
    Bool.and(Comparison.obs_22_a(),
      Bool.and(
        Bool.and(Comparison.obs_22_b_ref(),
          Bool.and(Comparison.obs_22_b_ft(),
            Bool.and(Comparison.obs_22_b_nfin(), Comparison.obs_22_b_core()))),
        Bool.and(
          Bool.and(Comparison.obs_22_c_hg_ref(),
            Bool.and(Comparison.obs_22_c_hg_ft2(), Comparison.obs_22_c_hg_ft4())),
          Bool.and(Comparison.obs_22_c_pg_ref(),
            Bool.and(Comparison.obs_22_c_pg_ft2(),
              Bool.and(Comparison.obs_22_c_pg_ft4(), Comparison.obs_22_c_core())))))))
  +e23: Nat = Logic.bool_to_nat(Bool.and(Comparison.obs_23_a(), Comparison.obs_23_b()))
  cons_nat_congr(Comparison.obs_00(), 1n,
    [Comparison.obs_01(), Comparison.obs_02(), Comparison.obs_03(), Comparison.obs_04(),
     Comparison.obs_05(), Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_00(),
  cons_nat_congr(Comparison.obs_01(), 0n,
    [Comparison.obs_02(), Comparison.obs_03(), Comparison.obs_04(),
     Comparison.obs_05(), Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_01(),
  cons_nat_congr(Comparison.obs_02(), 1n,
    [Comparison.obs_03(), Comparison.obs_04(),
     Comparison.obs_05(), Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_02(),
  cons_nat_congr(Comparison.obs_03(), 0n,
    [Comparison.obs_04(),
     Comparison.obs_05(), Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_03(),
  cons_nat_congr(Comparison.obs_04(), 1n,
    [Comparison.obs_05(), Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_04(),
  cons_nat_congr(Comparison.obs_05(), 0n,
    [Comparison.obs_06(), Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_05(),
  cons_nat_congr(Comparison.obs_06(), 0n,
    [Comparison.obs_07(), Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_06(),
  cons_nat_congr(Comparison.obs_07(), 1n,
    [Comparison.obs_08(),
     Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_07(),
  cons_nat_congr(Comparison.obs_08(), 0n,
    [Comparison.obs_09(), Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_08(),
  cons_nat_congr(Comparison.obs_09(), 1n,
    [Comparison.obs_10(), Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_09(),
  cons_nat_congr(Comparison.obs_10(), 0n,
    [Comparison.obs_11(), Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_10(),
  cons_nat_congr(Comparison.obs_11(), 1n,
    [Comparison.obs_12(),
     e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_11(),
  cons_nat_congr(Comparison.obs_12(), 0n,
    [e13, Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_12(),
  cons_nat_congr(e13, 1n,
    [Comparison.obs_14(), Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_13(),
  cons_nat_congr(Comparison.obs_14(), 0n,
    [Comparison.obs_15(), Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_14(),
  cons_nat_congr(Comparison.obs_15(), 0n,
    [Comparison.obs_16(),
     e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_15(),
  cons_nat_congr(Comparison.obs_16(), 1n,
    [e17, Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_16(),
  cons_nat_congr(e17, 1n,
    [Comparison.obs_18(), Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 1n, 0n, 0n, 1n, 0n],
    p_obs_17(),
  cons_nat_congr(Comparison.obs_18(), 1n,
    [Comparison.obs_19(), Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [1n, 0n, 0n, 1n, 0n],
    p_obs_18(),
  cons_nat_congr(Comparison.obs_19(), 1n,
    [Comparison.obs_20(),
     Comparison.obs_21(), e22, e23],
    [0n, 0n, 1n, 0n],
    p_obs_19(),
  cons_nat_congr(Comparison.obs_20(), 0n,
    [Comparison.obs_21(), e22, e23],
    [0n, 1n, 0n],
    p_obs_20(),
  cons_nat_congr(Comparison.obs_21(), 0n,
    [e22, e23],
    [1n, 0n],
    p_obs_21(),
  cons_nat_congr(e22, 1n,
    [e23],
    [0n],
    p_obs_22(),
  cons_nat_congr(e23, 0n,
    Nil{}, Nil{},
    p_obs_23(), {==}))))))))))))))))))))))))
