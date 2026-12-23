import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ./TransitionSystem.bend as TS
import ./TraceSystem.bend as Tr
import ./TemporalTester.bend as TT
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/KInduction semantic laws (PR #431).

# [proof->req~behavioral-k-induction~1]
law k_induction_sound:
  for +k: Nat
  for +ps: List<&2, Bool>
  for +hbase: {TS.prefix_true(k, ps) == True{} : Bool}
  for +hstep: {TS.k_step_holds_along(k, ps) == True{} : Bool}
  {TS.all_true_bool(ps) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law k_induction_strengthened:
  for +k: Nat
  for +xs: List<&2, TS.PairBool>
  for +hbase: {TS.prefix_true(k, TS.proj_both(xs)) == True{} : Bool}
  for +hstep: {TS.k_step_holds_along(k, TS.proj_both(xs)) == True{} : Bool}
  {TS.all_true_bool(TS.proj_p(xs)) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_step_nonneg:
  for +x: IntLib.Integer
  for +x_next: IntLib.Integer
  for hx: {IntLib.int_le_bool(IntLib.zero(), x) == True{} : Bool}
  for htr: {TS.counter_trans(x, x_next) == True{} : Bool}
  {IntLib.int_le_bool(IntLib.zero(), x_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_path_nonneg:
  for +path: List<&2, IntLib.Integer>
  for +hinit: {TS.counter_is_init_path(path) == True{} : Bool}
  {TS.all_int_nonneg(path) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_nonneg:
  for +t: Nat
  {IntLib.int_le_bool(IntLib.zero(), TS.counter_state(t)) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_no_lasso:
  for +pref: Nat
  for +cyc: Nat
  {IntLib.int_eq(TS.counter_state(Nat.add(pref, 1n+cyc)), TS.counter_state(pref)) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law loop_simple_step2_sound:
  for +s0: TS.LoopState
  for +s1: TS.LoopState
  for +s2: TS.LoopState
  for ht0: {TS.loop_trans(s0, s1) == True{} : Bool}
  for ht1: {TS.loop_trans(s1, s2) == True{} : Bool}
  for hsimp: {TS.loop_eq(s0, s1) == False{} : Bool}
  {TS.loop_ok(s2) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law slot_obs_congruence_prop:
  for +s1: TS.SlotRefState
  for +s2: TS.SlotRefState
  for heq: {IntLib.maybe_int_eq(TS.slot_obs(s1), TS.slot_obs(s2)) == True{} : Bool}
  {TS.slot_prop(s1) == TS.slot_prop(s2) : Bool}

# [proof->req~behavioral-k-induction~1]
law slot_obs_congruence_trans:
  for +s1: TS.SlotRefState
  for +s2: TS.SlotRefState
  for +s_next: TS.SlotRefState
  for heq: {IntLib.maybe_int_eq(TS.slot_obs(s1), TS.slot_obs(s2)) == True{} : Bool}
  {TS.slot_trans(s1, s_next) == TS.slot_trans(s2, s_next) : Bool}

# [proof->req~behavioral-k-induction~1]
law slot_obs_simple_step2_sound:
  for +s0: TS.SlotRefState
  for +s1: TS.SlotRefState
  for +s2: TS.SlotRefState
  for ht0: {TS.slot_trans(s0, s1) == True{} : Bool}
  for ht1: {TS.slot_trans(s1, s2) == True{} : Bool}
  for hsimp: {IntLib.maybe_int_eq(TS.slot_obs(s0), TS.slot_obs(s1)) == False{} : Bool}
  {TS.slot_prop(s2) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law buchi_return_inf_fair_obs_congruence:
  for +p1: TS.BuchiInfState
  for +p2: TS.BuchiInfState
  for +q: TS.BuchiInfState
  for heq: {TS.buchi_eq(TS.buchi_inf_obs(p1), TS.buchi_inf_obs(p2)) == True{} : Bool}
  Logic.And(
    {TS.buchi_return_inf_trans(p1, q) == TS.buchi_return_inf_trans(p2, q) : Bool},
    Logic.And(
      {TS.buchi_viol(TS.buchi_inf_obs(p1)) == TS.buchi_viol(TS.buchi_inf_obs(p2)) : Bool},
      {TS.buchi_fair(TS.buchi_inf_obs(p1)) == TS.buchi_fair(TS.buchi_inf_obs(p2)) : Bool}))

# [proof->req~behavioral-k-induction~1]
law buchi_trap_inv_init:
  {TS.buchi_trap_inv(TS.buchi_trap_l2s_init()) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law buchi_trap_inv_step:
  for +st: TS.L2SState
  for +next_st: TS.BuchiSt
  for +snap: Bool
  for hinv: {TS.buchi_trap_inv(st) == True{} : Bool}
  for htrans: {TS.buchi_trap_trans(TS.l2s_cur_obs(st), next_st) == True{} : Bool}
  {TS.buchi_trap_inv(TS.buchi_trap_step_state(st, next_st, snap)) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law buchi_trap_inv_implies_not_bad:
  for +st: TS.L2SState
  for hinv: {TS.buchi_trap_inv(st) == True{} : Bool}
  {TS.l2s_bad(st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law buchi_trap_l2s_never_bad:
  for +steps: List<&2, TS.L2STrapStep>
  for +end_st: TS.L2SState
  for hrun: {TS.l2s_run_trap(steps, TS.buchi_trap_l2s_init()) == Some{end_st} : Maybe<&2, TS.L2SState>}
  {TS.l2s_bad(end_st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law prev_init_ne_succ:
  for +c0: Nat
  for +p: Nat
  for +c1: Nat
  {TS.prev_obs_eq(TS.PrevState{None{}, c0}, TS.PrevState{Some{p}, c1}) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law prev_repro_obs_congruence_trans:
  for +s1: TS.PrevState
  for +s2: TS.PrevState
  for +s_next: TS.PrevState
  for +heq: {TS.prev_obs_eq(s1, s2) == True{} : Bool}
  {TS.prev_repro_trans(s1, s_next) == TS.prev_repro_trans(s2, s_next) : Bool}

# [proof->req~behavioral-k-induction~1]
law prev_dec_no_init_path_2:
  for +s0: TS.PrevBitState
  for +s1: TS.PrevBitState
  for +s2: TS.PrevBitState
  for +rest: List<&2, TS.PrevBitState>
  {TS.prev_dec_is_init_path(s0 <> (s1 <> (s2 <> rest))) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law registered_latch_loop_outer_true:
  for +s: TS.NestedLatchState
  for +s_next: TS.NestedLatchState
  for +hstep: {TS.nested_latch_step(s, s_next) == True{} : Bool}
  for +hclose: {TS.nested_latch_obs_eq(s, s_next) == True{} : Bool}
  {TS.latch_outer(s) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law user_scope_primitive_unbounded:
  for +bound: Nat
  {Tr.user_scope(Tr.PrimitiveDecl{}, bound) == None{} : Maybe<&2, Nat>}

# [proof->req~behavioral-k-induction~1]
law ever_count_monotone:
  for +st: Tr.ScopedLatch
  for +n0: Bool
  for +n1: Bool
  NatLib.Le(Tr.ever_count(st), Tr.ever_count(Tr.latch_step(st, n0, n1)))

# [proof->req~behavioral-k-induction~1]
law ever_count_run_monotone:
  for +steps: List<&2, Tr.StepPair>
  for +st: Tr.ScopedLatch
  NatLib.Le(Tr.ever_count(st), Tr.ever_count(Tr.run_latch_steps(steps, st)))

# [proof->req~behavioral-k-induction~1]
law final_adjacent_implies_stable:
  for +par0: Bool
  for +ch0: Bool
  for +rest: List<&2, Tr.ModStep>
  for +hlive: {Tr.all_par_live(Tr.ModStep{par0, ch0} <> rest) == True{} : Bool}
  for +hfin: {Tr.all_final_steps_ok(Tr.ModStep{par0, ch0} <> rest) == True{} : Bool}
  {Tr.all_ch_eq(ch0, Tr.ModStep{par0, ch0} <> rest) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law initial_birth_enforces_child:
  for +ch0: Bool
  for +rest: List<&2, Tr.ModStep>
  for hok: {Tr.all_initial_steps_ok(Tr.ModStep{True{}, ch0} <> rest) == True{} : Bool}
  {ch0 == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law always_tester_trace_sound:
  for +tr: List<&2, TT.AVStep>
  for +v_end: Bool
  for +hok: {TT.always_tester_trace_ok(tr, v_end) == True{} : Bool}
  for +hv0: {TT.head_av_v(tr, v_end) == True{} : Bool}
  Logic.And({TT.all_av_a(tr) == True{} : Bool}, {v_end == True{} : Bool})

# [proof->req~behavioral-k-induction~1]
law weak_until_tester_trace_sound:
  for +tr: List<&2, TT.ABVStep>
  for +v_end: Bool
  for +hok: {TT.weak_until_tester_trace_ok(tr, v_end) == True{} : Bool}
  for +hv0: {TT.head_abv_v(tr, v_end) == True{} : Bool}
  {TT.abv_weak_until_prefix(tr) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law strong_until_relax_trace_sound:
  for +tr: List<&2, TT.ABVStep>
  for +v_end: Bool
  for +hok: {TT.strong_until_tester_trace_ok(tr, v_end) == True{} : Bool}
  for +hv0: {TT.head_abv_v(tr, v_end) == True{} : Bool}
  {TT.abv_weak_until_prefix(tr) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law prev_tester_trace_exact:
  for +tr: List<&2, TT.AVStep>
  for +hok: {TT.prev_tester_trace_ok(tr) == True{} : Bool}
  {TT.av_v_list(tr) == TT.prev_denote(tr) : List<&2, Bool>}

# [proof->req~behavioral-k-induction~1]
law since_tester_trace_exact:
  for +tr: List<&2, TT.ABVStep>
  for +hok: {TT.since_tester_trace_ok(tr) == True{} : Bool}
  {TT.abv_v_list(tr) == TT.since_denote(tr) : List<&2, Bool>}

# [proof->req~behavioral-k-induction~1]
law next_tester_trace_exact:
  for +tr: List<&2, TT.AVStep>
  for +a_end: Bool
  for +hok: {TT.next_tester_trace_ok(tr, a_end) == True{} : Bool}
  {TT.av_v_list(tr) == TT.next_denote(tr, a_end) : List<&2, Bool>}

# [proof->req~behavioral-k-induction~1]
law liveness_testers_stutter_rejected_by_fairness:
  {Bool.and(
    Bool.and(TT.eventually_tester_step(True{}, False{}, True{}),
      Bool.not(TT.eventually_tester_fair(True{}, False{}))),
    Bool.and(TT.strong_until_tester_step(True{}, True{}, False{}, True{}),
      Bool.not(TT.strong_until_tester_fair(True{}, False{})))) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_next_prev:
  for +tr: List<&2, TT.GuardObs>
  {TT.all_next_guard(tr) == TT.all_prev_guard(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_always_once:
  for +tr: List<&2, TT.GuardObs>
  {TT.all_always_guard(tr) == TT.all_once_guard(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_weak_until_since:
  for +tr: List<&2, TT.GuardAB>
  {TT.all_weak_until_guard(tr) == TT.all_since_guard(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_lifetime_next:
  for +tr: List<&2, TT.LifetimeObs>
  {TT.all_lifetime_next(tr) == TT.all_lifetime_prev(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_lifetime_always:
  for +tr: List<&2, TT.LifetimeObs>
  {TT.all_lifetime_always(tr) == TT.all_lifetime_once(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law t2_parent_death_cancels_next:
  for +g0: Bool
  for +a0: Bool
  for +g1: Bool
  for +a1: Bool
  for +rest: List<&2, TT.LifetimeObs>
  {TT.all_lifetime_next(TT.LifetimeObs{g0, True{}, a0} <> (TT.LifetimeObs{g1, False{}, a1} <> rest)) ==
   TT.all_lifetime_next(TT.LifetimeObs{g1, False{}, a1} <> rest) : Bool}

# [proof->req~behavioral-k-induction~1]
law relax_liveness_sound_monotone:
  for +f: TT.MiniCore
  for +x: TT.Elem2
  for +tr: List<&2, TT.TwoElemState>
  for +hm: {TT.is_positive_monotone(f) == True{} : Bool}
  for +heval: {TT.eval_mini(f, x, tr) == True{} : Bool}
  {TT.eval_mini(TT.relax_liveness(f), x, tr) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law one_eventually_syntactic_relax_unsound:
  {Bool.and(
    TT.eval_mini(TT.one_eventually_formula(), TT.ElemA{}, TT.one_live_trace()),
    Bool.and(
      Bool.not(TT.eval_mini(TT.relax_liveness(TT.one_eventually_formula()), TT.ElemA{}, TT.one_live_trace())),
      Bool.not(TT.is_positive_monotone(TT.one_eventually_formula())))) == True{} : Bool}

# Mutation-sensitive law: dropping the inner captured-`next` edge latch from
# loop-closure equality admits the bogus 1-state loop and breaks this obligation.
# [proof->req~behavioral-k-induction~1]
law registered_inner_latch_blocks_bogus_loop:
  {Candidate.check_bogus_nested_loop_accepted() == False{} : Bool}

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 1n, 0n, 1n, 1n, 0n, 1n, 0n, 1n, 1n, 1n, 0n, 1n, 1n] : List<&2, Nat>}
