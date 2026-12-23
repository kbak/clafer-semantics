import Base
import ./TransitionSystem.bend as TS
import ./TraceSystem.bend as Tr
import ./TemporalTester.bend as TT
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.k_induction_sound(k, ps, hbase, hstep):
  TS.k_induction_sound(k, ps, hbase, hstep)

def Laws.k_induction_strengthened(k, xs, hbase, hstep):
  TS.k_induction_strengthened(k, xs, hbase, hstep)

def Laws.counter_step_nonneg(x, x_next, hx, htr):
  TS.counter_step_nonneg(x, x_next, hx, htr)

def Laws.counter_path_nonneg(path, hinit):
  TS.counter_path_nonneg(path, hinit)

def Laws.counter_nonneg(t):
  TS.counter_nonneg(t)

def Laws.counter_no_lasso(pref, cyc):
  TS.counter_no_lasso(pref, cyc)

def Laws.loop_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp):
  TS.loop_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp)

def Laws.slot_obs_congruence_prop(s1, s2, heq):
  TS.slot_obs_congruence_prop(s1, s2, heq)

def Laws.slot_obs_congruence_trans(s1, s2, s_next, heq):
  TS.slot_obs_congruence_trans(s1, s2, s_next, heq)

def Laws.slot_obs_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp):
  TS.slot_obs_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp)

def Laws.buchi_return_inf_fair_obs_congruence(p1, p2, q, heq):
  TS.buchi_return_inf_fair_obs_congruence(p1, p2, q, heq)

def Laws.buchi_trap_inv_init():
  TS.buchi_trap_inv_init()

def Laws.buchi_trap_inv_step(st, next_st, snap, hinv, htrans):
  TS.buchi_trap_inv_step(st, next_st, snap, hinv, htrans)

def Laws.buchi_trap_inv_implies_not_bad(st, hinv):
  TS.buchi_trap_inv_implies_not_bad(st, hinv)

def Laws.buchi_trap_l2s_never_bad(steps, end_st, hrun):
  TS.buchi_trap_l2s_never_bad(steps, end_st, hrun)

def Laws.prev_init_ne_succ(c0, p, c1):
  TS.prev_init_ne_succ(c0, p, c1)

def Laws.prev_repro_obs_congruence_trans(s1, s2, s_next, heq):
  TS.prev_repro_obs_congruence_trans(s1, s2, s_next, heq)

def Laws.prev_dec_no_init_path_2(s0, s1, s2, rest):
  TS.prev_dec_no_init_path_2(s0, s1, s2, rest)

def Laws.registered_latch_loop_outer_true(s, s_next, hstep, hclose):
  TS.registered_latch_loop_outer_true(s, s_next, hstep, hclose)

def Laws.user_scope_primitive_unbounded(bound):
  Tr.user_scope_primitive_unbounded(bound)

def Laws.ever_count_monotone(st, n0, n1):
  Tr.ever_count_monotone(st, n0, n1)

def Laws.ever_count_run_monotone(steps, st):
  Tr.ever_count_run_monotone(steps, st)

def Laws.final_adjacent_implies_stable(par0, ch0, rest, hlive, hfin):
  Tr.final_adjacent_implies_stable(par0, ch0, rest, hlive, hfin)

def Laws.initial_birth_enforces_child(ch0, rest, hok):
  Tr.initial_birth_enforces_child(ch0, rest, hok)

def Laws.always_tester_trace_sound(tr, v_end, hok, hv0):
  TT.always_tester_trace_sound(tr, v_end, hok, hv0)

def Laws.weak_until_tester_trace_sound(tr, v_end, hok, hv0):
  TT.weak_until_tester_trace_sound(tr, v_end, hok, hv0)

def Laws.strong_until_relax_trace_sound(tr, v_end, hok, hv0):
  TT.strong_until_relax_trace_sound(tr, v_end, hok, hv0)

def Laws.prev_tester_trace_exact(tr, hok):
  TT.prev_tester_trace_exact(tr, hok)

def Laws.since_tester_trace_exact(tr, hok):
  TT.since_tester_trace_exact(tr, hok)

def Laws.next_tester_trace_exact(tr, a_end, hok):
  TT.next_tester_trace_exact(tr, a_end, hok)

def Laws.liveness_testers_stutter_rejected_by_fairness():
  TT.liveness_testers_stutter_rejected_by_fairness()

def Laws.safety_duality_next_prev(tr):
  TT.safety_duality_next_prev(tr)

def Laws.safety_duality_always_once(tr):
  TT.safety_duality_always_once(tr)

def Laws.safety_duality_weak_until_since(tr):
  TT.safety_duality_weak_until_since(tr)

def Laws.safety_duality_lifetime_next(tr):
  TT.safety_duality_lifetime_next(tr)

def Laws.safety_duality_lifetime_always(tr):
  TT.safety_duality_lifetime_always(tr)

def Laws.t2_parent_death_cancels_next(g0, a0, g1, a1, rest):
  TT.t2_parent_death_cancels_next(g0, a0, g1, a1, rest)

def Laws.relax_liveness_sound_monotone(f, x, tr, hm, heval):
  TT.relax_liveness_sound_monotone(f, x, tr, hm, heval)

def Laws.one_eventually_syntactic_relax_unsound():
  TT.one_eventually_syntactic_relax_unsound()

def Laws.registered_inner_latch_blocks_bogus_loop():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
