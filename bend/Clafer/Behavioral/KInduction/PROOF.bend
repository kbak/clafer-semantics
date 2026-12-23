import Base
import ./TransitionSystem.bend as TS
import ./TraceSystem.bend as Tr
import ./TemporalTester.bend as TT
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.counter_nonneg(t):
  TS.counter_nonneg(t)

def Laws.counter_no_lasso(pref, cyc):
  TS.counter_no_lasso(pref, cyc)

def Laws.loop_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp):
  TS.loop_simple_step2_sound(s0, s1, s2, ht0, ht1, hsimp)

def Laws.slot_obs_congruence_prop(s1, s2, heq):
  TS.slot_obs_congruence_prop(s1, s2, heq)

def Laws.buchi_trap_inv_implies_not_bad(st, hinv):
  TS.buchi_trap_inv_implies_not_bad(st, hinv)

def Laws.prev_init_ne_succ(c0, p, c1):
  TS.prev_init_ne_succ(c0, p, c1)

def Laws.registered_latch_loop_outer_true(s, s_next, hstep, hclose):
  TS.registered_latch_loop_outer_true(s, s_next, hstep, hclose)

def Laws.user_scope_primitive_unbounded(bound):
  Tr.user_scope_primitive_unbounded(bound)

def Laws.ever_count_monotone(st, n0, n1):
  Tr.ever_count_monotone(st, n0, n1)

def Laws.always_tester_step_sound(a_cur, out_next, hstep):
  TT.always_tester_step_sound(a_cur, out_next, hstep)

def Laws.safety_duality_next_prev(tr):
  TT.safety_duality_next_prev(tr)

def Laws.safety_duality_always_once(tr):
  TT.safety_duality_always_once(tr)

def Laws.one_eventually_syntactic_relax_differs():
  TT.one_eventually_syntactic_relax_differs()

def Laws.registered_inner_latch_blocks_bogus_loop():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
