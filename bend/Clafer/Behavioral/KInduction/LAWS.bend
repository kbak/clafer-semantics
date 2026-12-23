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
law buchi_trap_inv_implies_not_bad:
  for +st: TS.L2SState
  for hinv: {TS.buchi_trap_inv(st) == True{} : Bool}
  {TS.l2s_bad(st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law prev_init_ne_succ:
  for +c0: Nat
  for +p: Nat
  for +c1: Nat
  {TS.prev_obs_eq(TS.PrevState{None{}, c0}, TS.PrevState{Some{p}, c1}) == False{} : Bool}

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
law always_tester_step_sound:
  for +a_cur: Bool
  for +out_next: Bool
  for hstep: {TT.always_tester_step(True{}, a_cur, out_next) == True{} : Bool}
  {Bool.and(a_cur, out_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_next_prev:
  for +tr: List<&2, TT.GuardObs>
  {TT.all_next_guard(tr) == TT.all_prev_guard(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law safety_duality_always_once:
  for +tr: List<&2, TT.GuardObs>
  {TT.all_always_guard(tr) == TT.all_once_guard(tr) : Bool}

# [proof->req~behavioral-k-induction~1]
law one_eventually_syntactic_relax_differs:
  {Logic.bool_eq(TT.one_of_two(True{}, False{}), TT.one_of_two(True{}, True{})) == False{} : Bool}

# Mutation-sensitive law: dropping the inner captured-`next` edge latch from
# loop-closure equality admits the bogus 1-state loop and breaks this obligation.
# [proof->req~behavioral-k-induction~1]
law registered_inner_latch_blocks_bogus_loop:
  {Candidate.check_bogus_nested_loop_accepted() == False{} : Bool}

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 1n, 0n, 1n, 1n, 0n, 1n, 0n, 1n, 1n, 1n, 0n] : List<&2, Nat>}
