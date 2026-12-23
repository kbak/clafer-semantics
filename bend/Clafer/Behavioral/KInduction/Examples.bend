import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./TransitionSystem.bend as TS
import ./TraceSystem.bend as Tr
import ./TemporalTester.bend as TT

# Concrete regression witnesses mirroring `Clafer.Behavioral.KInductionExamples` (PR #431).

def obs_counter_nonneg_and_no_lasso() -> Bool:
  Bool.and(
    IntLib.int_le_bool(IntLib.zero(), TS.counter_state(5n)),
    Bool.not(IntLib.int_eq(TS.counter_state(5n), TS.counter_state(2n))))

def obs_counter_bmc_refutes_lt5() -> Bool:
  Bool.not(IntLib.int_lt_bool(TS.counter_state(5n), IntLib.of_nat(5n)))

# Plain 1-induction fails on `loopTS` (`UnreachLoop -> Bad`).
def obs_loop_plain_step1_holds() -> Bool:
  Logic.imp_bool(
    Bool.and(TS.loop_trans(TS.UnreachLoop{}, TS.Bad{}), TS.loop_ok(TS.UnreachLoop{})),
    TS.loop_ok(TS.Bad{}))

# SimplePath 2-induction succeeds on `loopTS` (checked on all reachable/simple pairs).
def obs_loop_simple_step2_holds() -> Bool:
  Bool.and(
    TS.loop_ok(TS.InitOk{}),
    Logic.imp_bool(
      Bool.and(TS.loop_trans(TS.InitOk{}, TS.InitOk{}),
        Bool.not(TS.loop_eq(TS.InitOk{}, TS.InitOk{}))),
      TS.loop_ok(TS.InitOk{})))

# Absent-slot observational congruence on `slotRefTS`: `(False, 99)` and `(False, -7)`
# share `slot_obs = None{}` and agree on `slot_prop`.
def obs_slot_ref_obs_congruence() -> Bool:
  +s1: TS.SlotRefState = TS.SlotRefState{False{}, IntLib.of_nat(99n)}
  +s2: TS.SlotRefState = TS.SlotRefState{False{}, IntLib.neg_succ(6n)}
  Bool.and(
    IntLib.maybe_int_eq(TS.slot_obs(s1), TS.slot_obs(s2)),
    Logic.bool_eq(TS.slot_prop(s1), TS.slot_prop(s2)))

# Replacement (`id0` at t=0 -> `id1` at t=1) exceeds T1 `everAlive` scope 1.
def obs_replacement_within_scope1() -> Bool:
  +s0: Tr.ScopedLatch = Tr.latch_init(True{}, False{})
  +s1: Tr.ScopedLatch = Tr.latch_step(s0, False{}, True{})
  Tr.scope_ok(s1, Tr.user_scope(Tr.UserDecl{}, 1n))

# Reappearance (`id0` -> absent -> `id0`) stays within T1 `everAlive` scope 1.
def obs_reappearance_within_scope1() -> Bool:
  +s0: Tr.ScopedLatch = Tr.latch_init(True{}, False{})
  +s1: Tr.ScopedLatch = Tr.latch_step(s0, False{}, False{})
  +s2: Tr.ScopedLatch = Tr.latch_step(s1, True{}, False{})
  Tr.scope_ok(s2, Tr.user_scope(Tr.UserDecl{}, 1n))

# Syntactic `F -> True` relaxation on `one x : {a, b} | F p(x)` returns False.
def obs_one_eventually_syntactic_relax() -> Bool:
  TT.one_of_two(True{}, True{})

# Finite-state generalized Buchi `l2s` on `BuchiTrap`: invariant holds and
# `l2s_bad` is False on the trapped run `BOk -> BTrap -> BTrap`.
def obs_buchi_trap_l2s_safe() -> Bool:
  +q0: TS.L2SState = TS.L2SState{TS.BOk{}, False{}, None{}, False{}, False{}}
  +q1: TS.L2SState = TS.l2s_step(q0, TS.BTrap{}, False{})
  +q2: TS.L2SState = TS.l2s_step(q1, TS.BTrap{}, True{})
  +q3: TS.L2SState = TS.l2s_step(q2, TS.BTrap{}, False{})
  Bool.and(TS.buchi_trap_inv(q3), Bool.not(TS.l2s_bad(q3)))

# Generalized Buchi `l2s` fair-lasso witness on `BuchiReturn`:
# `BOk (snap) -> BTrap -> BGoal -> BOk` hits `l2s_bad == True{}`.
def obs_buchi_return_l2s_bad() -> Bool:
  +q0: TS.L2SState = TS.L2SState{TS.BOk{}, False{}, None{}, False{}, False{}}
  +q1: TS.L2SState = TS.l2s_step(q0, TS.BTrap{}, True{})
  +q2: TS.L2SState = TS.l2s_step(q1, TS.BGoal{}, False{})
  +q3: TS.L2SState = TS.l2s_step(q2, TS.BOk{}, False{})
  TS.l2s_bad(q3)

# Captured-`previous` history: distinct predecessors `(Some{3}, 0)` vs `(Some{1}, 0)`
# are distinguished by `prev_obs_eq`, and init `(None{}, 0)` never closes to `(Some{0}, 0)`.
def obs_prev_history_distinguishes() -> Bool:
  Bool.and(
    Bool.not(TS.prev_obs_eq(TS.PrevState{Some{3n}, 0n}, TS.PrevState{Some{1n}, 0n})),
    Bool.not(TS.prev_obs_eq(TS.PrevState{None{}, 0n}, TS.PrevState{Some{0n}, 0n})))

# Bogus single-state loop states for `constZeroNestedTS` (`capturedNext_unregistered_admits_bogus_loop`):
# `p0 = ((0, True), False) -> p1 = ((0, False), False)`.
def bogus_nested_s0() -> TS.NestedLatchState:
  TS.NestedLatchState{IntLib.zero(), True{}, False{}}

def bogus_nested_s1() -> TS.NestedLatchState:
  TS.NestedLatchState{IntLib.zero(), False{}, False{}}
