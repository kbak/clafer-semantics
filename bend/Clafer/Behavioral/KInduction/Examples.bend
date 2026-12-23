import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./TransitionSystem.bend as TS
import ./TraceSystem.bend as Tr
import ./TemporalTester.bend as TT

# Concrete regression witnesses mirroring `Clafer.Behavioral.KInductionExamples` (PR #431).

def counter_prefix5() -> List<&2, IntLib.Integer>:
  [ TS.counter_state(0n), TS.counter_state(1n), TS.counter_state(2n),
    TS.counter_state(3n), TS.counter_state(4n), TS.counter_state(5n) ]

def obs_counter_nonneg_and_no_lasso() -> Bool:
  +p: List<&2, IntLib.Integer> = counter_prefix5()
  Bool.and(
    Bool.and(TS.counter_is_init_path(p), TS.all_int_nonneg(p)),
    Bool.not(IntLib.int_eq(TS.counter_state(5n), TS.counter_state(2n))))

def obs_counter_bmc_refutes_lt5() -> Bool:
  Bool.and(
    TS.counter_is_init_path(counter_prefix5()),
    Bool.not(IntLib.int_lt_bool(TS.counter_state(5n), IntLib.of_nat(5n))))

# Plain 1-induction fails on `loopTS` (checked exhaustively over all 9 pairs in `LoopState^2`).
def obs_loop_plain_step1_holds() -> Bool:
  TS.loop_plain_step1_holds()

# SimplePath 2-induction succeeds on `loopTS` (base `m < 2` and all 27 triples in `LoopState^3`).
def obs_loop_simple_step2_holds() -> Bool:
  TS.loop_simple_step2_holds()

# Absent-slot observational congruence on `slotRefTS`: `slot_init` holds on `(True, 0)`,
# and `(False, 99)` vs `(False, -7)` share `slot_obs = None{}`, agree on `slot_prop`,
# and agree on `slot_trans` across target shapes `(False, 42)`, `(True, 1)`, and `(True, 0)`.
def obs_slot_ref_obs_congruence() -> Bool:
  +s0: TS.SlotRefState = TS.SlotRefState{True{}, IntLib.zero()}
  +s1: TS.SlotRefState = TS.SlotRefState{False{}, IntLib.of_nat(99n)}
  +s2: TS.SlotRefState = TS.SlotRefState{False{}, IntLib.neg_succ(6n)}
  +t_dead: TS.SlotRefState = TS.SlotRefState{False{}, IntLib.of_nat(42n)}
  +t_one: TS.SlotRefState = TS.SlotRefState{True{}, IntLib.one()}
  +t_zero: TS.SlotRefState = TS.SlotRefState{True{}, IntLib.zero()}
  Bool.and(
    TS.slot_init(s0),
    Bool.and(
      IntLib.maybe_int_eq(TS.slot_obs(s1), TS.slot_obs(s2)),
      Bool.and(
        Logic.bool_eq(TS.slot_prop(s1), TS.slot_prop(s2)),
        Bool.and(
          Logic.bool_eq(TS.slot_trans(s1, t_dead), TS.slot_trans(s2, t_dead)),
          Bool.and(
            Logic.bool_eq(TS.slot_trans(s1, t_one), TS.slot_trans(s2, t_one)),
            Logic.bool_eq(TS.slot_trans(s1, t_zero), TS.slot_trans(s2, t_zero)))))))

# Replacement (`id0` at t=0 -> `id1` at t=1) exceeds T1 `everAlive` scope 1.
def obs_replacement_within_scope1() -> Bool:
  +s_end: Tr.ScopedLatch =
    Tr.run_latch_steps([Tr.StepPair{False{}, True{}}], Tr.latch_init(True{}, False{}))
  Tr.scope_ok(s_end, Tr.user_scope(Tr.UserDecl{}, 1n))

# Reappearance (`id0` -> absent -> `id0`) stays within T1 `everAlive` scope 1.
def obs_reappearance_within_scope1() -> Bool:
  +s_end: Tr.ScopedLatch =
    Tr.run_latch_steps(
      [Tr.StepPair{False{}, False{}}, Tr.StepPair{True{}, False{}}],
      Tr.latch_init(True{}, False{}))
  Tr.scope_ok(s_end, Tr.user_scope(Tr.UserDecl{}, 1n))

# Syntactic `F -> True` relaxation on `one x : {a, b} | F p(x)` via `relax_liveness`
# evaluates to False on `one_live_trace` (even though the unrelaxed formula holds).
def obs_one_eventually_syntactic_relax() -> Bool:
  TT.eval_mini(TT.relax_liveness(TT.one_eventually_formula()), TT.ElemA{}, TT.one_live_trace())

def is_none_l2s(+m: Maybe<&2, TS.L2SState>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def check_some_trap_safe(+m: Maybe<&2, TS.L2SState>) -> Bool:
  match m:
    case None{}: False{}
    case Some{q}: Bool.and(TS.buchi_trap_inv(q), Bool.not(TS.l2s_bad(q)))

def check_some_l2s_bad(+m: Maybe<&2, TS.L2SState>) -> Bool:
  match m:
    case None{}: False{}
    case Some{q}: TS.l2s_bad(q)

# Finite-state generalized Buchi `l2s` on `BuchiTrap`:
# 1. Valid 3-step transition-checked run `BOk -> BTrap -> BTrap (snap) -> BTrap` preserves
#    `buchi_trap_inv` and keeps `l2s_bad == False{}`.
# 2. Invalid `BuchiReturn` escape path `BOk (snap) -> BTrap -> BGoal -> BOk` is rejected
#    (`None{}`) by `l2s_run_trap` because `buchi_trap_trans(BTrap{}, BGoal{}) == False{}`.
def obs_buchi_trap_l2s_safe() -> Bool:
  +q0: TS.L2SState = TS.buchi_trap_l2s_init()
  +trap_run: Maybe<&2, TS.L2SState> =
    TS.l2s_run_trap(
      [ TS.L2STrapStep{TS.BTrap{}, False{}},
        TS.L2STrapStep{TS.BTrap{}, True{}},
        TS.L2STrapStep{TS.BTrap{}, False{}} ], q0)
  +bogus_escape: Maybe<&2, TS.L2SState> =
    TS.l2s_run_trap(
      [ TS.L2STrapStep{TS.BTrap{}, True{}},
        TS.L2STrapStep{TS.BGoal{}, False{}},
        TS.L2STrapStep{TS.BOk{}, False{}} ], q0)
  Bool.and(check_some_trap_safe(trap_run), is_none_l2s(bogus_escape))

# Generalized Buchi `l2s` fair-lasso witness on infinite-state `buchiReturnInfTS`:
# 1. Transition-checked 3-step path `(BOk, 0) (snap) -> (BTrap, 1) -> (BGoal, 2) -> (BOk, 3)`
#    closes observationally (`saved_obs = Some{BOk{}}`) across distinct dead `Integer` payloads
#    and hits `l2s_bad == True{}`.
# 2. Multi-condition (`m = 2`) fairness accumulator keeps `l2s_bad == False{}` when only
#    one of two fairness obligations has been seen (`[True{}, False{}]`), flipping to `True{}`
#    only after both `[True{}, True{}]` are satisfied in the cycle.
def obs_buchi_return_l2s_bad() -> Bool:
  +s0: TS.BuchiInfState = TS.BuchiInfState{TS.BOk{}, IntLib.zero()}
  +q0: TS.L2SState = TS.l2s_init(s0, 1n)
  +inf_run: Maybe<&2, TS.L2SState> =
    TS.l2s_run_return_inf(
      [ TS.L2SInfStep{TS.BuchiInfState{TS.BTrap{}, IntLib.of_nat(1n)}, True{}},
        TS.L2SInfStep{TS.BuchiInfState{TS.BGoal{}, IntLib.of_nat(2n)}, False{}},
        TS.L2SInfStep{TS.BuchiInfState{TS.BOk{}, IntLib.of_nat(3n)}, False{}} ], q0)
  +m0: TS.L2SState = TS.l2s_init(s0, 2n)
  +m1: TS.L2SState = TS.l2s_step(m0, TS.BuchiInfState{TS.BTrap{}, IntLib.of_nat(1n)}, True{}, [True{}, False{}])
  +m2: TS.L2SState = TS.l2s_step(m1, TS.BuchiInfState{TS.BOk{}, IntLib.of_nat(2n)}, False{}, [False{}, False{}])
  +m3: TS.L2SState = TS.l2s_step(m1, TS.BuchiInfState{TS.BOk{}, IntLib.of_nat(2n)}, False{}, [False{}, True{}])
  Bool.and(
    TS.buchi_return_inf_init(s0),
    Bool.and(
      check_some_l2s_bad(inf_run),
      Bool.and(Bool.not(TS.l2s_bad(m2)), TS.l2s_bad(m3))))

# Captured-`previous` history (`prevReproTS` + `prevDecreaseTS` + `NoInitPath 2`):
# 1. `prevReproTS`: cur-only breaks `ObsCongruence` (`(Some 3, 0) -> (Some 0, 1)` holds while
#    `(Some 1, 0) -> (Some 0, 1)` fails), `prev_obs_eq` distinguishes them, and the 4-step path
#    `3 -> 0 -> 1 -> 0 -> 2` is valid from `prev_repro_init`.
# 2. `prevDecreaseTS`: a valid 1-step init path `[(None, B1), (Some B1, B0)]` exists,
#    while 2-step candidate paths fail `prev_dec_is_init_path` (`NoInitPath 2`), and init
#    `(None, 0)` never closes to `(Some 0, 0)`.
def obs_prev_history_distinguishes() -> Bool:
  +p_a: TS.PrevState = TS.PrevState{Some{3n}, 0n}
  +p_b: TS.PrevState = TS.PrevState{Some{1n}, 0n}
  +p_next: TS.PrevState = TS.PrevState{Some{0n}, 1n}
  +r0: TS.PrevState = TS.PrevState{None{}, 3n}
  +r1: TS.PrevState = TS.PrevState{Some{3n}, 0n}
  +r2: TS.PrevState = TS.PrevState{Some{0n}, 1n}
  +r3: TS.PrevState = TS.PrevState{Some{1n}, 0n}
  +r4: TS.PrevState = TS.PrevState{Some{0n}, 2n}
  +repro_valid: Bool =
    Bool.and(TS.prev_repro_init(r0),
      Bool.and(TS.prev_repro_trans(r0, r1),
        Bool.and(TS.prev_repro_trans(r1, r2),
          Bool.and(TS.prev_repro_trans(r2, r3), TS.prev_repro_trans(r3, r4)))))
  +dec1_ok: Bool =
    TS.prev_dec_is_init_path([TS.PrevBitState{None{}, TS.B1{}}, TS.PrevBitState{Some{TS.B1{}}, TS.B0{}}])
  +dec2_fail: Bool =
    Bool.not(TS.prev_dec_is_init_path([
      TS.PrevBitState{None{}, TS.B1{}},
      TS.PrevBitState{Some{TS.B1{}}, TS.B0{}},
      TS.PrevBitState{Some{TS.B0{}}, TS.B0{}}]))
  Bool.and(
    Bool.and(TS.prev_repro_trans(p_a, p_next), Bool.not(TS.prev_repro_trans(p_b, p_next))),
    Bool.and(
      Bool.and(Bool.not(TS.prev_obs_eq(p_a, p_b)), repro_valid),
      Bool.and(
        Bool.and(dec1_ok, dec2_fail),
        Bool.not(TS.prev_obs_eq(TS.PrevState{None{}, 0n}, TS.PrevState{Some{0n}, 0n})))))

# Bogus single-state loop states for `constZeroNestedTS` (`capturedNext_unregistered_admits_bogus_loop`):
# `p0 = ((0, True), False) -> p1 = ((0, False), False)`.
def bogus_nested_s0() -> TS.NestedLatchState:
  TS.NestedLatchState{IntLib.zero(), True{}, False{}}

def bogus_nested_s1() -> TS.NestedLatchState:
  TS.NestedLatchState{IntLib.zero(), False{}, False{}}

# T2 parent-lifetime cancellation witness (`compiled_cancelModel_t2_cancellation`):
# when parent dies at `t = 1` (`p1 = False`), T2 `all_lifetime_next` and `all_lifetime_always`
# both hold (`True{}`) despite `a1 = False{}`, whereas unguarded `all_next_guard` fails (`False{}`).
def obs_t2_parent_death_cancels() -> Bool:
  +life_tr: List<&2, TT.LifetimeObs> =
    [ TT.LifetimeObs{True{}, True{}, True{}},
      TT.LifetimeObs{False{}, False{}, False{}} ]
  +raw_tr: List<&2, TT.GuardObs> =
    [ TT.GuardObs{True{}, True{}},
      TT.GuardObs{False{}, False{}} ]
  Bool.and(
    Bool.and(TT.all_lifetime_next(life_tr), TT.all_lifetime_always(life_tr)),
    Bool.not(TT.all_next_guard(raw_tr)))

# Positive-monotone syntactic relaxation witness (`positive_monotone_relax_sound`):
# `all x : {a, b} | live(x) U live(x)` is positive-monotone, and relaxing `U -> W`
# preserves satisfaction soundly.
def obs_positive_monotone_relax() -> Bool:
  +f: TT.MiniCore = TT.MQuant{TT.QAll{}, TT.MStrongUntil{TT.MAtomLive{}, TT.MAtomLive{}}}
  +tr: List<&2, TT.TwoElemState> = [TT.TwoElemState{True{}, True{}}]
  Bool.and(
    TT.is_positive_monotone(f),
    Bool.and(
      TT.eval_mini(f, TT.ElemA{}, tr),
      TT.eval_mini(TT.relax_liveness(f), TT.ElemA{}, tr)))
