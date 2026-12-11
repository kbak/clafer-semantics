import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../Observation/Structural.bend as Structural
import ../Observation/Examples.bend as ObsExamples
import ../Patterns/Modifiers.bend as Modifiers
import ./Lasso.bend as Lasso
import ./FiniteEval.bend as FiniteEval
import ./Composition.bend as Composition
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 22-element observation vector matching
# tests/bend_behavioral_verification_comparison.lean.
# Expected: [1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1]
# Mutated:  [1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0]

# ---------------------------------------------------------------------------
# 22 observations (0-indexed; modular leaf booleans for fast BendTT checking)
# ---------------------------------------------------------------------------

# 0. Valid cycling lasso and self-loop lasso check against Examples.model
def obs_00_a() -> Bool:
  Bool.and(
    Lasso.lasso_checks(4n, 8n, 3n, TracesExamples.model(), Examples.cycle(TracesExamples.f4_0())),
    Lasso.lasso_checks(4n, 8n, 0n, TracesExamples.model(), Examples.self_loop()))

def obs_00_b() -> Bool:
  +sl: Trace.LassoTrace<4n, 8n, 0n> = Examples.self_loop()
  +c0: Lasso.LClock<0n> = Lasso.lasso_clock(0n, TracesExamples.f1_0(), 0n)
  +c1: Lasso.LClock<0n> = Lasso.lasso_clock(0n, TracesExamples.f1_0(), 1n)
  Bool.and(Lasso.clock_starts(4n, 8n, 0n, sl, c0, TracesExamples.f8_3()),
    Bool.and(Bool.not(Lasso.clock_starts(4n, 8n, 0n, sl, c1, TracesExamples.f8_3())),
      Bool.not(Lasso.clock_ends(4n, 8n, 0n, sl, c0, TracesExamples.f8_3()))))

# 1. Out-of-range loop index, empty-state loopIndex, parent switch, and direct-type switch are rejected by admit
def obs_01() -> Nat:
  Logic.bool_to_nat(
    Bool.or(
      Bool.not(Lasso.is_none_trace(4n, 8n, 3n, Lasso.raw_admit(4n, 8n, 3n, Examples.raw_bad_loop()))),
      Bool.or(
        Bool.not(Lasso.is_none_at(0n, Lasso.loop_index(0n, 0n))),
        Bool.or(
          Bool.not(Lasso.is_none_trace(4n, 8n, 3n, Lasso.raw_admit(4n, 8n, 3n, Examples.raw_bad_parent()))),
          Bool.not(Lasso.is_none_trace(4n, 8n, 3n, Lasso.raw_admit(4n, 8n, 3n, Examples.raw_bad_type())))))))

# 2. Duplicate reference target for the same head occurrence fails lasso checks
def obs_02() -> Nat:
  Logic.bool_to_nat(
    Lasso.lasso_checks(4n, 8n, 3n, TracesExamples.model(), Examples.duplicate_target()))

# 3. starts holds at initial time zero and first loop arrival (t = 3), not on later repeats (t = 4)
def obs_03_a() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_0(), Examples.core_starts(), TracesExamples.f8_0(), 0n),
    Bool.not(Examples.eval_cycle(TracesExamples.f4_0(), Examples.core_starts(), TracesExamples.f8_0(), 4n)))

def obs_03_b() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_3(), Examples.core_starts(), TracesExamples.f8_3(), 3n),
    Bool.not(Examples.eval_cycle(TracesExamples.f4_3(), Examples.core_starts(), TracesExamples.f8_3(), 4n)))

# 4. Loop entry 2 ends context 3 at t = 3 and births it again at t = 5; always starts is false on cycle 0
def obs_04_a() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_2(), Examples.core_ends(), TracesExamples.f8_3(), 3n),
    Examples.eval_cycle(TracesExamples.f4_2(), Examples.core_starts(), TracesExamples.f8_3(), 5n))

def obs_04_b() -> Bool:
  Bool.not(
    Examples.eval_cycle(TracesExamples.f4_0(),
      Examples.core_always(Examples.core_starts()), TracesExamples.f8_0(), 0n))

# 5. Parent cancellation discharges both fNever (F false) and gTrue (G true) on cycle 0
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Examples.eval_cycle(TracesExamples.f4_0(), Examples.f_never(), TracesExamples.f8_3(), 0n),
      Examples.eval_cycle(TracesExamples.f4_0(), Examples.g_true(), TracesExamples.f8_3(), 0n)))

# 6. Persistent contexts do not discharge fNever, context death alone does not cancel X, and U rejects false left side
def obs_06_a() -> Bool:
  Bool.or(
    Examples.eval_cycle(TracesExamples.f4_0(), Examples.f_never(), TracesExamples.f8_0(), 0n),
    Examples.eval_cycle(TracesExamples.f4_0(), Examples.f_never(), TracesExamples.f8_1(), 0n))

def obs_06_b() -> Bool:
  Bool.or(
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CNext{Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}, Examples.live_this()}},
      TracesExamples.f8_3(), 0n),
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CUntil{Formula.CNot{Formula.CTruth{}}, Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}},
      TracesExamples.f8_3(), 0n))

# 7. weakUntil cancelled at parent death (t = 2) holds from t = 1 without reviving, while newly begun at t = 3 fails
def obs_07() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Examples.eval_cycle(TracesExamples.f4_0(), Examples.weak_until_absent(), TracesExamples.f8_3(), 1n),
      Bool.not(Examples.eval_cycle(TracesExamples.f4_0(), Examples.weak_until_absent(), TracesExamples.f8_3(), 3n))))

# 8. Captured head re-dereferences across step while captured target retains old value, and captured identity/parent survive absence
def obs_08_a() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_0(), Examples.captured_head(), TracesExamples.f8_3(), 3n),
    Bool.not(Examples.eval_cycle(TracesExamples.f4_0(), Examples.captured_target(), TracesExamples.f8_3(), 3n)))

def obs_08_b() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CLetSet{Formula.DThisLive{}, Formula.CNext{Formula.CAtom{Formula.AInhabited{Formula.DLocal{0n}}}}},
      TracesExamples.f8_3(), 0n),
    Bool.and(
      Bool.not(Examples.eval_cycle(TracesExamples.f4_0(),
        Formula.CNext{Examples.live_this()}, TracesExamples.f8_3(), 0n)),
      Examples.eval_cycle(TracesExamples.f4_0(),
        Formula.CNext{Formula.CAtom{Formula.AInhabited{Formula.DThisParent{}}}},
        TracesExamples.f8_3(), 0n)))

# 9. Finite quantifiers evaluate one this, lone extent 2, all empty, some empty, and no empty
def obs_09_a() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CQuant{Formula.QOne{}, Formula.DThisLive{},
        Formula.CNext{Formula.CAtom{Formula.AInhabited{Formula.DLocal{0n}}}}},
      TracesExamples.f8_3(), 0n),
    Bool.not(Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CQuant{Formula.QLone{}, Formula.DDeclLive{2n}, Formula.CTruth{}},
      TracesExamples.f8_3(), 0n)))

def obs_09_b() -> Bool:
  Bool.and(
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CQuant{Formula.QAll{}, Formula.DEmpty{}, Formula.CNot{Formula.CTruth{}}},
      TracesExamples.f8_3(), 0n),
    Bool.and(
      Bool.not(Examples.eval_cycle(TracesExamples.f4_0(),
        Formula.CQuant{Formula.QSome{}, Formula.DEmpty{}, Formula.CTruth{}},
        TracesExamples.f8_3(), 0n)),
      Examples.eval_cycle(TracesExamples.f4_0(),
        Formula.CQuant{Formula.QNo{}, Formula.DEmpty{}, Formula.CTruth{}},
        TracesExamples.f8_3(), 0n)))

# 10. Finite checker protocol separates VSatisfied, VViolated, VUnsupported, and VMalformed, and checks attached_for_obj
def obs_10_a() -> Bool:
  +m: MCS.EffectiveCore<4n> = TracesExamples.model()
  +c0: Trace.LassoTrace<4n, 8n, 3n> = Examples.cycle(TracesExamples.f4_0())
  +ctx0: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycle_ctx(TracesExamples.f4_0())
  +e3: Environment.ListEnv<8n> = Examples.env8(TracesExamples.f8_3())
  Bool.and(
    FiniteEval.check_verdict_eq(
      FiniteEval.check_at(4n, 8n, 3n, m, c0, Some{ctx0}, e3, Formula.CTruth{}, 0n),
      FiniteEval.VSatisfied{}),
    Bool.and(
      FiniteEval.check_verdict_eq(
        FiniteEval.check_at(4n, 8n, 3n, m, c0, Some{ctx0}, e3, Formula.CNot{Formula.CTruth{}}, 0n),
        FiniteEval.VViolated{}),
      Bool.and(
        FiniteEval.check_verdict_eq(
          FiniteEval.check_at(4n, 8n, 3n, m, Examples.duplicate_target(),
            Some{Examples.duplicate_target_ctx()}, e3, Formula.CTruth{}, 0n),
          FiniteEval.VMalformed{}),
        FiniteEval.check_verdict_eq(
          FiniteEval.check_at(4n, 8n, 3n, m, c0, None{}, e3, Formula.CTruth{}, 0n),
          FiniteEval.VUnsupported{}))))

def obs_10_b() -> Bool:
  +m: MCS.EffectiveCore<4n> = TracesExamples.model()
  +ctx0: Formula.ObsCtx<4n, 8n, 3n> = Examples.cycle_ctx(TracesExamples.f4_0())
  +e3: Environment.ListEnv<8n> = Examples.env8(TracesExamples.f8_3())
  Bool.and(
    FiniteEval.check_verdict_eq(
      FiniteEval.check_raw(4n, 8n, 3n, m, Examples.raw_bad_loop(), Some{ctx0}, e3, Formula.CTruth{}, 0n),
      FiniteEval.VMalformed{}),
    Bool.and(
      FiniteEval.attached_for_obj(4n, 8n, 3n, ctx0, TracesExamples.f8_3(), Examples.live_this()),
      Bool.and(
        Bool.not(FiniteEval.attached_for_obj(4n, 8n, 3n, ctx0, TracesExamples.f8_3(),
          Formula.CNext{Examples.live_this()})),
        FiniteEval.check_verdict_eq(
          FiniteEval.check_at(4n, 8n, 3n, m, Examples.bad_root_cycle(),
            Some{Examples.bad_root_cycle_ctx()}, e3, Formula.CTruth{}, 0n),
          FiniteEval.VMalformed{}))))

# 11. Mixed past/future history tracking distinguishes t = 1 vs t = 2 on singleState
def obs_11_a() -> Bool:
  +pp: Formula.CoreFormula = Formula.CPrevious{Formula.CPrevious{Formula.CTruth{}}}
  Bool.and(
    Bool.not(Examples.eval_single(pp, 1n)),
    Bool.and(
      Examples.eval_single(pp, 2n),
      Bool.and(
        Examples.eval_single(Examples.core_eventually(pp), 0n),
        Bool.not(Examples.eval_single(Examples.core_always(Formula.CNot{pp}), 0n)))))

def obs_11_b() -> Bool:
  Bool.and(
    Examples.eval_single(Formula.CPrevious{Examples.core_eventually(Formula.CTruth{})}, 1n),
    Bool.and(
      Examples.eval_single(Formula.CSince{Formula.CNot{Formula.CTruth{}}, Formula.CTruth{}}, 0n),
      Examples.eval_single(Formula.CSince{Formula.CTruth{}, Formula.CPrevious{Formula.CTruth{}}}, 1n)))

# 12. Parent gap resets parentOnce history while persistent parent retains it, and past binders preserve captures
def obs_12_a() -> Bool:
  +po: Formula.CoreFormula = Examples.parent_once_core()
  Bool.and(Examples.is_parent_once_shape(po),
    Bool.and(
      Bool.not(FiniteEval.eval_core_machine(1n, 3n, 2n,
        Examples.history_ctx(False{}), Examples.env3(TracesExamples.f3_2()), po, 2n)),
      FiniteEval.eval_core_machine(1n, 3n, 2n,
        Examples.history_ctx(True{}), Examples.env3(TracesExamples.f3_2()), po, 2n)))

def obs_12_b() -> Bool:
  Bool.and(
    Bool.not(Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CLetSet{Formula.DThisLive{},
        Formula.CPrevious{Formula.CAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DThisLive{}}}}},
      TracesExamples.f8_3(), 3n)),
    Examples.eval_cycle(TracesExamples.f4_0(),
      Formula.CQuant{Formula.QOne{}, Formula.DThisLive{},
        Formula.CPrevious{Formula.CAtom{Formula.AInhabited{Formula.DLocal{0n}}}}},
      TracesExamples.f8_3(), 3n))

# 13. Partial previous demands no atom at t = 0, is ProgUndefined at t = 1, and ProgSatisfied at t = 2
def obs_13() -> Nat:
  +pctx = Composition.smoke_pctx_missing_at_zero()
  +env = Composition.smoke_env_root()
  Logic.bool_to_nat(
    Bool.and(
      Composition.prog_verdict_eq(
        Composition.program_check(1n, 1n, 1n, pctx, Examples.prev_prog(), env, 0n),
        Composition.ProgViolated{}),
      Bool.and(
        Composition.prog_verdict_eq(
          Composition.program_check(1n, 1n, 1n, pctx, Examples.neg_prev_prog(), env, 0n),
          Composition.ProgSatisfied{}),
        Bool.and(
          Composition.prog_verdict_eq(
            Composition.program_check(1n, 1n, 1n, pctx, Examples.prev_prog(), env, 1n),
            Composition.ProgUndefined{}),
          Composition.prog_verdict_eq(
            Composition.program_check(1n, 1n, 1n, pctx, Examples.prev_prog(), env, 2n),
            Composition.ProgSatisfied{})))))

# 14. Mutation witness 1 (`1 -> 0`): partial once at t = 2 is ProgUndefined via Candidate.check_program
def obs_14() -> Nat:
  Logic.bool_to_nat(Candidate.check_once_missing_at_zero_undef())

# 15. Lowered core initializer keeps its inactive birth guard and accepts a later-undefined RHS
def obs_15() -> Nat:
  Logic.bool_to_nat(Examples.prod_undef_later_init_holds())

# 16. Full composed behavioral qualification accepts replaceable parent model (common_check on cycle 0)
def obs_16() -> Nat:
  Logic.bool_to_nat(
    Composition.common_check(4n, 8n, 3n,
      Examples.cancellation_model(), Examples.cycle_pctx(TracesExamples.f4_0())))

# 17. Full composed behavioral qualification rejects stable parent model (common_check on cycle 3)
def obs_17() -> Nat:
  Logic.bool_to_nat(
    Composition.common_check(4n, 8n, 3n,
      Examples.cancellation_model(), Examples.cycle_pctx(TracesExamples.f4_3())))

# 18. Richer inherited finality model accepts fixed trace and rejects reference target mutation
def obs_18_a() -> Bool:
  +sc: Structural.StructCore<8n> = ObsExamples.struct_model(False{}, False{})
  +core: MCS.EffectiveCore<8n> = Structural.struct_core(8n, sc)
  +fam: MCS.Family<8n> = MCS.core_family(8n, core)
  Bool.and(Structural.struct_wf_bool(8n, sc),
    Bool.and(
      Modifiers.mod_final(Modifiers.effective_mods(8n, fam, Examples.inherited_final_mods(), TracesExamples.f8_5())),
      Modifiers.holds_final(8n, 7n, 1n, core, Examples.fixed_inherited_trace(), TracesExamples.f8_5())))

def obs_18_b() -> Bool:
  +core: MCS.EffectiveCore<8n> = Structural.struct_core(8n, ObsExamples.struct_model(False{}, False{}))
  Bool.not(Modifiers.holds_final(8n, 7n, 1n, core, ObsExamples.struct_trace(False{}), TracesExamples.f8_5()))

# 19. Mutation witness 2 (`0 -> 1`): strict partial implication `¬⊤ → atom` is ProgUndefined (not ProgSatisfied)
def obs_19() -> Nat:
  Logic.bool_to_nat(Candidate.check_strict_false_implication_sat())

# 20. Cancelled partial domain satisfies both signs while a defined false atom is ProgViolated
def obs_20_a() -> Bool:
  +pctx2 = Examples.partial_table_pctx(2n, False{})
  +e3 = Examples.env8(TracesExamples.f8_3())
  Bool.and(
    Composition.prog_verdict_eq(
      Composition.program_check(4n, 8n, 3n, pctx2, Examples.prog_ev_atom0(), e3, 0n),
      Composition.ProgSatisfied{}),
    Composition.prog_verdict_eq(
      Composition.program_check(4n, 8n, 3n, pctx2, Examples.prog_not_ev_atom0(), e3, 0n),
      Composition.ProgSatisfied{}))

def obs_20_b() -> Bool:
  Composition.prog_verdict_eq(
    Composition.program_check(4n, 8n, 3n,
      Examples.partial_table_pctx(1n, False{}), Examples.prog_atom0(),
      Examples.env8(TracesExamples.f8_3()), 0n),
    Composition.ProgViolated{})

# 21. Mutation witness 3 (`1 -> 0`): strict partial domains remain ProgUndefined across all 4 partial cases
def obs_21() -> Nat:
  Logic.bool_to_nat(Candidate.check_partial_domain_cases_undef())

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-lassos~1]
# [utest->req~behavioral-finite-checker~1]
# [utest->req~behavioral-past-verification~1]
# [utest->req~behavioral-qualification~1]
# [utest->req~behavioral-past-formulas~1]
def main() -> List<&2, Nat>:
  [Logic.bool_to_nat(Bool.and(obs_00_a(), obs_00_b())),
   obs_01(),
   obs_02(),
   Logic.bool_to_nat(Bool.and(obs_03_a(), obs_03_b())),
   Logic.bool_to_nat(Bool.and(obs_04_a(), obs_04_b())),
   obs_05(),
   Logic.bool_to_nat(Bool.or(obs_06_a(), obs_06_b())),
   obs_07(),
   Logic.bool_to_nat(Bool.and(obs_08_a(), obs_08_b())),
   Logic.bool_to_nat(Bool.and(obs_09_a(), obs_09_b())),
   Logic.bool_to_nat(Bool.and(obs_10_a(), obs_10_b())),
   Logic.bool_to_nat(Bool.and(obs_11_a(), obs_11_b())),
   Logic.bool_to_nat(Bool.and(obs_12_a(), obs_12_b())),
   obs_13(),
   obs_14(),
   obs_15(),
   obs_16(),
   obs_17(),
   Logic.bool_to_nat(Bool.and(obs_18_a(), obs_18_b())),
   obs_19(),
   Logic.bool_to_nat(Bool.and(obs_20_a(), obs_20_b())),
   obs_21()]
