-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/KInduction/Comparison.bend (PR #431).
import Clafer.Behavioral.KInductionExamples

open Clafer.Behavioral Clafer.Behavioral.KInductionExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem replacement_not_le_one :
    ¬ ({x | x ∈ (TraceSystem.liftScoped replacementTrace 1).everAlive ∧ x ≠ 0}.encard ≤ 1) := by
  rw [replacement_exceeds_everAlive_scope]
  decide

-- [utest->req~behavioral-k-induction~1]
def observations : List Nat :=
  [ -- 0. Unbounded counter `x >= 0` holds and admits no lasso
    accept (And.intro counter_nonneg counter_no_lasso),
    -- 1. Unbounded counter BMC certifies counterexample to `x < 5` at `k = 5`
    accept counter_refutes_lt5,
    -- 2. Plain 1-induction fails on `loopTS`
    reject loopTS_plain_step1_fails,
    -- 3. 2-induction with `SimplePath` proves `loopTS`
    accept loopTS_simple_step2_proves,
    -- 4. Observational congruence canonicalizes absent-slot `Int` references
    accept (And.intro slotRef_congruence slotRef_obs_simple_proves),
    -- 5. Replacement (`id0 -> id1`) fails T1 `everAlive` scope 1
    reject replacement_not_le_one,
    -- 6. Reappearance (`id0 -> absent -> id0`) stays within T1 `everAlive` scope 1
    accept reappearance_within_everAlive_scope,
    -- 7. Syntactic `F -> True` relaxation fails on `one x : {a, b} | F p(x)`
    reject one_eventually_syntactic_relax_unsound.2,
    -- 8. Finite-state generalized Büchi `l2s` proves `buchiTrapTS` fair safety
    accept buchiTrap_l2s_proves_fair_safety,
    -- 9. Generalized Büchi `l2s` certifies fair-lasso counterexample on `buchiReturnInfTS`
    accept buchiReturnInf_l2s_certifies_fair_counterexample,
    -- 10. Captured-`previous` history restores `ObsCongruence` and blocks `loop = 0`
    accept (And.intro prevRepro_prevObs_obsCongruence prevDecrease_noInitPath2_and_no_lasso),
    -- 11. Registered captured-`next` inner edge latch blocks bogus 1-state loop
    reject capturedNext_registered_prevents_bogus_lasso.2,
    -- 12. T2 parent-lifetime cancellation proves nested `X` assertion on parent death
    accept compiled_cancelModel_t2_cancellation,
    -- 13. Positive-monotone syntactic liveness relaxation (`U -> W` under `all`) is sound
    accept positive_monotone_relax_sound
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
