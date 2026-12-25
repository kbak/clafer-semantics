-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/L2SStrengthening/Comparison.bend (#440).
import Clafer.Behavioral.L2SStrengtheningExamples

open Clafer.Behavioral Clafer.Behavioral.L2SStrengtheningExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem nonInvRestrict_lemma_not_invariant :
    ¬ nonInvRestrictTS.FairInvariant (fun (_ : Fin 1) s => s = 1) (fun s => s ≠ 2) := by
  intro hinv
  obtain ⟨σ, hfair, ⟨t, ht⟩⟩ := nonInvariant_restrict_l2s_unsound.2.2
  exact hinv σ hfair t ht

private theorem counter_has_fair_run_refutes_no_run :
    ¬ (¬ KInductionExamples.counterTS.HasFairRun Fin.elim0) :=
  fun hno => hno counter_l2s_emptiness_unsound_infinite.2

-- [utest->req~behavioral-k-induction~1]
def observations : List Nat :=
  [ -- 0. Strengthened `l2s` proves fair safety of `strengthenTS` via 1-inductive invariant `s ≠ 2`
    accept (And.intro strengthenTS_lemma_reachInvariant strengthenTS_strengthened_l2s_proves),
    -- 1. Plain (unstrengthened) `l2s` 1-induction fails on `strengthenTS`
    reject strengthenTS_plain_l2s_step1_fails,
    -- 2. Direct `k = 1` strengthened `l2s` proves fair safety of `savedOkTS`
    accept savedOkTS_strengthened_l2s_k1_proves,
    -- 3. Strengthened `l2s` certifies fair counterexample on infinite-state `infBranchTS` without `L` invariance
    accept infBranchTS_strengthened_certifies_fair_counterexample,
    -- 4. Non-`obs`-respecting invariant `p.2 = false` breaks `FairObsCongruence` on `hiddenInvTS.restrict L`
    reject hiddenInv_restrict_breaks_fairObsCongruence.2.2.2,
    -- 5. Non-invariant `obs`-respecting `s ≠ 2` on `nonInvRestrictTS` is rejected (not a fair-run invariant)
    reject nonInvRestrict_lemma_not_invariant,
    -- 6. `vacuousFairTS` proves `NO_RUN` via `l2s` emptiness despite all finite prefixes being satisfiable
    accept vacuousFairTS_no_fair_run_despite_all_prefixes,
    -- 7. Compiled vacuity transfer (`¬ Possible ∅ → ∀ a, Asserts a`) and `assert [ 1 = 0 ]` equivalence
    accept (And.intro compiled_vacModel_emptiness_and_vacuity compiled_ads_vacuity_iff_one_eq_zero),
    -- 8. Infinite-state `feasibleInfTS` and compiled `scopedBehavioralModel` certify `HAS_RUN` / `Possible ∅`
    accept (And.intro feasibleInfTS_emptiness_certifies_hasFairRun compiled_feasibleModel_possible),
    -- 9. Infinite-state `l2s` emptiness boundary: `counterTS` has a fair run (`NO_RUN` is false)
    reject counter_has_fair_run_refutes_no_run
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
