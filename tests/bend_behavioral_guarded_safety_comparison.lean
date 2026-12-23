-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/GuardedSafety/Comparison.bend (#433).
import Clafer.Behavioral.KInductionExamples

open Clafer.Behavioral Clafer.Behavioral.KInductionExamples
open Clafer.Behavioral.TemporalTester Clafer.Behavioral.TraceSystem

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private def adsBadS0 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
  ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 15⟩

private def adsBadS1 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
  ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 20⟩

private theorem ads_bad_accel_fails :
    ¬ SafetyDuality.evalOneStepSatisfies adsIds adsObs adsDecelAssertion
        adsDecelAssertion_isOneStep true (.closed (Sum.inl 1)) adsBadS0 adsBadS1 := by
  have hs0 : adsSpeedSet adsBadS0 = {Sum.inr 15} := by ext y; simp [adsSpeedSet, adsBadS0]
  have hsBad : adsSpeedSet adsBadS1 = {Sum.inr 20} := by ext y; simp [adsSpeedSet, adsBadS1]
  rintro ⟨_, htr⟩
  rcases htr with (hmrm | hpos) | hnext
  · exact hmrm (by simp [adsObs, adsBadS0])
  · exact hpos ⟨15, hs0, by omega⟩
  · have hp : stateParentPresent adsIds (Sum.inl 1) adsBadS1 := Or.inr ⟨Sum.inl 0, rfl, by simp [adsBadS1]⟩
    obtain ⟨v, hv, hlt⟩ := hnext hp (Sum.inr 20) (by simp [hsBad]) 15 hs0
    have hv20 : v = 20 := (Sum.inr.inj hv).symm
    omega

-- [utest->req~behavioral-k-induction~1]
def observations : List Nat :=
  [ -- 0. ADS deceleration assertion proved at k=1 on unbounded Int speed
    accept adsDecel_oneStep_kInduction_proves,
    -- 1. ADS deceleration assertion fails on accelerating step (15 -> 20)
    reject ads_bad_accel_fails,
    -- 2. Signed T2 cancellation of `!(X p)` on parent death
    accept oneStep_t2_cancellation_and_next_imp.1,
    -- 3. Signed T2 cancellation of `X undef => X undef` on parent death
    accept oneStep_t2_cancellation_and_next_imp.2.1,
    -- 4. Strict `Defined` rejects `X undef => X undef` when parent survives
    reject oneStep_t2_cancellation_and_next_imp.2.2.1,
    -- 5. `X p => X q` fails when parent survives with p = True and q = False
    reject oneStep_t2_cancellation_and_next_imp.2.2.2.1,
    -- 6. `X p => X q` holds when parent survives with p = True and q = True
    accept oneStep_t2_cancellation_and_next_imp.2.2.2.2,
    -- 7. Nested `all` + nested `let` + `ite` over `X (stateLocal)` holds while undefined guard is rejected
    accept oneStep_nested_all_let_ite_and_undef_guard
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
