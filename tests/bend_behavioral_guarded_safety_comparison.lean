-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/GuardedSafety/Comparison.bend (#433).
-- Every observation index checks the EXACT SAME concrete 2-state query as Comparison.bend.
import Clafer.Behavioral.KInductionExamples

open Clafer.Behavioral Clafer.Behavioral.KInductionExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-k-induction~1]
def observations : List Nat :=
  [ -- 0. ADS deceleration holds on valid braking step (15 -> 14 under mrmActive && braking)
    accept adsDecel_concrete_steps_and_absent_speed.1,
    -- 1. ADS deceleration fails on violating accelerating step (15 -> 20 under mrmActive)
    reject adsDecel_concrete_steps_and_absent_speed.2.1,
    -- 2. Strict extraction rejects ADS deceleration when speed is absent at t (even with mrm = false)
    reject adsDecel_concrete_steps_and_absent_speed.2.2.1,
    -- 3. Strict extraction rejects ADS deceleration when speed = 15 at t and absent at t + 1 (parent alive)
    reject adsDecel_concrete_steps_and_absent_speed.2.2.2,
    -- 4. Signed T2 cancellation of `!(X p)` on parent death
    accept oneStep_t2_cancellation_and_next_imp.1,
    -- 5. Signed T2 cancellation of `X undef => X undef` on parent death
    accept oneStep_t2_cancellation_and_next_imp.2.1,
    -- 6. Strict `Defined` rejects `X undef => X undef` when parent survives
    reject oneStep_t2_cancellation_and_next_imp.2.2.1,
    -- 7. `X p => X q` fails when parent survives with p = True and q = False
    reject oneStep_t2_cancellation_and_next_imp.2.2.2.1,
    -- 8. `X p => X q` holds when parent survives with p = True and q = True
    accept oneStep_t2_cancellation_and_next_imp.2.2.2.2,
    -- 9. Nested 2-element `all {15, 8}` + nested `let` + `ite` holds on 15 -> 9 (both branches)
    accept oneStep_nested_all_let_ite_two_element.2.1,
    -- 10. Nested 2-element `all {15, 8}` + nested `let` + `ite` fails on 15 -> 12 (x = 8 fails)
    reject oneStep_nested_all_let_ite_two_element.2.2
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
