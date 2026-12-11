-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Traces/Comparison.bend (V2-06).
import Clafer.Behavioral.Examples
import Clafer.Behavioral.Lifetime
import Clafer.Behavioral.PastExamples
import Clafer.Behavioral.Trace
import Clafer.Behavioral.Snapshot

open Clafer Clafer.Behavioral

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private instance (k : Fin 4) : DecidablePred (Examples.phaseLive k) := fun x => by
  unfold Examples.phaseLive
  infer_instance

private instance (t : Nat) (x : Fin 8) : Decidable (x ∈ Examples.cycling.live t) := by
  simp only [Examples.cycling, Set.mem_ofPred_eq]
  infer_instance

private instance (t : Nat) (d : Fin 4) (x y : Fin 8) :
    Decidable (Examples.cycling.deref t d x y) := by
  unfold Examples.cycling Examples.phaseDeref
  infer_instance

private instance (t : Nat) (x : Fin 8) : Decidable (Examples.cycling.Ends t x) := by
  unfold Trace.Ends
  infer_instance

private instance (t : Nat) (p x : Fin 8) : Decidable (Examples.cycling.ParentAt t p x) := by
  unfold Trace.ParentAt
  infer_instance

-- [itest->req~behavioral-structural-compatibility~1]
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-traces~1]
-- [utest->req~behavioral-identities~1]
-- [utest->req~behavioral-snapshot-bridge~1]
-- [utest->req~behavioral-past-foundation~1]
def observations : List Nat :=
  [ -- 0. `cycling` trace is admissible for `Examples.model`
    accept (P := Examples.cycling.Admissible Examples.model)
      Examples.cycling_admissible,
    -- 1. Bag head 3 starts at 0, ends at 0, and starts again on reappearance at 3
    accept (P := Examples.cycling.Starts 0 3 ∧ Examples.cycling.Ends 0 3 ∧
        Examples.cycling.Starts 3 3)
      ⟨(Examples.cycling.starts_zero 3).mpr (by decide),
        by decide,
        (Examples.cycling.starts_succ 2 3).mpr (by decide)⟩,
    -- 2. Head 3 keeps parent 1 across reappearance while changing deref target 5 -> 6
    accept (P := Examples.cycling.ParentAt 0 1 3 ∧ Examples.cycling.ParentAt 3 1 3 ∧
        Examples.cycling.deref 0 2 3 5 ∧ Examples.cycling.deref 3 2 3 6 ∧
        ¬ Examples.cycling.deref 3 2 3 5)
      (by decide),
    -- 3. Parent 2 replaces parent 1 at time 2 (child 3 absent); parent 1 returns at time 3
    accept (P := Examples.cycling.Starts 2 2 ∧ Examples.cycling.Ends 2 2 ∧
        Examples.cycling.Starts 3 1 ∧ 1 ∉ Examples.cycling.live 2 ∧
        2 ∈ Examples.cycling.live 2 ∧ 3 ∉ Examples.cycling.live 2)
      ⟨(Examples.cycling.starts_succ 1 2).mpr (by decide),
        by decide,
        (Examples.cycling.starts_succ 2 1).mpr (by decide),
        by decide, by decide, by decide⟩,
    -- 4. Orphan trace (child 3 live at time 2 while parent 1 is absent) is invalid
    reject (P := Examples.orphan.Valid Examples.model)
      (fun h =>
        have bad := h.parent_live 2 3 1 (Or.inr ⟨rfl, rfl⟩) rfl
        (by simp only [Examples.orphan, Set.mem_ofPred_eq]; decide :
          ¬ (1 ∈ Examples.orphan.live 2)) bad),
    -- 5. Dangling dereference trace (absent head 3 to unused target 7 at time 1) is invalid
    reject (P := Examples.dangling.Valid Examples.model)
      (fun h =>
        have bad := ((h.states 1).typed.2 2 3 7 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)).1.1
        (by decide : 3 ∉ Examples.cycling.live 1) bad),
    -- 6. Constant bag correspondence, admissibility, starts only at 0, and never ends
    accept (P := StaticCorrespondence (Verification.Examples.refs false)
          (Verification.realize Verification.Examples.bag) Examples.ConstantBag.identities ∧
        Examples.ConstantBag.correspondence.constant.Admissible
          (Verification.Examples.refs false) ∧
        (∀ t x, Examples.ConstantBag.correspondence.constant.Starts t x ↔ t = 0) ∧
        (∀ t x, ¬ Examples.ConstantBag.correspondence.constant.Ends t x))
      ⟨Examples.ConstantBag.correspondence,
        Examples.ConstantBag.correspondence.constant_admissible
          Verification.Examples.refs_valid Verification.Examples.refs_supported
          Verification.Examples.bag_satisfies,
        Examples.ConstantBag.correspondence.constant_starts,
        Examples.ConstantBag.correspondence.constant_never_ends⟩,
    -- 7. Constant inheritance correspondence and admissibility
    accept (P := StaticCorrespondence Verification.Examples.inheritance
          (Verification.realize Verification.Examples.nested)
          Examples.ConstantInheritance.identities ∧
        Examples.ConstantInheritance.correspondence.constant.Admissible
          Verification.Examples.inheritance)
      ⟨Examples.ConstantInheritance.correspondence,
        Examples.ConstantInheritance.correspondence.constant_admissible
          Verification.Examples.inheritance_valid Verification.Examples.inheritance_supported
          Verification.Examples.nested_satisfies⟩,
    -- 8. Strong previous fails at time zero
    reject (P := Lifetime.previous (fun _ => True) (fun _ => True) 0)
      PastExamples.strong_previous_at_zero,
    -- 9. Weak previous holds vacuously at time zero
    accept (P := Lifetime.weakPrevious (fun _ => True) (fun _ => False) 0)
      PastExamples.weak_previous_at_zero,
    -- 10. `once` includes current time 0
    accept (P := Lifetime.once (fun _ => True) (fun j => j = 0) 0)
      PastExamples.once_includes_now,
    -- 11. `historically` includes current time 0 (fails when body fails at 0)
    reject (P := Lifetime.historically (fun _ => True) (fun j => j ≠ 0) 0)
      PastExamples.historically_includes_now,
    -- 12. `since` and `triggered` include current time 0
    accept (P := Lifetime.since (fun _ => True) (fun _ => False) (fun j => j = 0) 0 ∧
        ¬ Lifetime.triggered (fun _ => True) (fun _ => True) (fun _ => False) 0)
      ⟨PastExamples.since_includes_now, PastExamples.triggered_includes_now⟩,
    -- 13. Late-born child observes parent history before child birth
    accept (P := Lifetime.once (fun _ => True) (fun j => j = 0) 2 ∧
        ¬ Lifetime.once (fun j => 2 ≤ j) (fun j => j = 0) 2)
      PastExamples.parent_history_before_child_birth,
    -- 14. Strong previous resets at parent birth
    reject (P := Lifetime.previous (fun j => j ≠ 1) (fun j => j = 1) 2 ∨
        ¬ Temporal.previous (fun j => j = 1) 2)
      (fun h => h.elim PastExamples.previous_resets_at_parent_birth.2
        (· PastExamples.previous_resets_at_parent_birth.1)),
    -- 15. Mutation witness (`1 -> 0`): parent-bounded `always` stops at parent absence (`d = 2`)
    -- while naive global `∀ t, P t → a t` fails at `t = 3` after parent reappearance
    accept (P := Lifetime.always (fun t => t % 4 ≠ 2) (fun t => t % 4 ≠ 3) 0 ∧
        ¬ (∀ t, t % 4 ≠ 2 → t % 4 ≠ 3))
      ⟨(Lifetime.always_before_end (P := fun t => t % 4 ≠ 2) (a := fun t => t % 4 ≠ 3)
          (t := 0) (d := 2) (by decide) (by decide)).mpr (fun j _ hlt _ => by omega),
        fun h => h 3 (by decide) rfl⟩,
    -- 16. `once` forgets old lifetime across parent absence
    reject (P := Lifetime.once (fun j => j ≠ 1) (fun j => j = 0) 2 ∨
        ¬ Temporal.once (fun j => j = 0) 2)
      (fun h => h.elim PastExamples.once_forgets_old_lifetime.2
        (· PastExamples.once_forgets_old_lifetime.1)),
    -- 17. `since` forgets old lifetime across parent absence
    reject (P := Lifetime.since (fun j => j ≠ 1) (fun _ => True) (fun j => j = 0) 2 ∨
        ¬ Temporal.since (fun _ => True) (fun j => j = 0) 2)
      (fun h => h.elim PastExamples.since_forgets_old_lifetime.2
        (· PastExamples.since_forgets_old_lifetime.1)),
    -- 18. `historically` and `triggered` forget old lifetime across parent absence
    accept (P := Lifetime.historically (fun j => j ≠ 1) (fun j => j ≠ 0) 2 ∧
        Lifetime.triggered (fun j => j ≠ 1) (fun _ => False) (fun j => j ≠ 0) 2)
      ⟨PastExamples.historically_forgets_old_lifetime,
        PastExamples.triggered_forgets_old_lifetime⟩,
    -- 19. Equal single-predecessor lasso clock states can still have different nested past
    accept (P := PastExamples.singleState.clock 1 = PastExamples.singleState.clock 2 ∧
        ¬ Temporal.previous (Temporal.previous (fun _ => True)) 1 ∧
        Temporal.previous (Temporal.previous (fun _ => True)) 2)
      PastExamples.equal_clock_different_past ]

theorem observations_exact :
    observations = [1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1] := rfl

def main : IO Unit :=
  IO.println (repr observations)
