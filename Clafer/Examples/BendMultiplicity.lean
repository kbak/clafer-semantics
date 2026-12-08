module

public import Clafer.Examples.Walkthrough

/-!
# Canonical finite containment forests

SoSyM §§5.3–5.4 and §6.2.3/Figure 23: local multiplicity is per parent.
List positions identify parents; each count denotes a disjoint consecutive
block of child identities. Ownership is built in, while multiplicity is checked.
The parent declaration is unrestricted, permitting any number of parents.
-/

@[expose] public section
namespace Clafer.Examples.BendMultiplicity
open Semantics Verification DPGraph.Predicates

def model (optionalChild : Bool) : EffectiveCore 3 :=
  { Walkthrough.model with family :=
    { Walkthrough.model.family with multiplicity := fun d =>
      if d = 1 then unrestricted
      else if d = 2 then if optionalChild then optional else one
      else one } }

theorem model_valid (optionalChild : Bool) : (model optionalChild).WellFormed := by
  cases optionalChild <;>
    exact admitted_wellFormed _ Walkthrough.certificate (by decide) (by decide)

theorem model_supported (optionalChild : Bool) : (model optionalChild).Supported := by
  cases optionalChild <;> exact admitted_supported _ Walkthrough.certificate (by decide)

-- [impl->req~bend-local-multiplicity~1]
/-- The same count vector consumed by Bend, expanded to actual object/link tables. -/
def configuration (counts : List Nat) : Candidate 3 where
  size := 1 + counts.length + counts.sum
  root := ⟨0, by omega⟩
  head d x := (d == 0 && x.val == 0) ||
    (d == 1 && 1 ≤ x.val && x.val ≤ counts.length) ||
    (d == 2 && 1 + counts.length ≤ x.val)
  contains d p x :=
    (d == 1 && p.val == 0 && 1 ≤ x.val && x.val ≤ counts.length) ||
    (d == 2 && 1 ≤ p.val && p.val ≤ counts.length &&
      1 + counts.length + (counts.take (p.val - 1)).sum ≤ x.val &&
      x.val < 1 + counts.length + (counts.take (p.val - 1)).sum +
        counts[p.val - 1]?.getD 0)
  deref _ _ _ := false

def verdict (optionalChild : Bool) (counts : List Nat) : Bool :=
  check (model optionalChild) (configuration counts)

-- [proof->req~bend-local-multiplicity~1]
/-- Existing Lean correctness, not a theorem relating Bend and Lean encodings. -/
theorem verdict_correct (optionalChild : Bool) (counts : List Nat) :
    verdict optionalChild counts = true ↔
      StructuralSatisfies (model optionalChild) (realize (configuration counts)) :=
  check_correct _ _ (model_valid _) (model_supported _)

-- [proof->req~bend-local-multiplicity~1]
theorem phone_camera_outcomes :
    verdict true [0] = true ∧ verdict true [1] = true ∧ verdict true [2] = false := by
  decide

theorem per_parent_witness : verdict false [1, 1] = true := by decide
theorem cross_parent_counterexample : verdict false [2, 0] = false := by decide
theorem empty_parents : verdict false [] = true ∧ verdict true [] = true := by decide

end Clafer.Examples.BendMultiplicity
