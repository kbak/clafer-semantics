-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/SymmetryBreaking/Comparison.bend (#444).
import Clafer.Behavioral.SymmetryBreakingExamples

open Clafer.Behavioral Clafer.Behavioral.SymmetryBreaking Clafer.Behavioral.SymmetryBreakingExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private def reap1pPrev : Signal := fun t => t = 0 ∨ t = 3
private def reap1pCurr : Signal := fun t => t = 2 ∨ t = 3

private theorem reap1p_ok : FirstAppearRel reap1pPrev reap1pCurr := by
  rw [firstAppearRel_iff]
  have hp : firstAppear reap1pPrev = (0 : ENat) :=
    (firstAppear_eq_coe_iff _ 0).mpr ⟨Or.inl rfl, fun j hj => by omega⟩
  have hc : firstAppear reap1pCurr = (2 : ENat) :=
    (firstAppear_eq_coe_iff _ 2).mpr ⟨Or.inl rfl, fun j hj => by
      simp only [reap1pCurr]; omega⟩
  rw [hp, hc]
  exact Nat.cast_le.mpr (by decide)

private def bad1pPrev : Signal := fun t => t = 2
private def bad1pCurr : Signal := fun t => t = 0 ∨ t = 2

private theorem bad1p_reject : ¬ FirstAppearRel bad1pPrev bad1pCurr := by
  rw [firstAppearRel_iff]
  have hp : firstAppear bad1pPrev = (2 : ENat) :=
    (firstAppear_eq_coe_iff _ 2).mpr ⟨rfl, fun j hj => by simp [bad1pPrev]; omega⟩
  have hc : firstAppear bad1pCurr = (0 : ENat) :=
    (firstAppear_eq_coe_iff _ 0).mpr ⟨Or.inl rfl, fun j hj => by omega⟩
  rw [hp, hc]
  intro hle
  have h20 : 2 ≤ 0 := Nat.cast_le.mp hle
  omega

private theorem cardHigh2_strict_lt_reject :
    ¬ FirstAppearOrderedRel (fun t => t = 0) (fun t => t = 0) ((0 : Nat) < 0) :=
  boundary3_cardHigh2_strict_lt_unsat.1 (Equiv.refl _)

-- [utest->req~behavioral-identities~1]
def observations : List Nat :=
  [ -- 0. Mechanism 1: weighted blocks [4, 2] disjoint in pool 6 + singleton canonical H = 1 equivalence
    accept (And.intro mech1_weighted_blocks_disjoint_and_card (mech1_final_disjointSlice_equivalence ∅)),
    -- 1. Mechanism 2 (1-parent): reappearing `prev` at t=0,3 before `curr` at t=2,3 satisfies `FirstAppearRel`
    accept reap1p_ok,
    -- 2. Mechanism 2 (1-parent): out-of-order `curr` at t=0 before `prev` at t=2 violates `FirstAppearRel`
    reject bad1p_reject,
    -- 3. Mechanism 2 (multi-parent): `sibUnsortedTrace` fails `MultiParentFirstAppearOrdered` at (0, 1)
    reject mech2_sibModel_trace_witnesses.1,
    -- 4. Mechanism 2 (multi-parent): `sibSortedTrace` satisfies `MultiParentFirstAppearOrdered` (+ model equivalence)
    accept (And.intro mech2_sibModel_trace_witnesses.2.1 (mech2_multiParent_sibModel_asserts_and_possible_iff ∅)),
    -- 5. Unconditional LHS `Releases (prev /\ ok) ...` falsely rejects `sibSortedTrace` at (1, 2)
    reject mech2_sibModel_trace_witnesses.2.2.1,
    -- 6. Never-alive shared-parent trace `sibNeverAliveTrace` satisfies `MultiParentFirstAppearOrdered` vacuously
    accept mech2_sibModel_trace_witnesses.2.2.2,
    -- 7. Boundary 1 (non-equivariant): `nonEquivConstraint` is UNSAT under `SingleParentFirstAppearOrdered`
    reject boundary1_nonEquivariant_false_unsat.2.2,
    -- 8. Boundary 2 (single-direction): `cycModel` satisfiable unbroken, under `breakAB`, and under `breakBA`
    accept (And.intro boundary2_cyclic_mutual_ref_false_unsat.2.1
      (And.intro boundary2_cyclic_mutual_ref_false_unsat.2.2.1
        boundary2_cyclic_mutual_ref_false_unsat.2.2.2.1)),
    -- 9. Boundary 2 (cyclic double-break): `cycModel` under `breakAB /\ breakBA` is UNSAT (false UNSAT)
    reject boundary2_cyclic_mutual_ref_false_unsat.2.2.2.2,
    -- 10. Boundary 3 (`card.high = 2` strict `<`): simultaneous birth under same parent fails strict `<`
    reject cardHigh2_strict_lt_reject
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
