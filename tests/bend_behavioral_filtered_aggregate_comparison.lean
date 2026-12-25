-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/FilteredAggregate/Comparison.bend (#441).
import Clafer.Behavioral.FilteredAggregateExamples

open Clafer.Behavioral.Aggregate Clafer.Behavioral.FilteredAggregate
open Clafer.Behavioral.FilteredAggregateExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem strictIte_partial_s0_ne_12 :
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 0)) (vmRamPartial v)) ≠ some 12 := by
  rw [strictIte_unsound_on_unselected_missing.2.2.1]
  decide

private theorem filtered_partial_s1_not_isSome :
    ¬ (Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 1)) vmRamPartial).isSome := by
  rw [selected_missing_invalidates_witness.1]
  decide

private theorem filter_missing_zero_not_isSome :
    ¬ (Fold.sum.evalFiltered (Set.univ : Set VM) predMissing (fun _ => some 0)).isSome := by
  rw [filter_missing_invalidates_fold_witness.1]
  decide

private theorem empty_s2_identities_with_guarded :
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => guardedTerm .sum (some (vmHost v = 2)) (vmRamPartial v)) = some 0 := by
  rw [← foldFiltered_eq_guarded_sum]
  exact empty_selection_identities_with_missing_unselected.1

private theorem guarded_total_s0_sum :
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => guardedTerm .sum (some (vmHost v = 0)) (vmRamTotal v)) = some 12 := by
  rw [← foldFiltered_eq_guarded_sum]
  exact strictIte_agrees_when_total.1

-- [utest->req~behavioral-integer-aggregates~1]
def observations : List Nat :=
  [ -- 0. `evalFiltered .sum` on partial VM-packing server 0 = `some 12`
    accept strictIte_unsound_on_unselected_missing.1,
    -- 1. `evalFiltered .product` on partial VM-packing server 0 = `some 32`
    accept strictIte_unsound_on_unselected_missing.2.2.2.1,
    -- 2. Naive `strictIteTerm` fold on partial VM-packing server 0 != `some 12` (returns `none`)
    reject strictIte_partial_s0_ne_12,
    -- 3. `strictIteTerm` agrees on total VM-packing server 0 (`sum = 12`, `product = 32`)
    accept (And.intro strictIte_agrees_when_total.2.1 strictIte_agrees_when_total.2.2.2.1),
    -- 4. Selected VM (`vm2` on server 1) with `ram = none` makes `evalFiltered` undefined
    reject filtered_partial_s1_not_isSome,
    -- 5. Empty server 2 yields `some 0` (`sum`) and `some 1` (`product`) despite missing unselected `vm2`
    accept (And.intro empty_selection_identities_with_missing_unselected.1
      empty_selection_identities_with_missing_unselected.2.1),
    -- 6. Undefined filter `predMissing` invalidates fold even when every body value is `some 0`
    reject filter_missing_zero_not_isSome,
    -- 7. Inverted set-reference `hostedSet 0` agrees with `evalFiltered` (`some 12`)
    accept (And.intro vm_packing_inverse_setRef_witness.1
      (vm_packing_inverse_setRef_witness.2.1.trans vm_packing_inverse_setRef_witness.2.2)),
    -- 8. Bag reference `bagRefTarget` double-counts `vm0` (`16 != 12`), disagreeing with `evalFiltered`
    reject bag_reference_double_counts_witness.2.1,
    -- 9. Candidate guarded-term lowering on partial VM-packing server 0 (`sum = some 12`)
    accept strictIte_unsound_on_unselected_missing.2.1,
    -- 10. Candidate guarded-term lowering on partial VM-packing server 0 (`product = some 32`)
    accept strictIte_unsound_on_unselected_missing.2.2.2.2.1,
    -- 11. Candidate guarded-term lowering on total VM-packing server 0 (`sum = some 12`)
    accept guarded_total_s0_sum,
    -- 12. Candidate guarded-term lowering on empty server 2 with missing unselected `vm2` (`sum = some 0`)
    accept empty_s2_identities_with_guarded
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
