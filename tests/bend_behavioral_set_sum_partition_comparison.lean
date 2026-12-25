-- Standalone canonical Lean comparison oracle for
-- bend/Clafer/Behavioral/SetSumPartition/Comparison.bend (#446).
import Clafer.Behavioral.SetSumPartitionExamples

open Clafer.Behavioral Clafer.Behavioral.SetSumPartition Clafer.Behavioral.SetSumPartitionExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem bag_unweighted_indicator_disagrees_occ :
    ¬ (weightedIndicatorSum allItems
        (inheritedTargets (binModel false) bagDupTrace 0 2 bin0) itemWeightOpt =
       PrimitiveExpression.integer (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) binIntegers
        (Environment.closed bin0) 0 sumBinRefWeightExpr) := by
  rw [bag_ref_double_counts_vs_indicator.1, bag_ref_double_counts_vs_indicator.2.1]
  decide

-- [utest->req~behavioral-integer-aggregates~1]
def observations : List Nat :=
  [ -- 0. Set-reference `sum this.r.w` agrees with weighted target-membership indicator sum (`some 8`)
    accept set_ref_sum_agrees_with_indicator,
    -- 1. Unselected `none` attribute preserves both `Fold.sum.eval` and `weightedIndicatorSum` (`some 8`)
    accept unselected_none_preserves_set_ref_sum,
    -- 2. Bag-reference occurrence-indexed `sum this.r.w` with duplicate heads yields `some 10`
    accept bag_ref_double_counts_vs_indicator.1,
    -- 3. Unweighted target-membership indicator sum disagrees with bag-reference occurrence sum (`5 != 10`)
    reject bag_unweighted_indicator_disagrees_occ,
    -- 4. Multiplicity-weighted sum (`fiberCard = 2`, `2 * 5 = 10`) agrees with bag occurrence sum
    accept (And.intro bag_ref_double_counts_vs_indicator.2.2.2.1
      bag_ref_double_counts_vs_indicator.2.2.2.2),
    -- 5. `one` total functional partition satisfies `owner : T -> P` duality and `8 + 7 = 15` load conservation
    accept functional_partition_total_one_witness,
    -- 6. `lone` partial functional partition satisfies `owner : T -> Option P` and `3 + 5 = 8`, `8 + 7 = 15`
    accept functional_partition_partial_lone_witness,
    -- 7. Shared-item non-partition violates `lone` (`FunctionalPartitionPartial`) and breaks conservation (`20 > 15`)
    reject shared_item_non_partition_counterexample.1,
    -- 8. Guarded optional-parent constraint (`Constraint.nested`) is SAT with `Opt` absent
    accept optional_parent_guarded_sat_unguarded_false_unsat.2.2.1,
    -- 9. Unguarded optional-parent constraint (dropping `Opt ∈ live`, root `¬ member`) is false UNSAT
    reject optional_parent_guarded_sat_unguarded_false_unsat.2.2.2.2
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
