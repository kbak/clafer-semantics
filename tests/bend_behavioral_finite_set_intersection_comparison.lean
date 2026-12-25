-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/FiniteSetIntersection/Comparison.bend (#447).
import Clafer.Behavioral.FiniteSetIntersectionExamples

open Clafer.Behavioral.FiniteSetIntersection
open Clafer.Behavioral.FiniteSetIntersectionExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem undefined_operand_not_defined :
    ¬ ∃ p, partialInterCard .le 1 (none : Option (Set Nat)) (some ({0} : Set Nat)) = some p := by
  rintro ⟨p, hp⟩
  rw [undefined_operand_d3_counterexample.1] at hp
  cases hp

-- [utest->req~behavioral-reference-atoms~1]
def observations : List Nat :=
  [ -- 0. Finite-domain `pbCount` agrees with `#(A ∩ B)` across all 6 `CardOp`s and `k ∈ {-1, 0, 1, 5}`
    accept pb_cardOp_all_thresholds_witness,
    -- 1. `no (A₀ ∩ B₀)` agrees with 2-SAT clauses `!inA[i] ∨ !inB[i]` and `pbCount = 0`
    accept no_inter_twoSat_witness,
    -- 2. `some` / `lone` / `one` agree with PB counts across cardinalities 0, 1, 2
    accept quantifiers_zero_one_two_witness,
    -- 3. Missing domain coverage (`3 ∉ dom3` in `A ∩ B = {2, 3}`): `pbCount = 1 < 2 = #(A ∩ B)` undercounts
    accept missing_domain_coverage_counterexample,
    -- 4. D3 strict definedness: `partialInterCard .le 1 none (some {0})` is undefined (`none`, NOT `some True`)
    reject undefined_operand_not_defined,
    -- 5. Disjoint clique with slack (`|D| = 4`, sizes `[1, 2]`, `sum = 3 ≤ 4`, element `3` uncovered)
    accept disjoint_clique_slack_witness,
    -- 6. Exact disjoint clique cover (`|D| = 4`, sizes `[1, 2, 1]`, `sum = 4 = |D|`, unique cover)
    accept disjoint_clique_exact_cover_witness,
    -- 7. Over-capacity disjoint clique (`|D| = 4`, sizes `[2, 2, 1]`, `sum = 5 > 4`) is unsatisfiable
    reject disjoint_clique_over_capacity_unsat,
    -- 8. Non-disjoint boundary: overlapping subsets of `dom4` can sum to `6 > 4 = |D|`
    accept non_disjoint_clique_sum_exceeds_card_witness,
    -- 9. Strictly increasing lookup table `![10, 20, 35, 50]` preserves all 6 comparisons
    accept strict_increasing_table_witness,
    -- 10. Strictly decreasing lookup table `![50, 35, 20, 10]` flips `< ↔ >`, `≤ ↔ ≥` and preserves `=`, `≠`
    accept strict_decreasing_table_witness,
    -- 11. Plateau comparison `plateauTable 0 < plateauTable 1` (`5 < 5`) is False (mutation target!)
    reject non_strict_monotone_plateau_counterexample.2.2.1,
    -- 12. Non-strict monotonic plateau `![5, 5, 10]` breaks all 6 bi-implications against key comparisons
    accept non_strict_monotone_plateau_counterexample
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
