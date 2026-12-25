-- Standalone canonical Lean comparison oracle for
-- `bend/Clafer/Behavioral/NextDistribution/Comparison.bend` (#448).
import Clafer.Behavioral.NextDistributionExamples

open Clafer Clafer.Behavioral Clafer.Behavioral.NextDistributionExamples

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-past-formulas~1]
def observations : List Nat :=
  [ -- 0. Mutable `let` domain (6 -> 5): `letSet (X eq)` holds, `X (letSet eq)` fails, `extractCommonNext = none`
    accept letSet_next_mutable_domain_ne,
    -- 1. Strict D3 `let` definedness gap under parent death (`t = 1 -> 2`)
    accept letSet_next_partial_defined_boundary,
    -- 2. Mutable quantifier domain (`all` and `some` over `{3, 4} -> ∅`)
    accept quant_next_mutable_domain_ne,
    -- 3. Non-`X` future mixed with `X` (`F p || X q` vs `X (F p || q)`)
    accept eventually_or_next_ne,
    -- 4. Nested temporal `X (G p) => X (G q)` vs `X (G p => G q)` on surviving parent
    accept (And.intro nested_temporal_next_always_implies.1 nested_temporal_next_always_implies.2.1),
    -- 5. Nested temporal `X (G p) => X (G q)` vs `X (G p => G q)` under parent death (both signs)
    accept nested_temporal_next_always_implies.2.2.1,
    -- 6. Partial undefinedness on surviving parent: `X (G p) => X (G q)` fails positive satisfaction (0)
    reject nested_temporal_next_always_implies.2.2.2.2.2.1,
    -- 7. Partial undefinedness on surviving parent: both fail `Defined` and negative satisfaction
    accept (And.intro nested_temporal_next_always_implies.2.2.2.1
      (And.intro nested_temporal_next_always_implies.2.2.2.2.1
        (And.intro nested_temporal_next_always_implies.2.2.2.2.2.2.2.1
          nested_temporal_next_always_implies.2.2.2.2.2.2.2.2))),
    -- 8. Iterated depth-2 extraction (`X (X (G p)) => X (X (F q))`) cancels at intermediate gap `t = 2`
    accept nested_double_next_implies,
    -- 9. `iff`, `xor`, `ite` of `X` subformulas under parent death in BOTH signs
    accept (And.intro (iff_xor_ite_next_both_signs_cancel true) (iff_xor_ite_next_both_signs_cancel false)),
    -- 10. Constant `.truth` negative-polarity boundary under parent death
    accept raw_counting_barrier_and_truth_boundaries.2.2,
    -- 11. `initially` `+`/`-` overlap at `¬ Starts` vs `previous` disjointness and `p || X a ↔ !p => X a`
    accept past_disjunct_and_initially_overlap_witness,
    -- 12. Frame-constant always-defined `letSet` lifting over `X` and `G` (surviving & dying parent, both signs)
    accept frameConstant_letSet_next_and_always_witness,
    -- 13. Occurrence-bag preservation (`let s = 1 ++ 1`, `sum = 2`) vs dropped `occurrencesOf` (`1`) & product (`4` vs `2`)
    accept letOcc_preservation_and_dropped_witness,
    -- 14. Shadowing hygiene (`let s = 1 ++ 1` shadowed by `let s = 5` / `all s : {5}`): hygienic `5` vs leaked `2`
    accept letOcc_shadow_hygiene_and_leak_witness
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
