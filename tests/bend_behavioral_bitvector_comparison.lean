-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/BitVector/Comparison.bend (#442).
import Clafer.Behavioral.BitVectorExamples

open Clafer.Behavioral Clafer.Behavioral.BitVector Clafer.Behavioral.BitVectorExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-reference-atoms~1]
def observations : List Nat :=
  [ -- 0. D3 strict empty extraction returns `none`, contrasting with S11 integer coercion (`some 0`)
    accept (And.intro d3_strict_vs_s11_integer_coercion.1 d3_strict_vs_s11_integer_coercion.2.1),
    -- 1. Strict extraction succeeds on singleton `{some 5#4}` and rejects multi-element `{some 1#4, some 2#4}`
    accept (And.intro strict_extract_witnesses.1 strict_extract_witnesses.2.2.1),
    -- 2. Modular wrapping arithmetic (`15+1=0`, `0-1=15`, `5*4=4`, `-8=8`) and bitwise NOT/AND/OR/XOR
    accept wrapping_arithmetic_and_bitwise,
    -- 3. Total SMT-LIB2 overshifts (`shl`/`lshr` -> `0#4`; `ashr` sign-bit fill `15#4` vs `0#4`) and in-range shifts (`0b1010#4` by `1#4`)
    accept (And.intro smtlib2_overshift_witnesses in_range_shift_witnesses),
    -- 4. D3 strict `udiv 5#4 0#4 = none` contrasting with SMT-LIB2 total `BitVec.smtUDiv 5#4 0#4 = 15#4`
    accept (And.intro d3_div_zero_vs_smtlib2_and_intMin.1 d3_div_zero_vs_smtlib2_and_intMin.2.2.2.2.2.2.1),
    -- 5. D3 strict `urem`/`sdiv`/`srem` at divisor `0#4` and `udiv 0#4 0#4` all return `none`
    accept (And.intro d3_div_zero_vs_smtlib2_and_intMin.2.1
      (And.intro d3_div_zero_vs_smtlib2_and_intMin.2.2.1
        (And.intro d3_div_zero_vs_smtlib2_and_intMin.2.2.2.1
          d3_div_zero_vs_smtlib2_and_intMin.2.2.2.2.1))),
    -- 6. Signed truncating div/rem and defined wrapping `sdiv INT_MIN (-1) = INT_MIN`, `srem INT_MIN (-1) = 0`
    accept (And.intro signed_truncating_div_rem_bv4
      (And.intro d3_div_zero_vs_smtlib2_and_intMin.2.2.2.2.2.2.2.2.2.1
        d3_div_zero_vs_smtlib2_and_intMin.2.2.2.2.2.2.2.2.2.2)),
    -- 7. Power-of-2 `bv4` negative rotate agrees: `rotl x (-1#4) = rotr x 1#4`
    accept (rotl_negOne_bv4_agrees_with_rotr_one 0b1001#4),
    -- 8. Non-power-of-2 `bv6` negative rotate diverges: `rotl 0b100001#6 (-1#6) = rotr 0b100001#6 1#6` is FALSE
    reject rotl_negOne_bv6_diverges.2.2.2.2,
    -- 9. Unsigned vs signed comparison (`ult 1 15`, `slt 15 1`) and `literalFits` (`-8..15` fit, `-9`/`16` rejected)
    accept (And.intro (And.intro unsigned_vs_signed_comparison_bv4.1 unsigned_vs_signed_comparison_bv4.2.1)
      literalFits_bv4_boundaries),
    -- 10. Wrapping `Fold.evalBV` (`10+10=4`, `10*10=4` mod 16) with strict missing propagation
    accept (And.intro wrapping_folds_bv4.1
      (And.intro wrapping_folds_bv4.2.1 wrapping_folds_bv4.2.2.2.2.1)),
    -- 11. Unsigned `Extreme.selectBV` (`min`/`max` of `{15#4, 1#4}`) and strict `none` on empty extremum
    accept (And.intro unsigned_extrema_and_empty_strictness.1
      (And.intro unsigned_extrema_and_empty_strictness.2.1
        unsigned_extrema_and_empty_strictness.2.2.2.1))
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
