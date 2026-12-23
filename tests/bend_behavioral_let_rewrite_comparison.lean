-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/LetRewrite/Comparison.bend (#434).
import Clafer.Behavioral.LetCaptureExamples

open Clafer Clafer.Behavioral Clafer.Behavioral.LetCaptureExamples

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-integer-coercion~1]
-- [utest->req~behavioral-transition-sugar~1]
def observations : List Nat :=
  [ -- 0. Scalar increment transition (5 -> 6): `all` and `let` agree and satisfy
    accept scalar_increment_transition_agrees,
    -- 1. Guarded immediate transition (v > 0 => X (this = v + 1)): `all` and `let` agree and satisfy
    accept guarded_immediate_transition_agrees,
    -- 2. Eventual transition persistence (5 -> 6 -> 7): keeping `x = v` matches `all` (fails), dropping unsoundly passes
    accept eventual_transition_persistence_boundary,
    -- 3. Absent LHS (`no x`) under relational equality: `all` and `some => let` satisfy, bare `let` fails
    accept absent_lhs_relEq_vs_let,
    -- 4. Absent LHS (`no x`) under coerced equality: binds `v = 0` (disagrees with `some => let`)
    accept absent_lhs_coerceEq_binds_zero,
    -- 5. Absent LHS (`no x`) under strict extraction: `all`, `let extract`, and `some => let extract` are all undefined
    accept absent_lhs_extractEq_undefined,
    -- 6. Multi-valued LHS `{1, 2}` under relational equality: `all` vacuous True, bare `let` and `some => let` fail
    accept multivalued_lhs_relEq_vs_some_let,
    -- 7. Multi-valued LHS `{1, 2}` under coerced/extract equality: coerce binds sum 3, extract undefined
    accept multivalued_lhs_coerce_sums_and_extract_undefined,
    -- 8. Strict `Defined` gap (`10 / v > 0` at `x = {5}`): `let` satisfies True
    accept strict_defined_div_zero_gap.1,
    -- 9. Strict `Defined` gap (`10 / v > 0` at `x = {5}`): `all` is undefined (fails `Satisfies`)
    reject strict_defined_div_zero_gap.2.2.1,
    -- 10. Reverse strict `Defined` gap (`extract(v) = extract(v)` at `x = ∅`): `all` satisfies, `some => let` undefined
    accept (And.intro strict_defined_empty_extract_gap.1 strict_defined_empty_extract_gap.2.1),
    -- 11. Rewrite preconditions separate safe scalar increment from partial division, absent, and multi-valued cases
    accept (And.intro scalar_increment_transition_agrees.1
      (And.intro strict_defined_div_zero_gap.2.1
        (And.intro absent_lhs_relEq_vs_let.2.2 multivalued_lhs_relEq_vs_some_let.2.1)))
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
