-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/QuantifierPruning/Comparison.bend (#445).
import Clafer.Behavioral.QuantifierPruningExamples

open Clafer Clafer.Behavioral Clafer.Behavioral.QuantifierPruningExamples

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-formula-denotation~1]
def observations : List Nat :=
  [ -- 0. Dead-branch `implies` with defined body agrees with `truth` in both signs and satisfies `true`
    accept (And.intro dead_implies_defined_vs_undef.1 dead_implies_defined_vs_undef.2.1),
    -- 1. Dead-branch `implies` with undefined body (`(1 = 2) => (10 / 0 > 0)`) fails `Satisfies true` (mutation-sensitive!)
    reject dead_implies_defined_vs_undef.2.2.1,
    -- 2. Dead-branch `and` (`(1 = 2) && b`): defined agrees with `!truth` in both signs (satisfies `false`), undefined fails both signs
    accept (And.intro dead_and_defined_vs_undef.1
      (And.intro dead_and_defined_vs_undef.2.1
        (And.intro dead_and_defined_vs_undef.2.2.1 dead_and_defined_vs_undef.2.2.2.1))),
    -- 3. Dead-branch `or` (`(1 = 1) || b`): defined agrees with `truth` in both signs (satisfies `true`), undefined fails both signs
    accept (And.intro dead_or_defined_vs_undef.1
      (And.intro dead_or_defined_vs_undef.2.1
        (And.intro dead_or_defined_vs_undef.2.2.1 dead_or_defined_vs_undef.2.2.2.1))),
    -- 4. Static singleton inequality with at least one non-empty (`{1} = {2}` and `{1} = ∅` false, guarded `!truth` holds)
    accept (And.intro static_singleton_and_optional_empty_boundary.1
      (And.intro static_singleton_and_optional_empty_boundary.2.1
        (And.intro static_singleton_and_optional_empty_boundary.2.2.2.1
          static_singleton_and_optional_empty_boundary.2.2.2.2.1))),
    -- 5. Optional empty singleton boundary (`∅ = ∅` is `some True`, guarded `!truth` fails)
    accept (And.intro static_singleton_and_optional_empty_boundary.2.2.1
      static_singleton_and_optional_empty_boundary.2.2.2.2.2),
    -- 6. 3-element `{1, 2, 3}` symmetric-pair folding for `all` (`disj` holds, non-`disj` fails on `(1, 1)`)
    accept (And.intro symm_fold_all_some_no_agrees.1
      (And.intro symm_fold_all_some_no_agrees.2.1
        (And.intro symm_fold_all_some_no_agrees.2.2.1 symm_fold_all_some_no_agrees.2.2.2.1))),
    -- 7. 3-element `{1, 2, 3}` symmetric-pair folding for `some` and `no`
    accept (And.intro symm_fold_all_some_no_agrees.2.2.2.2.1
      (And.intro symm_fold_all_some_no_agrees.2.2.2.2.2.1
        (And.intro symm_fold_all_some_no_agrees.2.2.2.2.2.2.1
          symm_fold_all_some_no_agrees.2.2.2.2.2.2.2))),
    -- 8. Boundary 1: `one` and `lone` fail under symmetric-pair folding on `{1, 2}`
    accept one_and_lone_disj_fold_boundary,
    -- 9. Boundary 2: truth-symmetric, definedness-asymmetric `(10 / u = 10) || True` fails under folding on `{1, 0}`
    accept defined_asymm_fold_boundary,
    -- 10. Boundary 3: non-associative decimal rounding product `(4 ⊗ 6) ⊗ 7 = 1` vs `(7 ⊗ 6) ⊗ 4 = 2` on `{4, 7}`
    accept roundMul10_primitive_fold_boundary,
    -- 11. Diagonal boundary: domain-restricted `disj` holds on `10 / (u - v)`, guarded `u ≠ v => body` undefined
    accept disj_guard_diagonal_definedness_boundary
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
