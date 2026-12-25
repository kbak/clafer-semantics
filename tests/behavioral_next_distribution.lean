import Clafer.Behavioral.NextDistributionExamples

/-! Regression checks for general `X`-distribution equivalences,
`extractCommonNext`, iterated `extractNextDepth`, past-disjunct factoring, and
signed past-condition coverage. -/

open Clafer.Behavioral

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-past-formulas~1]
#check Formula.not_next_defined_iff
#check Formula.not_next_denote_iff
#check Formula.not_next_satisfies_iff
#check Formula.and_next_defined_iff
#check Formula.and_next_denote_iff
#check Formula.and_next_satisfies_iff
#check Formula.or_next_defined_iff
#check Formula.or_next_denote_iff
#check Formula.or_next_satisfies_iff
#check Formula.implies_next_defined_iff
#check Formula.implies_next_denote_iff
#check Formula.implies_next_satisfies_iff
#check Formula.iff_next_defined_iff
#check Formula.iff_next_denote_iff
#check Formula.iff_next_satisfies_iff
#check Formula.xor_next_defined_iff
#check Formula.xor_next_denote_iff
#check Formula.xor_next_satisfies_iff
#check Formula.ite_next_defined_iff
#check Formula.ite_next_denote_iff
#check Formula.ite_next_satisfies_iff

#check Formula.not_next_raw_cancel_ne
#check Formula.xor_next_raw_cancel_ne
#check Formula.quant_one_not_next_cancel_ne
#check Formula.truth_next_denote_false_cancel_ne

#check Formula.extractCommonNext
#check Formula.extractCommonNext_defined_iff
#check Formula.extractCommonNext_denote_iff
#check Formula.extractCommonNext_satisfies_iff
#check Formula.extractCommonNext_size_lt
#check Formula.iterNext_defined_iff
#check Formula.iterNext_denote_iff
#check Formula.iterNext_satisfies_iff
#check Formula.extractNextDepth
#check Formula.extractNextDepth_defined_iff
#check Formula.extractNextDepth_denote_iff
#check Formula.extractNextDepth_satisfies_iff
#check Formula.extractNextDepth_fixed
#check Formula.extractNextDepth_eq_step

#check Formula.or_iff_not_implies_satisfies
#check Formula.or_next_iff_implies_next
#check Formula.implies_iff_not_or_satisfies
#check Formula.ite_iff_and_implies_satisfies
#check Formula.denote_polarity_cover
#check Formula.past_polarity_cover
#check Formula.classicalPast_polarity_iff
#check Formula.classicalPast_polarity_disjoint
#check Formula.initially_polarity_overlap
#check Formula.ite_denote_true_iff_neg_guards
#check Formula.ite_denote_true_of_cases
#check Formula.ite_classicalPast_denote_true_iff
#check Formula.ite_initially_overlap_true
#check Formula.implies_next_guard_iff
#check Formula.or_next_guard_iff

#check NextDistributionExamples.letSet_next_mutable_domain_ne
#check NextDistributionExamples.letSet_next_partial_defined_boundary
#check NextDistributionExamples.quant_next_mutable_domain_ne
#check NextDistributionExamples.eventually_or_next_ne
#check NextDistributionExamples.nested_temporal_next_always_implies
#check NextDistributionExamples.nested_double_next_implies
#check NextDistributionExamples.iff_xor_ite_next_both_signs_cancel
#check NextDistributionExamples.raw_counting_barrier_and_truth_boundaries
#check NextDistributionExamples.past_disjunct_and_initially_overlap_witness

-- Executable checks on `extractCommonNext`, `extractNextDepth`, `isPastOnly`, `isClassicalPast`.
example :
    Formula.extractCommonNext
      (Formula.ite (.next (.atom true))
        (.not (.next (.always (.atom true))))
        (.xor (.next (.eventually (.atom false))) (.next (.weakUntil (.atom true) (.atom false)))) :
        NextDistributionExamples.TwoF 0) =
    some (.ite (.atom true)
      (.not (.always (.atom true)))
      (.xor (.eventually (.atom false)) (.weakUntil (.atom true) (.atom false)))) := by
  repeat rw [Formula.extractCommonNext_eq]; simp [Formula.extractCommonNextStep]

example :
    (Formula.since (.previous (.atom true)) (.once (.atom false)) :
      NextDistributionExamples.TwoF 0).isClassicalPast = true := by
  repeat rw [Formula.isClassicalPast_eq]; simp [Formula.isClassicalPastStep]

example :
    (Formula.initially (.atom false) : NextDistributionExamples.TwoF 0).isPastOnly = true ∧
    (Formula.initially (.atom false) : NextDistributionExamples.TwoF 0).isClassicalPast = false := by
  constructor
  · repeat rw [Formula.isPastOnly_eq]; simp [Formula.isPastOnlyStep]
  · rw [Formula.isClassicalPast_eq]; rfl

#eval show IO Unit from do
  let f : NextDistributionExamples.TwoF 0 :=
    .iff (.next (.next (.atom true))) (.next (.next (.always (.atom false))))
  let (d, core) := Formula.extractNextDepth f
  unless d == 2 do
    throw (IO.userError s!"expected depth 2, got {d}")
  match core with
  | .iff (.atom true) (.always (.atom false)) => pure ()
  | _ => throw (IO.userError "unexpected extracted core")
  unless Formula.extractCommonNext core |>.isNone do
    throw (IO.userError "extracted core should be a fixpoint")
  unless (Formula.initially (.atom false) : NextDistributionExamples.TwoF 0).isPastOnly == true &&
         (Formula.initially (.atom false) : NextDistributionExamples.TwoF 0).isClassicalPast == false do
    throw (IO.userError "initially past classification mismatch")
  IO.println "behavioral next_distribution: executable extractNextDepth & past checkers passed"
