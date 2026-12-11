-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Formulas/Comparison.bend (V2-07).
import Clafer.Behavioral.FormulaExamples
import Clafer.Behavioral.IntegerObservationExamples
import Clafer.Behavioral.ArithmeticExamples
import Clafer.Behavioral.AggregateExamples

open Clafer Clafer.Behavioral

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~behavioral-integer-coercion~1]
-- [itest->req~behavioral-integer-arithmetic~1]
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
-- [utest->req~behavioral-integer-aggregates~1]
def observations : List Nat :=
  [ -- 0. Mutation witness (`1 -> 0`): both `F error` and `¬(F error)` hold when parent 1 is absent at `t = 2`
    accept (P := (FormulaExamples.error.eventually : FormulaExamples.F 0).denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
        FormulaExamples.error.eventually.not.denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.source 0)
      FormulaExamples.both_polarities,
    -- 1. Late negation after lifetime lowering fails for `¬(F error)` under parent absence
    reject (P := ((FormulaExamples.error.eventually : FormulaExamples.F 0).lower.not).eval
          Examples.cycling FormulaExamples.noError FormulaExamples.source 0)
      FormulaExamples.late_negation_rejected,
    -- 2. Nested triple negation preserves signed polarity
    accept (P := (FormulaExamples.error.eventually.not.not.not : FormulaExamples.F 0).denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.source 0)
      FormulaExamples.nested_negation,
    -- 3. Under a persistent parent (`machine`), `F error` and `¬(F error)` cannot both hold
    reject (P := (Formula.eventually (.atom ()) : FormulaExamples.F 0).denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.machine 0 ∧
        (Formula.eventually (.atom ()) : FormulaExamples.F 0).not.denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.machine 0)
      (FormulaExamples.persistent_no_both () 0),
    -- 4. Root context has persistent obligations so `F error` is rejected
    reject (P := (FormulaExamples.error.eventually : FormulaExamples.F 0).denote
          Examples.cycling FormulaExamples.noError true (.closed 0) 0)
      FormulaExamples.root_eventually_false,
    -- 5. Attachment context matters, source death does not cancel `X`, and `G` does not resume across gaps
    accept (P := ((FormulaExamples.error.eventually : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (FormulaExamples.error.eventually : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.machine 0) ∧
        (¬ (FormulaExamples.error.next : FormulaExamples.F 0).denote
          Examples.cycling FormulaExamples.noError true FormulaExamples.source 0) ∧
        ((FormulaExamples.error.always : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.beforeGap true FormulaExamples.source 0 ∧
          ¬ (FormulaExamples.error.always : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.beforeGap true FormulaExamples.source 3))
      ⟨FormulaExamples.attachment_matters,
        FormulaExamples.source_death_does_not_cancel,
        FormulaExamples.no_resumption⟩,
    -- 6. Quantified sign distribution (`all`/`some`/`no`) and empty-domain quantifier boundaries
    accept (P := ((Formula.quant .all () FormulaExamples.error.eventually.not :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.quant .some () FormulaExamples.error.eventually :
            FormulaExamples.F 0).not.denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.quant .no () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0) ∧
        ((Formula.quant .all () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.emptyDomain true FormulaExamples.source 0 ∧
          ¬ (Formula.quant .some () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.emptyDomain true FormulaExamples.source 0 ∧
          (Formula.quant .no () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.emptyDomain true FormulaExamples.source 0 ∧
          ¬ (Formula.quant .one () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.emptyDomain true FormulaExamples.source 0 ∧
          (Formula.quant .lone () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.emptyDomain true FormulaExamples.source 0))
      ⟨FormulaExamples.quantified_cancellation, FormulaExamples.empty_quantifiers⟩,
    -- 7. Exact cardinality quantifiers `one` and `lone` act as sign-distribution barriers
    accept (P := ((Formula.quant .one () FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (Formula.quant .one () FormulaExamples.error.eventually :
            FormulaExamples.F 0).not.denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (Formula.quant .one () FormulaExamples.error.eventually.not :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0) ∧
        (Formula.quant .lone () FormulaExamples.error.eventually :
          FormulaExamples.F 0).not.denote
          Examples.cycling FormulaExamples.twoChoices true FormulaExamples.source 0)
      ⟨FormulaExamples.one_barrier, FormulaExamples.lone_barrier⟩,
    -- 8. Signed Boolean expansions, `U`/`W` boundaries, and `initially`/`finally` anchor boundaries
    accept (P := ((Formula.implies FormulaExamples.error.eventually (.not .truth) :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.iff FormulaExamples.error.eventually FormulaExamples.error.eventually.not :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.xor FormulaExamples.error.eventually FormulaExamples.error.eventually :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.ite FormulaExamples.error.eventually (.not .truth) .truth :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0) ∧
        ((Formula.strongUntil .truth FormulaExamples.error :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (Formula.strongUntil FormulaExamples.error FormulaExamples.error :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (Formula.weakUntil .truth FormulaExamples.error :
            FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.machine 0) ∧
        (¬ (FormulaExamples.error.initially : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (FormulaExamples.error.initially : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 3 ∧
          (FormulaExamples.error.initially.not : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 3 ∧
          ¬ (FormulaExamples.error.finally : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          (FormulaExamples.error.finally : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true (.closed 0) 0))
      ⟨FormulaExamples.boolean_expansions,
        FormulaExamples.until_and_weak_boundaries,
        FormulaExamples.anchor_boundaries⟩,
    -- 9. Time-spanning environments: capture survives absence, bag heads stay distinct, nested bindings push cleanly
    accept (P := ((Formula.letSet .this (.next (.atom (.inhabited (.var 0)))) :
            FormulaExamples.SF 0).denote
            Examples.cycling FormulaExamples.sets true FormulaExamples.source 0 ∧
          ¬ (Formula.letSet .this (.next (.atom (.equal (.var 0) .this))) :
            FormulaExamples.SF 0).denote
            Examples.cycling FormulaExamples.sets true FormulaExamples.source 0) ∧
        ((SetExpr.var 0 : SetExpr (Fin 4) 1).eval
            Examples.model Examples.cycling (FormulaExamples.source.push {3, 4}) 1 = {3, 4} ∧
          (3 : Fin 8) ≠ 4) ∧
        (((FormulaExamples.source.push {3}).push {5}).lookup 0 = {5} ∧
          ((FormulaExamples.source.push {3}).push {5}).lookup 1 = {3} ∧
          ((FormulaExamples.source.push {3}).push {5}).this = 3))
      ⟨FormulaExamples.capture_survives_absence,
        FormulaExamples.captured_bag_heads,
        FormulaExamples.nested_capture⟩,
    -- 10. Absent integer set coerces to `0` while remaining distinct from `{0}`
    accept (P := IntegerObservation.coerce IntegerObservationExamples.integers ∅ = some 0 ∧
        ((∅ : Set Int) ≠ {0} ∧
          IntegerObservation.coerce IntegerObservationExamples.integers ∅ =
            IntegerObservation.coerce IntegerObservationExamples.integers {0}))
      ⟨IntegerObservationExamples.absent_contributes_zero,
        IntegerObservationExamples.absent_stays_distinct⟩,
    -- 11. Strict scalar extraction rejects the empty set (`extract ∅ = none`)
    reject (P := (IntegerObservationExamples.integers.extract ∅).isSome = true)
      (fun h => by
        rw [IntegerObservationExamples.strict_extraction_unchanged.1] at h
        cases h),
    -- 12. Finite integer-set coercion sums distinct targets once
    accept (P := IntegerObservation.coerce IntegerObservationExamples.integers {2, 3} = some 5 ∧
        IntegerObservation.coerce IntegerObservationExamples.integers ({2} ∪ {2}) = some 2)
      ⟨IntegerObservationExamples.multiple_values_sum,
        IntegerObservationExamples.equal_targets_once⟩,
    -- 13. Off-domain (non-integer) element is rejected by coercion (`coerce tagged {none} = none`)
    reject (P := (IntegerObservation.coerce IntegerObservationExamples.tagged {none}).isSome = true)
      (fun h => by
        rw [IntegerObservationExamples.noninteger_rejected] at h
        cases h),
    -- 14. Signed truncating-toward-zero division and matching remainder
    accept (P := (Arithmetic.Binary.divide.apply (-5) 2 = some (-2) ∧
          Arithmetic.Binary.divide.apply 5 (-2) = some (-2) ∧
          Arithmetic.Binary.divide.apply (-5) (-2) = some 2) ∧
        (Arithmetic.Binary.remainder.apply (-5) 2 = some (-1) ∧
          Arithmetic.Binary.remainder.apply 5 (-2) = some 1 ∧
          Arithmetic.Binary.remainder.apply (-5) (-2) = some (-1)))
      ⟨ArithmeticExamples.signed_division, ArithmeticExamples.signed_remainder⟩,
    -- 15. Absent denominator (coercing to `0`) and all zero divisors are rejected (`none`)
    reject (P := (Arithmetic.Binary.divide.eval (some 5)
            (IntegerObservation.coerce IntegerObservationExamples.integers ∅)).isSome = true ∨
        (Arithmetic.Binary.divide.apply 5 0).isSome = true ∨
        (Arithmetic.Binary.divide.apply 0 0).isSome = true ∨
        (Arithmetic.Binary.remainder.apply 5 0).isSome = true ∨
        (Arithmetic.Binary.remainder.apply 0 0).isSome = true)
      (fun h => by
        rcases h with h | h | h | h | h
        · rw [ArithmeticExamples.absent_denominator] at h; cases h
        · rw [ArithmeticExamples.all_zero_divisors_rejected.1] at h; cases h
        · rw [ArithmeticExamples.all_zero_divisors_rejected.2.1] at h; cases h
        · rw [ArithmeticExamples.all_zero_divisors_rejected.2.2.1] at h; cases h
        · rw [ArithmeticExamples.all_zero_divisors_rejected.2.2.2] at h; cases h),
    -- 16. Absent numerator/addend coerce to `0` and arithmetic has no machine overflow
    accept (P := Arithmetic.Binary.divide.eval
          (IntegerObservation.coerce IntegerObservationExamples.integers ∅) (some 2) = some 0 ∧
        Arithmetic.Binary.add.eval
          (IntegerObservation.coerce IntegerObservationExamples.integers ∅) (some 1) = some 1 ∧
        (Arithmetic.Binary.multiply.apply 100000 100000 = some 10000000000 ∧
          Arithmetic.Binary.add.apply 2147483640 100 = some 2147483740))
      ⟨ArithmeticExamples.absent_numerator,
        ArithmeticExamples.absent_addend,
        ArithmeticExamples.no_machine_overflow⟩,
    -- 17. Occurrence-indexed folds preserve repeated heads, distinct-target coercion counts once, empty folds yield identities
    accept (P := (Aggregate.Fold.sum.eval (Set.univ : Set (Fin 2)) (fun _ => some 3) = some 6 ∧
          Aggregate.Fold.product.eval (Set.univ : Set (Fin 2)) (fun _ => some 3) = some 9) ∧
        IntegerObservation.coerce IntegerObservationExamples.integers {3} = some 3 ∧
        (Aggregate.Fold.sum.eval (∅ : Set Nat) (fun _ => none) = some 0 ∧
          Aggregate.Fold.product.eval (∅ : Set Nat) (fun _ => none) = some 1))
      ⟨AggregateExamples.repeated_head_values,
        AggregateExamples.distinct_target_conversion,
        AggregateExamples.empty_folds⟩,
    -- 18. Empty extrema selects `some ∅` (distinct from `some {0}` and coercing to `some 0`),
    -- while a missing fold occurrence and non-integer extrema are rejected (`none`)
    reject (P := Aggregate.Extreme.minimum.select IntegerObservationExamples.integers ∅ = some {0} ∨
        (Aggregate.Fold.sum.eval ({0, 1} : Set Nat)
          (fun x => if x = 0 then some 3 else none)).isSome = true ∨
        (Aggregate.Extreme.minimum.select IntegerObservationExamples.tagged {none}).isSome = true ∨
        ¬ (Aggregate.Extreme.minimum.select IntegerObservationExamples.integers ∅ = some ∅ ∧
          IntegerObservation.operand IntegerObservationExamples.integers
            (Aggregate.Extreme.minimum.select IntegerObservationExamples.integers ∅) = some 0))
      (fun h => by
        rcases h with h | h | h | h
        · exact (AggregateExamples.empty_extrema .minimum).2.1 h
        · rw [AggregateExamples.missing_occurrence] at h; cases h
        · rw [AggregateExamples.noninteger_extrema .minimum] at h; cases h
        · exact h ⟨(AggregateExamples.empty_extrema .minimum).1,
            (AggregateExamples.empty_extrema .minimum).2.2⟩),
    -- 19. Finite extrema select exact singleton minimum and maximum integer objects
    accept (P := Aggregate.Extreme.minimum.select IntegerObservationExamples.integers {-2, 5} =
          some {-2} ∧
        Aggregate.Extreme.maximum.select IntegerObservationExamples.integers {-2, 5} =
          some {5})
      AggregateExamples.finite_extrema ]

theorem observations_exact :
    observations = [1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1] := rfl

def main : IO Unit :=
  IO.println (repr observations)
