-- Standalone canonical Lean comparison oracle for bend/DPGraph/Comparison.bend (V2-02).
import DPGraph.Examples
import DPGraph.SemanticsExamples
import DPGraph.Span.Examples
import DPGraph.Predicates.Examples
import DPGraph.Predicates.Examples.FunctionalKey

open CategoryTheory DPGraph

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
def observations : List Nat :=
  [ -- 0. `collapse` satisfies `equalArrows` on `sourceFormula`
    accept (P := SemanticsExamples.equalArrows.Satisfies Examples.collapse Examples.sourceFormula)
      SemanticsExamples.collapse_satisfies,
    -- 1. `id` fails `equalArrows` on `sourceFormula`
    reject (P := SemanticsExamples.equalArrows.Satisfies (Prefunctor.id Examples.arity)
        Examples.sourceFormula)
      SemanticsExamples.identity_fails,
    -- 2. Formula translation composition law on `collapse` and `swap`
    accept (P := (Examples.sourceFormula.translate Examples.collapse).translate Examples.swap =
        Examples.sourceFormula.translate (Examples.collapse.comp Examples.swap))
      Examples.explicit_translation_comp,
    -- 3. Reduct of `targetModel` along `collapseHom` is a `sourceGraph` model
    accept (P := SemanticsExamples.equalArrows.IsModel Examples.sourceGraph
        (SemanticsExamples.equalArrows.reduct Examples.collapseHom
          SemanticsExamples.targetModel).val)
      SemanticsExamples.restricted_is_model,
    -- 4. `Span.Examples.parallel` is not `SetValued`
    reject (P := Predicates.SetValued Span.Examples.parallel)
      Span.Examples.parallel_not_jointlyInjective,
    -- 5. `first.comp second` does not commute with reduced `ofRelation (relationComp ...)` (Q1)
    reject (P := Predicates.Commutation Span.Examples.first Span.Examples.second
        (Span.ofRelation (relationComp Span.Examples.first.red Span.Examples.second.red)))
      Predicates.Examples.reduction_not_commutation.2,
    -- 6. `(first.comp second).red` agrees with `relationComp first.red second.red` (Q1)
    accept (P := (Span.Examples.first.comp Span.Examples.second).red =
        relationComp Span.Examples.first.red Span.Examples.second.red)
      Span.Examples.two_path_reduction,
    -- 7. `TargetMultiplicity [2..2] two`
    accept (P := Predicates.TargetMultiplicity ⟨2, .finite 2⟩ Predicates.Examples.two)
      Predicates.Examples.two_range,
    -- 8. `TargetMultiplicity [0..1] two` fails
    reject (P := Predicates.TargetMultiplicity ⟨0, .finite 1⟩ Predicates.Examples.two)
      Predicates.Examples.two_upper_fails,
    -- 9. `SourceMultiplicity [1..1] split`
    accept (P := Predicates.SourceMultiplicity ⟨1, .finite 1⟩ Predicates.Examples.split)
      Predicates.Examples.split_source_one,
    -- 10. `TargetMultiplicity [1..1] split` fails
    reject (P := Predicates.TargetMultiplicity ⟨1, .finite 1⟩ Predicates.Examples.split)
      Predicates.Examples.split_target_not_one,
    -- 11. `Inverse two two.inverse` and `relabeled_inverse`
    accept (P := Predicates.Inverse Predicates.Examples.two Predicates.Examples.two.inverse ∧
        Predicates.Inverse Predicates.Examples.two Predicates.Examples.liftedTwo.inverse)
      ⟨⟨Span.Iso.refl _⟩, Predicates.Examples.relabeled_inverse⟩,
    -- 12. `Commutation two (identity Unit) two` and `relabeled_commutation`
    accept (P := Predicates.Commutation Predicates.Examples.two (Span.identity Unit)
          Predicates.Examples.two ∧
        Predicates.Commutation Predicates.Examples.two (Span.identity Unit)
          Predicates.Examples.liftedTwo)
      ⟨⟨Span.rightUnit Predicates.Examples.two⟩, Predicates.Examples.relabeled_commutation⟩,
    -- 13. `Cover partition ∧ Disjoint partition` (Q8)
    accept (P := Predicates.Cover Predicates.Examples.partition ∧
        Predicates.Disjoint Predicates.Examples.partition)
      ⟨Predicates.Examples.partition_cover, Predicates.Examples.partition_disjoint⟩,
    -- 14. `Disjoint bagPartition ∧ ¬ SetValued (bagPartition 0)`
    accept (P := Predicates.Disjoint Predicates.Examples.bagPartition ∧
        ¬ Predicates.SetValued (Predicates.Examples.bagPartition 0))
      ⟨Predicates.Examples.bag_partition_disjoint,
        Predicates.Examples.bag_partition_not_setValued 0⟩,
    -- 15. `Disjoint (repeated singletonImage false)` fails (Q8)
    reject (P := Predicates.Disjoint (fun _ : Fin 2 => Predicates.Examples.singletonImage false))
      Predicates.Examples.repeated_not_disjoint,
    -- 16. `Inclusion properInclusion ∧ ¬ Inclusion permutation ∧ ¬ Inclusion duplicatedIdentity`
    accept (P := Predicates.Inclusion Predicates.Examples.properInclusion ∧
        ¬ Predicates.Inclusion Predicates.Examples.permutation ∧
        ¬ Predicates.Inclusion Predicates.Examples.duplicatedIdentity)
      ⟨Predicates.Examples.proper_inclusion,
        Predicates.Examples.permutation_not_inclusion,
        Predicates.Examples.duplicate_identity_not_inclusion⟩,
    -- 17. `Key [bagKey]` holds despite non-set-valuedness and identical reduced support
    accept (P := Predicates.Key (fun _ : Fin 1 => Predicates.Examples.bagKey) ∧
        ¬ Predicates.SetValued Predicates.Examples.bagKey ∧
        Predicates.Examples.bagKey.red false = Predicates.Examples.bagKey.red true)
      ⟨Predicates.Examples.bagKey_key,
        Predicates.Examples.bagKey_not_setValued,
        Predicates.Examples.bagKey_same_support⟩,
    -- 18. `Key Remarriage.spouses` fails
    reject (P := Predicates.Key Predicates.Examples.Remarriage.spouses)
      Predicates.Examples.Remarriage.spouses_not_key,
    -- 19. `Key Remarriage.spouseDate`
    accept (P := Predicates.Key Predicates.Examples.Remarriage.spouseDate)
      Predicates.Examples.Remarriage.spouseDate_key ]

theorem observations_exact :
    observations = [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1] := rfl

def main : IO Unit :=
  IO.println observations
