-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Observation/Comparison.bend (V2-08).
import Clafer.Behavioral.ReferenceObservationExamples
import Clafer.Behavioral.InheritedReferenceExamples
import Clafer.Behavioral.StructuralExamples
import Clafer.Behavioral.StructuralBindingExamples
import Clafer.Behavioral.ConcreteInheritanceExamples
import Clafer.Behavioral.PrimitiveExpressionExamples
import Clafer.Behavioral.PartialExamples
import Clafer.Behavioral.LetCaptureExamples
import Clafer.Behavioral.AnchorExamples

open Clafer Clafer.Behavioral

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~behavioral-structural-compatibility~1]
-- [itest->req~clafer-compile-groups~1]
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-inherited-reference-observation~1]
-- [utest->req~behavioral-snapshot-bridge~1]
-- [utest->req~behavioral-identities~1]
-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-past-formulas~1]
-- [utest->req~behavioral-qualification~1]
-- [utest->req~behavioral-modifiers~1]
-- [utest->req~behavioral-patterns~1]
def observations : List Nat :=
  [ -- 0. Swapping reference assignments preserves heads and targets while distinguishing assignments
    accept (P := ReferenceObservation.heads (ReferenceObservationExamples.swapped false) () 0 =
            ReferenceObservation.heads (ReferenceObservationExamples.swapped true) () 0 ∧
          ReferenceObservation.targets (ReferenceObservationExamples.swapped false) () 0 =
            ReferenceObservation.targets (ReferenceObservationExamples.swapped true) () 0 ∧
          ReferenceObservation.assignments (ReferenceObservationExamples.swapped false) () 0 ≠
            ReferenceObservation.assignments (ReferenceObservationExamples.swapped true) () 0)
      ⟨ReferenceObservationExamples.swapped_same_heads,
        ReferenceObservationExamples.swapped_same_targets,
        ReferenceObservationExamples.swapped_different_assignments⟩,
    -- 1. Bag head vs target counts (2 heads, 1 target) and finite target observation over an infinite integer carrier
    accept (P := (Constraints.finiteCard
            (ReferenceObservation.heads (Examples.cycling.raw Examples.model 0) 2 1) = some ⟨2⟩ ∧
          Constraints.finiteCard
            (ReferenceObservation.targets (Examples.cycling.raw Examples.model 0) 2 1) = some ⟨1⟩) ∧
        (ReferenceObservation.targets ReferenceObservationExamples.integerRefs () 0).Finite)
      ⟨ReferenceObservationExamples.bag_counts,
        ReferenceObservationExamples.finite_integer_observation⟩,
    -- 2. Absent reference head has no raw dereference tuple
    reject (P := Examples.cycling.deref 1 2 3 5)
      ReferenceObservationExamples.absent_head,
    -- 3. Inherited reference resolves to nearest declared owner along the super chain
    accept (P := InheritedReference.Owner InheritedReferenceExamples.family 2 1 ∧
        (InheritedReference.Owner InheritedReferenceExamples.family 4 4 ∧
          ¬ InheritedReference.Owner InheritedReferenceExamples.family 4 1))
      ⟨InheritedReferenceExamples.inherited_owner,
        InheritedReferenceExamples.nearer_declaration_wins⟩,
    -- 4. Reference target declaration is not the reference owner
    reject (P := InheritedReference.Owner InheritedReferenceExamples.family 2 3)
      InheritedReferenceExamples.owner_is_not_target,
    -- 5. Inherited bag heads share a changing target and disappear when heads leave live state
    accept (P := (InheritedReference.deref InheritedReferenceExamples.family
            (InheritedReferenceExamples.state 0) 2 1 3 ∧
          InheritedReference.deref InheritedReferenceExamples.family
            (InheritedReferenceExamples.state 0) 2 2 3 ∧
          (1 : Fin 5) ≠ 2) ∧
        (InheritedReference.deref InheritedReferenceExamples.family
            (InheritedReferenceExamples.state 1) 2 1 4 ∧
          ¬ InheritedReference.deref InheritedReferenceExamples.family
            (InheritedReferenceExamples.state 1) 2 1 3) ∧
        ¬ InheritedReference.deref InheritedReferenceExamples.family
          (InheritedReferenceExamples.state 2) 2 1 3)
      ⟨InheritedReferenceExamples.two_heads_one_target,
        InheritedReferenceExamples.current_target,
        InheritedReferenceExamples.disappears 1 3⟩,
    -- 6. Richer behavioral structural models (nested abstract and redeclared reference) are admitted
    accept (P := Structural.Admissible (StructuralExamples.model false false)
            (StructuralExamples.trace false) ∧
        Structural.Admissible (StructuralExamples.model true true)
          (StructuralExamples.trace true))
      ⟨StructuralExamples.admitted false false,
        StructuralExamples.admitted true true⟩,
    -- 7. Nested abstract under concrete parent lies outside the old guarded family domain
    reject (P := (StructuralExamples.model true false).family.WellFormed)
      StructuralExamples.nested_abstract_outside_old_domain,
    -- 8. Set-reference duplicate target within a containment fiber is rejected
    reject (P := Structural.Valid StructuralExamples.setModel (StructuralExamples.trace false))
      StructuralExamples.set_duplicates_rejected,
    -- 9. Conflicting redeclared reference refinement tuple is rejected
    reject (P := Structural.Valid (StructuralExamples.model false true)
        StructuralExamples.conflicting)
      StructuralExamples.conflicting_refinement_rejected,
    -- 10. Inherited effective group bound overflow is rejected
    reject (P := Structural.Valid StructuralExamples.tooSmallGroup (StructuralExamples.trace false))
      StructuralExamples.inherited_group_overflow_rejected,
    -- 11. Structural support binding keeps distinct target links, updates explicit deref, and satisfies inclusion
    accept (P := (StructuralBindingExamples.firstTarget ≠ StructuralBindingExamples.secondTarget ∧
          ((StructuralBindingExamples.resolved 0).map
              (StructuralBindingExamples.support.arrow 3)).source
              StructuralBindingExamples.firstTarget =
            ((StructuralBindingExamples.resolved 0).map
              (StructuralBindingExamples.support.arrow 3)).source
              StructuralBindingExamples.secondTarget ∧
          ((StructuralBindingExamples.resolved 0).map
              (StructuralBindingExamples.support.arrow 3)).target
              StructuralBindingExamples.firstTarget =
            ((StructuralBindingExamples.resolved 0).map
              (StructuralBindingExamples.support.arrow 3)).target
              StructuralBindingExamples.secondTarget) ∧
        ((3, 5) ∈ Constraints.ambientRelation
            ((StructuralBindingExamples.resolved 0).map
              (StructuralBindingExamples.support.arrow 2)) ∧
          (3, 6) ∈ Constraints.ambientRelation
            ((StructuralBindingExamples.resolved 1).map
              (StructuralBindingExamples.support.arrow 2))) ∧
        DPGraph.Predicates.Inclusion
          ((StructuralBindingExamples.resolved 0).map
            (StructuralBindingExamples.support.arrow 4)))
      ⟨StructuralBindingExamples.target_links_not_collapsed,
        StructuralBindingExamples.explicit_deref_changes,
        StructuralBindingExamples.inclusion_valid 0⟩,
    -- 12. Inheritance from a concrete clafer is admitted in behavioral source semantics outside the static guard
    accept (P := Structural.Admissible ConcreteInheritanceExamples.model
            ConcreteInheritanceExamples.trace ∧
        ¬ ConcreteInheritanceExamples.model.toEffectiveCore.Supported)
      ⟨ConcreteInheritanceExamples.admitted,
        ConcreteInheritanceExamples.outside_static_guard⟩,
    -- 13. Infinite integer carrier admits trace; stored head tracks current target while captured target stays fixed
    accept (P := Structural.Admissible PrimitiveExpressionExamples.model
            PrimitiveExpressionExamples.trace ∧
        PrimitiveExpression.integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace)
          PrimitiveExpressionExamples.integers
          ((Environment.closed (.inl 0)).push {.inl 1}) 1
          (.coerce (.set PrimitiveExpressionExamples.targetVariable)) = some 5 ∧
        (SetExpr.var 0).eval PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace)
          ((Environment.closed (.inl 0)).push {PrimitiveExpressionExamples.integers.encode 3}) 1 =
          {PrimitiveExpressionExamples.integers.encode 3})
      ⟨PrimitiveExpressionExamples.admitted,
        PrimitiveExpressionExamples.stored_head_current_value,
        PrimitiveExpressionExamples.captured_target_unchanged⟩,
    -- 14. Occurrence-indexed reference head sum counts both heads (6) and empty extrema differs from literal 0
    accept (P := PrimitiveExpression.integer PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace)
          PrimitiveExpressionExamples.integers
          (Environment.closed (.inl 0)) 0
          (.fold .sum (.cons (.set (.extent 1)) .nil)
            (.coerce (.set PrimitiveExpressionExamples.targetVariable))) = some 6 ∧
        (PrimitiveExpression.Atom.equal (.extreme .minimum (.set .empty)) (.literal 0)).eval
          PrimitiveExpressionExamples.model.toEffectiveCore
          (Structural.observed PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace)
          PrimitiveExpressionExamples.integers
          (Environment.closed (.inl 0)) 0 = some False)
      ⟨PrimitiveExpressionExamples.reference_head_sum,
        PrimitiveExpressionExamples.empty_extrema_not_zero⟩,
    -- 15. Division by zero is undefined and satisfies neither polarity
    reject (P := (Formula.atom (.integerEqual (.binary .divide (.literal 5) (.literal 0))
            (.literal 0)) :
          Formula (PrimitiveExpression.Atom (Fin 3)) (CollectionExpr (Fin 3)) 0).Satisfies
        PrimitiveExpressionExamples.trace
        (PartialObservation.primitives PrimitiveExpressionExamples.model
          PrimitiveExpressionExamples.trace PrimitiveExpressionExamples.integers)
        true (.closed (.inl 1)) 0)
      PartialExamples.division_zero_neither.1,
    -- 16. Strict static integer extraction on an empty set is undefined and fails satisfaction
    reject (P :=
        let e : Constraints.Expr PrimitiveExpressionExamples.support [] .boolean :=
          .equal (.integerOf (by decide) (.empty (.objects 2))) (.integer 0)
        (Formula.atom (.ofExpr e) :
          Formula (StaticObservation.Atom PrimitiveExpressionExamples.support)
            (StaticObservation.Domain PrimitiveExpressionExamples.support) 0).Satisfies
          PrimitiveExpressionExamples.trace
          (StaticObservation.observation PrimitiveExpressionExamples.trace.live
            PrimitiveExpressionExamples.binding)
          true (.closed (.inl 1)) 0)
      PartialExamples.static_partial_extraction_neither.1,
    -- 17. Mutation witness (`0 -> 1`): strict Boolean disjunction rejects undefined RHS even when LHS is truth
    reject (P := (Formula.or .truth (.atom ()) : PartialExamples.F 0).Defined
        Examples.cycling PartialExamples.missing PartialExamples.source 0)
      PartialExamples.strict_boolean.1,
    -- 18. Cancellation bounds definedness for `G`/`X`, empty quantifier domains are defined, and inactive anchors are defined
    accept (P := (Formula.always (.atom ()) : PartialExamples.F 0).Satisfies
          Examples.cycling PartialExamples.beforeGap true PartialExamples.source 0 ∧
        ((Formula.next (.atom ()) : PartialExamples.F 0).Satisfies
            Examples.cycling PartialExamples.missing true PartialExamples.source 1 ∧
          (Formula.next (.atom ()) : PartialExamples.F 0).Satisfies
            Examples.cycling PartialExamples.missing false PartialExamples.source 1) ∧
        (Formula.quant .all () (.atom ()) : PartialExamples.F 0).Defined
          Examples.cycling { PartialExamples.missing with domain := fun _ _ _ => some ∅ }
          PartialExamples.source 0 ∧
        (Formula.initially (.atom ()) : PartialExamples.F 0).Defined
          Examples.cycling PartialExamples.missing PartialExamples.source 1)
      ⟨PartialExamples.cancellation_ends_definedness,
        PartialExamples.next_cancelled,
        PartialExamples.empty_domain_defined,
        PartialExamples.inactive_anchor_defined⟩,
    -- 19. Early truth at `t = 0` does not hide an undefined state before parent cancellation in `F`
    reject (P := (Formula.eventually (.atom ()) : PartialExamples.F 0).Defined
        Examples.cycling PartialExamples.onlyZero PartialExamples.source 0)
      PartialExamples.early_truth_does_not_hide_undefined,
    -- 20. `let`-set capture distinguishes outer vs inner `next`, preserves same-state/current-head split, and survives rebirth
    accept (P := (Examples.cycling.Admissible Examples.model ∧
          (Formula.letSet LetCaptureExamples.targets (.next LetCaptureExamples.sameOld)).denote
            Examples.cycling FormulaExamples.sets true LetCaptureExamples.oldTarget 3 ∧
          ¬ (Formula.next (.letSet LetCaptureExamples.targets LetCaptureExamples.sameOld)).denote
            Examples.cycling FormulaExamples.sets true LetCaptureExamples.oldTarget 3) ∧
        ((Formula.letSet LetCaptureExamples.targets LetCaptureExamples.sameOld).denote
            Examples.cycling FormulaExamples.sets true LetCaptureExamples.oldTarget 3 ∧
          (SetExpr.step (.deref 2) (.var 0)).eval
            Examples.model Examples.cycling (FormulaExamples.source.push {3}) 4 = {5} ∧
          (SetExpr.var 0 : SetExpr (Fin 4) 1).eval
            Examples.model Examples.cycling (FormulaExamples.source.push {6}) 4 = {6}) ∧
        ((SetExpr.extent 2 : SetExpr (Fin 4) 0).eval
            Examples.model Examples.cycling FormulaExamples.source 0 = {3, 4} ∧
          (SetExpr.extent 2 : SetExpr (Fin 4) 0).eval
            Examples.model Examples.cycling FormulaExamples.source 1 = ∅ ∧
          (∀ t, (SetExpr.var 0 : SetExpr (Fin 4) 1).eval
            Examples.model Examples.cycling (FormulaExamples.source.push {3, 4}) t = {3, 4}) ∧
          3 ∈ Examples.cycling.live 3))
      ⟨LetCaptureExamples.target_capture_distinguishes,
        LetCaptureExamples.same_state_and_current_head,
        LetCaptureExamples.changing_set_and_rebirth⟩,
    -- 21. Anchored existence differs from recurrence, endless `finally` is vacuous, nested `initially` needs presence, and signed negation stays inside anchors
    accept (P := ((FormulaExamples.error.eventually.initially : FormulaExamples.F 0).Attached
            Examples.cycling FormulaExamples.eventAtOne (fun _ => {0}) ∧
          ¬ (FormulaExamples.error.eventually : FormulaExamples.F 0).Attached
            Examples.cycling FormulaExamples.eventAtOne (fun _ => {0})) ∧
        (FormulaExamples.error.finally : FormulaExamples.F 0).PartialAttached
          Examples.cycling AnchorExamples.missing (fun _ => {0}) ∧
        (let ρ : Environment (Fin 8) 0 := .closed 2
         let p : FormulaExamples.SF 0 := .not .truth
         let written := (p.initially.next.next).lower.expandAnchors
         let printed := ((AnchorExamples.presentThis.previous.not.implies p).next.next).lower
         ρ.this ∈ Examples.cycling.live 2 ∧
           written.eval Examples.cycling FormulaExamples.sets ρ 2 ∧
           ¬ printed.eval Examples.cycling FormulaExamples.sets ρ 2 ∧
           printed.AnchorFree) ∧
        (let ρ : Environment (Fin 8) 0 := .closed 0
         (Formula.not (.initially .truth) : FormulaExamples.SF 0).denote
           Examples.cycling FormulaExamples.sets true ρ 1 ∧
         ¬ (Formula.not (.implies (.and AnchorExamples.presentThis
             (.not (.previous AnchorExamples.presentThis))) .truth) : FormulaExamples.SF 0).denote
           Examples.cycling FormulaExamples.sets true ρ 1))
      ⟨AnchorExamples.once_is_not_recurrent,
        AnchorExamples.endless_final_is_vacuous,
        AnchorExamples.nested_initially_requires_current_presence,
        AnchorExamples.negation_at_inactive_root_birth⟩,
    -- 22. Existential quantifier requires every quantified member to be defined (strict domain)
    reject (P := (Formula.quant .some () (.atom ()) : PartialExamples.F 0).Defined
        Examples.cycling PartialExamples.memberMissing PartialExamples.source 0)
      (PartialExamples.every_quantified_member .some),
    -- 23. Anchored `initially` requires the body at every repeated birth, not only time 0
    reject (P := (FormulaExamples.error.initially : FormulaExamples.F 0).PartialAttached
        Examples.cycling (.ofTotal AnchorExamples.onlyZero) (fun _ => {3}))
      AnchorExamples.second_birth_required ]

theorem observations_exact :
    observations = [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0] := rfl

def main : IO Unit :=
  IO.println (repr observations)
