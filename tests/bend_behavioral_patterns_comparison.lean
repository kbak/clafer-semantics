-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Patterns/Comparison.bend (V2-09).
import Clafer.Behavioral.ModifierExamples
import Clafer.Behavioral.ModifierBoundaryExamples
import Clafer.Behavioral.PropertyExamples
import Clafer.Behavioral.TransitionExamples
import Clafer.Behavioral.PatternExamples
import Clafer.Behavioral.AbsentReferenceExamples
import Clafer.Behavioral.AbstractMultiplicityExamples

open Clafer Clafer.Behavioral

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~behavioral-structural-compatibility~1]
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-modifiers~1]
-- [utest->req~behavioral-properties~1]
-- [utest->req~behavioral-transition-sugar~1]
-- [utest->req~behavioral-patterns~1]
-- [utest->req~abstract-multiplicity~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-inherited-reference-observation~1]
-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-snapshot-bridge~1]
def observations : List Nat :=
  [ -- 0. Target swap is admissible and preserves `finaltarget`; cycling lasso satisfies `finalref`, and `initial` holds at every birth
    accept (P := Structural.Admissible ModifierExamples.model ModifierExamples.swap.unfold ∧
        Modifiers.FinalTarget ModifierExamples.model ModifierExamples.swap.unfold 2 ∧
        Modifiers.FinalRef ModifierExamples.model (LassoExamples.cycle 3).unfold 2 ∧
        Modifiers.Initial ModifierExamples.model (ModifierExamples.birthFixture true).unfold 2)
      ⟨ModifierExamples.swap_admitted,
        ModifierExamples.swap_finaltarget,
        ModifierExamples.cycle_finalref,
        ModifierExamples.initial_every_birth⟩,
    -- 1. Target swap violates `finalref` despite preserving the target image
    reject (P := Modifiers.FinalRef ModifierExamples.model ModifierExamples.swap.unfold 2)
      ModifierExamples.swap_not_finalref,
    -- 2. Inherited reference mutation violates `finalref` on the inherited field
    reject (P := Modifiers.FinalRef (StructuralExamples.model false false)
        (StructuralExamples.trace false) 5)
      ModifierExamples.inherited_ref_mutation,
    -- 3. Missing child on parent rebirth violates `initial`
    reject (P := Modifiers.Initial ModifierExamples.model
        (ModifierExamples.birthFixture false).unfold 2)
      ModifierExamples.initial_rebirth_missing,
    -- 4. Inherited modifier boundaries: combined `finalref`/`finaltarget` replacement (not `final`), bag multiplicity, and head/parent gap resets
    accept (P := (Modifiers.Holds (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .replace).unfold
            (ModifierBoundaryExamples.annotations true) ∧
          ¬ Modifiers.Final (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .replace).unfold 2) ∧
        (ModifierBoundaryExamples.bagTargets .bag 0 = {6, 6, 7} ∧
          ModifierBoundaryExamples.bagTargets .bag 1 = {6, 7, 7} ∧
          Modifiers.FinalTarget (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .bag).unfold 2 ∧
          ReferenceObservation.heads (Structural.current (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .bag).unfold 0) 2 1 =
            ReferenceObservation.heads (Structural.current (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .bag).unfold 1) 2 1) ∧
        (Modifiers.Holds (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .headGap).unfold
            (ModifierBoundaryExamples.annotations true) ∧
          (∀ t, 1 ∈ (ModifierBoundaryExamples.fixture true .headGap).unfold.live t) ∧
          (ModifierBoundaryExamples.fixture true .headGap).unfold.Starts 2 2 ∧
          (Structural.current (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .headGap).unfold 0).deref 2 2 6 ∧
          (Structural.current (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .headGap).unfold 2).deref 2 2 7) ∧
        (Modifiers.Holds (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .parentGap).unfold
            (ModifierBoundaryExamples.annotations true) ∧
          (ModifierBoundaryExamples.fixture true .parentGap).unfold.Starts 2 1 ∧
          ReferenceObservation.targets (Structural.current (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .parentGap).unfold 0) 2 1 ≠
            ReferenceObservation.targets (Structural.current (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .parentGap).unfold 2) 2 1))
      ⟨ModifierBoundaryExamples.combined_replacement true,
        ModifierBoundaryExamples.bag_multiplicity true,
        ModifierBoundaryExamples.head_gap_resets true,
        ModifierBoundaryExamples.parent_gap_resets true⟩,
    -- 5. Losing a target violates `finaltarget` even while `finalref` holds
    reject (P := Modifiers.FinalTarget (ModifierBoundaryExamples.model true)
        (ModifierBoundaryExamples.fixture true .loseTarget).unfold 2)
      (ModifierBoundaryExamples.loses_target_only true).2,
    -- 6. Adding a target violates `finaltarget` even while `finalref` holds
    reject (P := Modifiers.FinalTarget (ModifierBoundaryExamples.model true)
        (ModifierBoundaryExamples.fixture true .addTarget).unfold 2)
      (ModifierBoundaryExamples.adds_target_only true).2,
    -- 7. Feasibility separates from universality, source `!` is not meta-failure, and negative scenarios use conjunction
    accept (P := (PropertyExamples.models.Possible {PropertyExamples.startsPresent} ∧
          ¬ PropertyExamples.models.Asserts PropertyExamples.startsPresent) ∧
        ((FormulaExamples.error.eventually : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          FormulaExamples.error.eventually.not.denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0 ∧
          ¬ (¬ (FormulaExamples.error.eventually : FormulaExamples.F 0).denote
            Examples.cycling FormulaExamples.noError true FormulaExamples.source 0)) ∧
        (¬ (Formula.not (.implies FormulaExamples.error (.next FormulaExamples.error)) :
            FormulaExamples.F 0).denote Examples.cycling FormulaExamples.noError true (.closed 0) 0 ∧
          (Formula.not (.and FormulaExamples.error (.next FormulaExamples.error)) :
            FormulaExamples.F 0).denote Examples.cycling FormulaExamples.noError true (.closed 0) 0))
      ⟨PropertyExamples.possible_not_universal,
        PropertyExamples.source_not_is_not_failure,
        PropertyExamples.negative_scenario_conjunction⟩,
    -- 8. A nested assertion fails when one sibling instance violates it
    reject (P := PropertyExamples.nestedFailure.Holds Examples.cycling
        (.ofTotal PropertyExamples.oneGoodInstance))
      PropertyExamples.nested_all_instances,
    -- 9. Transition chains check three-state sequences, conditional first source, non-persisting entry guards, parent-death cancellation, and mixed chains
    accept (P := (TransitionExamples.sequence.expand TransitionExamples.context).denote
          Examples.cycling TransitionExamples.timed true TransitionExamples.root 0 ∧
        (TransitionExamples.sequence.expand TransitionExamples.context).denote
          Examples.cycling TransitionExamples.timed true TransitionExamples.root 7 ∧
        (TransitionExamples.guardedEventual.expand TransitionExamples.context).denote
          Examples.cycling TransitionExamples.delayed true TransitionExamples.root 0 ∧
        ((3 : Fin 8) ∈ TransitionExamples.parentGap.live 0 ∧
          (TransitionExamples.leave.expand (TransitionExamples.atom 0)).denote
            TransitionExamples.parentGap TransitionExamples.gapSource true (.closed 3) 0) ∧
        ((Transitions.Chain.link (TransitionExamples.atom 0) none .immediate
          (.link (TransitionExamples.atom 1) (some (TransitionExamples.atom 1)) .eventual
            (.stop (TransitionExamples.atom 2)))).expand TransitionExamples.context).denote
          Examples.cycling TransitionExamples.timed true TransitionExamples.root 0)
      ⟨TransitionExamples.three_states,
        TransitionExamples.first_source_conditional,
        TransitionExamples.entry_guard_need_not_persist,
        TransitionExamples.parent_death_cancels,
        TransitionExamples.mixed_sequence⟩,
    -- 10. A missing intermediate state violates a chained transition
    reject (P := (TransitionExamples.sequence.expand TransitionExamples.context).denote
        Examples.cycling TransitionExamples.missingMiddle true TransitionExamples.root 0)
      TransitionExamples.missing_middle_rejected,
    -- 11. Early source disappearance before target holds violates an eventual transition
    reject (P := ((Transitions.Chain.link (TransitionExamples.atom 0) none .eventual
        (.stop (TransitionExamples.atom 1))).expand (TransitionExamples.atom 0)).denote
        Examples.cycling TransitionExamples.liveSource true (.closed 3) 0)
      TransitionExamples.eventual_source_disappearance_rejected,
    -- 12. Complete 6x5 pattern/scope matrix passes all positive, negative, and opposite-sign checks
    accept (P := (∀ row column, PatternExamples.check row column true true = true) ∧
        (∀ row column, PatternExamples.check row column false true = false) ∧
        ((∀ row column, PatternExamples.check row column true false = false) ∧
          (∀ row column, PatternExamples.check row column false false = true)))
      ⟨PatternExamples.all_thirty_positive,
        PatternExamples.all_thirty_negative,
        PatternExamples.all_thirty_opposite_signs⟩,
    -- 13. Mutation witness 1 (`0 -> 1`): D2 `between` late-trigger regression rejects a late unanswered trigger (historical pre-D2 `pinnedBetween` is `true`)
    reject (P := PatternExamples.checkFormula
        (Patterns.expand (.follow PatternExamples.s PatternExamples.p)
          (.between PatternExamples.q PatternExamples.r))
        PatternExamples.laterTrigger = true)
      (fun h => Bool.noConfusion (PatternExamples.between_late_trigger_regression.2.symm.trans h)),
    -- 14. Mutation witness 2 (`0 -> 1`): D2 `after` first-opener regression rejects a violation after the first opener (historical pre-D2 `pinnedAfterPrecedence` is `true`)
    reject (P := PatternExamples.checkFormula
        (Patterns.expand (.precede PatternExamples.s PatternExamples.p)
          (.after PatternExamples.q))
        PatternExamples.repeatedOpener = true)
      (fun h => Bool.noConfusion (PatternExamples.first_opener_regression.2.symm.trans h)),
    -- 15. Pattern scope boundaries: unfinished `between`/`afterUntil`, exclusive close, inclusive open, simultaneous empty interval, cancellation premise, parent gap, first closer, and root attachment vs `initially`
    accept (P := (PatternExamples.checkFormula
            (Patterns.expand (.sometime PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.unfinished = true ∧
          PatternExamples.checkFormula
            (Patterns.expand (.sometime PatternExamples.p)
              (.afterUntil PatternExamples.q PatternExamples.r))
            PatternExamples.unfinished = false) ∧
        (PatternExamples.checkFormula
            (Patterns.expand (.sometime PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.atClose = false ∧
          PatternExamples.checkFormula
            (Patterns.expand (.never PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.atClose = true) ∧
        (PatternExamples.checkFormula
            (Patterns.expand (.sometime PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.atOpen = true ∧
          PatternExamples.checkFormula
            (Patterns.expand (.never PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.atOpen = false) ∧
        (PatternExamples.checkFormula
            (Patterns.expand (.sometime PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.simultaneous = true ∧
          PatternExamples.checkFormula
            (Patterns.expand (.follow PatternExamples.s PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.simultaneous = true) ∧
        (PatternExamples.checkFormula
            (Patterns.expand (.always PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.unfinished true 3 0 = true ∧
          PatternExamples.checkFormula
            (Patterns.expand (.always PatternExamples.p)
              (.between PatternExamples.q PatternExamples.r))
            PatternExamples.unfinished false 3 0 = true) ∧
        (PatternExamples.checkFormula
            (Patterns.expand (.follow PatternExamples.s PatternExamples.p)
              (.afterUntil PatternExamples.q PatternExamples.r))
            PatternExamples.acrossGap true 3 0 = true ∧
          PatternExamples.checkFormula
            (Patterns.expand (.follow PatternExamples.s PatternExamples.p)
              (.afterUntil PatternExamples.q PatternExamples.r))
            PatternExamples.acrossGap true 3 3 = false) ∧
        PatternExamples.checkFormula
          (Patterns.expand (.sometime PatternExamples.p)
            (.between PatternExamples.q PatternExamples.r))
          PatternExamples.repeatedCloser = false ∧
        ((Properties.Constraint.root PatternExamples.afterPrecedence.initially).Holds
            PatternExamples.trace.unfold
            (.ofTotal (PatternExamples.observation PatternExamples.attachmentOpeners)) ∧
          ¬ (Properties.Constraint.root PatternExamples.afterPrecedence).Holds
            PatternExamples.trace.unfold
            (.ofTotal (PatternExamples.observation PatternExamples.attachmentOpeners))))
      ⟨PatternExamples.unfinished_scope_difference,
        PatternExamples.closing_event_excluded,
        PatternExamples.opening_event_included,
        PatternExamples.simultaneous_empty_interval,
        PatternExamples.cancellation_scope_premise,
        PatternExamples.parent_gap_and_reappearance,
        PatternExamples.first_closer,
        PatternExamples.root_attachment_not_initially⟩,
    -- 16. Absent-reference outcomes A-E, explicit identity gaps, captured absence observation, and non-resuming cancelled obligations
    accept (P := (∀ t ∈ ([0, 2] : List Nat),
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 0)
              AbsentReferenceExamples.value.next t = true ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 1)
              AbsentReferenceExamples.value.next t = false ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 2)
              AbsentReferenceExamples.value.next t = false ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 3)
              AbsentReferenceExamples.value.next t = true ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 1)
              AbsentReferenceExamples.value.not.next t = true ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 4)
              AbsentReferenceExamples.value.next t = false) ∧
        ((3 : Fin 8) ∉ (AbsentReferenceExamples.fixture 1).unfold.live 1 ∧
          (AbsentReferenceExamples.fixture 1).unfold.Starts 2 3 ∧
          (3 : Fin 8) ∉ (AbsentReferenceExamples.fixture 2).unfold.live 1 ∧
          (4 : Fin 8) ∈ (AbsentReferenceExamples.fixture 2).unfold.live 1 ∧
          (AbsentReferenceExamples.fixture 2).unfold.deref 1 2 4 5 ∧
          ¬ (AbsentReferenceExamples.fixture 3).unfold.ParentPresent 3 1 ∧
          (AbsentReferenceExamples.fixture 3).unfold.Starts 2 1) ∧
        ((SetExpr.var 0).eval Examples.model (AbsentReferenceExamples.fixture 1).unfold
            ((Environment.closed 3).push {3}) 1 = {3} ∧
          (SetExpr.step (.deref 2) (.var 0)).eval Examples.model
            (AbsentReferenceExamples.fixture 1).unfold ((Environment.closed 3).push {3}) 1 = ∅) ∧
        (AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 3)
            (.and AbsentReferenceExamples.value.next AbsentReferenceExamples.value.not.next) 0 = true ∧
          AbsentReferenceExamples.check AbsentReferenceExamples.afterParentGap
            AbsentReferenceExamples.value.always 0 = true ∧
          AbsentReferenceExamples.check AbsentReferenceExamples.afterParentGap
            AbsentReferenceExamples.value.always 2 = false))
      ⟨AbsentReferenceExamples.accepted_outcomes,
        AbsentReferenceExamples.identities_and_gaps,
        AbsentReferenceExamples.capture_observes_absence,
        AbsentReferenceExamples.cancelled_does_not_resume⟩,
    -- 17. Absent-reference transition boundaries, two-value counter boundaries, and permitted disappearance without pending constraints
    accept (P := (∀ t ∈ ([0, 2] : List Nat),
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 0)
              AbsentReferenceExamples.transition t = true ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 1)
              AbsentReferenceExamples.transition t = false ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 2)
              AbsentReferenceExamples.transition t = false ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 3)
              AbsentReferenceExamples.transition t = true ∧
            AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 1)
              ((Transitions.Chain.link AbsentReferenceExamples.value.not none .immediate
                (.stop AbsentReferenceExamples.value)).expand AbsentReferenceExamples.present) t = true) ∧
        (AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 4)
            AbsentReferenceExamples.counter.always 0 = true ∧
          AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 4)
            AbsentReferenceExamples.counter 2 = true ∧
          AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 1)
            AbsentReferenceExamples.counter 0 = false ∧
          AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 2)
            AbsentReferenceExamples.counter 2 = false ∧
          AbsentReferenceExamples.check (AbsentReferenceExamples.fixture 3)
            AbsentReferenceExamples.counter 2 = true) ∧
        (∃ τ : Trace (Fin 4) (Fin 8),
          (Properties.Model.structural (Structural.Core.ofEffective Examples.model)
            (fun τ => PartialObservation.ofTotal (Observation.sets Examples.model τ)) ∅).Satisfies τ ∧
          (3 : Fin 8) ∈ τ.live 0 ∧ (3 : Fin 8) ∉ τ.live 1))
      ⟨AbsentReferenceExamples.transition_boundaries,
        AbsentReferenceExamples.counter_boundaries,
        AbsentReferenceExamples.permitted_disappearance⟩,
    -- 18. Adding a hidden dereference tuple to an absent head invalidates the candidate lasso
    reject (P := decide ((AbsentReferenceExamples.hidden 3).checks Examples.model) = true)
      (fun h => Bool.noConfusion (AbsentReferenceExamples.hidden_rejected.1.symm.trans h)),
    -- 19. Infinite-integer absent-reference witness is valid and separates literal `3` satisfaction from literal `4` failure
    accept (P := Structural.Valid PrimitiveExpressionExamples.model
          AbsentReferenceExamples.IntegerWitness.stable ∧
        ((AbsentReference.equalValue 1 3).next.Satisfies
            AbsentReferenceExamples.IntegerWitness.stable
            (.primitives PrimitiveExpressionExamples.model
              AbsentReferenceExamples.IntegerWitness.stable PrimitiveExpressionExamples.integers)
            true (Environment.closed (.inl 1)) 0 ∧
          ¬ (AbsentReference.equalValue 1 4).next.Satisfies
            AbsentReferenceExamples.IntegerWitness.stable
            (.primitives PrimitiveExpressionExamples.model
              AbsentReferenceExamples.IntegerWitness.stable PrimitiveExpressionExamples.integers)
            true (Environment.closed (.inl 1)) 0))
      ⟨AbsentReferenceExamples.IntegerWitness.stable_valid,
        AbsentReferenceExamples.IntegerWitness.literal_success_failure 0⟩,
    -- 20. Aggregate abstract multiplicity admits optional-ancestor global count `4 ∈ 3..6` and nested exact-one count
    accept (P := AbstractMultiplicity.Admissible
          (AbstractMultiplicityExamples.core (some ⟨3, .finite 6⟩))
          (AbstractMultiplicityExamples.trace (fun _ => false)) ∧
        AbstractMultiplicity.Admissible
          (AbstractMultiplicityExamples.nestedCore Clafer.one)
          (StructuralExamples.trace false))
      ⟨AbstractMultiplicityExamples.optional_admitted,
        AbstractMultiplicityExamples.nested_admitted⟩,
    -- 21. Two present parents totaling 8 heads violate global abstract upper bound `3..6`
    reject (P := AbstractMultiplicity.Valid
        (AbstractMultiplicityExamples.core (some ⟨3, .finite 6⟩))
        (AbstractMultiplicityExamples.trace (fun _ => true)))
      AbstractMultiplicityExamples.two_parents_rejected,
    -- 22. Absent optional parent leaving 4 heads violates global abstract lower bound `5..*`
    reject (P := AbstractMultiplicity.Valid
        (AbstractMultiplicityExamples.core (some ⟨5, .unbounded⟩))
        (AbstractMultiplicityExamples.trace (fun _ => false)))
      AbstractMultiplicityExamples.absent_parent_lower_failure,
    -- 23. Later-state expansion violates every-state aggregate abstract multiplicity
    reject (P := AbstractMultiplicity.Valid
        (AbstractMultiplicityExamples.core (some ⟨3, .finite 6⟩))
        (AbstractMultiplicityExamples.trace (fun t => t != 0)))
      AbstractMultiplicityExamples.later_violation.2 ]

theorem observations_exact :
    observations = [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] := rfl

def main : IO Unit :=
  IO.println (repr observations)
