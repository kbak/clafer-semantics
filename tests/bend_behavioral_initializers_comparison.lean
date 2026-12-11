-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Initializers/Comparison.bend (V2-10).
import Clafer.Behavioral.InitializerTransportExamples
import Clafer.Behavioral.InitializerLegacy
import Clafer.Behavioral.InitializerCandidateExamples
import Clafer.Behavioral.InitializerClassification
import Clafer.Behavioral.InitializerContractExamples
import Clafer.Behavioral.InitializerProductionExamples
import Clafer.Behavioral.InitializerReplacementExamples
import Clafer.Behavioral.InitializerSimultaneousExamples
import Clafer.Behavioral.InitializerSourceExamples
import Clafer.Behavioral.InitializerClockExamples
import Clafer.Behavioral.InitializerClockBoundaryExamples
import Clafer.Behavioral.ModifierLoweringExamples

open Clafer Clafer.Behavioral Clafer.Behavioral.Initializers

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~behavioral-structural-compatibility~1]
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-initializer-contract~1]
-- [utest->req~initializer-clock-selection~1]
-- [utest->req~behavioral-initializer-birth-test~1]
-- [utest->req~behavioral-past-formulas~1]
-- [utest->req~behavioral-modifiers~1]
-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-snapshot-bridge~1]
-- [utest->req~behavioral-qualification~1]
def observations : List Nat :=
  [ -- 0. Source-context transport preserves the false temporal condition under original Box attachment and requires `2`
    accept (P := Transport.moved TransportExamples.rhs (Transport.move (.closed 1) 3) 0 = some 2 ∧
        ¬ TransportExamples.flagCondition.raw TransportExamples.disappearing
          (.sets Examples.model TransportExamples.disappearing) (.closed 1) 0)
      ⟨TransportExamples.transported_requires_two,
        TransportExamples.original_condition_false⟩,
    -- 1. Name-only rewrite into child context flips the condition and yields `some 1`, refuting `some 2`
    reject (P := Transport.conditional TransportExamples.disappearing
        (.ofTotal (.sets Examples.model TransportExamples.disappearing))
        TransportExamples.naiveCondition
        (fun _ _ => some (1 : Int)) (fun _ _ => some 2) (.closed 3) 0 = some 2)
      (fun h => (by decide : some (1 : Int) ≠ some 2)
        (TransportExamples.name_only_requires_one.symm.trans h)),
    -- 2. Transport preserves parent navigation across absence while direct absent navigation is empty and captured values remain intact
    accept (P := Transport.moved
          (fun ρ t => some (SetExpr.eval Examples.model TransportExamples.disappearing ρ t (.thisStep .parent)))
          (Transport.move (.closed 1) 3) 1 = some {0} ∧
        SetExpr.eval Examples.model TransportExamples.disappearing (.closed 3) 1 (.thisStep .parent) = ∅ ∧
        Transport.moved
          (fun ρ t => some (SetExpr.eval Examples.model TransportExamples.disappearing ρ t (.var 0)))
          (Transport.move ((Environment.closed 1).push {3}) 4) 1 = some {3})
      ⟨TransportExamples.moved_absent_parent,
        TransportExamples.absent_direct_navigation.1,
        TransportExamples.retained_capture⟩,
    -- 3. Historical strict legacy profile rejects `:=` (`.defaultValue`) elaboration
    reject (P := (Legacy.elaborate .defaultValue
        (.set .empty : CollectionExpr (Fin 1) 0) (.set .empty) (.literal 1)).isSome = true)
      (fun h => Bool.noConfusion
        ((congrArg Option.isSome
          (Legacy.default_rejected (.set .empty : CollectionExpr (Fin 1) 0) (.set .empty) (.literal 1))).symm.trans h)),
    -- 4. Empty collection at parent birth satisfies `CollectionBirths` even with an undefined RHS and later additions
    accept (P := Candidate.CollectionBirths CandidateExamples.delayed (fun _ => {1})
        CandidateExamples.delayedHeads CandidateExamples.delayedTargets (fun _ _ => none))
      CandidateExamples.empty_collection_later_additions.2.1,
    -- 5. Later additions with an undefined RHS violate `EveryLive`
    reject (P := Candidate.EveryLive CandidateExamples.delayed (fun _ => {1})
        CandidateExamples.delayedHeads CandidateExamples.delayedTargets (fun _ _ => none))
      CandidateExamples.empty_collection_later_additions.2.2,
    -- 6. Legacy strict implication rejects division-by-zero RHS even on an empty head set
    reject (P := (Legacy.constant (.set .empty) (.set .empty)
          (.integer (.binary .divide (.literal 6) (.literal 0)) : CollectionExpr (Fin 3) 0)).Satisfies
        PrimitiveExpressionExamples.trace
        (.primitives PrimitiveExpressionExamples.model PrimitiveExpressionExamples.trace
          PrimitiveExpressionExamples.integers)
        true (.closed (.inl 0)) 0)
      CandidateExamples.strict_guard_counterexample.2.2,
    -- 7. Late single birth succeeds with a defined RHS at birth, and a never-present head satisfies `SingleBirths` even with an undefined RHS
    accept (P := Candidate.SingleBirths CandidateExamples.delayed (fun _ => {3})
          (fun _ _ => 6) (fun t _ => if t = 0 then none else some {6}) ∧
        Candidate.SingleBirths (CandidateExamples.sample (fun _ => 1)) (fun _ => {3})
          (fun _ _ => 6) (fun _ _ => none))
      ⟨CandidateExamples.late_single_birth.1,
        CandidateExamples.never_present_single.2⟩,
    -- 8. A wrong target value at head rebirth violates `SingleBirths`
    reject (P := Candidate.SingleBirths Examples.cycling (fun _ => {3})
        (fun t _ => if t % 4 = 0 then 5 else 6) (fun _ _ => some {5}))
      CandidateExamples.rebirth_requires_fresh_value,
    -- 9. Shorthand initializer classification admits defaults, parented/parentless abstract clocks, and concrete optional declarations
    accept (P := GroupCard.opt.childDefault = optional ∧
        (GroupCard.bounds unrestricted).childDefault = one ∧
        Classification.classify ⟨true, true, none, .opt⟩ true = .ok .instanceBirth ∧
        Classification.classify ⟨true, true, some unrestricted, .opt⟩ false = .ok .parentBirth ∧
        Classification.classify ⟨true, false, none, .opt⟩ true = .ok .instanceBirth ∧
        Classification.classify ⟨true, false, some unrestricted, .opt⟩ false = .ok .globalZero ∧
        Classification.classify ⟨false, true, some optional, .opt⟩ false = .ok .instanceBirth)
      ⟨Classification.default_and_abstract_matrix.1,
        Classification.default_and_abstract_matrix.2.1,
        Classification.default_and_abstract_matrix.2.2.1,
        Classification.default_and_abstract_matrix.2.2.2.1,
        Classification.default_and_abstract_matrix.2.2.2.2.1,
        Classification.default_and_abstract_matrix.2.2.2.2.2.1,
        Classification.default_and_abstract_matrix.2.2.2.2.2.2.2.2.2.2.1⟩,
    -- 10. Bounded parentless abstract shorthand, non-scalar abstract single, and invalid bounds are rejected by shorthand classification
    reject (P := (Classification.classify ⟨true, false, some optional, .opt⟩ true).isOk = true ∨
        (Classification.classify ⟨true, false, some ⟨2, .finite 2⟩, .opt⟩ false).isOk = true ∨
        (Classification.classify ⟨true, false, some ⟨1, .unbounded⟩, .opt⟩ true).isOk = true ∨
        (Classification.classify ⟨true, true, none, .opt⟩ false).isOk = true ∨
        (Classification.classify ⟨false, true, some ⟨2, .finite 1⟩, .opt⟩ true).isOk = true)
      (fun h => by
        rcases h with h | h | h | h | h
        · rw [Classification.default_and_abstract_matrix.2.2.2.2.2.2.1] at h
          exact Bool.noConfusion h
        · rw [Classification.default_and_abstract_matrix.2.2.2.2.2.2.2.1] at h
          exact Bool.noConfusion h
        · rw [Classification.default_and_abstract_matrix.2.2.2.2.2.2.2.2.1] at h
          exact Bool.noConfusion h
        · rw [Classification.default_and_abstract_matrix.2.2.2.2.2.2.2.2.2.1] at h
          exact Bool.noConfusion h
        · rw [Classification.default_and_abstract_matrix.2.2.2.2.2.2.2.2.2.2.2] at h
          exact Bool.noConfusion h),
    -- 11. Conservative scalar admission accepts literals, duplicate unions, scalar intersections, leaf certificates, and partial arithmetic while rejecting multi-value unions and uncertified extents
    accept (P := Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false) (.literal 1) = true ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false) (.union (.literal 1) (.literal 1)) = true ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false) (.union (.literal 1) (.literal 2)) = false ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false) (.inter (.set (.extent 0)) (.literal 1)) = true ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false) (.set (.extent 0)) = false ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => true) (.set (.extent 0)) = true ∧
        Bounds.scalar (fun (_ : SetExpr (Fin 1) 0) => false)
          (.integer (.binary .divide (.literal 1) (.literal 0))) = true)
      ContractExamples.scalar_admission_examples,
    -- 12. Inherited per-instance initializer rejects a late birth with a mismatched target
    reject (P := Candidate.SingleBirths (LifecycleExamples.fixture .lateTwo).unfold
        (ContractExamples.G .lateTwo) (ContractExamples.V .lateTwo) (fun _ _ => some {6}))
      ContractExamples.late_two_rejected_by_inherited.2.2,
    -- 13. Global collection initialization aggregates across parents and repeated-target bags satisfy exact-three collection birth
    accept (P := Candidate.CollectionBirths (LifecycleExamples.fixture .cross).unfold (fun _ => {0})
          (fun t _ => ContractExamples.G .cross t)
          (fun t _ => ContractExamples.V .cross t '' ContractExamples.G .cross t)
          (fun _ _ => some {6, 7}) ∧
        (Structural.Admissible (ModifierBoundaryExamples.model true)
            (ContractExamples.Bags.restart .bag 0) ∧
          Candidate.CollectionBirths (ContractExamples.Bags.restart .bag 0) (fun _ => {1})
            (fun _ _ => ContractExamples.Bags.heads0 .bag 0)
            (fun _ _ => ContractExamples.Bags.targets0 .bag 0)
            (fun _ _ => some {6, 7})))
      ⟨ContractExamples.global_cross_parent.2.1,
        ContractExamples.Bags.repeated_bag_birth 0⟩,
    -- 14. Missing target in a nonempty bag collection is rejected by the guarded initializer equation
    reject (P := Candidate.Guarded (ContractExamples.Bags.heads0 .loseTarget 1)
        (ContractExamples.Bags.targets0 .loseTarget 1) (some {6, 7}))
      ContractExamples.Bags.missing_and_extra_rejected.2.2.1,
    -- 15. A changing RHS violates constant `=` equality across live states
    reject (P := Meaning ProductionExamples.fixed ProductionExamples.fixedView
        ProductionExamples.source (ProductionExamples.constant .changing))
      ProductionExamples.changing_rejects_equality,
    -- 16. Production elaboration preserves distinct original root vs concrete parent contexts
    accept (P := Meaning ProductionExamples.fixed
          (Structure.view (LifecycleExamples.model false false) ProductionExamples.fixed
            ProductionExamples.fixed_valid ProductionExamples.abstractOwner)
          ProductionExamples.contextSource ProductionExamples.inheritedContext ∧
        ¬ Meaning ProductionExamples.fixed
          (Structure.view (LifecycleExamples.model false false) ProductionExamples.fixed
            ProductionExamples.fixed_valid ProductionExamples.concreteOwner)
          ProductionExamples.contextSource (ProductionExamples.ownContext .instanceBirth))
      ⟨ProductionExamples.inherited_context_initializes,
        ProductionExamples.own_context_conflicts .instanceBirth (Or.inl rfl)⟩,
    -- 17. Production elaboration satisfies parent replacement, simultaneous mutual initialization, and temporal-condition source witnesses
    accept (P := Meaning ReplacementExamples.trace
          (Structure.view ReplacementExamples.richModel ReplacementExamples.trace
            ReplacementExamples.rich_valid ReplacementExamples.owner)
          ReplacementExamples.source ReplacementExamples.initializer ∧
        Meaning SimultaneousExamples.trace
          (Structure.view SimultaneousExamples.richModel SimultaneousExamples.trace
            SimultaneousExamples.rich_valid (SimultaneousExamples.owner 2 (Or.inl rfl)))
          SimultaneousExamples.source (SimultaneousExamples.initial 2 true) ∧
        Meaning SourceExamples.trace
          (Structure.view SourceExamples.richModel SourceExamples.trace
            SourceExamples.rich_valid SourceExamples.xOwner)
          SourceExamples.source SourceExamples.xInitializer)
      ⟨ReplacementExamples.replacement_elaboration.1,
        SimultaneousExamples.both_birth_equations.1,
        SourceExamples.source_elaboration.1⟩,
    -- 18. Mutation witness 1 (`1 -> 0`): bounded `0..3` parentless abstract with explicit `some .collection` elaborates to `.globalZero` and holds on `.lateParent`
    accept (P := ClockSelection.elaborate (ClockExamples.bounded ⟨0, .finite 3⟩) 4 .initial false ()
            (some .collection) = .ok (ClockExamples.obligation .globalZero) ∧
        Meaning (LifecycleExamples.fixture .lateParent).unfold
          (ClockExamples.globalView .lateParent) (ClockExamples.source (some {6}))
          (ClockExamples.obligation .globalZero))
      ⟨ClockExamples.bounded_elaboration.2.1,
        ClockExamples.late_separates.2.1⟩,
    -- 19. Mutation witness 2 (`1 -> 0`): bounded `0..3` parentless abstract with explicit `some .instance` elaborates to `.instanceBirth` and rejects `.lateParent`
    accept (P := ClockSelection.elaborate (ClockExamples.bounded ⟨0, .finite 3⟩) 4 .initial true ()
            (some .instance) = .ok (ClockExamples.obligation .instanceBirth) ∧
        ¬ Meaning (LifecycleExamples.fixture .lateParent).unfold
          (ClockExamples.globalView .lateParent) (ClockExamples.source (some {6}))
          (ClockExamples.obligation .instanceBirth))
      ⟨ClockExamples.bounded_elaboration.1,
        ClockExamples.late_separates.2.2⟩,
    -- 20. Mutation witness 3 (`0 -> 1`): constant exact-3 bag with explicit `some .instance` rejects `{6, 7}` despite aggregate `=` holding
    reject (P := Meaning (ContractExamples.Bags.restart .bag 0)
        ClockBoundaryExamples.Constant.v
        (ClockBoundaryExamples.source (some {6, 7}))
        (ClockBoundaryExamples.equation .instanceBirth))
      ClockBoundaryExamples.Constant.static_disagreement.2.2,
    -- 21. Explicit per-instance head rebirth and parent collection rebirth both recheck and reject stale values
    reject (P := Meaning (ClockBoundaryExamples.τ .headGap) (ClockBoundaryExamples.view .headGap)
          (fun _ ρ _ => some {if ρ.this = 1 then (6 : Fin 9) else 8})
          (ClockBoundaryExamples.equation .instanceBirth) ∨
        Meaning (ClockBoundaryExamples.τ .parentGap) (ClockBoundaryExamples.view .parentGap)
          (ClockBoundaryExamples.source (some {6, 7}))
          (ClockBoundaryExamples.equation .parentBirth))
      (fun h => h.elim
        ClockBoundaryExamples.head_rebirth_rechecks.2
        ClockBoundaryExamples.parent_rebirth_rechecks.2),
    -- 22. Plural concrete per-instance duplicate targets, duplicate bag collection, and lowered finality cores (replacement and lifetime resets) all succeed
    accept (P := (3 ∈ (ClockBoundaryExamples.Plural.v none).instances 0 ∧
          Meaning (AbstractMultiplicityExamples.trace (fun _ => true))
            (ClockBoundaryExamples.Plural.v none)
            (fun (_ : Unit) _ _ => some {0}) ⟨3, .parent, .instanceBirth, ()⟩) ∧
        Meaning (ClockBoundaryExamples.τ .bag) (ClockBoundaryExamples.view .bag)
          (ClockBoundaryExamples.source (some {6, 7}))
          (ClockBoundaryExamples.equation .parentBirth) ∧
        (ModifierLoweringExamples.accepts true .replace .finalref ∧
          ModifierLoweringExamples.accepts true .replace .finaltarget ∧
          ¬ ModifierLoweringExamples.accepts true .replace .final) ∧
        (Modifiers.LoweredHolds (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .headGap).unfold
            (ModifierBoundaryExamples.annotations true)
            (Modifiers.coreObservation (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .headGap).unfold) ∧
          Modifiers.LoweredHolds (ModifierBoundaryExamples.model true)
            (ModifierBoundaryExamples.fixture true .parentGap).unfold
            (ModifierBoundaryExamples.annotations true)
            (Modifiers.coreObservation (ModifierBoundaryExamples.model true)
              (ModifierBoundaryExamples.fixture true .parentGap).unfold)))
      ⟨ClockBoundaryExamples.Plural.each_duplicate_targets none,
        ClockBoundaryExamples.duplicate_bag_collection,
        ModifierLoweringExamples.replacement_core true,
        ModifierLoweringExamples.lifetime_resets_core true⟩,
    -- 23. Lowered `finaltarget` core rejects target loss
    reject (P := ModifierLoweringExamples.accepts true .loseTarget .finaltarget)
      (ModifierLoweringExamples.additions_losses_core true).2.2.2 ]

theorem observations_exact :
    observations = [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0] := rfl

def main : IO Unit :=
  IO.println (repr observations)
