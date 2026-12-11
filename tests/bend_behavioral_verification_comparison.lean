-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/Verification/Comparison.bend (V2-11).
import Clafer.Behavioral.LassoExamples
import Clafer.Behavioral.PastIntegrationExamples
import Clafer.Behavioral.QualificationExamples

open Clafer Clafer.Behavioral

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [utest->req~behavioral-lassos~1]
-- [utest->req~behavioral-finite-checker~1]
-- [utest->req~behavioral-past-verification~1]
-- [utest->req~behavioral-qualification~1]
-- [utest->req~behavioral-past-formulas~1]
def observations : List Nat :=
  [ -- 0. Valid cycling lasso and self-loop lasso check against `Examples.model`
    accept (P := (LassoExamples.cycle 0).unfold.Valid Examples.model ∧
        decide (LassoExamples.selfLoop.checks Examples.model) = true ∧
        LassoExamples.selfLoop.starts (LassoExamples.selfLoop.clock 0) 3 = true ∧
        LassoExamples.selfLoop.starts (LassoExamples.selfLoop.clock 1) 3 = false ∧
        LassoExamples.selfLoop.ends (LassoExamples.selfLoop.clock 0) 3 = false)
      ⟨LassoExamples.cycle_valid 0, by decide, by decide, by decide, by decide⟩,
    -- 1. Out-of-range loop index, empty-state `loopIndex`, parent switch, and direct-type switch are rejected by `admit`
    reject (P := ({LassoExamples.raw with loop := 4}).admit.isSome = true ∨
        (Lasso.loopIndex 0 0).isSome = true ∨
        ({LassoExamples.raw with
          parent := fun i x => if i = 3 ∧ x = 3 then some 2 else Examples.pool.parent x}).admit.isSome = true ∨
        ({LassoExamples.raw with
          directType := fun i x => if i = 3 ∧ x = 3 then 1 else Examples.pool.directType x}).admit.isSome = true)
      (by decide),
    -- 2. Duplicate reference target for the same head occurrence fails lasso `checks`
    reject (P := decide (LassoExamples.duplicateTarget.checks Examples.model) = true)
      (by decide),
    -- 3. `starts` holds at initial time zero and first loop arrival (`t = 3`), not on later repeats (`t = 4`)
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 0) (.atom .starts) 0 0 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.atom .starts) 0 4 = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 3) (.atom .starts) 3 3 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 3) (.atom .starts) 3 4 = false)
      (by simp [LassoExamples.evaluate, FiniteObservation.sets, SetAtom.finite]; decide),
    -- 4. Loop entry 2 ends context 3 at `t = 3` and births it again at `t = 5`; `always starts` is false on `cycle 0`
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 2) (.atom .ends) 3 3 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 2) (.atom .starts) 3 5 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.always (.atom .starts)) 0 = false)
      (by simp [LassoExamples.evaluate, FiniteObservation.sets, SetAtom.finite]; decide),
    -- 5. Parent cancellation discharges both `fNever` (`F false`) and `gTrue` (`G true`) on `cycle 0`
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.fNever = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.gTrue = true)
      (by
        simp [LassoExamples.evaluate, LassoExamples.fNever, LassoExamples.gTrue,
          FiniteObservation.sets, SetAtom.finite]
        decide),
    -- 6. Persistent contexts do not discharge `fNever`, context death alone does not cancel `X`, and `U` rejects a false left side
    reject (P := LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.fNever 0 = true ∨
        LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.fNever 1 = true ∨
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.next (.or (.not (.atom .parentPresent)) LassoExamples.liveThis)) = true ∨
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.strongUntil (.not .truth) (.not (.atom .parentPresent))) = true)
      (by
        simp [LassoExamples.evaluate, LassoExamples.fNever, LassoExamples.liveThis,
          FiniteObservation.sets, SetAtom.finite]
        decide),
    -- 7. `weakUntil` cancelled at parent death (`t = 2`) holds from `t = 1` without reviving, while newly begun at `t = 3` fails
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 0)
          (.weakUntil (.and (.atom .parentPresent) (.not LassoExamples.liveThis))
            (.not (.atom .parentPresent))) 3 1 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.weakUntil (.and (.atom .parentPresent) (.not LassoExamples.liveThis))
            (.not (.atom .parentPresent))) 3 3 = false)
      (by
        simp [LassoExamples.evaluate, LassoExamples.liveThis,
          FiniteObservation.sets, SetAtom.finite]
        decide),
    -- 8. Captured head re-dereferences across step (`capturedHead` true) while captured target retains old value (`capturedTarget` false), and captured identity/parent navigation survive absence
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.capturedHead 3 3 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) LassoExamples.capturedTarget 3 3 = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.letSet .this (.next (.atom (.source (.inhabited (.var 0)))))) = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.next LassoExamples.liveThis) = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.next (.atom (.source (.inhabited (.thisStep .parent))))) = true)
      (by
        simp [LassoExamples.evaluate, LassoExamples.capturedHead, LassoExamples.capturedTarget,
          LassoExamples.liveThis, FiniteObservation.sets, SetAtom.finite]
        decide),
    -- 9. Finite quantifiers evaluate `one .this`, `lone (.extent 2)`, `all .empty`, `some .empty`, and `no .empty`
    accept (P := LassoExamples.evaluate (LassoExamples.cycle 0)
          (.quant .one .this (.next (.atom (.source (.inhabited (.var 0)))))) = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.quant .lone (.extent 2) .truth) = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.quant .all .empty (.not .truth)) = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.quant .some .empty .truth) = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 0) (.quant .no .empty .truth) = true)
      (by simp [LassoExamples.evaluate, FiniteObservation.sets, SetAtom.finite]; decide),
    -- 10. Finite checker protocol separates `.satisfied`, `.violated`, `.unsupported`, and `.malformed`, and checks `attachedFinite`
    accept (P := Verification.checkAt Examples.model LassoExamples.cert (LassoExamples.cycle 0)
          (some (FiniteAdapter.sets Examples.model (LassoExamples.cycle 0)))
          (.truth : LassoExamples.K) (.closed 3) 0 = .satisfied ∧
        Verification.checkAt Examples.model LassoExamples.cert (LassoExamples.cycle 0)
          (some (FiniteAdapter.sets Examples.model (LassoExamples.cycle 0)))
          (.not .truth : LassoExamples.K) (.closed 3) 0 = .violated ∧
        Verification.checkAt Examples.model LassoExamples.cert LassoExamples.duplicateTarget
          (some (FiniteAdapter.sets Examples.model LassoExamples.duplicateTarget))
          (.truth : LassoExamples.K) (.closed 3) 0 = .violated ∧
        Verification.checkAt Examples.model LassoExamples.cert (LassoExamples.cycle 0)
          (O := Observation.sets Examples.model (LassoExamples.cycle 0).unfold)
          none (.truth : LassoExamples.K) (.closed 3) 0 = .unsupported ∧
        Verification.checkRaw Examples.model LassoExamples.cert
          (some {LassoExamples.raw with loop := 4})
          (fun L => some (FiniteAdapter.sets Examples.model L))
          (.truth : LassoExamples.K) (.closed 3) 0 = .malformed ∧
        LassoExamples.liveThis.attachedFinite (LassoExamples.cycle 0)
          (FiniteObservation.sets Examples.model (LassoExamples.cycle 0)) (fun _ => {3}) = true ∧
        (.next LassoExamples.liveThis : LassoExamples.K).attachedFinite (LassoExamples.cycle 0)
          (FiniteObservation.sets Examples.model (LassoExamples.cycle 0)) (fun _ => {3}) = false ∧
        Verification.checkAt Examples.model LassoExamples.cert
          {LassoExamples.cycle 0 with identities := {Examples.pool with root := 1}}
          (some (FiniteAdapter.sets Examples.model
            {LassoExamples.cycle 0 with identities := {Examples.pool with root := 1}}))
          (.truth : LassoExamples.K) (.closed 3) 0 = .malformed)
      (by
        simp [Verification.checkAt, Verification.checkRaw, FiniteAdapter.sets,
          LassoExamples.liveThis, Core.attachedFinite, FiniteObservation.sets, SetAtom.finite]
        decide),
    -- 11. Mixed past/future history tracking distinguishes `t = 1` vs `t = 2` for `prev (prev truth)`, `eventually (prev (prev truth))`, and `since truth (prev truth)`
    accept (P := PastIntegrationExamples.run (.previous (.previous .truth)) 1 = false ∧
        PastIntegrationExamples.run (.previous (.previous .truth)) 2 = true ∧
        PastIntegrationExamples.run (.eventually (.previous (.previous .truth))) = true ∧
        PastIntegrationExamples.run (.always (.not (.previous (.previous .truth)))) = false ∧
        PastIntegrationExamples.run (.previous (.eventually .truth)) 1 = true ∧
        PastIntegrationExamples.run (.since (.not .truth) .truth) = true ∧
        PastIntegrationExamples.run (.since .truth (.previous .truth)) 1 = true)
      (by simp [PastIntegrationExamples.run, PastIntegrationExamples.total]; decide),
    -- 12. Parent gap resets `parentOnce` history while a persistent parent retains it (and past binders preserve captured identities)
    accept (P := PastIntegrationExamples.parentOnce =
          (Formula.once (.atom ()) : Formula PastIntegrationExamples.A PastIntegrationExamples.D 0).lower ∧
        PastIntegrationExamples.parentOnce.finite PastIntegrationExamples.history
          PastIntegrationExamples.mark (.closed 2) 2 = false ∧
        PastIntegrationExamples.parentOnce.finite
          {PastIntegrationExamples.history with live := fun k x => x != 2 || k == 2}
          PastIntegrationExamples.mark (.closed 2) 2 = true ∧
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.letSet .this (.previous (.atom (.source (.equal (.var 0) .this))))) 3 3 = false ∧
        LassoExamples.evaluate (LassoExamples.cycle 0)
          (.quant .one .this (.previous (.atom (.source (.inhabited (.var 0)))))) 3 3 = true)
      ⟨PastIntegrationExamples.parentOnce_lower,
        by simp [PastIntegrationExamples.parentOnce, PastIntegrationExamples.mark]; decide,
        by simp [PastIntegrationExamples.parentOnce, PastIntegrationExamples.mark]; decide,
        by simp [LassoExamples.evaluate, FiniteObservation.sets, SetAtom.finite]; decide,
        by simp [LassoExamples.evaluate, FiniteObservation.sets, SetAtom.finite]; decide⟩,
    -- 13. Partial `previous` demands no atom at `t = 0` (`.violated` positive / `.satisfied` negative), is `.undefined` at `t = 1`, and `.satisfied` at `t = 2`
    accept (P := PastIntegrationExamples.previousProgram.check PastIntegrationExamples.partialTrace
          PastIntegrationExamples.missingAtZero (.closed 0) 0 = .violated ∧
        PastIntegrationExamples.negativePreviousProgram.check PastIntegrationExamples.partialTrace
          PastIntegrationExamples.missingAtZero (.closed 0) 0 = .satisfied ∧
        PastIntegrationExamples.previousProgram.check PastIntegrationExamples.partialTrace
          PastIntegrationExamples.missingAtZero (.closed 0) 1 = .undefined ∧
        PastIntegrationExamples.previousProgram.check PastIntegrationExamples.partialTrace
          PastIntegrationExamples.missingAtZero (.closed 0) 2 = .satisfied)
      (by
        simp [Formula.Program.check, PastIntegrationExamples.previousProgram,
          PastIntegrationExamples.negativePreviousProgram, FinitePartialObservation.checked]
        decide),
    -- 14. Mutation witness 1 (`1 -> 0`): partial `once` at `t = 2` is `.undefined` despite a true present witness because `t = 0` is undefined
    accept (P := PastIntegrationExamples.onceProgram.check PastIntegrationExamples.partialTrace
        PastIntegrationExamples.missingAtZero (.closed 0) 2 = .undefined)
      (by
        simp [Formula.Program.check, PastIntegrationExamples.onceProgram,
          FinitePartialObservation.checked]
        decide),
    -- 15. Lowered core initializer keeps its inactive guard and accepts a later-undefined RHS
    accept (P :=
        let o := Initializers.ProductionExamples.initial .undefinedLater
        let τ := Initializers.ProductionExamples.fixed
        let v := Initializers.ProductionExamples.fixedView
        ∀ t x, x ∈ Initializers.attachments τ v o t → x ∈ τ.live t →
          (Initializers.lowerCore o).eval τ
            (Initializers.observation τ v Initializers.ProductionExamples.source).checked (.closed x) t)
      PastIntegrationExamples.lowered_initializer_keeps_inactive_guard,
    -- 16. Full composed behavioral qualification accepts the replaceable parent model (`check 0 = true`)
    accept (P := QualificationExamples.check 0 = true ∧
        QualificationExamples.cancellationModel.Satisfies (LassoExamples.cycle 0).unfold)
      ⟨QualificationExamples.replaceable_both_signs,
        QualificationExamples.full_replaceable_model⟩,
    -- 17. Full composed behavioral qualification rejects the stable parent model (`check 3 = true` refuted via `full_stable_rejection`)
    reject (P := QualificationExamples.check 3 = true)
      (fun h => QualificationExamples.full_stable_rejection
        ((QualificationExamples.check_agrees 3).mp h)),
    -- 18. Richer inherited finality model accepts the fixed trace and rejects reference target mutation
    accept (P := QualificationExamples.inheritedModel.Satisfies ModifierExamples.fixedInherited ∧
        ¬ QualificationExamples.inheritedModel.Satisfies (StructuralExamples.trace false))
      ⟨QualificationExamples.inherited_full_model,
        QualificationExamples.inherited_mutation_rejected⟩,
    -- 19. Mutation witness 2 (`0 -> 1`): strict partial implication `¬⊤ → atom` is `.undefined`, refuting `.satisfied`
    reject (P := QualificationExamples.Partial.check
        (.implies (.not .truth) QualificationExamples.Partial.atom) 0 false = .satisfied)
      (fun h => by
        rw [QualificationExamples.Partial.strict_false_implication] at h
        cases h),
    -- 20. Cancelled partial domain satisfies both signs while a defined false atom is `.violated`
    accept (P := (QualificationExamples.Partial.check
            QualificationExamples.Partial.atom.eventually 2 false = .satisfied ∧
          QualificationExamples.Partial.check
            QualificationExamples.Partial.atom.eventually 2 false 3 0 false = .satisfied) ∧
        QualificationExamples.Partial.check QualificationExamples.Partial.atom 1 false = .violated)
      ⟨QualificationExamples.Partial.cancelled_domain_both_signs,
        QualificationExamples.Partial.defined_false_distinct⟩,
    -- 21. Mutation witness 3 (`1 -> 0`): strict partial domains remain `.undefined` for early truth, missing quantifier domain, partially undefined counted member, and rebirth new domain
    accept (P := QualificationExamples.Partial.check
          QualificationExamples.Partial.atom.eventually 1 true = .undefined ∧
        (QualificationExamples.program
          (.quant .all () .truth : QualificationExamples.Partial.F) true).check
            QualificationExamples.Partial.L QualificationExamples.Partial.missingDomain (.closed 0) 0 = .undefined ∧
        (QualificationExamples.program
          (.quant .some () (.atom ()) : QualificationExamples.Partial.F) true).check
            QualificationExamples.Partial.L QualificationExamples.Partial.mixedMembers (.closed 0) 0 = .undefined ∧
        QualificationExamples.Partial.check
          QualificationExamples.Partial.atom.eventually 2 false 3 3 = .undefined)
      ⟨QualificationExamples.Partial.early_truth_still_undefined,
        QualificationExamples.Partial.missing_domain_not_empty.1,
        QualificationExamples.Partial.every_counted_member_defined .some,
        QualificationExamples.Partial.rebirth_new_domain⟩ ]

theorem observations_exact :
    observations = [1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1] := rfl

def main : IO Unit :=
  IO.println (repr observations)
