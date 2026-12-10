module

public import Clafer.Compile.Realization
public import Clafer.BendInheritedRealizationExamples

/-!
# Compiled inherited realization declarations, gluing & whole-model witnesses

Independent Lean oracle mirroring `bend/Clafer/compile_realization/`:
reuses the 5-declaration selected AST (`Sing`, `disp : Opt`, `Opt`, `sz` with
`xor` group and `authoredAbstract = false` / `isAbstract = true`, `sm` optional)
and its parametric candidate `config includeSm` over `Fin 4`, together with the
2-declaration explicit abstract leaf AST (`Sing`, `Leaf`) and
`leafNonemptyConfig` over `Fin 2`, from `Clafer.BendInheritedRealizationExamples`.

Proves all 12 canonical Lean witnesses for `Clafer.Compile.Realization`:
forgetfulness (`compileRealized.1 = compileAugmented`), declaration emission and
gluing for explicit abstract cover/disjoint (`dOpt`) and realized ordinary field
group (`dSz`), positive satisfaction of cover/disjoint, field group, and full
glued `IsModel` (`whole_model` / `correspondence`) on `config true`, separation on
`config false` (`completeBank` + `abstractFormula` still hold while `fieldFormula`
at `dSz` and full glued `IsModel` reject), empty-family (arity-0) `coverFormula`
rejection at `lLeaf`, and the single-site `selectedConfig` verdicts.
-/

@[expose] public section

namespace Clafer.BendCompileRealizationExamples
open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics
open Clafer.BendInheritedRealizationExamples

private theorem inRange_unrestricted {α : Type} : InRange unrestricted α := by
  unfold InRange unrestricted
  exact ⟨⟨Function.Embedding.ofIsEmpty⟩, trivial⟩

/-! ## 1. Authored Interpretations & Realization Identifiers -/

noncomputable def emptyAuthored :
    Interpretation (Constraints.signature input.constraint) (semanticGraph (Fin 4)) :=
  ⟨fun q => (constraintId_empty_ast q).elim⟩

noncomputable def emptyLeafAuthored :
    Interpretation (Constraints.signature leafInput.constraint) (semanticGraph (Fin 2)) :=
  ⟨fun q => (constraintId_empty_leaf q).elim⟩

noncomputable def optExplicitId : Compile.Realization.ExplicitId input :=
  ⟨dOpt, rfl⟩

noncomputable def szFieldId : Compile.Realization.FieldId input :=
  ⟨dSz, ⟨rfl, rfl⟩⟩

noncomputable def leafExplicitId : Compile.Realization.ExplicitId leafInput :=
  ⟨lLeaf, rfl⟩

theorem config_authoredHolds (includeSm : Bool) :
    Compile.Realization.AuthoredHolds input emptyAuthored (config includeSm) :=
  fun q => (constraintId_empty_ast q).elim

theorem sz_not_concrete_group :
    ¬ ∃ p : Compile.Groups.Id (family input), p.val = dSz := by
  rintro ⟨⟨d, hd⟩, rfl⟩
  change realCore.family.isAbstract dSz = false at hd
  rw [family_eq] at hd
  exact Bool.noConfusion hd

/-! ## 2. Forgetfulness & Actual Bank/Glued Declaration Emission (Witnesses 1–3) -/

-- [proof->req~clafer-compile-realization~1]
theorem forget_recovers_augmented :
    (Compile.Realization.compileRealized input).1 = Compile.compileAugmented input :=
  Compile.Realization.forget input

-- [proof->req~clafer-compile-realization~1]
theorem opt_abstract_declared_and_glued :
    Compile.Realization.abstractFormula input optExplicitId false ∈
      (Compile.Realization.bank input).diagram.declarations ∧
    Compile.Realization.abstractFormula input optExplicitId true ∈
      (Compile.Realization.bank input).diagram.declarations ∧
    (Compile.Realization.abstractFormula input optExplicitId false).translate (groupLabel input) ∈
      (Compile.Realization.glued input).declarations ∧
    (Compile.Realization.abstractFormula input optExplicitId true).translate (groupLabel input) ∈
      (Compile.Realization.glued input).declarations :=
  ⟨Compile.Realization.cover_declared input optExplicitId,
   Compile.Realization.disjoint_declared input optExplicitId,
   (Compile.Realization.glued_declarations input _).mpr ⟨.inr (.inl ⟨optExplicitId, false⟩), rfl⟩,
   (Compile.Realization.glued_declarations input _).mpr ⟨.inr (.inl ⟨optExplicitId, true⟩), rfl⟩⟩

-- [proof->req~clafer-compile-realization~1]
theorem sz_field_declared_and_glued :
    ((family input).isAbstract dSz = true ∧ realCore.explicitAbstract dSz = false) ∧
    Compile.Realization.fieldFormula input szFieldId ∈
      (Compile.Realization.bank input).diagram.declarations ∧
    (Compile.Realization.fieldFormula input szFieldId).translate (groupLabel input) ∈
      (Compile.Realization.glued input).declarations :=
  ⟨szFieldId.property,
   Compile.Realization.field_declared input szFieldId,
   (Compile.Realization.glued_declarations input _).mpr ⟨.inr (.inr szFieldId), rfl⟩⟩

/-! ## 3. Cover, Disjoint, Field & Whole-Model Correspondence (Witnesses 4–6) -/

theorem config_cover_dOpt (includeSm : Bool) :
    (DPGraph.Predicates.interpretation (Fin 4)).Satisfies
      ((config includeSm).interpret realCore.toEffectiveCore)
      (Compile.Realization.coverFormula realCore dOpt) :=
  (Compile.Realization.cover_iff realCore (config includeSm) dOpt).mpr
    (config_abstracts includeSm dOpt rfl).1

theorem config_disjoint_dOpt (includeSm : Bool) :
    (DPGraph.Predicates.interpretation (Fin 4)).Satisfies
      ((config includeSm).interpret realCore.toEffectiveCore)
      (Compile.Realization.disjointFormula realCore dOpt) :=
  (Compile.Realization.disjoint_iff realCore (config includeSm)
      (config_localConditions includeSm).1 dOpt).mpr
    (config_abstracts includeSm dOpt rfl).2

theorem config_abstractFormula_dOpt (includeSm : Bool) :
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      ((config includeSm).interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId false) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      ((config includeSm).interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId true) :=
  ⟨(Compile.Realization.abstract_iff input emptyAuthored (config includeSm)
      (config_localConditions includeSm).1).mpr (config_abstracts includeSm) optExplicitId false,
   (Compile.Realization.abstract_iff input emptyAuthored (config includeSm)
      (config_localConditions includeSm).1).mpr (config_abstracts includeSm) optExplicitId true⟩

theorem config_true_cover_and_disjoint_dOpt :
    (DPGraph.Predicates.interpretation (Fin 4)).Satisfies
      ((config true).interpret realCore.toEffectiveCore)
      (Compile.Realization.coverFormula realCore dOpt) ∧
    (DPGraph.Predicates.interpretation (Fin 4)).Satisfies
      ((config true).interpret realCore.toEffectiveCore)
      (Compile.Realization.disjointFormula realCore dOpt) :=
  ⟨config_cover_dOpt true, config_disjoint_dOpt true⟩

theorem config_true_field_dSz :
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      ((config true).interpret (EffectiveCore.erase input))
      (Compile.Realization.fieldFormula input szFieldId) :=
  (Compile.Realization.field_iff input emptyAuthored (config true)
      (config_typed true) szFieldId).mpr
    (config_true_groups dSz rfl)

-- [proof->req~clafer-compile-realization~1]
theorem config_true_whole_model :
    (config true).Typed (EffectiveCore.erase input) ∧
    (config true).Rooted (EffectiveCore.erase input) ∧
    (config true).DeclarationDisjoint (EffectiveCore.erase input) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).IsModel
      (Compile.Realization.glued input).toDPGraph
      (Compile.Realization.descend input (config true)) :=
  (Compile.Realization.whole_model input emptyAuthored realCore_selected (config true)).mpr
    ⟨config_true_satisfies, config_authoredHolds true⟩

theorem config_true_glued_model :
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).IsModel
      (Compile.Realization.glued input).toDPGraph
      (Compile.Realization.descend input (config true)) :=
  config_true_whole_model.2.2.2

/-! ## 4. Separation on `config false`: `#65` Bank + Abstract Hold, Field & Glued Reject (Witnesses 7–9) -/

theorem config_concrete_groups (includeSm : Bool) (p : Compile.Groups.Id (family input)) :
    Compile.Groups.Holds (family input) (config includeSm) p.val := by
  rcases p with ⟨d, hd⟩
  intro x
  change realCore.family.isAbstract d = false at hd
  change InRange ((realCore.family.group d).effective.range) _
  rw [family_eq] at hd ⊢
  fin_cases d <;> simp [explicitFamily] at hd ⊢
  all_goals exact inRange_unrestricted

theorem config_completeBank_model (includeSm : Bool) :
    (groupInterpretation input (Fin 4) emptyAuthored).IsModel
      (completeBank input).diagram
      ((config includeSm).interpret (EffectiveCore.erase input)) := by
  have hlocal := config_localModel includeSm
  rintro φ ⟨(l | q) | p, rfl⟩
  · exact hlocal _ ⟨l, rfl⟩
  · exact (constraintId_empty_ast q).elim
  · exact (generated_group_iff input emptyAuthored (config includeSm)
      (config_typed includeSm) p).mpr (config_concrete_groups includeSm p)

theorem config_bank_and_abstracts (includeSm : Bool) :
    (groupInterpretation input (Fin 4) emptyAuthored).IsModel
      (completeBank input).diagram
      ((config includeSm).interpret (EffectiveCore.erase input)) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      ((config includeSm).interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId false) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      ((config includeSm).interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId true) :=
  ⟨config_completeBank_model includeSm,
   (config_abstractFormula_dOpt includeSm).1,
   (config_abstractFormula_dOpt includeSm).2⟩

-- [proof->req~clafer-compile-realization~1]
theorem config_false_field_dSz_rejected :
    ¬ (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
        ((config false).interpret (EffectiveCore.erase input))
        (Compile.Realization.fieldFormula input szFieldId) := by
  intro h
  exact config_false_groups_sz_rejected
    ((Compile.Realization.field_iff input emptyAuthored (config false)
      (config_typed false) szFieldId).mp h)

-- [proof->req~clafer-compile-realization~1]
theorem config_false_glued_model_rejected :
    ¬ (Compile.Realization.interpretation input (Fin 4) emptyAuthored).IsModel
        (Compile.Realization.glued input).toDPGraph
        (Compile.Realization.descend input (config false)) := by
  intro h
  have hbank := (Compile.Realization.glued_model_iff input
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored) (config false)).mp h
  exact config_false_field_dSz_rejected
    (hbank _ (Compile.Realization.field_declared input szFieldId))

/-! ## 5. Empty-Family (Arity-0) Cover Rejection at `lLeaf` (Witness 10) -/

theorem leaf_no_subtypes (c : Fin 2) : leafCore.family.super c ≠ some lLeaf := by
  intro hsup
  have hids := congrArg (Option.map (Compile.sourceId leafAst)) hsup
  change Option.map (Compile.sourceId leafAst)
    (Compile.resolveOption leafAst (leafAst.at c).declaration.super _) = _ at hids
  rw [Compile.resolveOption_ids] at hids
  fin_cases c <;> cases hids

theorem leaf_member_card_zero :
    Fintype.card (Compile.Realization.Member leafCore lLeaf) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ => leaf_no_subtypes c hc⟩

theorem leaf_cover_declared :
    Compile.Realization.abstractFormula leafInput leafExplicitId false ∈
      (Compile.Realization.bank leafInput).diagram.declarations :=
  Compile.Realization.cover_declared leafInput leafExplicitId

-- [proof->req~clafer-compile-realization~1]
theorem leaf_nonempty_cover_rejected :
    ¬ (DPGraph.Predicates.interpretation (Fin 2)).Satisfies
        (leafNonemptyConfig.interpret leafCore.toEffectiveCore)
        (Compile.Realization.coverFormula leafCore lLeaf) := by
  intro h
  obtain ⟨c, hc, _⟩ := (Compile.Realization.cover_iff leafCore leafNonemptyConfig lLeaf).mp h
    g1 (by simp [leafNonemptyConfig])
  exact leaf_no_subtypes c hc

theorem leaf_nonempty_abstractFormula_cover_rejected :
    ¬ (Compile.Realization.interpretation leafInput (Fin 2) emptyLeafAuthored).Satisfies
        (leafNonemptyConfig.interpret (EffectiveCore.erase leafInput))
        (Compile.Realization.abstractFormula leafInput leafExplicitId false) :=
  leaf_nonempty_cover_rejected

/-! ## 6. Single-Site Selected Candidate Verdicts (Witnesses 11–12) -/

def includeChild : Bool := true

def selectedConfig : Configuration (Fin 5) (Fin 4) :=
  config includeChild

theorem selectedConfig_bank_and_abstracts :
    (groupInterpretation input (Fin 4) emptyAuthored).IsModel
      (completeBank input).diagram
      (selectedConfig.interpret (EffectiveCore.erase input)) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      (selectedConfig.interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId false) ∧
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).Satisfies
      (selectedConfig.interpret (EffectiveCore.erase input))
      (Compile.Realization.abstractFormula input optExplicitId true) :=
  config_bank_and_abstracts includeChild

theorem selectedConfig_glued_model :
    (Compile.Realization.interpretation input (Fin 4) emptyAuthored).IsModel
      (Compile.Realization.glued input).toDPGraph
      (Compile.Realization.descend input selectedConfig) :=
  config_true_glued_model

/-! ## 7. Executable 12-Element Observation Vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-compile-groups~1]
def observations : List Nat :=
  [accept forget_recovers_augmented,
   accept opt_abstract_declared_and_glued,
   accept sz_field_declared_and_glued,
   accept config_true_cover_and_disjoint_dOpt,
   accept config_true_field_dSz,
   accept config_true_whole_model,
   accept (config_bank_and_abstracts false),
   reject config_false_field_dSz_rejected,
   reject config_false_glued_model_rejected,
   reject leaf_nonempty_cover_rejected,
   accept selectedConfig_bank_and_abstracts,
   accept selectedConfig_glued_model]

theorem observations_exact :
    observations = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1] := rfl

end Clafer.BendCompileRealizationExamples
