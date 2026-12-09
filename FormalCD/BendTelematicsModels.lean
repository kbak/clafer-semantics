module

public import FormalCD.BendVCExamples
public import FormalCD.BendTelematicsShape
public import FormalCD.Telematics.Examples

/-! Whole-model laws for the actual Figure 21b candidate family. SoSyM
§6.1.1–3 and Figure 21b, with accepted Q7/Q8. The component and optional link
inventories are finite witnesses; the integer domain remains all mathematical
integers and the two versions are arbitrary. -/

@[expose] public section
namespace FormalCD.BendTelematicsModels
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Telematics
open FormalCD.BendVCExamples

instance (s : Bool) : Subsingleton (Server s) := by
  cases s <;> dsimp [Server] <;> infer_instance

-- [proof->req~formalcd-figure21-example~1]
theorem between_multiplicity (s a b : Bool) (upper : Nat) (h : 0 < upper) :
    TargetMultiplicity ⟨0,.finite upper⟩ (between (Server s) a b) := by
  intro x
  have : Subsingleton ((between (Server s) a b).toFamily.Index x) :=
    ⟨fun p q => Subtype.ext (Subsingleton.elim (α := Server s) _ _)⟩
  exact Telematics.Examples.zero_upper h

-- [proof->req~formalcd-figure21-example~1]
theorem between_set (s a b : Bool) : SetValued (between (Server s) a b) :=
  fun _ _ _ => Subsingleton.elim (α := Server s) _ _

-- [proof->req~formalcd-figure21-example~1]
theorem version_set (display ecu : Int) : SetValued (version display ecu) :=
  fun _ _ h => (version_total_single display ecu).2 (congrArg Prod.fst h)

-- [proof->req~formalcd-figure21-example~1]
theorem inverse_holds (s : Bool) :
    Inverse (between (Server s) false true) (between (Server s) true false) :=
  ⟨Span.Iso.refl _⟩

-- [proof->req~formalcd-figure21-example~1]
theorem cover_holds (s : Bool) (display ecu : Int) :
    (interpretation realization).Satisfies (model s display ecu) (declaration .cover) := by
  rintro ⟨x,b,rfl⟩
  cases b
  · exact ⟨1,(),rfl⟩
  · exact ⟨0,(),rfl⟩

-- [proof->req~formalcd-figure21-example~1]
theorem disjoint_holds (s : Bool) (display ecu : Int) :
    (interpretation realization).Satisfies (model s display ecu) (declaration .disjoint) := by
  intro i j hij l k he
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hv : object true = object false := congrArg Subtype.val he
    have bad := object_injective hv
    cases bad
  · have hv : object false = object true := congrArg Subtype.val he
    have bad := object_injective hv
    cases bad
  · exact hij rfl

-- [proof->req~formalcd-figure21-example~1]
theorem other_declarations (s : Bool) (display ecu : Int) (c : Declaration) (hc : c ≠ .vc) :
    (interpretation realization).Satisfies (model s display ecu) (declaration c) := by
  cases c
  · exact disjoint_holds s display ecu
  · exact cover_holds s display ecu
  · exact inverse_holds s
  · exact inclusion_valid true
  · exact inclusion_valid false
  · exact between_multiplicity s true false 5 (by decide)
  · exact version_one display ecu
  · exact between_multiplicity s false true 1 (by decide)
  · exact (hc rfl).elim
  · exact version_set display ecu
  · exact between_set s false true
  · exact between_set s true false

-- [proof->req~formalcd-vc-witnesses~1]
theorem model_iff (s : Bool) (display ecu : Int) :
    (interpretation realization).IsModel diagram.toDPGraph (model s display ecu) ↔
      (s = true → ecu ≤ display) := by
  constructor
  · intro h
    exact (satisfaction_exact s display ecu).mp (h _ (declared .vc))
  · intro h f ⟨c,hc⟩
    subst f
    by_cases hv : c = .vc
    · subst c; exact (satisfaction_exact s display ecu).mpr h
    · exact other_declarations s display ecu c hv

-- [impl->req~formalcd-vc-witnesses~1]
def wholeModel : (interpretation realization).Model diagram.toDPGraph :=
  ⟨model true 9 7,(model_iff true 9 7).mpr (by decide)⟩

-- [proof->req~formalcd-vc-witnesses~1]
theorem equal_model : (interpretation realization).IsModel diagram.toDPGraph (model true 7 7) :=
  (model_iff true 7 7).mpr (by decide)
-- [proof->req~formalcd-vc-witnesses~1]
theorem lower_not_model : ¬ (interpretation realization).IsModel diagram.toDPGraph (model true 7 9) := by
  rw [model_iff]; decide
-- [proof->req~formalcd-vc-witnesses~1]
theorem lower_other_declarations (c : Declaration) (hc : c ≠ .vc) :
    (interpretation realization).Satisfies (model true 7 9) (declaration c) :=
  other_declarations true 7 9 c hc
-- [proof->req~formalcd-vc-witnesses~1]
theorem unserved_model (display ecu : Int) :
    (interpretation realization).IsModel diagram.toDPGraph (model false display ecu) :=
  (model_iff false display ecu).mpr (by intro h; cases h)
-- [proof->req~formalcd-vc-witnesses~1]
theorem unserved_not_total : ¬ Total (between (Server false) false true) := by
  intro h
  obtain ⟨l,_⟩ := h (point false)
  exact l.elim
-- [proof->req~formalcd-vc-witnesses~1]
theorem every_integer_realized (n : Int) (s : Bool) (display ecu : Int) :
    realization.encode n ∈ (show Set Object from (model s display ecu).obj .int) := ⟨n,rfl⟩
-- [proof->req~formalcd-vc-witnesses~1]
theorem component_classes_nonempty : Nonempty comp ∧ Nonempty (view false) ∧ Nonempty (view true) :=
  ⟨⟨component false⟩,⟨point false⟩,⟨point true⟩⟩

-- The same result holds for the independent ordinary fixture; its ambient tags
-- and component labels differ, so this asserts semantic agreement, not equality.
-- [proof->req~formalcd-vc-witnesses~1]
theorem ordinary_models_agree (s : Bool) (display ecu : Int) :
    (interpretation realization).IsModel diagram.toDPGraph (model s display ecu) ↔
    (interpretation Telematics.Examples.integers).IsModel diagram.toDPGraph
      (Telematics.Examples.modelMap s ecu display) := by
  rw [model_iff,Telematics.Examples.model_iff]

-- [proof->req~formalcd-vc-witnesses~1]
theorem checker_whole_model (s : Bool) (display ecu : Int) :
    check s display ecu = true ↔
    (interpretation realization).IsModel diagram.toDPGraph (model s display ecu) := by
  rw [checker_exact,satisfaction_exact,model_iff]

-- Exact original server-link inventories for this example family.
def serverLinks : (s : Bool) → List (Server s)
  | false => []
  | true => [()]

-- [proof->req~formalcd-vc-witnesses~1]
theorem serverLinks_complete (s : Bool) (l : Server s) : l ∈ serverLinks s := by
  cases s with
  | false => exact l.elim
  | true => cases l; exact List.mem_singleton_self _

-- [proof->req~formalcd-vc-witnesses~1]
theorem serverLinks_nodup (s : Bool) : (serverLinks s).Nodup := by
  cases s with
  | false => exact List.nodup_nil
  | true => exact List.nodup_singleton ()

def observations : List Nat := BendVCExamples.observations ++
  [(serverLinks false).length,(serverLinks true).length]

-- [proof->req~formalcd-vc-witnesses~1]
theorem observations_exact : observations = [1,1,0,1,0,1,0,1,0,1] := rfl

-- All admitted full candidates, with independent ambient/link universes, share
-- this whole-bank correspondence. It quantifies over actual declarations.
-- [proof->req~formalcd-figure21-example~1]
theorem whole_model_exact {U : Type u} (r : BendInteger.Code U) (hr : r.Valid)
    (m : BendAmbientGraph.Binding.{u,w,0,0} BendVC.diagramShape U) :
    (BendVC.interpretation r).IsModel BendTelematicsShape.diagram.diagram.raw.object
      m.map.toPrefunctor ↔
    (Telematics.interpretation (r.toOrdinary hr)).IsModel Telematics.diagram.toDPGraph
      (BendVC.diagramFromOriginal.comp m.decode) := by
  constructor
  · intro hm f ⟨c,hc⟩
    subst f
    have hd := hm _ (show BendVocabulary.FormulaCode.toFormula (BendTelematicsShape.declaration c) ∈
      BendTelematicsShape.diagram.diagram.raw.object.declarations from ⟨c,rfl⟩)
    have h := (BendVC.formula_satisfaction_exact r hr m _).mp hd
    rw [show BendVC.formulaToOriginal (BendVocabulary.FormulaCode.toFormula (BendTelematicsShape.declaration c)) =
      Telematics.declaration c from BendTelematicsShape.declaration_exact c] at h
    exact h
  · intro hm f ⟨c,hc⟩
    subst f
    apply (BendVC.formula_satisfaction_exact r hr m _).mpr
    rw [show BendVC.formulaToOriginal (BendVocabulary.FormulaCode.toFormula (BendTelematicsShape.declaration c)) =
      Telematics.declaration c from BendTelematicsShape.declaration_exact c]
    exact hm _ (Telematics.declared c)

/-- Native whole-model protocol: the existing model plus extraction resources
for its actual VC binding. It does not change the meaning of IsModel. -/
-- [impl->req~formalcd-vc-witnesses~1]
structure Protocol {U : Type u} (r : BendInteger.Code U)
    (m : BendAmbientGraph.Binding.{u,w,0,0} BendVC.diagramShape U) where
  whole : (BendVC.interpretation r).IsModel BendTelematicsShape.diagram.diagram.raw.object m.map.toPrefunctor
  vc : BendVC.Extraction r (BendVC.binding.comp m.map).code

-- [proof->req~formalcd-vc-witnesses~1]
theorem protocol_exact {U : Type u} (r : BendInteger.Code U)
    (m : BendAmbientGraph.Binding.{u,w,0,0} BendVC.diagramShape U) :
    Nonempty (Protocol r m) ↔
      (BendVC.interpretation r).IsModel BendTelematicsShape.diagram.diagram.raw.object m.map.toPrefunctor := by
  constructor
  · exact fun ⟨p⟩ => p.whole
  · intro hm
    have hc := hm _ (show BendVocabulary.FormulaCode.toFormula (BendTelematicsShape.declaration .vc) ∈
      BendTelematicsShape.diagram.diagram.raw.object.declarations from ⟨.vc,rfl⟩)
    change (BendVC.interpretation r).Satisfies m.map.toPrefunctor BendVC.formula at hc
    obtain ⟨vc⟩ := (BendVC.extraction_satisfaction_exact r m).mpr hc
    exact ⟨⟨hm,vc⟩⟩

-- [proof->req~formalcd-vc-witnesses~1]
theorem protocol_ordinary_exact {U : Type u} (r : BendInteger.Code U) (hr : r.Valid)
    (m : BendAmbientGraph.Binding.{u,w,0,0} BendVC.diagramShape U) :
    Nonempty (Protocol r m) ↔
      (Telematics.interpretation (r.toOrdinary hr)).IsModel Telematics.diagram.toDPGraph
        (BendVC.diagramFromOriginal.comp m.decode) :=
  (protocol_exact r m).trans (whole_model_exact r hr m)

end FormalCD.BendTelematicsModels
