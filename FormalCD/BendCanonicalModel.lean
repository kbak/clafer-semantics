module

public import FormalCD.BendCanonicalNames
public import FormalCD.BendCanonicalArities
public import FormalCD.BendCanonicalBuiltins
public import FormalCD.BendCanonicalReflection

/-! The canonical whole model, SoSyM §6.1.3/Figure 21c and Appendix 2.
The interpretation is defined without a global selector realization. Its arity
witness retains the external context validity and the actual fixed selection.
Canonical model construction requires alignment at the actual canonical packet.
The mathematical existence construction does not synthesize a native global
selector. Independent source universes and full formula identities are retained. -/

@[expose] public section
universe v e f s p h av ae u w
namespace FormalCD.BendCanonicalModel
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows

namespace Fiber
variable {Id : Type p} {σ : Signature.{s,av,ae}} {G : Quiv.{v,e}} {U : Type u}

/-- This is the actual extension dispatch. Context validity needed by an arity
primitive is retained locally; it is not inferred from selector alignment. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
noncomputable def meaning (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (symbol : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Code (BendMetamodelShape.arities symbol) (rawGraph.{u,w} U)) : Prop :=
  match symbol with
  | .inl p => Nonempty (BendPredicateInterpretation.Evidence p binding)
  | .inr .nd => ∃ b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U,
      b.map.code = binding ∧ BendNameDiscipline.Meaning c.names registry b
  | .inr .ad => ∃ valid : c.arities.Valid,
      c.selector.Evidence (c.arities.toOrdinary valid) binding

-- [proof->req~dpgraph-interpretation~1]
theorem meaning_respects (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (symbol : BendMetamodelShape.Symbol)
    (a b : BendMorphism.Code (BendMetamodelShape.arities symbol) (rawGraph.{u,w} U))
    (same : a.Same b) : meaning c registry symbol a ↔ meaning c registry symbol b := by
  rw [(BendMorphism.Code.same_iff_eq a b).mp same]

-- [impl->req~dpgraph-interpretation~1]
noncomputable def interpretation (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) :
    Interpretation BendMetamodelShape.vocabulary.signature (rawGraph.{u,w} U).carrier where
  meaning p := {d | meaning c registry p (BendMorphism.Map.fromPrefunctor
    (G := BendMetamodelShape.arities p) (H := rawGraph U) d).code}

-- [proof->req~dpgraph-interpretation~1]
theorem interpretation_action (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (p : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Map (BendMetamodelShape.arities p) (rawGraph.{u,w} U)) :
    binding.toPrefunctor ∈ (interpretation c registry).meaning p ↔ meaning c registry p binding.code := by
  change meaning c registry p (BendMorphism.Map.fromPrefunctor binding.toPrefunctor).code ↔ _
  rw [BendMorphism.Map.from_to]

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction_action (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (p : BendMetamodelShape.Symbol)
    {H : BendMorphism.Graph} (binding : BendMorphism.Map (BendMetamodelShape.arities p) H)
    (model : BendMorphism.Map H (rawGraph.{u,w} U)) :
    (interpretation c registry).Satisfies model.toPrefunctor ⟨p,binding.toPrefunctor⟩ ↔
      meaning c registry p (binding.comp model).code :=
  interpretation_action c registry p (binding.comp model)

/-- Entire symbols and every vertex/arrow assignment are transported. -/
-- [proof->req~formalcd-formula-identity~1]
theorem formula_transport (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) {H : BendMorphism.Graph}
    (a b : BendVocabulary.FormulaCode.Certified BendMetamodelShape.Symbol BendMetamodelShape.arities H)
    (same : BendVocabulary.FormulaCode.Same a.val b.val) (model : BendMorphism.Map H (rawGraph.{u,w} U)) :
    (interpretation c registry).Satisfies model.toPrefunctor (BendVocabulary.FormulaCode.toFormula a) ↔
    (interpretation c registry).Satisfies model.toPrefunctor (BendVocabulary.FormulaCode.toFormula b) := by
  rw [(BendVocabulary.FormulaCode.full_formula_exact a b).mp same]

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem legacy_meaning (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) (p : BendMetamodelShape.Symbol)
    (binding : BendMorphism.Code (BendMetamodelShape.arities p) (rawGraph.{u,w} U)) :
    meaning c registry p binding ↔ c.legacy.meaning registry valid p binding := by
  cases p with
  | inl p => rfl
  | inr p => cases p with
    | nd => rfl
    | ad =>
      change (∃ h : c.arities.Valid, c.selector.Evidence (c.arities.toOrdinary h) binding) ↔ _
      rw [c.arity_exact registry valid binding]
      exact ⟨fun ⟨_,proof⟩ => proof,fun proof => ⟨valid.2,proof⟩⟩

-- [proof->req~dpgraph-interpretation~1]
theorem legacy_interpretation (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (valid : c.Valid) :
    interpretation c registry = c.legacy.interpretation registry valid := by
  unfold interpretation BendDisciplineInterpretation.Code.interpretation
  congr 1
  funext p
  apply Set.ext
  intro binding
  exact legacy_meaning c registry valid p _

-- [proof->req~predicate-interpretation~1]
theorem builtin_exact (c : BendFiberDescriptor.Context.{s,av,ae,v,e,u,w,p} Id σ G U)
    (registry : BendStructure.Registry Id) (p : Predicates.Symbol)
    (binding : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    meaning c registry (.inl p) binding.map.code ↔
      (BendPredicateSignature.fromOriginal p).comp binding.decode ∈ (Predicates.interpretation U).meaning p :=
  BendPredicateInterpretation.evidence_exact binding
end Fiber

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

noncomputable def context
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    BendFiberDescriptor.Context.{s,av,ae,v,e,_,max av ae,p} R.Id Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) :=
  ⟨BendCanonicalNames.context D,BendCanonicalArities.context D,choice⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem context_valid (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (context D choice).Valid := ⟨BendCanonicalNames.context_valid D,BendCanonicalArities.context_valid D⟩

/-- Only the choice at this exact full packet is fixed. -/
-- [impl->req~formalcd-metamodel-realization~1]
def Aligned (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) : Prop :=
  choice.describe (BendCanonicalArities.admittedPacket D bank image valid) =
    BendCanonicalArities.fiberDescriptor D bank image valid

noncomputable def interpreted (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :=
  Fiber.interpretation (context D choice) (BendStructure.Registry.encode R)

noncomputable def diagram : DPGraph BendMetamodelShape.vocabulary.signature :=
  ⟨BendMetamodelShape.shape.carrier,BendMetamodelShape.declarations⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem diagram_exact : diagram = BendMetamodelShape.raw.object := rfl

/-- Auxiliary context for context-independent builtins; its descriptor is unused. -/
noncomputable def builtinContext : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D) where
  names := by
    simpa only [BendStructure.Registry.decode_encode] using
      (BendCanonicalNames.context (F := F) (H := H) D).toContext (BendStructure.Registry.encode R) (BendCanonicalNames.context_valid D)
  arities := (BendCanonicalArities.context (F := F) (H := H) D).toOrdinary (BendCanonicalArities.context_valid D)
  describe := ArityDescriptor.missing


/-- Built-in satisfaction on the complete actual restriction. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem builtin_satisfaction (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : BendCanonicalBuiltins.IsBuiltin d) {p : Predicates.Symbol}
    (selected : BendMorphism.Map (BendPredicateSignature.arity p) BendMetamodelShape.shape)
    (formula_eq : declaration d = vocabulary.embed ⟨p,BendMetamodelShape.bindingEquivalence (.inl p) selected⟩) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      ⟨.inl p,selected.toPrefunctor⟩ := by
  apply (Fiber.satisfaction_action (context D choice) _ (.inl p) selected _).mpr
  apply (BendPredicateInterpretation.evidence_exact (BendCanonicalReflection.restriction D bank image valid selected)).mpr
  rw [BendCanonicalReflection.restriction_decode]
  have holds := BendCanonicalBuiltins.other_declarations D bank image valid (builtinContext D) d builtin
  rw [formula_eq] at holds
  exact holds

-- [proof->req~formalcd-metamodel-realization~1]
theorem other_declarations (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (d : Declaration) (builtin : BendCanonicalBuiltins.IsBuiltin d) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration d)) := by
  cases d <;> cases builtin
  case predefStrIn =>
    exact builtin_satisfaction D bank image valid choice .predefStrIn (by trivial) _ (BendMetamodelShape.declaration_exact .predefStrIn).symm
  case classIn =>
    exact builtin_satisfaction D bank image valid choice .classIn (by trivial) _ (BendMetamodelShape.declaration_exact .classIn).symm
  case mapIn =>
    exact builtin_satisfaction D bank image valid choice .mapIn (by trivial) _ (BendMetamodelShape.declaration_exact .mapIn).symm
  case predefIn =>
    exact builtin_satisfaction D bank image valid choice .predefIn (by trivial) _ (BendMetamodelShape.declaration_exact .predefIn).symm
  case singIn =>
    exact builtin_satisfaction D bank image valid choice .singIn (by trivial) _ (BendMetamodelShape.declaration_exact .singIn).symm
  case domIn =>
    exact builtin_satisfaction D bank image valid choice .domIn (by trivial) _ (BendMetamodelShape.declaration_exact .domIn).symm
  case inclIn =>
    exact builtin_satisfaction D bank image valid choice .inclIn (by trivial) _ (BendMetamodelShape.declaration_exact .inclIn).symm
  case nameSet =>
    exact builtin_satisfaction D bank image valid choice .nameSet (by trivial) _ (BendMetamodelShape.declaration_exact .nameSet).symm
  case nameTotal =>
    exact builtin_satisfaction D bank image valid choice .nameTotal (by trivial) _ (BendMetamodelShape.declaration_exact .nameTotal).symm
  case nameSingle =>
    exact builtin_satisfaction D bank image valid choice .nameSingle (by trivial) _ (BendMetamodelShape.declaration_exact .nameSingle).symm
  case predefNameSet =>
    exact builtin_satisfaction D bank image valid choice .predefNameSet (by trivial) _ (BendMetamodelShape.declaration_exact .predefNameSet).symm
  case predefNameTotal =>
    exact builtin_satisfaction D bank image valid choice .predefNameTotal (by trivial) _ (BendMetamodelShape.declaration_exact .predefNameTotal).symm
  case predefNameSingle =>
    exact builtin_satisfaction D bank image valid choice .predefNameSingle (by trivial) _ (BendMetamodelShape.declaration_exact .predefNameSingle).symm
  case soSet =>
    exact builtin_satisfaction D bank image valid choice .soSet (by trivial) _ (BendMetamodelShape.declaration_exact .soSet).symm
  case soTotal =>
    exact builtin_satisfaction D bank image valid choice .soTotal (by trivial) _ (BendMetamodelShape.declaration_exact .soTotal).symm
  case soSingle =>
    exact builtin_satisfaction D bank image valid choice .soSingle (by trivial) _ (BendMetamodelShape.declaration_exact .soSingle).symm
  case taSet =>
    exact builtin_satisfaction D bank image valid choice .taSet (by trivial) _ (BendMetamodelShape.declaration_exact .taSet).symm
  case taTotal =>
    exact builtin_satisfaction D bank image valid choice .taTotal (by trivial) _ (BendMetamodelShape.declaration_exact .taTotal).symm
  case taSingle =>
    exact builtin_satisfaction D bank image valid choice .taSingle (by trivial) _ (BendMetamodelShape.declaration_exact .taSingle).symm
  case predSet =>
    exact builtin_satisfaction D bank image valid choice .predSet (by trivial) _ (BendMetamodelShape.declaration_exact .predSet).symm
  case predTotal =>
    exact builtin_satisfaction D bank image valid choice .predTotal (by trivial) _ (BendMetamodelShape.declaration_exact .predTotal).symm
  case predSingle =>
    exact builtin_satisfaction D bank image valid choice .predSingle (by trivial) _ (BendMetamodelShape.declaration_exact .predSingle).symm
  case classifiersCover =>
    exact builtin_satisfaction D bank image valid choice .classifiersCover (by trivial) _ (BendMetamodelShape.declaration_exact .classifiersCover).symm
  case classifiersDisjoint =>
    exact builtin_satisfaction D bank image valid choice .classifiersDisjoint (by trivial) _ (BendMetamodelShape.declaration_exact .classifiersDisjoint).symm
  case predefinedCover =>
    exact builtin_satisfaction D bank image valid choice .predefinedCover (by trivial) _ (BendMetamodelShape.declaration_exact .predefinedCover).symm
  case predefinedDisjoint =>
    exact builtin_satisfaction D bank image valid choice .predefinedDisjoint (by trivial) _ (BendMetamodelShape.declaration_exact .predefinedDisjoint).symm

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_names (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .nd)) := by
  apply (Fiber.satisfaction_action (context D choice) _ (.inr .nd) BendMetamodelShape.nameMap _).mpr
  exact ⟨(binding D bank image valid).precompose BendMetamodelShape.nameMap,rfl,
    BendCanonicalNames.satisfies_names D bank image valid⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_arities (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .ad)) := by
  apply (Fiber.satisfaction_action (context D choice) _ (.inr .ad) BendMetamodelShape.arityMap _).mpr
  exact ⟨BendCanonicalArities.context_valid D,BendCanonicalArities.selected_meaning D bank image valid choice selected⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_total (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .argsTotal)) ↔
        Metamodel.Realization.Supported D :=
  (Fiber.satisfaction_action (context D choice) _ (.inl .total)
    (BendStructure.Supported.unaryMap BendMetamodelShape.shape .args) _).trans
      (BendCanonicalReflection.total_exact D bank image valid)

-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_key (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration .key)) ↔
        Metamodel.Realization.Separated D :=
  (Fiber.satisfaction_action (context D choice) _ (.inl (.key 2)) BendMetamodelShape.keyBinding _).trans
      (BendCanonicalReflection.key_exact D bank image valid)

/-- Every original declaration, including both disciplines and the two source
conditions, is proved at the actual canonical encoding map. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem declaration_holds (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D)
    (d : Declaration) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula (BendMetamodelShape.declaration d)) := by
  cases d
  case argsTotal => exact (satisfies_total D bank image valid choice).mpr supported
  case key => exact (satisfies_key D bank image valid choice).mpr separated
  case nd => exact satisfies_names D bank image valid choice
  case ad => exact satisfies_arities D bank image valid choice selected
  all_goals exact other_declarations D bank image valid choice _ (by trivial)


/-- The declaration witness may use any completely equal formula description.
This closure includes the symbol path and isolated vertex assignments. -/
-- [proof->req~formalcd-formula-identity~1]
-- [proof->req~formalcd-metamodel-realization~1]
theorem entry_holds (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D)
    (formula : BendMetamodelShape.Certified) (entry : BendMetamodelShape.Entry formula.val) :
    (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
      (BendVocabulary.FormulaCode.toFormula formula) :=
  (Fiber.formula_transport (context D choice) _ _ formula entry.same _).mp
    (declaration_holds D bank image valid choice selected supported separated entry.item)

/-- Exact closure over the existing complete declaration set. -/
-- [proof->req~dpgraph-interpretation~1]
theorem entry_model_exact (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (∀ formula : BendMetamodelShape.Certified, BendMetamodelShape.Entry formula.val →
      (interpreted D choice).Satisfies (binding D bank image valid).map.toPrefunctor
        (BendVocabulary.FormulaCode.toFormula formula)) ↔
    (interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor := by
  constructor
  · intro holds formula declared
    let certified := BendVocabulary.FormulaCode.fromFormula formula
    have roundtrip : BendVocabulary.FormulaCode.toFormula certified = formula :=
      BendVocabulary.FormulaCode.to_from (A := BendMetamodelShape.arities) formula
    have member : Nonempty (BendMetamodelShape.Entry certified.val) := by
      apply (BendMetamodelShape.declarations_exact certified).mp
      exact roundtrip.symm ▸ (show formula ∈ BendMetamodelShape.declarations from declared)
    obtain ⟨entry⟩ := member
    exact roundtrip ▸ holds certified entry
  · intro holds formula entry
    exact holds _ ((BendMetamodelShape.declarations_exact formula).mpr ⟨entry⟩)

/-- Necessity is independent of fixed-selector alignment and source proof
resources: it queries the two actual members and directly reflects satisfaction. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem necessary (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (model : (interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor) :
    Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D :=
  ⟨(satisfies_total D bank image valid choice).mp (model _ ⟨.argsTotal,rfl⟩),
   (satisfies_key D bank image valid choice).mp (model _ ⟨.key,rfl⟩)⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem model_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice) :
    (interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor ↔
      Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D := by
  constructor
  · exact necessary D bank image valid choice
  · rintro ⟨support,separation⟩
    exact (entry_model_exact D bank image valid choice).mp
      (entry_holds D bank image valid choice selected support separation)

/-- Agreement with the original theorem, preserving the actual represented
whole model rather than substituting an unrelated true interpretation. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem ordinary_model_iff (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice) :
    (interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor ↔
      (Metamodel.interpretation (Metamodel.Realization.context D)).IsModel
        Metamodel.diagram.toDPGraph (Metamodel.Realization.encode D) :=
  (model_iff D bank image valid choice selected).trans (Metamodel.Realization.model_iff D).symm

/-- This is exactly the existing certified map and whole-model predicate. -/
noncomputable def model (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D) :
    {m : BendMorphism.Map BendMetamodelShape.shape (rawGraph.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) //
      (interpreted D choice).IsModel diagram m.toPrefunctor} :=
  ⟨(binding D bank image valid).map,(model_iff D bank image valid choice selected).mpr ⟨supported,separated⟩⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem model_code (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice)
    (supported : Metamodel.Realization.Supported D) (separated : Metamodel.Realization.Separated D) :
    (model D bank image valid choice selected supported separated).val.code =
      (binding D bank image valid).map.code := rfl

/-- Mathematical alignment exists for every ordinary source CD and exact bank
and name-image presentation. This uses the ordinary classical selector from
#314; no native total selector algorithm is claimed. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem aligned_exists (valid : image.Valid (BendStructure.Registry.encode R).name) :
    ∃ choice, Aligned D bank image valid choice :=
  ⟨BendCanonicalArities.selector D bank image valid,BendFiberDescriptor.Selector.atPacket_selected _ _⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem every_source (valid : image.Valid (BendStructure.Registry.encode R).name) :
    ∃ choice, Aligned D bank image valid choice ∧
      ((interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor ↔
        Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D) := by
  obtain ⟨choice,selected⟩ := aligned_exists D bank image valid
  exact ⟨choice,selected,model_iff D bank image valid choice selected⟩

/-- The complete native source input record. Repeated fields certify the same
fixed source data; none assumes a target law or either source conclusion. -/
structure Inputs where
  admission0 : BendRealizationArrows.Inputs D bank image
  admission1 : BendRealizationArrows.Inputs D bank image
  admission2 : BendRealizationArrows.Inputs D bank image
  name_image : image.Valid (BendStructure.Registry.encode R).name
  names : BendCanonicalNames.Inputs (F := F) D image
  arities : BendCanonicalArities.Inputs D bank
  endpoints : (∀ e : ArrowData D.carrier, {v // v = e.1}) ×
    (∀ e : ArrowData D.carrier, {v // v = e.2.1})
  formulas : ∀ x, {c // c = BendEffectiveSyntax.raw (bank x).val}
  arguments : BendEffectiveSyntax.Arguments (fun x => BendEffectiveSyntax.raw (bank x).val)
    (fun x a => (BendEffectiveSyntax.raw (bank x).val).binding.edge a)
  kinds : (BendStructure.Registry.encode R).Live
  annotations : ∀ v, {i // i = D.predefined v}
  refinement : ∀ v, {i // i = D.predefined v}
  admission_annotations : ∀ v, {i // i = D.predefined v}

-- [proof->req~formalcd-realization-boundaries~1]
theorem inputs_exact : Nonempty (Inputs D bank image) ↔ image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨input⟩; exact input.name_image
  · intro valid
    obtain ⟨admission⟩ := (BendRealizationArrows.inputs_exact D bank image).mpr valid
    obtain ⟨names⟩ := (BendCanonicalNames.inputs_exact (F := F) D image).mpr valid
    obtain ⟨arities⟩ := BendCanonicalArities.inputs_exact D bank
    obtain ⟨kinds⟩ := BendStructure.Registry.live_exact (BendStructure.Registry.encode R)
    exact ⟨⟨admission,admission,admission,valid,names,arities,
      ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨_,rfl⟩,
      BendEffectiveSyntax.arguments_exact _,kinds,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩⟩

abbrev Conditions := BendCanonicalRestrictions.Choice.Select (BendCanonicalReflection.SupportLive D bank)
  (BendCanonicalRestrictions.Source.Separated (BendCanonicalArities.Indices D bank)
    (fun x => (BendCanonicalRestrictions.decode D bank x).binding.edge)
    (fun x => (BendCanonicalRestrictions.decode D bank x).symbol))

/-- Exact ordinary meaning of the indexed source conjunction. This is not a
native duplication of an affine model or condition callback. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem conditions_exact : Nonempty (Conditions D bank) ↔
    Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D := by
  constructor
  · rintro ⟨c⟩
    exact ⟨(BendCanonicalReflection.support_live_exact D bank).mp ⟨(c .zero).down⟩,
      (BendCanonicalRestrictions.indexed_source_exact D bank).mp ⟨(c (.next .zero)).down⟩⟩
  · rintro ⟨supported,separated⟩
    obtain ⟨support⟩ := (BendCanonicalReflection.support_live_exact D bank).mpr supported
    obtain ⟨separate⟩ := (BendCanonicalRestrictions.indexed_source_exact D bank).mpr separated
    exact ⟨BendCanonicalRestrictions.Choice.ofPair (support,separate)⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem model_conditions (valid : image.Valid (BendStructure.Registry.encode R).name)
    (choice : BendFiberDescriptor.Selector Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D))
    (selected : Aligned D bank image valid choice) :
    (interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor ↔
      Nonempty (Conditions D bank) :=
  (model_iff D bank image valid choice selected).trans (conditions_exact D bank).symm


/-- No source CD is excluded by the exact bank/image/resource presentations or
by mathematical selector availability. This does not require support/separation:
those remain precisely the subsequent whole-model acceptance conditions. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem every_ordinary_cd :
    let bank := Equiv.refl (Metamodel.Realization.Declared D)
    let image := Image.canonical (BendStructure.Registry.encode R).name
    let valid := Image.canonical_valid (BendStructure.Registry.encode R).name
    ∃ choice, Aligned D bank image valid choice ∧ Nonempty (Inputs D bank image) ∧
      ((interpreted D choice).IsModel diagram (binding D bank image valid).map.toPrefunctor ↔
        (Metamodel.interpretation (Metamodel.Realization.context D)).IsModel
          Metamodel.diagram.toDPGraph (Metamodel.Realization.encode D)) := by
  dsimp only
  obtain ⟨choice,selected⟩ := aligned_exists D (Equiv.refl _) (Image.canonical _) (Image.canonical_valid _)
  exact ⟨choice,selected,(inputs_exact D _ _).mpr (Image.canonical_valid _),
    ordinary_model_iff D _ _ (Image.canonical_valid _) choice selected⟩

end FormalCD.BendCanonicalModel
