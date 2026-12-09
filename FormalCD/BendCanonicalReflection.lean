module

public import DPGraph.BendPredicateInterpretation
public import FormalCD.BendCanonicalRestrictions

/-! Direct reflection of the unchanged concrete witness interpretation at the
actual canonical restrictions. SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
A witness may retain any completely equal admitted packet. No source support,
separation or target primitive conclusion is assumed in its elimination.
-/

@[expose] public section
universe v e f s p h av ae u w
namespace FormalCD.BendCanonicalReflection
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows

namespace Concrete

/-- One existing concrete witness determines the predicate on the requested full
binding. This is the same witness envelope, not an independently supplied protocol. -/
-- [proof->req~predicate-interpretation~1]
theorem reflect {U : Type u} {p : Predicates.Symbol}
    (binding : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U)
    (evidence : BendPredicateInterpretation.Evidence p binding.map.code) :
    (BendPredicateSignature.fromOriginal p).comp binding.decode ∈
      (Predicates.interpretation U).meaning p :=
  (BendPredicateInterpretation.evidence_exact binding).mp ⟨evidence⟩

/-- Introduction preserves the actual requested code and full admission. -/
-- [proof->req~predicate-interpretation~1]
noncomputable def introduce {U : Type u} {p : Predicates.Symbol}
    (binding : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U)
    (holds : (BendPredicateSignature.fromOriginal p).comp binding.decode ∈
      (Predicates.interpretation U).meaning p) :
    BendPredicateInterpretation.Evidence p binding.map.code :=
  Classical.choice ((BendPredicateInterpretation.evidence_exact binding).mpr holds)

/-- The selected arrow is the actual edge description, not merely a span with
isomorphic or equal reduced behavior. Its original raw supports survive. -/
-- [proof->req~predicate-unary-maps~1]
theorem total_arrow {U : Type u}
    (binding : BendMorphism.Code (BendPredicateSignature.arity .total) (rawGraph.{u,w} U))
    (target : Arrow.{u,w} U) (selected : target = binding.edge ())
    (evidence : BendPredicateInterpretation.Evidence .total binding) :
    Function.Surjective target.raw.source := by
  have same := (evidence.packet_same.2 ()).trans selected.symm
  change (evidence.primitive.packet.edge Arity.UnaryEdge.arrow).arrow = target at same
  rw [← same]
  exact evidence.primitive.holds

/-- Reflect at any completely equal admitted packet, including arbitrary hidden
support/key descriptors. Admission is a representation fact, never the key law. -/
-- [proof->req~predicate-interpretation~1]
theorem packet {U : Type u} {p : Predicates.Symbol}
    (target : BendPredicateInterpretation.Packet.{u,w} U p) (valid : target.Valid)
    (evidence : BendPredicateInterpretation.Evidence p target.code.code) :
    target.Primitive p valid := by
  have holds := reflect (target.binding valid) evidence
  rw [BendPredicateInterpretation.Packet.binding_decode] at holds
  exact (BendPredicateInterpretation.Packet.primitive_exact target valid).mpr holds

/-- The existing envelope supplies admission of its requested packet. The
reflection theorem below does not assume a separate target validity certificate. -/
-- [proof->req~predicate-interpretation~1]
theorem packet_admission {U : Type u} {p : Predicates.Symbol}
    (target : BendPredicateInterpretation.Packet.{u,w} U p)
    (evidence : BendPredicateInterpretation.Evidence p target.code.code) : target.Valid := by
  let b : Binding (BendPredicateSignature.arity p) U := ⟨target.code,evidence.admits.2⟩
  have same : BendPredicateInterpretation.original b = target.rawDiagram :=
    (BendPredicateSignature.bindingEquiv p (rawGraph U)).apply_symm_apply target.rawDiagram
  have admitted : BendPredicateInterpretation.Admitted target.rawDiagram :=
    same ▸ BendPredicateInterpretation.originalAdmitted b
  exact ⟨admitted.vertices,fun edge => admitted.arrows edge⟩

/-- Direct key reflection consumes the original envelope, and obtains all
required admission from it. No target primitive law is a premise. -/
-- [proof->req~predicate-key~1]
theorem key_packet {U : Type u} {n : Nat}
    (target : BendPredicateInterpretation.Packet.{u,w} U (.key n))
    (evidence : BendPredicateInterpretation.Evidence (.key n) target.code.code) :
    ∃ valid : target.Valid, target.Primitive (.key n) valid :=
  ⟨packet_admission target evidence,packet target (packet_admission target evidence) evidence⟩

end Concrete

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

/-- Precompose the actual full encoding, retaining every selected vertex and
arrow descriptor. No replacement packet or quotient of formula values is used. -/
-- [impl->req~formalcd-metamodel-realization~1]
noncomputable def restriction (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol}
    (selected : BendMorphism.Map (BendPredicateSignature.arity p) BendMetamodelShape.shape) :=
  (binding D bank image valid).precompose selected

-- [proof->req~formalcd-formula-identity~1]
theorem restriction_actions (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol}
    (selected : BendMorphism.Map (BendPredicateSignature.arity p) BendMetamodelShape.shape) :
    (restriction D bank image valid selected).map.code.vertex =
      (binding D bank image valid).map.code.vertex ∘ selected.code.vertex ∧
    (restriction D bank image valid selected).map.code.edge =
      (binding D bank image valid).map.code.edge ∘ selected.code.edge := ⟨rfl,rfl⟩

-- [proof->req~formalcd-formula-identity~1]
theorem restriction_decode (valid : image.Valid (BendStructure.Registry.encode R).name)
    {p : Predicates.Symbol}
    (selected : BendMorphism.Map (BendPredicateSignature.arity p) BendMetamodelShape.shape) :
    (BendPredicateSignature.fromOriginal p).comp (restriction D bank image valid selected).decode =
      (BendMetamodelShape.bindingEquivalence (.inl p) selected).comp
        (BendCanonicalRestrictions.fullModel D bank image valid) := by
  unfold restriction
  rw [Binding.decode_precompose]
  change _ = (((BendPredicateSignature.fromOriginal p).comp selected.toPrefunctor).comp
    BendMetamodelShape.graphTo).comp
      (BendMetamodelShape.graphFrom.comp (binding D bank image valid).decode)
  simp only [Prefunctor.comp_assoc]
  rw [← Prefunctor.comp_assoc BendMetamodelShape.graphTo,
    show BendMetamodelShape.graphTo.comp BendMetamodelShape.graphFrom =
      Prefunctor.id BendMetamodelShape.shape.carrier from
      BendMetamodelShape.Bridge.native_roundtrip BendMetamodelShape.shapeEquiv,
    Prefunctor.id_comp]

noncomputable def totalBinding (valid : image.Valid (BendStructure.Registry.encode R).name) :=
  restriction D bank image valid (p := .total)
    (BendStructure.Supported.unaryMap BendMetamodelShape.shape .args)
noncomputable def keyBinding (valid : image.Valid (BendStructure.Registry.encode R).name) :=
  restriction D bank image valid (p := .key 2) BendMetamodelShape.keyBinding

-- [proof->req~formalcd-formula-identity~1]
theorem total_selection :
    BendMetamodelShape.bindingEquivalence (.inl .total)
      (BendStructure.Supported.unaryMap BendMetamodelShape.shape .args) =
        FormalCD.arrowBinding Metamodel.Edge.args := by
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro a b edge
  cases edge
  rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem total_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendPredicateInterpretation.Evidence .total (totalBinding D bank image valid).map.code) ↔
      Metamodel.Realization.Supported D := by
  rw [BendPredicateInterpretation.evidence_exact]
  change (BendPredicateSignature.fromOriginal .total).comp
    (restriction D bank image valid (p := .total) (BendStructure.Supported.unaryMap BendMetamodelShape.shape .args)).decode ∈ _ ↔ _
  rw [restriction_decode D bank image valid (p := .total) (BendStructure.Supported.unaryMap BendMetamodelShape.shape .args),total_selection]
  exact BendCanonicalRestrictions.full_total_args_iff D bank image valid

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~predicate-key~1]
theorem key_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendPredicateInterpretation.Evidence (.key 2) (keyBinding D bank image valid).map.code) ↔
      Metamodel.Realization.Separated D := by
  rw [BendPredicateInterpretation.evidence_exact]
  change (BendPredicateSignature.fromOriginal (.key 2)).comp
    (restriction D bank image valid (p := .key 2) BendMetamodelShape.keyBinding).decode ∈ _ ↔ _
  rw [restriction_decode D bank image valid (p := .key 2) BendMetamodelShape.keyBinding,BendMetamodelShape.key_binding]
  exact BendCanonicalRestrictions.literal_key_source_iff D bank image valid

/-- Actual satisfaction under the unchanged native concrete interpretation,
with the canonical full model and total-args declaration binding. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_total (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (BendPredicateInterpretation.interpretation _).Satisfies
      (binding D bank image valid).map.toPrefunctor
      ⟨.total,(BendStructure.Supported.unaryMap BendMetamodelShape.shape .args).toPrefunctor⟩ ↔
        Metamodel.Realization.Supported D := by
  change Nonempty (BendPredicateInterpretation.Evidence .total
    (BendMorphism.Map.fromPrefunctor
      ((BendStructure.Supported.unaryMap BendMetamodelShape.shape .args).toPrefunctor.comp
        (binding D bank image valid).map.toPrefunctor)).code) ↔ _
  rw [← BendMorphism.Map.to_comp,BendMorphism.Map.from_to]
  exact total_exact D bank image valid

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~predicate-key~1]
theorem satisfies_key (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (BendPredicateInterpretation.interpretation _).Satisfies
      (binding D bank image valid).map.toPrefunctor
      ⟨.key 2,BendMetamodelShape.keyBinding.toPrefunctor⟩ ↔
        Metamodel.Realization.Separated D := by
  change Nonempty (BendPredicateInterpretation.Evidence (.key 2)
    (BendMorphism.Map.fromPrefunctor
      (BendMetamodelShape.keyBinding.toPrefunctor.comp
        (binding D bank image valid).map.toPrefunctor)).code) ↔ _
  rw [← BendMorphism.Map.to_comp,BendMorphism.Map.from_to]
  exact key_exact D bank image valid

-- [proof->req~formalcd-realization-boundaries~1]
noncomputable def total_introduce (valid : image.Valid (BendStructure.Registry.encode R).name)
    (supported : Metamodel.Realization.Supported D) :
    BendPredicateInterpretation.Evidence .total (totalBinding D bank image valid).map.code :=
  Classical.choice ((total_exact D bank image valid).mpr supported)

-- [proof->req~formalcd-realization-boundaries~1]
theorem total_reflect (valid : image.Valid (BendStructure.Registry.encode R).name)
    (evidence : BendPredicateInterpretation.Evidence .total (totalBinding D bank image valid).map.code) :
    Metamodel.Realization.Supported D := (total_exact D bank image valid).mp ⟨evidence⟩

-- [proof->req~formalcd-realization-boundaries~1]
noncomputable def key_introduce (valid : image.Valid (BendStructure.Registry.encode R).name)
    (separated : Metamodel.Realization.Separated D) :
    BendPredicateInterpretation.Evidence (.key 2) (keyBinding D bank image valid).map.code :=
  Classical.choice ((key_exact D bank image valid).mpr separated)

-- [proof->req~formalcd-realization-boundaries~1]
theorem key_reflect (valid : image.Valid (BendStructure.Registry.encode R).name)
    (evidence : BendPredicateInterpretation.Evidence (.key 2) (keyBinding D bank image valid).map.code) :
    Metamodel.Realization.Separated D := (key_exact D bank image valid).mp ⟨evidence⟩

/-- Native support returns an actual original occurrence for each effective
formula. The unit payload contributes no additional semantic requirement. -/
def SupportLive := (x : F) → (BendCanonicalArities.Indices D bank x) × Unit

-- [proof->req~formalcd-realization-boundaries~1]
theorem support_live_exact : Nonempty (SupportLive D bank) ↔ Metamodel.Realization.Supported D := by
  constructor
  · rintro ⟨support⟩ d
    obtain ⟨x,rfl⟩ := bank.surjective d
    exact ⟨(support x).1⟩
  · intro support
    exact ⟨fun x => ⟨Classical.choice (support (bank x)),()⟩⟩

/-- The one live evaluator used for introduction has exactly the fixed original
argument action; it adds no source condition. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem evaluation_available : Nonempty (BendEffectiveSyntax.Arguments
    (BendCanonicalRestrictions.decode D bank)
    (fun x => (BendCanonicalRestrictions.decode D bank x).binding.edge)) :=
  ⟨BendEffectiveSyntax.arguments_exact _⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem total_live_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendPredicateInterpretation.Evidence .total (totalBinding D bank image valid).map.code) ↔
      Nonempty (SupportLive D bank) :=
  (total_exact D bank image valid).trans (support_live_exact D bank).symm

/-- Reflection returns the existing indexed source separation protocol. Its
packed occurrence keys remain unchanged; this is not an ordered-argument law. -/
-- [proof->req~formalcd-realization-boundaries~1]
-- [proof->req~predicate-key~1]
theorem key_indexed_exact (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendPredicateInterpretation.Evidence (.key 2) (keyBinding D bank image valid).map.code) ↔
      Nonempty (BendCanonicalRestrictions.Source.Separated (BendCanonicalArities.Indices D bank)
        (fun x => (BendCanonicalRestrictions.decode D bank x).binding.edge)
        (fun x => (BendCanonicalRestrictions.decode D bank x).symbol)) :=
  (key_exact D bank image valid).trans (BendCanonicalRestrictions.indexed_source_exact D bank).symm

-- [proof->req~predicate-key~1]
noncomputable def key_reflect_indexed (valid : image.Valid (BendStructure.Registry.encode R).name)
    (evidence : BendPredicateInterpretation.Evidence (.key 2) (keyBinding D bank image valid).map.code) :
    BendCanonicalRestrictions.Source.Separated (BendCanonicalArities.Indices D bank)
      (fun x => (BendCanonicalRestrictions.decode D bank x).binding.edge)
      (fun x => (BendCanonicalRestrictions.decode D bank x).symbol) :=
  Classical.choice ((key_indexed_exact D bank image valid).mp ⟨evidence⟩)

end FormalCD.BendCanonicalReflection
