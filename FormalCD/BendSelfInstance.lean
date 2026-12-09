module

public import FormalCD.BendLocalReconstruction
public import FormalCD.BendMetamodelInventory

/-! The actual Figure 21c metamodel's closed semantic self-instance.
SoSyM §6.1.3 and Appendix 2 Definitions 8–10. All source resources and the fixed
context are constructed here. The source's total-edge presentation is explicit;
default designated heads are never identified with ordinary heads merely from
an isomorphism. This is the particular bounded, context-dependent construction,
not a universe fixed point or an unrestricted realization theorem. -/

@[expose] public section
namespace FormalCD.BendSelfInstance
open CategoryTheory DPGraph DPGraph.Predicates Metamodel
open BendMorphism BendAmbientGraph BendReferentImage BendTaggedExtents BendRealizationArrows
open BendVocabulary

/-- The very supported source object constructed in the native metamodel. -/
noncomputable abbrev source := BendMetamodelShape.diagram.decode

/-- Total-edge presentations retain every original arrow, including endpoints. -/
def totalEdges (G : Graph) : G.Edge ≃ ArrowData G.carrier where
  toFun e := ⟨G.source e,G.target e,⟨e,rfl,rfl⟩⟩
  invFun e := e.2.2.val
  left_inv _ := rfl
  right_inv e := by rcases e with ⟨a,b,e,hs,ht⟩; cases hs; cases ht; rfl

noncomputable def bank : Declaration ≃ Realization.Declared source :=
  Equiv.ofBijective (fun d => ⟨FormulaCode.toFormula (BendMetamodelShape.declaration d),⟨d,rfl⟩⟩) (by
    constructor
    · intro a b same
      apply BendMetamodelShape.declaration_injective
      exact FormulaCode.equivalence.injective (congrArg Subtype.val same)
    · rintro ⟨_,d,rfl⟩; exact ⟨d,rfl⟩)

-- [proof->req~formalcd-formula-identity~1]
theorem bank_action (d : Declaration) :
    (bank d).val = FormulaCode.toFormula (BendMetamodelShape.declaration d) := rfl

/-- Source metadata uses the explicit singleton registry-image carrier, exactly
as the native source packet. No registry-name injectivity principle is assumed. -/
noncomputable def image : Image Unit BendName.Name Unit :=
  ⟨id,fun _ => BendName.encode "SING",id⟩

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem image_valid : image.Valid (BendStructure.Registry.encode BendMetamodelShape.registry.decode).name :=
  ⟨fun _ => by simp [image,BendStructure.Registry.encode,BendStructure.Registry.decode,
      BendMetamodelShape.registry,BendName.decode_encode],fun _ _ _ => Subsingleton.elim _ _,fun _ => rfl⟩

/-- Actual raw arity edges, before translating to typed total arrows. -/
abbrev Arrows := BendMetamodelInventory.Arrows

noncomputable def occurrence (d : Declaration) :
    Arrows d ≃ ArrowData (BendMetamodelShape.vocabulary.signature.arity (bank d).val.symbol) :=
  totalEdges (BendMetamodelShape.arities (BendMetamodelShape.declaration d).val.symbol)

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem supported : Realization.Supported source := by
  intro f
  obtain ⟨d,rfl⟩ := bank.surjective f
  exact (BendMetamodelInventory.supported d).map (occurrence d)

-- [proof->req~formalcd-metamodel-self-instance~1]
-- [proof->req~predicate-key~1]
theorem separated : Realization.Separated source := by
  intro f g symbols bags
  obtain ⟨a,rfl⟩ := bank.surjective f
  obtain ⟨b,rfl⟩ := bank.surjective g
  obtain ⟨bijection,targets⟩ := bags
  have same : a = b := BendMetamodelInventory.separated a b symbols
    ⟨((occurrence a).trans bijection).trans (occurrence b).symm,fun i => by
      have equal := congrArg (fun e : ArrowData source.carrier => e.2.2.val) (targets (occurrence a i))
      exact equal⟩
  exact congrArg bank same

abbrev Universe := SourceAmbient (F := Declaration) (H := Unit) source

noncomputable def reference := BendClosedArity.Source.defaultReference source bank image image_valid
noncomputable def code := reference.binding.map.code
noncomputable def context := BendClosedArity.Source.context source bank image reference image_valid
noncomputable def interpretation := BendClosedArity.Source.interpretation source bank image reference image_valid

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem source_resources : Nonempty (BendCanonicalModel.Inputs source bank image) :=
  (BendCanonicalModel.inputs_exact source bank image).mpr image_valid

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem reference_resources : Nonempty (BendClosedArity.Source.DefaultInputs source bank image) :=
  (BendClosedArity.Source.default_inputs_exact source bank image).mpr image_valid

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem whole_model : interpretation.IsModel BendCanonicalModel.diagram reference.binding.map.toPrefunctor :=
  (BendClosedArity.Source.model_iff source bank image reference image_valid).mpr ⟨supported,separated⟩

-- [impl->req~formalcd-metamodel-self-instance~1]
noncomputable def selfModel : interpretation.Model BendCanonicalModel.diagram :=
  BendClosedArity.Source.model source bank image reference image_valid supported separated

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem model_code : selfModel.val = reference.binding.map.toPrefunctor := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem raw_encoding :
    (BendClosedArity.Projection.binding reference.binding).map.code.Same
      (BendRealizationArrows.code source bank image) := reference.projection

/-- Equality closure includes all thirty declarations and every equal full
formula, preserving symbols and isolated vertex assignments. -/
-- [proof->req~formalcd-formula-identity~1]
theorem declared (formula : BendMetamodelShape.Certified) (member : BendMetamodelShape.Entry formula.val) :
    interpretation.Satisfies selfModel.val (FormulaCode.toFormula formula) :=
  BendClosedArity.Source.entry source bank image reference image_valid supported separated formula member

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem source_ordinary_model :
    (Metamodel.interpretation (Realization.context source)).IsModel Metamodel.diagram.toDPGraph
      (Realization.encode source) :=
  (BendClosedArity.Source.ordinary_model_iff source bank image reference image_valid).mp whole_model

/-- Exact decoding of the actual source object includes complete formulas,
metadata and the explicit singleton registry-identity correspondence. -/
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_source : BendMetamodelShape.decodedDiagram = Metamodel.diagram :=
  BendMetamodelShape.decodedDiagram_exact

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_self_instantiation :
    (Metamodel.interpretation (Realization.context Metamodel.diagram)).IsModel Metamodel.diagram.toDPGraph
      (Realization.encode Metamodel.diagram) := Realization.Self.self_instantiation

noncomputable def localRepresentation :=
  BendLocalReconstruction.Closed.canonical source bank image reference image_valid

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem local_valid : localRepresentation.Valid :=
  BendLocalReconstruction.Closed.canonical_valid source bank image reference image_valid

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem reconstruction : BendLocalReconstruction.decodeRaw localRepresentation = source.toRawOver :=
  BendLocalReconstruction.Closed.roundtrip source bank image reference image_valid

/-- The actual encoded Formula vertex carrier, not merely its source list. -/
abbrev FormulaCarrier := (code.vertex .formula).Carrier

noncomputable def formulaObjects : FormulaCarrier ≃ Declaration where
  toFun f := f.value.down
  invFun d := ⟨⟨d⟩⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

noncomputable def formulaIndex : FormulaCarrier ≃ Fin 30 :=
  formulaObjects.trans BendMetamodelInventory.declarationsEquiv.symm

/-- Formula subset objects are counted through actual admitted embedding. -/
noncomputable def FormulaExtent := (show Set Universe from reference.binding.decode.obj Metamodel.Node.formula)

noncomputable def formulaExtent : FormulaExtent ≃ Fin 30 :=
  ((code.vertex .formula).extentEquiv (reference.binding.admitted.vertices .formula)).symm.trans formulaIndex

noncomputable instance : Fintype FormulaCarrier := Fintype.ofEquiv (Fin 30) formulaIndex.symm
noncomputable instance : Fintype FormulaExtent :=
  Fintype.ofEquiv (Fin 30) formulaExtent.symm

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem thirty_formula_objects : Fintype.card FormulaCarrier = 30 :=
  (Fintype.card_congr formulaIndex).trans (Fintype.card_fin 30)

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem thirty_formula_extent : Fintype.card FormulaExtent = 30 :=
  (Fintype.card_congr formulaExtent).trans (Fintype.card_fin 30)

/-- Actual designated link identities of the returned model's args arrow. -/
abbrev ArgumentCarrier := (code.edge .args).span.Head

noncomputable def argumentOccurrences : ArgumentCarrier ≃ Sigma Arrows where
  toFun l := ⟨l.down.1,(occurrence l.down.1).symm l.down.2⟩
  invFun l := ⟨⟨l.1,occurrence l.1 l.2⟩⟩
  left_inv l := by
    rcases l with ⟨⟨d,i⟩⟩
    exact congrArg ULift.up (congrArg (Sigma.mk d) ((occurrence d).apply_symm_apply i))
  right_inv l := by rcases l with ⟨d,i⟩; simp only [Equiv.symm_apply_apply]

/-- The intermediate position is the original declaration with its own local
arity index; a repeated target never changes the local occurrence. -/
noncomputable def argumentPositions : ArgumentCarrier ≃
    Σ d : Declaration, Fin (BendMetamodelInventory.arityCount d) :=
  argumentOccurrences.trans (Equiv.sigmaCongrRight BendMetamodelInventory.arrowsEquiv)

-- [proof->req~formalcd-formula-identity~1]
theorem position_identity (a b : ArgumentCarrier) :
    argumentPositions a = argumentPositions b ↔ a = b := argumentPositions.injective.eq_iff

noncomputable instance : Fintype ArgumentCarrier :=
  Fintype.ofEquiv (Sigma Arrows) argumentOccurrences.symm

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem forty_six_argument_links : Fintype.card ArgumentCarrier = 46 :=
  (Fintype.card_congr argumentOccurrences).trans BendMetamodelInventory.original_occurrence_count

noncomputable def argumentIndex : ArgumentCarrier ≃ Fin 46 :=
  (Fintype.equivFin ArgumentCarrier).trans (Equiv.cast (congrArg Fin forty_six_argument_links))

/-- Relocation to typed endpoints does not change the designated link carrier. -/
-- [proof->req~span-representation~1]
theorem decoded_argument_links :
    (reference.binding.decode.map ((totalEdges BendMetamodelShape.shape) .args).2.2).Link = ArgumentCarrier := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem argument_owner (d : Declaration) (i : Arrows d) :
    ((code.edge .args).span.endpoints (argumentOccurrences.symm ⟨d,i⟩)).1 = Tagged.formula d := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem argument_target (d : Declaration) (i : Arrows d) :
    ((code.edge .args).span.endpoints (argumentOccurrences.symm ⟨d,i⟩)).2 =
      Tagged.arrow ((totalEdges BendMetamodelShape.shape) (BendMetamodelInventory.evaluate d i)) := by
  change Tagged.arrow ((Candidate.ofFormula (bank d).val).argument (occurrence d i)) = _
  apply congrArg Tagged.arrow
  apply (totalEdges BendMetamodelShape.shape).symm.injective
  rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem so_source (e : BendMetamodelShape.Edge) :
    ((code.edge .so).span.endpoints ⟨⟨(totalEdges BendMetamodelShape.shape) e⟩⟩).1 =
      Tagged.arrow ((totalEdges BendMetamodelShape.shape) e) := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem so_target (e : BendMetamodelShape.Edge) :
    ((code.edge .so).span.endpoints ⟨⟨(totalEdges BendMetamodelShape.shape) e⟩⟩).2 =
      Tagged.vertex (BendMetamodelShape.shape.source e) := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem ta_source (e : BendMetamodelShape.Edge) :
    ((code.edge .ta).span.endpoints ⟨⟨(totalEdges BendMetamodelShape.shape) e⟩⟩).1 =
      Tagged.arrow ((totalEdges BendMetamodelShape.shape) e) := rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem ta_target (e : BendMetamodelShape.Edge) :
    ((code.edge .ta).span.endpoints ⟨⟨(totalEdges BendMetamodelShape.shape) e⟩⟩).2 =
      Tagged.vertex (BendMetamodelShape.shape.target e) := rfl

/-- Equal argument values do not identify separate original occurrences. -/
-- [proof->req~formalcd-formula-identity~1]
theorem occurrence_identity (a b : Sigma Arrows) :
    argumentOccurrences.symm a = argumentOccurrences.symm b ↔ a = b :=
  argumentOccurrences.symm.injective.eq_iff

/-- The source formula and original arity arrow are preserved all the way
through the actual model link, rather than re-created from its target. -/
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem model_argument_roundtrip (l : ArgumentCarrier) :
    argumentOccurrences.symm (argumentOccurrences l) = l := argumentOccurrences.symm_apply_apply l

/-- The actual encoded Formula objects match the original ordinary self-model
through declaration identity, not through a name or argument-bag quotient. -/
noncomputable def originalFormulaObjects : FormulaCarrier ≃ Realization.extent Metamodel.diagram .formula :=
  formulaObjects.trans Realization.Self.formulaObjectsEquiv

noncomputable def originalOccurrence (d : Declaration) :
    Arrows d ≃ ArrowData (Metamodel.vocabulary.signature.arity (Metamodel.declaration d).symbol) := by
  cases d
  all_goals first
    | exact BendPredicateSignature.unaryEquiv.edge
    | exact (BendPredicateSignature.fanInEquiv 2).edge
    | exact (BendPredicateSignature.fanOutEquiv 2).edge
    | exact BendMetamodelShape.nameEquiv.edge
    | exact BendMetamodelShape.arityEquiv.edge

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_occurrence_target (d : Declaration) (i : Arrows d) :
    BendMetamodelShape.shapeEquiv.edge (BendMetamodelInventory.evaluate d i) =
      (Candidate.ofFormula (Metamodel.declaration d)).argument (originalOccurrence d i) := by
  cases d <;> first | rfl | (fin_cases i <;> rfl)

noncomputable def originalArgumentLinks : ArgumentCarrier ≃
    ((Realization.encode Metamodel.diagram).map Metamodel.Edge.args).Link :=
  (argumentOccurrences.trans (Equiv.sigmaCongrRight originalOccurrence)).trans
    Realization.Self.argumentLinksEquiv

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_formula_count :
    Fintype.card FormulaCarrier = Fintype.card (Realization.extent Metamodel.diagram .formula) :=
  Fintype.card_congr originalFormulaObjects

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_argument_count :
    Fintype.card ArgumentCarrier = Fintype.card (((Realization.encode Metamodel.diagram).map Metamodel.Edge.args).Link) :=
  Fintype.card_congr originalArgumentLinks

/-- The singleton registry transport and complete source binding correspondence
are the existing explicit bridges, not an identification by shared names. -/
-- [proof->req~formalcd-formula-identity~1]
theorem original_formula (d : Declaration) :
    BendMetamodelShape.decode (FormulaCode.fromFormula (bank d).val) = Metamodel.declaration d := by
  rw [bank_action,FormulaCode.from_to]
  exact BendMetamodelShape.declaration_exact d

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem reconstructed_native_raw :
    BendStructure.Raw.encode BendMetamodelShape.registry (BendLocalReconstruction.decodeRaw localRepresentation) =
      BendMetamodelShape.raw := by
  rw [reconstruction]
  exact BendStructure.Raw.encode_decode _ _

namespace Original
/-- A separate fixed reference with literally the original ordinary link heads.
The default native support heads need only be bijective to these, as above. -/
noncomputable def reference := BendClosedArity.Original.reference Metamodel.diagram

-- [proof->req~span-representation~1]
theorem heads (edge : BendMetamodelShape.Edge) :
    (reference.binding.map.code.edge edge).span.Head =
      ((Realization.encode Metamodel.diagram).map (BendMetamodelShape.shapeEquiv.edge edge).2.2).Link :=
  BendClosedArity.Original.original_heads Metamodel.diagram edge

-- [proof->req~formalcd-formula-identity~1]
theorem full_encoding :
    BendClosedArity.Rebase.diagram (ambientEquiv Metamodel.diagram (Equiv.refl _)) reference.binding.decode =
      BendMetamodelShape.graphTo.comp (Realization.encode Metamodel.diagram) :=
  BendClosedArity.Original.full_decode Metamodel.diagram

/-- This exact all-binding theorem uses its fixed original-head reference and
ambient transport; it never infers span equality from an isomorphism. -/
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem all_queries (d : Metamodel.arityShape ⥤q semanticGraph.{0,0} (Realization.Ambient Metamodel.diagram)) :
    BendClosedArity.Closed.Meaning
      (BendClosedArity.Source.context Metamodel.diagram (Equiv.refl _)
        (BendClosedArity.Original.image (R := Metamodel.registry)) reference (Image.canonical_valid _))
      (BendClosedArity.Original.query Metamodel.diagram d).map.code ↔
    ArityDiscipline (Realization.arities Metamodel.diagram) d
      ((Realization.context Metamodel.diagram).describe d) :=
  BendClosedArity.Original.every_query Metamodel.diagram d

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem reconstruction :
    Realization.decodeRaw Realization.Self.selfModel.val (Realization.context Metamodel.diagram)
      (Realization.modes Metamodel.diagram) = Metamodel.diagram.toRawOver := Realization.Self.self_reconstruction

end Original

end FormalCD.BendSelfInstance
