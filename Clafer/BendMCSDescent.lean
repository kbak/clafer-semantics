module
public import Clafer.BendMCSGluing
public import FormalCD.BendReferentDescent

/-! SoSyM §§6.1.1–3 and §6.2.5: exact MCS metadata descent. Typed source
banks, compatible metadata, naming, and effective defaults remain distinct. -/
@[expose] public section
namespace Clafer.BendMCSDescent
open CategoryTheory DPGraph FormalCD
open DPGraph.BendMorphism DPGraph.BendReferentImage
open BendMCSFamilies BendMCSGluing FormalCD.BendStructure FormalCD.BendVocabulary
variable {C V CR MR UV UE Id : Type} {f : BendMCSFamilies.Code C}

-- [impl->req~clafer-gluing-formalcd~1]
def metadata (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (p : V → Option Id) :
    Total.Metadata r.graph Id := ⟨l.class_name,l.map_name,p,mode⟩
-- [impl->req~clafer-gluing-identity~1]
structure Compatible (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (p : V → Option Id) : Prop where
  incidence : BendMCSGluing.Incidence r l
  metadata : FormalCD.BendReferentDescent.MetadataCompatible (ends := endpoints r) l.class_referent l.map_referent (metadata r l p)

-- [proof->req~clafer-gluing-identity~1]
theorem compatible_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (registry : BendStructure.Registry Id) (p : V → Option Id) :
    Compatible r l p ↔ MCS.Gluing.Compatible r.decode (BendMCSLabels.decode l) (R := registry.decode) p := by
  constructor
  · intro h
    refine ⟨(incidence_exact r l).mp h.incidence,?_,?_,h.metadata.predefined,?_⟩
    · intro v w eq
      exact (BendName.same_exact _ _).mp (h.metadata.class_name v w eq)
    · intro m n eq
      exact (BendName.same_exact _ _).mp (h.metadata.map_name ((mapIdentityEquiv f).symm m) ((mapIdentityEquiv f).symm n) eq)
    · intro m n eq
      have same := h.metadata.mode ((mapIdentityEquiv f).symm m) ((mapIdentityEquiv f).symm n) eq
      simpa only [metadata,id_eq,← mode_exact,Equiv.apply_symm_apply] using same
  · intro h
    refine ⟨(incidence_exact r l).mpr h.toIncidence,⟨?_,?_,h.predefined,?_⟩⟩
    · intro v w eq
      exact (BendName.same_exact _ _).mpr (h.class_name v w eq)
    · intro m n eq
      have same := h.map_name (mapIdentityEquiv f m) (mapIdentityEquiv f n)
        (by simpa only [BendMCSLabels.decode,Equiv.symm_apply_apply] using eq)
      apply (BendName.same_exact _ _).mpr
      simpa only [metadata,BendMCSLabels.decode,Equiv.symm_apply_apply] using same
    · intro m n eq
      have same := h.mode (mapIdentityEquiv f m) (mapIdentityEquiv f n)
        (by simpa only [BendMCSLabels.decode,Equiv.symm_apply_apply] using eq)
      simpa only [metadata,id_eq,mode_exact] using same

-- [impl->req~clafer-gluing-formalcd~1]
abbrev Naming (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (registry : BendStructure.Registry Id) (p : V → Option Id) :=
  FormalCD.BendReferentDescent.Naming (ends := endpoints r) registry l.class_referent (metadata r l p)
-- [proof->req~clafer-gluing-formalcd~1]
theorem naming_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (registry : BendStructure.Registry Id) (p : V → Option Id) :
    Naming r l registry p ↔ MCS.Gluing.Naming (BendMCSLabels.decode l) (R := registry.decode) p := by
  constructor
  · intro h
    refine ⟨?_,?_,h.unique_predefined,?_⟩
    · intro v i eq
      exact (BendName.same_exact _ _).mp (h.predefined_name v i eq)
    · intro v eq bad
      exact h.user_name v eq ((registry.reserved_exact _).mpr bad)
    · intro m hm
      have observed : mode ((mapIdentityEquiv f).symm m) = .inclusion := by simpa only [← mode_exact,Equiv.apply_symm_apply] using hm
      exact (BendName.same_exact _ _).mp (h.inclusion_name _ observed) |>.trans (BendName.decode_encode "isA")
  · intro h
    refine ⟨?_,?_,h.unique_predefined,?_⟩
    · intro v i eq
      exact (BendName.same_exact _ _).mpr (h.predefined_name v i eq)
    · intro v eq bad
      exact h.user_name v eq ((registry.reserved_exact _).mp bad)
    · intro m hm
      apply (BendName.same_exact _ _).mpr
      have observed := h.inclusion_name (mapIdentityEquiv f m) (by simpa only [metadata,mode_exact] using hm)
      simpa only [metadata,BendMCSLabels.decode,Equiv.symm_apply_apply,BendName.decode_encode] using observed

section Descent
variable (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (p : V → Option Id)
  (image : BendMCSGluing.Code f V CR MR UV UE)
  (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
  (compatible : Compatible r l p)
-- [impl->req~clafer-gluing-formalcd~1]
def descended : Total.Metadata (BendMCSGluing.graph r image) Id :=
  FormalCD.BendReferentDescent.descendMetadata image.classes image.maps (metadata r l p)
-- [proof->req~clafer-gluing-formalcd~1]
include cv compatible in
theorem class_name_label (v : V) : BendName.Same ((descended r l p image).className (image.classes.label v)) (l.class_name v) :=
  FormalCD.BendReferentDescent.class_name_label cv compatible.metadata v
-- [proof->req~clafer-gluing-formalcd~1]
include mv compatible in
theorem map_name_label (m : MapId f) : BendName.Same ((descended r l p image).mapName (image.maps.label m)) (l.map_name m) :=
  FormalCD.BendReferentDescent.map_name_label mv compatible.metadata m
-- [proof->req~clafer-gluing-formalcd~1]
include cv compatible in
theorem predefined_label (v : V) : (descended r l p image).predefined (image.classes.label v) = p v :=
  FormalCD.BendReferentDescent.predefined_label cv compatible.metadata v
-- [proof->req~clafer-gluing-formalcd~1]
include cv compatible in
theorem kind_label (registry : BendStructure.Registry Id) (v : V) :
    ((descended r l p image).predefined (image.classes.label v)).map registry.kind = (p v).map registry.kind :=
  congrArg (Option.map registry.kind) (predefined_label r l p image cv compatible v)
-- [proof->req~clafer-gluing-formalcd~1]
include mv compatible in
theorem mode_label (m : MapId f) : (descended r l p image).mode (image.maps.label m) = mode m :=
  FormalCD.BendReferentDescent.mode_label mv compatible.metadata m
end Descent

/-- Repeated observers are independent certificates for exactly the same data. -/
abbrev MetadataInputs (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :=
  FormalCD.BendReferentDescent.MetadataInputs l.class_referent l.map_referent image.classes image.maps
abbrev NamingInputs (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :=
  FormalCD.BendReferentDescent.NamingInputs l.class_referent l.map_referent image.classes image.maps
-- [proof->req~clafer-gluing-formalcd~1]
theorem metadata_inputs_exact (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :
    Nonempty (MetadataInputs l image) ↔ Image.Valid l.class_referent image.classes ∧ Image.Valid l.map_referent image.maps :=
  FormalCD.BendReferentDescent.metadata_inputs_exact image.classes image.maps
-- [proof->req~clafer-gluing-formalcd~1]
theorem naming_inputs_exact (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :
    Nonempty (NamingInputs l image) ↔ Image.Valid l.class_referent image.classes ∧ Image.Valid l.map_referent image.maps :=
  FormalCD.BendReferentDescent.naming_inputs_exact

section Defaults
variable {F S : Type} {A : S → Graph.{0,0}}
  (r : Roles f V) (d : Description S A) (valid : d.Valid)

-- [proof->req~clafer-gluing-formalcd~1]
theorem inclusion_action (m : MapId f) :
    BendMCSFormulas.formulaEquiv r (d.embedCertified valid (Supported.inclusion r.graph m)) =
      (d.toVocabulary valid).embed (FormalCD.inclusionFormula (MCS.Gluing.roleArrow r.decode (mapIdentityEquiv f m))) := by
  change (FormulaCode.toFormula _).translate r.toOriginal = _
  apply Eq.trans (congrArg (fun φ => φ.translate r.toOriginal) (Supported.inclusion_action d valid r.graph m))
  have arrow : (⟨r.source m,r.target m,r.toOriginal.map (Total.arrow r.graph m)⟩ : Metamodel.ArrowData r.decode.graph) =
      ⟨r.decode.source (mapIdentityEquiv f m),r.decode.target (mapIdentityEquiv f m),MCS.Gluing.roleArrow r.decode (mapIdentityEquiv f m)⟩ :=
    MCS.Roles.arrowData_ext r.decode _ _ rfl
  exact ((d.toVocabulary valid).embed_translate _ _).symm.trans
    (congrArg (d.toVocabulary valid).embed ((FormalCD.inclusionFormula_translate (Total.arrow r.graph m) r.toOriginal).trans
      (congrArg (fun a : Metamodel.ArrowData r.decode.graph => FormalCD.inclusionFormula a.2.2) arrow)))
-- [proof->req~clafer-gluing-formalcd~1]
theorem setValued_action (m : MapId f) :
    BendMCSFormulas.formulaEquiv r (d.embedCertified valid (Supported.setValued r.graph m)) =
      (d.toVocabulary valid).embed (FormalCD.setValuedFormula (MCS.Gluing.roleArrow r.decode (mapIdentityEquiv f m))) := by
  change (FormulaCode.toFormula _).translate r.toOriginal = _
  apply Eq.trans (congrArg (fun φ => φ.translate r.toOriginal) (Supported.setValued_action d valid r.graph m))
  have arrow : (⟨r.source m,r.target m,r.toOriginal.map (Total.arrow r.graph m)⟩ : Metamodel.ArrowData r.decode.graph) =
      ⟨r.decode.source (mapIdentityEquiv f m),r.decode.target (mapIdentityEquiv f m),MCS.Gluing.roleArrow r.decode (mapIdentityEquiv f m)⟩ :=
    MCS.Roles.arrowData_ext r.decode _ _ rfl
  exact ((d.toVocabulary valid).embed_translate _ _).symm.trans
    (congrArg (d.toVocabulary valid).embed ((FormalCD.setValuedFormula_translate (Total.arrow r.graph m) r.toOriginal).trans
      (congrArg (fun a : Metamodel.ArrowData r.decode.graph => FormalCD.setValuedFormula a.2.2) arrow)))

/-- These are actual complete source-bank members, including vocabulary
projection and both unary vertices; no declaration is inserted. -/
-- [impl->req~clafer-gluing-formalcd~1]
structure SourceDefaults (bank : BendMCSFormulas.Bank r F S A) : Prop where
  inclusion : ∀ m,mode m = .inclusion → Nonempty (bank.code.Member (d.embed (Supported.inclusion r.graph m).val))
  ordinary : ∀ m,mode m = .ordinary → Nonempty (bank.code.Member (d.embed (Supported.setValued r.graph m).val))

-- [proof->req~clafer-gluing-formalcd~1]
theorem defaults_exact (bank : BendMCSFormulas.Bank r F S A) :
    SourceDefaults r d bank ↔ MCS.Gluing.Defaults (W := d.toVocabulary valid) r.decode bank.decode := by
  constructor
  · intro h
    constructor
    · intro m hm
      obtain ⟨n,rfl⟩ := (mapIdentityEquiv f).surjective m
      have member := (bank.member_declared (d.embedCertified valid (Supported.inclusion r.graph n))).mp (h.inclusion n (by simpa only [mode_exact] using hm))
      exact (inclusion_action r d valid n) ▸ member
    · intro m hm
      obtain ⟨n,rfl⟩ := (mapIdentityEquiv f).surjective m
      have member := (bank.member_declared (d.embedCertified valid (Supported.setValued r.graph n))).mp (h.ordinary n (by simpa only [mode_exact] using hm))
      exact (setValued_action r d valid n) ▸ member
  · intro h
    constructor
    · intro m hm
      apply (bank.member_declared (d.embedCertified valid (Supported.inclusion r.graph m))).mpr
      rw [inclusion_action]
      exact h.inclusion _ (by simpa only [mode_exact] using hm)
    · intro m hm
      apply (bank.member_declared (d.embedCertified valid (Supported.setValued r.graph m))).mpr
      rw [setValued_action]
      exact h.ordinary _ (by simpa only [mode_exact] using hm)

-- [proof->req~clafer-gluing-formalcd~1]
theorem defaults_generic (l : BendMCSLabels.Labels f V CR MR) (p : V → Option Id)
    (bank : BendMCSFormulas.Bank r F S A) : SourceDefaults r d bank ↔
      BendReferentDescent.SourceDefaults (ends := endpoints r) (metadata r l p) (d.toVocabulary valid)
        (fun i => FormulaCode.toFormula ⟨bank.code.formula i,bank.bindings i⟩) := by
  constructor
  · intro h
    constructor
    · intro m hm
      have member := (BendMCSGluing.Translate.member_declared bank.code bank.bindings (d.embedCertified valid (Supported.inclusion r.graph m))).mp (h.inclusion m hm)
      exact (Supported.inclusion_action d valid r.graph m) ▸ member
    · intro m hm
      have member := (BendMCSGluing.Translate.member_declared bank.code bank.bindings (d.embedCertified valid (Supported.setValued r.graph m))).mp (h.ordinary m hm)
      exact (Supported.setValued_action d valid r.graph m) ▸ member
  · intro h
    constructor
    · intro m hm
      apply (BendMCSGluing.Translate.member_declared bank.code bank.bindings (d.embedCertified valid (Supported.inclusion r.graph m))).mpr
      exact (Supported.inclusion_action d valid r.graph m).symm ▸ h.inclusion m hm
    · intro m hm
      apply (BendMCSGluing.Translate.member_declared bank.code bank.bindings (d.embedCertified valid (Supported.setValued r.graph m))).mpr
      exact (Supported.setValued_action d valid r.graph m).symm ▸ h.ordinary m hm

abbrev DefaultInputs (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :=
  BendReferentDescent.DefaultInputs d l.map_referent (endpoints r) image.classes image.maps
-- [proof->req~clafer-gluing-formalcd~1]
include valid in
theorem default_inputs_exact (l : BendMCSLabels.Labels f V CR MR) (image : BendMCSGluing.Code f V CR MR UV UE) :
    Nonempty (DefaultInputs r d l image) ↔ Image.Valid l.map_referent image.maps ∧ (BendMCSGluing.label r image).Valid :=
  BendReferentDescent.default_inputs_exact d valid
end Defaults

section Raw
variable {F S : Type} {A : S → Graph.{0,0}}
  (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (registry : BendStructure.Registry Id) (p : V → Option Id)
  (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
  (bank : BendMCSFormulas.Bank r F S A)
  (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
  (compatible : Compatible r l p)

/-- This comparison is for a typed source bank. The native low-level raw
constructor is inspectable before admission; its complete/build API supplies
that separate admission and retains admission of the translated bank. -/
-- [impl->req~clafer-gluing-formalcd~1]
noncomputable def raw : BendStructure.Raw (d.toVocabulary supported) Id :=
  BendReferentDescent.raw (metadata r l p) (d.toVocabulary supported)
    (fun i => FormulaCode.toFormula ⟨bank.code.formula i,bank.bindings i⟩) cv mv compatible.incidence
-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_object : (raw r l p image d supported bank cv mv compatible).object =
    BendMCSGluing.output r l image cv mv compatible.incidence bank := rfl
-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_metadata : (raw r l p image d supported bank cv mv compatible).className = (descended r l p image).className ∧
    (raw r l p image d supported bank cv mv compatible).predefined = (descended r l p image).predefined ∧
    (∀ {a b} (e : a ⟶ b), (raw r l p image d supported bank cv mv compatible).mapName e = (descended r l p image).mapName e.val) ∧
    (∀ {a b} (e : a ⟶ b), (raw r l p image d supported bank cv mv compatible).mode e = (descended r l p image).mode e.val) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_wellFormed (naming : Naming r l registry p) (defaults : SourceDefaults r d bank) :
    (raw r l p image d supported bank cv mv compatible).WellFormed registry := by
  exact BendReferentDescent.raw_wellFormed (ends := endpoints r) (metadata r l p) (d.toVocabulary supported)
    (fun i => FormulaCode.toFormula ⟨bank.code.formula i,bank.bindings i⟩) cv mv compatible.incidence registry naming
      ((defaults_generic r d supported l p bank).mp defaults)
-- [impl->req~clafer-gluing-formalcd~1]
noncomputable def cd (naming : Naming r l registry p) (defaults : SourceDefaults r d bank) :
    BendStructure.CD (d.toVocabulary supported) registry :=
  ⟨raw r l p image d supported bank cv mv compatible,
    raw_wellFormed r l registry p image d supported bank cv mv compatible naming defaults⟩
-- [proof->req~clafer-gluing-formalcd~1]
theorem cd_raw (naming : Naming r l registry p) (defaults : SourceDefaults r d bank) :
    (cd r l registry p image d supported bank cv mv compatible naming defaults).raw = raw r l p image d supported bank cv mv compatible := rfl

-- [impl->req~clafer-gluing-formalcd~1]
noncomputable def complete (naming : Naming r l registry p) (defaults : SourceDefaults r d bank) :
    Supported.CD d registry × (BendMCSGluing.Translate.code bank.code (BendMCSGluing.label r image)).Admission := by
  let live := Classical.choice (d.live_exact.mpr supported)
  refine ⟨⟨live,cd r l registry p image d supported bank cv mv compatible naming defaults⟩,?_⟩
  exact Classical.choice ((BendMCSFormulas.Code.admission_exact _).mpr
    (BendMCSGluing.Translate.translated_valid bank.code bank.bindings (BendMCSGluing.labelMap r l image cv mv compatible.incidence)))
-- [proof->req~clafer-gluing-formalcd~1]
theorem complete_raw (naming : Naming r l registry p) (defaults : SourceDefaults r d bank) :
    (complete r l registry p image d supported bank cv mv compatible naming defaults).1.diagram.raw = raw r l p image d supported bank cv mv compatible := by
  rfl

noncomputable def ordinaryRaw : RawOver (d.toVocabulary supported) registry.decode :=
  MCS.Gluing.raw r.decode (BendMCSLabels.decode l) p ((compatible_exact r l registry p).mp compatible) bank.decode

-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_class_exact (v : UV) :
    (ordinaryRaw r l registry p d supported bank compatible).className (classEquiv l image cv v) =
      BendName.decode ((raw r l p image d supported bank cv mv compatible).className v) := by
  apply (BendName.same_exact _ _).mp
  exact compatible.metadata.class_name _ _
    ((DPGraph.Gluing.representative_spec l.class_referent (classEquiv l image cv v)).trans
      (Image.representative_spec cv v).symm)
-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_predefined_exact (v : UV) :
    (ordinaryRaw r l registry p d supported bank compatible).predefined (classEquiv l image cv v) =
      (raw r l p image d supported bank cv mv compatible).predefined v :=
  compatible.metadata.predefined _ _
    ((DPGraph.Gluing.representative_spec l.class_referent (classEquiv l image cv v)).trans
      (Image.representative_spec cv v).symm)
-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_kind_exact (v : UV) :
    ((ordinaryRaw r l registry p d supported bank compatible).predefined (classEquiv l image cv v)).map registry.kind =
      ((raw r l p image d supported bank cv mv compatible).predefined v).map registry.kind :=
  congrArg (Option.map registry.kind) (raw_predefined_exact r l registry p image d supported bank cv mv compatible v)

-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_map_exact (e : UE) :
    (ordinaryRaw r l registry p d supported bank compatible).mapName
      (Total.arrow (ordinaryGraph r l) (mapEquiv l image mv e)) =
      BendName.decode ((raw r l p image d supported bank cv mv compatible).mapName (Total.arrow (BendMCSGluing.graph r image) e)) := by
  apply (BendName.same_exact _ _).mp
  exact compatible.metadata.map_name _ _
    ((DPGraph.Gluing.representative_spec (BendMCSLabels.decode l).mapReferent (mapEquiv l image mv e)).trans
      (Image.representative_spec mv e).symm)
-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_mode_exact (e : UE) :
    (ordinaryRaw r l registry p d supported bank compatible).mode
      (Total.arrow (ordinaryGraph r l) (mapEquiv l image mv e)) =
      (raw r l p image d supported bank cv mv compatible).mode (Total.arrow (BendMCSGluing.graph r image) e) := by
  have law := compatible.metadata.mode _ _
    ((DPGraph.Gluing.representative_spec (BendMCSLabels.decode l).mapReferent (mapEquiv l image mv e)).trans
      (Image.representative_spec mv e).symm)
  change (MCS.Gluing.mapRepresentative (BendMCSLabels.decode l) (mapEquiv l image mv e)).mode = mode (image.maps.representative e)
  simpa only [metadata,id_eq,← mode_exact,Equiv.apply_symm_apply,MCS.Gluing.mapRepresentative] using law

-- [proof->req~clafer-gluing-formalcd~1]
theorem raw_declared_exact (query : FormulaCode.Certified S A (BendMCSGluing.graph r image)) :
    FormulaCode.toFormula query ∈ (raw r l p image d supported bank cv mv compatible).object.declarations ↔
      resultFormulaEquiv r l image cv mv compatible.incidence query ∈
        (ordinaryRaw r l registry p d supported bank compatible).toDPGraph.declarations :=
  output_declared r l image cv mv compatible.incidence bank query

end Raw

section Resources
variable {F S : Type} {A : S → Graph.{0,0}}
  (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (registry : BendStructure.Registry Id) (p : V → Option Id)
  (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
  (bank : BendMCSFormulas.Bank r F S A)

/-- Live defaults retain both the actual complete member and its independently
certified binding. Their existence has exactly the original default meaning. -/
structure Declared (bank : BendMCSFormulas.Bank r F S A) (query : FormulaCode.Certified S A r.graph) where
  valid : DPGraph.BendMorphism.Code.Realization query.val.binding
  member : bank.code.Member query.val
-- [proof->req~clafer-gluing-formalcd~1]
theorem declared_exact (query : FormulaCode.Certified S A r.graph) : Nonempty (Declared r bank query) ↔ Nonempty (bank.code.Member query.val) :=
  ⟨fun ⟨h⟩ => ⟨h.member⟩,fun ⟨h⟩ => ⟨⟨Classical.choice ((DPGraph.BendMorphism.Code.realization_iff_valid _).mpr query.property),h⟩⟩⟩
structure SourceDefaultsLive where
  inclusion : ∀ m,mode m = .inclusion → Declared r bank (d.embedCertified supported (Supported.inclusion r.graph m))
  ordinary : ∀ m,mode m = .ordinary → Declared r bank (d.embedCertified supported (Supported.setValued r.graph m))
-- [proof->req~clafer-gluing-formalcd~1]
theorem defaults_live_exact : Nonempty (SourceDefaultsLive r d supported bank) ↔ SourceDefaults r d bank := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun m hm => ⟨(h.inclusion m hm).member⟩,fun m hm => ⟨(h.ordinary m hm).member⟩⟩
  · intro h
    exact ⟨⟨fun m hm => Classical.choice ((declared_exact r bank _).mpr (h.inclusion m hm)),
      fun m hm => Classical.choice ((declared_exact r bank _).mpr (h.ordinary m hm))⟩⟩

-- [impl->req~clafer-gluing-formalcd~1]
structure BuildInputs where
  vocabulary : d.Live
  signature : DPGraph.BendPushoutData.SignatureEvidence A
  target_live : BendReferentDescent.ShapeLive (BendMCSGluing.graph r image)
  compatible : Compatible r l p
  naming_inputs : NamingInputs l image
  source_naming : Naming r l registry p
  default_inputs : DefaultInputs r d l image
  source_defaults : SourceDefaultsLive r d supported bank
  graph_inputs : BendMCSGluing.Inputs r l image
  original : bank.code.Admission
-- [proof->req~clafer-gluing-formalcd~1]
theorem build_inputs_exact : Nonempty (BuildInputs r l registry p image d supported bank) ↔
    Image.Valid l.class_referent image.classes ∧ Image.Valid l.map_referent image.maps ∧
      Compatible r l p ∧ Naming r l registry p ∧ SourceDefaults r d bank := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨cv,mv,_⟩ := (BendMCSGluing.inputs_exact _ _ _).mp ⟨h.graph_inputs⟩
    exact ⟨cv,mv,h.compatible,h.source_naming,(defaults_live_exact r d supported bank).mp ⟨h.source_defaults⟩⟩
  · rintro ⟨cv,mv,compatible,naming,defaults⟩
    obtain ⟨vocabulary⟩ := d.live_exact.mpr supported
    obtain ⟨names⟩ := (naming_inputs_exact l image).mpr ⟨cv,mv⟩
    obtain ⟨defaultInputs⟩ := (default_inputs_exact r d supported l image).mpr ⟨mv,(BendMCSGluing.labelMap r l image cv mv compatible.incidence).valid⟩
    obtain ⟨defaultLive⟩ := (defaults_live_exact r d supported bank).mpr defaults
    obtain ⟨graphInputs⟩ := (BendMCSGluing.inputs_exact _ _ _).mpr ⟨cv,mv,compatible.incidence⟩
    obtain ⟨original⟩ := bank.admission_available
    exact ⟨⟨vocabulary,DPGraph.BendPushoutData.signatureEvidence A,BendReferentDescent.shapeLive _,compatible,names,naming,
      defaultInputs,defaultLive,graphInputs,original⟩⟩
end Resources
end Clafer.BendMCSDescent
