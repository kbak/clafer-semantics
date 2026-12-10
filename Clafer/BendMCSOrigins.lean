module
public import Clafer.BendMCSDescent
public import Clafer.MCS.Gluing.Origins

/-! SoSyM §6.1, §6.2.3/Table 8 and §6.2.5: canonical origin annotations and
derived gluing naming. Semantic origins determine predefined registry entries;
displayed spelling never classifies a vertex. Metadata compatibility and
effective defaults remain explicit hypotheses for FormalCD construction. -/
@[expose] public section
namespace Clafer.BendMCSOrigins
open CategoryTheory DPGraph FormalCD
open DPGraph.BendMorphism DPGraph.BendReferentImage
open BendMCSFamilies BendMCSGluing BendMCSDescent
open FormalCD.BendStructure FormalCD.BendVocabulary

abbrev Id := MCS.Gluing.Predefined

-- [impl->req~clafer-gluing-formalcd~1]
def registry : BendStructure.Registry Id :=
  BendStructure.Registry.encode MCS.Gluing.registry

-- [proof->req~clafer-gluing-formalcd~1]
@[simp] theorem registry_decode : registry.decode = MCS.Gluing.registry :=
  BendStructure.Registry.decode_encode MCS.Gluing.registry

-- [proof->req~clafer-gluing-formalcd~1]
theorem registry_live : Nonempty registry.Live :=
  BendStructure.Registry.live_exact registry

-- [impl->req~clafer-gluing-formalcd~1]
def annotation : Origin → Option Id :=
  MCS.Gluing.originAnnotation

def origin : Option Id → Origin
  | none => .user
  | some .sing => .syntheticRoot
  | some (.primitive domain) => .primitive domain

-- [proof->req~clafer-gluing-formalcd~1]
@[simp] theorem origin_roundtrip (o : Origin) : origin (annotation o) = o := by
  cases o <;> rfl

-- [proof->req~clafer-gluing-formalcd~1]
@[simp] theorem annotation_roundtrip (a : Option Id) : annotation (origin a) = a := by
  cases a with
  | none => rfl
  | some id => cases id <;> rfl

-- [proof->req~clafer-gluing-formalcd~1]
theorem annotation_injective : Function.Injective annotation := by
  intro x y h
  rw [← origin_roundtrip x, ← origin_roundtrip y, h]

section Inverse
variable {C V : Type}

abbrev Choice (heads : C → V) (v : V) := {c : C // v = heads c}

-- [impl->req~clafer-gluing-formalcd~1]
def headInverse (heads : C → V) (chosen : ∀ v, Choice heads v) (v : V) : C :=
  (chosen v).val

-- [proof->req~clafer-gluing-formalcd~1]
theorem inverse_right (heads : C → V) (chosen : ∀ v, Choice heads v) (v : V) :
    heads (headInverse heads chosen v) = v :=
  (chosen v).property.symm

-- [proof->req~clafer-gluing-formalcd~1]
def inverse_live (heads : C → V) (chosen : ∀ v, Choice heads v) :
    ∀ v, {c : C // c = headInverse heads chosen v} :=
  fun v => ⟨headInverse heads chosen v, rfl⟩

-- [proof->req~clafer-gluing-formalcd~1]
theorem inverse_independent (heads : C → V) (inj : Function.Injective heads)
    (first second : ∀ v, Choice heads v) :
    headInverse heads first = headInverse heads second := by
  funext v
  exact inj ((inverse_right heads first v).trans (inverse_right heads second v).symm)

-- [proof->req~clafer-gluing-formalcd~1]
theorem inverse_left (heads : C → V) (inj : Function.Injective heads)
    (chosen : ∀ v, Choice heads v) (c : C) :
    headInverse heads chosen (heads c) = c :=
  inj (inverse_right heads chosen (heads c))

-- [proof->req~clafer-gluing-formalcd~1]
theorem choice_exact (heads : C → V) :
    Nonempty (∀ v, Choice heads v) ↔ Function.Surjective heads := by
  constructor
  · rintro ⟨chosen⟩ v
    exact ⟨headInverse heads chosen v, inverse_right heads chosen v⟩
  · intro surj
    classical
    exact ⟨fun v => ⟨Classical.choose (surj v), (Classical.choose_spec (surj v)).symm⟩⟩
end Inverse

section Annotations
variable {C V CR MR : Type} {f : BendMCSFamilies.Code C}

-- [impl->req~clafer-gluing-formalcd~1]
def code (f : BendMCSFamilies.Code C) (owners : V → C) (v : V) : Option Id :=
  annotation (f.rows (owners v)).origin

-- [impl->req~clafer-gluing-formalcd~1]
def canonical (r : Roles f V) (selected : ∀ v, Choice r.head v) : V → Option Id :=
  code f (headInverse r.head selected)

def At (heads : C → V) (owners : V → C) (v : V) :=
  {c : C // c = owners v ∧ v = heads c}

-- [proof->req~clafer-gluing-formalcd~1]
def observe (heads : C → V) (selected : ∀ v, Choice heads v) (v : V) :
    At heads (headInverse heads selected) v :=
  ⟨(selected v).val, rfl, (selected v).property⟩

-- [proof->req~clafer-gluing-formalcd~1]
theorem annotations_head (r : Roles f V) (inj : Function.Injective r.head)
    (selected : ∀ v, Choice r.head v) (c : C) :
    canonical r selected (r.head c) = annotation (f.rows c).origin := by
  change annotation (f.rows (headInverse r.head selected (r.head c))).origin = _
  rw [inverse_left r.head inj selected c]

-- [proof->req~clafer-gluing-formalcd~1]
theorem annotations_independent (r : Roles f V) (inj : Function.Injective r.head)
    (first second : ∀ v, Choice r.head v) :
    canonical r first = canonical r second :=
  congrArg (code f) (inverse_independent r.head inj first second)

-- [proof->req~clafer-gluing-formalcd~1]
theorem annotations_exact (r : Roles f V) (hc : r.Cojoining) :
    canonical r hc.head_surjective = MCS.Gluing.annotations ((Roles.cojoining_exact r).mp ⟨hc⟩) := by
  let hc' : r.decode.Cojoining := (Roles.cojoining_exact r).mp ⟨hc⟩
  funext v
  obtain ⟨c, rfl⟩ := hc.head_surjective v
  rw [annotations_head r hc.head_injective hc.head_surjective c, Roles.head_exact,
      MCS.Gluing.annotations_head hc' c]
  rfl

-- [proof->req~clafer-gluing-formalcd~1]
def origins_live (f : BendMCSFamilies.Code C) :
    ∀ c, {o : Origin // o = (f.rows c).origin} :=
  fun c => ⟨(f.rows c).origin, rfl⟩

/-- Callable observation bundle consumed by native naming derivation; every
valid family/naming assignment supplies it for the cojoining inverse. -/
structure NamingInputs (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (owners : V → C) where
  canonical_owners : ∀ v, At r.head owners v
  user_owners : ∀ v, At r.head owners v
  first_owners : ∀ v, At r.head owners v
  second_owners : ∀ v, At r.head owners v
  canonical_rows : f.Live
  user_rows : f.Live
  first_rows : f.Live
  second_rows : f.Live
  inclusion_rows : f.Live
  second_family : BendMCSFamilies.WellFormed f
  user_naming : BendMCSLabels.Naming r l

-- [proof->req~clafer-gluing-formalcd~1]
theorem naming_inputs_available (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (wf : BendMCSFamilies.WellFormed f) (selected : ∀ v, Choice r.head v)
    (nam : BendMCSLabels.Naming r l) :
    Nonempty (NamingInputs r l (headInverse r.head selected)) :=
  ⟨⟨observe r.head selected, observe r.head selected, observe r.head selected, observe r.head selected,
    f.live, f.live, f.live, f.live, f.live, wf, nam⟩⟩
end Annotations

section Construct
variable {C V CR MR UV UE F S : Type} {A : S → Graph.{0,0}} {f : BendMCSFamilies.Code C}

-- [impl->req~clafer-gluing-formalcd~1]
def owners {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR} {bank : BendMCSFormulas.Bank r F S A}
    (valid : BendMCSFormulas.Valid l bank) : V → C :=
  headInverse r.head valid.cojoining.head_surjective

-- [impl->req~clafer-gluing-formalcd~1]
def annotations {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR} {bank : BendMCSFormulas.Bank r F S A}
    (valid : BendMCSFormulas.Valid l bank) : V → Option Id :=
  canonical r valid.cojoining.head_surjective

-- [proof->req~clafer-gluing-formalcd~1]
theorem construct_annotations_head {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR}
    {bank : BendMCSFormulas.Bank r F S A} (valid : BendMCSFormulas.Valid l bank) (c : C) :
    annotations valid (r.head c) = annotation (f.rows c).origin :=
  annotations_head r valid.cojoining.head_injective valid.cojoining.head_surjective c

-- [proof->req~clafer-gluing-formalcd~1]
theorem construct_annotations_independent {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR}
    {bank : BendMCSFormulas.Bank r F S A}
    (first second : BendMCSFormulas.Valid l bank) :
    annotations first = annotations second :=
  annotations_independent r first.cojoining.head_injective
    first.cojoining.head_surjective second.cojoining.head_surjective

-- [proof->req~clafer-gluing-formalcd~1]
theorem construct_annotations_exact {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR}
    {bank : BendMCSFormulas.Bank r F S A} (valid : BendMCSFormulas.Valid l bank) :
    annotations valid =
      MCS.Gluing.annotations (((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩).cojoining) :=
  annotations_exact r valid.cojoining

private theorem registry_name_decode (i : Id) :
    registry.decode.name i = MCS.Gluing.registry.name i :=
  BendName.decode_encode (MCS.Gluing.registry.name i)

-- [proof->req~clafer-gluing-formalcd~1]
theorem naming_of_valid {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR}
    {bank : BendMCSFormulas.Bank r F S A} (valid : BendMCSFormulas.Valid l bank) :
    BendMCSDescent.Naming r l registry (annotations valid) := by
  rw [BendMCSDescent.naming_exact]
  have hordinary := MCS.Gluing.naming_of_valid ((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩)
  have hp : annotations valid =
      MCS.Gluing.annotations (((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩).cojoining) :=
    construct_annotations_exact valid
  refine ⟨?_, ?_, ?_, hordinary.inclusion_name⟩
  · intro v i hv
    rw [hp] at hv
    exact (hordinary.predefined_name v i hv).trans (registry_name_decode i).symm
  · intro v hv ⟨i, hi⟩
    rw [hp] at hv
    exact hordinary.user_name v hv ⟨i, (registry_name_decode i).symm.trans hi⟩
  · intro v w i hv hw
    rw [hp] at hv hw
    exact hordinary.unique_predefined v w i hv hw

-- [proof->req~clafer-gluing-formalcd~1]
theorem compatible_of_valid_exact {r : Roles f V} {l : BendMCSLabels.Labels f V CR MR}
    {bank : BendMCSFormulas.Bank r F S A} (valid : BendMCSFormulas.Valid l bank) :
    BendMCSDescent.Compatible r l (annotations valid) ↔
      MCS.Gluing.Compatible r.decode (BendMCSLabels.decode l) (R := MCS.Gluing.registry)
        (MCS.Gluing.annotations (((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩).cojoining)) := by
  rw [BendMCSDescent.compatible_exact r l registry (annotations valid)]
  have hp : annotations valid =
      MCS.Gluing.annotations (((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩).cojoining) :=
    construct_annotations_exact valid
  constructor
  · intro h
    refine ⟨h.toIncidence, h.class_name, h.map_name, ?_, h.mode⟩
    intro v w eq
    exact (congrFun hp v).symm.trans ((h.predefined v w eq).trans (congrFun hp w))
  · intro h
    refine ⟨h.toIncidence, h.class_name, h.map_name, ?_, h.mode⟩
    intro v w eq
    exact (congrFun hp v).trans ((h.predefined v w eq).trans (congrFun hp w).symm)

-- [impl->req~clafer-gluing-formalcd~1]
noncomputable def ofValid (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank)
    (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
    (compatible : BendMCSDescent.Compatible r l (annotations valid))
    (defaults : BendMCSDescent.SourceDefaults r d bank) :
    BendStructure.CD (d.toVocabulary supported) registry :=
  BendMCSDescent.cd r l registry (annotations valid) image d supported bank cv mv
    compatible (naming_of_valid valid) defaults

noncomputable def ordinaryOfValid (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (d : Description S A) (supported : d.Valid) (bank : BendMCSFormulas.Bank r F S A)
    (valid : BendMCSFormulas.Valid l bank)
    (compatible : BendMCSDescent.Compatible r l (annotations valid))
    (defaults : BendMCSDescent.SourceDefaults r d bank) :
    CDOver (d.toVocabulary supported) MCS.Gluing.registry :=
  MCS.Gluing.ofValid (W := d.toVocabulary supported)
    ((BendMCSFormulas.valid_exact l bank).mp ⟨valid⟩)
    ((compatible_of_valid_exact valid).mp compatible)
    ((BendMCSDescent.defaults_exact r d supported bank).mp defaults)

-- [proof->req~clafer-gluing-formalcd~1]
theorem ofValid_class_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank)
    (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
    (compatible : BendMCSDescent.Compatible r l (annotations valid))
    (defaults : BendMCSDescent.SourceDefaults r d bank) (v : UV) :
    (ordinaryOfValid r l d supported bank valid compatible defaults).className (classEquiv l image cv v) =
      BendName.decode ((ofValid r l image d supported bank valid cv mv compatible defaults).raw.className v) :=
  BendMCSDescent.raw_class_exact r l registry (annotations valid) image d supported bank cv mv compatible v

-- [proof->req~clafer-gluing-formalcd~1]
theorem ofValid_predefined_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank)
    (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
    (compatible : BendMCSDescent.Compatible r l (annotations valid))
    (defaults : BendMCSDescent.SourceDefaults r d bank) (v : UV) :
    (ordinaryOfValid r l d supported bank valid compatible defaults).predefined (classEquiv l image cv v) =
      (ofValid r l image d supported bank valid cv mv compatible defaults).raw.predefined v := by
  have base := BendMCSDescent.raw_predefined_exact r l registry (annotations valid) image d supported bank cv mv compatible v
  exact (congrFun (construct_annotations_exact valid)
    (MCS.Gluing.classRepresentative (BendMCSLabels.decode l) (classEquiv l image cv v))).symm.trans base

-- [proof->req~clafer-gluing-formalcd~1]
theorem ofValid_declared_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank)
    (cv : Image.Valid l.class_referent image.classes) (mv : Image.Valid l.map_referent image.maps)
    (compatible : BendMCSDescent.Compatible r l (annotations valid))
    (defaults : BendMCSDescent.SourceDefaults r d bank)
    (query : FormulaCode.Certified S A (BendMCSGluing.graph r image)) :
    FormulaCode.toFormula query ∈
      (ofValid r l image d supported bank valid cv mv compatible defaults).raw.object.declarations ↔
      resultFormulaEquiv r l image cv mv compatible.incidence query ∈
        (ordinaryOfValid r l d supported bank valid compatible defaults).declarations :=
  BendMCSDescent.raw_declared_exact r l registry (annotations valid) image d supported bank cv mv compatible query

-- [impl->req~clafer-gluing-formalcd~1]
structure OfValidInputs (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank) where
  naming_observations : NamingInputs r l (owners valid)
  vocabulary : d.Live
  signature : DPGraph.BendPushoutData.SignatureEvidence A
  target_live : FormalCD.BendReferentDescent.ShapeLive (BendMCSGluing.graph r image)
  compatible : BendMCSDescent.Compatible r l (annotations valid)
  naming_inputs : BendMCSDescent.NamingInputs l image
  default_inputs : BendMCSDescent.DefaultInputs r d l image
  source_defaults : BendMCSDescent.SourceDefaultsLive r d supported bank
  graph_inputs : BendMCSGluing.Inputs r l image
  admitted : bank.code.Admission

-- [proof->req~clafer-gluing-formalcd~1]
theorem ofValid_inputs_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (image : BendMCSGluing.Code f V CR MR UV UE) (d : Description S A) (supported : d.Valid)
    (bank : BendMCSFormulas.Bank r F S A) (valid : BendMCSFormulas.Valid l bank) :
    Nonempty (OfValidInputs r l image d supported bank valid) ↔
      Image.Valid l.class_referent image.classes ∧ Image.Valid l.map_referent image.maps ∧
        BendMCSDescent.Compatible r l (annotations valid) ∧ BendMCSDescent.SourceDefaults r d bank := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨cv, mv, _⟩ := (BendMCSGluing.inputs_exact _ _ _).mp ⟨h.graph_inputs⟩
    exact ⟨cv, mv, h.compatible, (BendMCSDescent.defaults_live_exact r d supported bank).mp ⟨h.source_defaults⟩⟩
  · rintro ⟨cv, mv, compatible, defaults⟩
    obtain ⟨obs⟩ := naming_inputs_available r l valid.family valid.cojoining.head_surjective valid.naming
    obtain ⟨build⟩ := (BendMCSDescent.build_inputs_exact r l registry (annotations valid) image d supported bank).mpr
      ⟨cv, mv, compatible, naming_of_valid valid, defaults⟩
    exact ⟨⟨obs, build.vocabulary, build.signature, build.target_live, build.compatible,
      build.naming_inputs, build.default_inputs, build.source_defaults, build.graph_inputs, build.original⟩⟩
end Construct

end Clafer.BendMCSOrigins
