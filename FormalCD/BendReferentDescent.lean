module

public import DPGraph.BendReferentImage
public import FormalCD.Gluing
public import FormalCD.BendStructure

/-!
# Compatible metadata on exact referent images

SoSyM §§6.1.1–3 and 6.2.5. Metadata descends only along its identification
fibers. An observation may forget representation certificates, such as validity
of a string encoding; this never identifies ordinary names or map modes.
Naming, predefined uniqueness and complete effective defaults remain separate
hypotheses. Generic graph, metadata, declaration and live-packet results retain
independent mathematical universes. Only the comparison with the existing
`FormalCD.Gluing` API uses that module's explicit small-universe boundary. Native
Bend keeps the established single-universe and supplied-image interfaces; this is
a mathematical representation model, not a verified source translation.
-/

@[expose] public section
universe a b h m o v e cv ce uv ue p s va ua j
namespace FormalCD.BendReferentDescent
open DPGraph.BendReferentImage

variable {A : Type a} {B : Type b} {H : Type h} {M : Type m} {O : Type o}
  {f : A → B} {image : Image A B H}

-- [impl->req~formalcd-referent-descent~1]
def Compatible (f : A → B) (values : A → M) (observe : M → O) : Prop :=
  ∀ x y, f x = f y → observe (values x) = observe (values y)

-- [impl->req~formalcd-referent-descent~1]
def descend (image : Image A B H) (values : A → M) : H → M :=
  values ∘ image.representative

-- [proof->req~formalcd-referent-descent~1]
theorem representative_independent (valid : Image.Valid f image)
    {values : A → M} {observe : M → O} (compatible : Compatible f values observe)
    {x y : A} (same : image.label x = image.label y) :
    observe (values x) = observe (values y) :=
  compatible x y ((Image.label_eq_iff valid x y).mp same)

-- [proof->req~formalcd-referent-descent~1]
theorem labeling (valid : Image.Valid f image) {values : A → M} {observe : M → O}
    (compatible : Compatible f values observe) (a : A) :
    observe (descend image values (image.label a)) = observe (values a) :=
  compatible _ _ ((Image.representative_spec valid (image.label a)).trans (valid.factor a))

/-- Exact equality of the entire observed metadata action. -/
-- [proof->req~formalcd-referent-descent~1]
theorem labeling_same (valid : Image.Valid f image) {values : A → M} {observe : M → O}
    (compatible : Compatible f values observe) :
    observe ∘ descend image values ∘ image.label = observe ∘ values :=
  funext (labeling valid compatible)

/-- The descent law cannot repair incompatible metadata. -/
-- [proof->req~formalcd-referent-descent~1]
theorem compatibility_iff_labeling (valid : Image.Valid f image) (values : A → M) (observe : M → O) :
    Compatible f values observe ↔
      ∀ a, observe (descend image values (image.label a)) = observe (values a) := by
  constructor
  · exact labeling valid
  · intro law x y same
    exact (law x).symm.trans ((congrArg (fun h => observe (descend image values h))
      ((Image.label_eq_iff valid x y).mpr same)).trans (law y))

/-- Every fixed function supplies its ordinary live evaluation without a new premise. -/
-- [proof->req~formalcd-referent-descent~1]
theorem realizes (values : A → M) : Nonempty (∀ a, {m : M // m = values a}) :=
  ⟨fun a => ⟨values a,rfl⟩⟩

/-- Supplied images and metadata evaluation have the same ordinary admission boundary. -/
-- [impl->req~formalcd-referent-descent~1]
structure Inputs (f : A → B) (image : Image A B H) (values : A → M) (observe : M → O) where
  image_live : Image.Live f image
  values_live : ∀ a, {m : M // m = values a}
  compatible : Compatible f values observe

-- [proof->req~formalcd-referent-descent~1]
theorem inputs_exact (f : A → B) (image : Image A B H) (values : A → M) (observe : M → O) :
    Nonempty (Inputs f image values observe) ↔ Image.Valid f image ∧ Compatible f values observe := by
  constructor
  · rintro ⟨i⟩
    exact ⟨(Image.live_exact f image).mp ⟨i.image_live⟩,i.compatible⟩
  · rintro ⟨valid,compatible⟩
    obtain ⟨live⟩ := (Image.live_exact f image).mpr valid
    exact ⟨live,fun a => ⟨values a,rfl⟩,compatible⟩

section Metadata
open DPGraph.BendMorphism BendStructure
variable {V : Type v} {E : Type e} {CV : Type cv} {CE : Type ce}
  {UV : Type uv} {UE : Type ue} {Id : Type p}
  {ends : E → V × V} {fv : V → CV} {fe : E → CE}
  (vertices : Image V CV UV) (edges : Image E CE UE)
  (metadata : Total.Metadata (origin ends) Id)

-- [impl->req~formalcd-referent-descent~1]
def descendMetadata : Total.Metadata (used ends vertices edges) Id where
  className := descend vertices metadata.className
  mapName := descend edges metadata.mapName
  predefined := descend vertices metadata.predefined
  mode := descend edges metadata.mode

-- [impl->req~formalcd-referent-descent~1]
structure MetadataCompatible (fv : V → CV) (fe : E → CE) (metadata : Total.Metadata (origin ends) Id) : Prop where
  class_name : Compatible fv metadata.className BendName.Name.text
  map_name : Compatible fe metadata.mapName BendName.Name.text
  predefined : Compatible fv metadata.predefined id
  mode : Compatible fe metadata.mode id

-- [impl->req~formalcd-referent-descent~1]
structure MetadataInputs (fv : V → CV) (fe : E → CE)
    (vertices : Image V CV UV) (edges : Image E CE UE) where
  class_names : Image.Live fv vertices
  map_names : Image.Live fe edges
  predefined : Image.Live fv vertices
  modes : Image.Live fe edges

-- [proof->req~formalcd-referent-descent~1]
theorem metadata_inputs_exact : Nonempty (MetadataInputs fv fe vertices edges) ↔
    Image.Valid fv vertices ∧ Image.Valid fe edges := by
  constructor
  · rintro ⟨inputs⟩
    exact ⟨(Image.live_exact _ _).mp ⟨inputs.class_names⟩,(Image.live_exact _ _).mp ⟨inputs.map_names⟩⟩
  · rintro ⟨hv,he⟩
    obtain ⟨vl⟩ := (Image.live_exact _ _).mpr hv
    obtain ⟨el⟩ := (Image.live_exact _ _).mpr he
    exact ⟨vl,el,vl,el⟩

variable {vertices edges metadata}
  (vv : Image.Valid fv vertices) (ev : Image.Valid fe edges)
  (compatible : MetadataCompatible fv fe metadata)

-- [proof->req~formalcd-referent-descent~1]
include vv compatible in
theorem class_name_label (v : V) :
    BendName.Same ((descendMetadata vertices edges metadata).className (vertices.label v)) (metadata.className v) :=
  labeling vv compatible.class_name v

-- [proof->req~formalcd-referent-descent~1]
include ev compatible in
theorem map_name_label (e : E) :
    BendName.Same ((descendMetadata vertices edges metadata).mapName (edges.label e)) (metadata.mapName e) :=
  labeling ev compatible.map_name e

-- [proof->req~formalcd-referent-descent~1]
include vv compatible in
theorem predefined_label (v : V) :
    (descendMetadata vertices edges metadata).predefined (vertices.label v) = metadata.predefined v :=
  labeling vv compatible.predefined v

-- [proof->req~formalcd-referent-descent~1]
include ev compatible in
theorem mode_label (e : E) :
    (descendMetadata vertices edges metadata).mode (edges.label e) = metadata.mode e :=
  labeling ev compatible.mode e

-- [proof->req~formalcd-referent-descent~1]
include vv compatible in
theorem kind_label (registry : BendStructure.Registry Id) (v : V) :
    ((descendMetadata vertices edges metadata).predefined (vertices.label v)).map registry.kind =
      (metadata.predefined v).map registry.kind := by
  rw [predefined_label vv compatible]

/-- The source may have duplicate occurrences of the same predefined referent. -/
-- [impl->req~formalcd-referent-descent~1]
structure Naming (registry : BendStructure.Registry Id) (fv : V → CV)
    (metadata : Total.Metadata (origin ends) Id) : Prop where
  predefined_name : ∀ v i, metadata.predefined v = some i → BendName.Same (metadata.className v) (registry.name i)
  user_name : ∀ v, metadata.predefined v = none → ¬ registry.Reserved (metadata.className v)
  unique_predefined : ∀ v w i, metadata.predefined v = some i → metadata.predefined w = some i → fv v = fv w
  inclusion_name : ∀ e, metadata.mode e = .inclusion → BendName.Same (metadata.mapName e) (BendName.encode "isA")

include vv in
/-- Source well-formedness is not assumed: two source occurrences may have the
same predefined identifier exactly when they name one target referent. -/
-- [proof->req~formalcd-referent-descent~1]
theorem naming_descends (registry : BendStructure.Registry Id)
    (source : Naming registry fv metadata) (W : Vocabulary.{s,va,ua})
    (declared : Set (DPGraph.Formula W.signature (used ends vertices edges).carrier)) :
    (Total.raw W (used ends vertices edges) declared (descendMetadata vertices edges metadata)).Naming registry := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u i h
    exact source.predefined_name (vertices.representative u) i h
  · intro u h
    exact source.user_name (vertices.representative u) h
  · intro u w i hu hw
    have same := (Image.label_eq_iff vv _ _).mpr
      (source.unique_predefined (vertices.representative u) (vertices.representative w) i hu hw)
    exact (vv.section_law u).symm.trans (same.trans (vv.section_law w))
  · intro a b edge h
    exact source.inclusion_name (edges.representative edge.val) h

end Metadata

section Raw
open CategoryTheory DPGraph DPGraph.BendMorphism BendStructure
variable {V : Type v} {E : Type e} {CV : Type cv} {CE : Type ce}
  {UV : Type uv} {UE : Type ue} {Id : Type p} {ι : Sort j}
  {ends : E → V × V} {fv : V → CV} {fe : E → CE}
  {vertices : Image V CV UV} {edges : Image E CE UE}
  (metadata : Total.Metadata (origin ends) Id)
  (W : Vocabulary.{s,va,ua})
  (formulas : ι → Formula W.signature (origin ends).carrier)

-- [impl->req~formalcd-referent-descent~1]
structure SourceDefaults : Prop where
  inclusion : ∀ edge, metadata.mode edge = .inclusion →
    W.embed (FormalCD.inclusionFormula (Total.arrow (origin ends) edge)) ∈ Set.range formulas
  ordinary : ∀ edge, metadata.mode edge = .ordinary →
    W.embed (FormalCD.setValuedFormula (Total.arrow (origin ends) edge)) ∈ Set.range formulas

variable (vv : Image.Valid fv vertices) (ev : Image.Valid fe edges)
  (inc : DPGraph.Gluing.Incidence ends fv fe)

-- [impl->req~formalcd-referent-descent~1]
def raw : BendStructure.Raw W Id :=
  Total.raw W (used ends vertices edges)
    (Set.range (fun i => (formulas i).translate (labelMap vv ev inc).toPrefunctor))
    (descendMetadata vertices edges metadata)

-- [proof->req~dpgraph-declaration-image~1]
theorem raw_declarations : (raw metadata W formulas vv ev inc).object.declarations =
    (fun φ => φ.translate (labelMap vv ev inc).toPrefunctor) '' Set.range formulas := by
  ext φ
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨formulas i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨ψ,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

omit metadata W formulas vv ev inc in
/-- Translation retains both actual endpoint images and the original edge image. -/
-- [proof->req~formula-translation~1]
theorem unary_map {G : Graph.{v,e}} {H : Graph.{uv,ue}} (map : Map G H) (edge : G.Edge) :
    (Supported.unaryMap G edge).comp map = Supported.unaryMap H (map.code.edge edge) := by
  apply (Map.same_iff_eq _ _).mp
  constructor
  · intro x
    cases x with
    | source => exact (map.valid.1 edge).symm
    | target => exact (map.valid.2 edge).symm
  · intro x
    rfl

omit metadata W formulas vv ev inc in
-- [proof->req~formula-translation~1]
theorem inclusion_translate {G : Graph.{v,e}} {H : Graph.{uv,ue}} (map : Map G H) (edge : G.Edge) :
    (FormalCD.inclusionFormula (Total.arrow G edge)).translate map.toPrefunctor =
      FormalCD.inclusionFormula (Total.arrow H (map.code.edge edge)) := by
  apply congrArg (Formula.mk (σ := Predicates.signature) .inclusion)
  exact (congrArg (fun b => b.comp map.toPrefunctor) (Supported.unary_inclusion G edge)).symm.trans
    ((congrArg (BendPredicateSignature.bindingEquiv .inclusion H) (unary_map map edge)).trans
      (Supported.unary_inclusion H (map.code.edge edge)))

omit metadata W formulas vv ev inc in
-- [proof->req~formula-translation~1]
theorem setValued_translate {G : Graph.{v,e}} {H : Graph.{uv,ue}} (map : Map G H) (edge : G.Edge) :
    (FormalCD.setValuedFormula (Total.arrow G edge)).translate map.toPrefunctor =
      FormalCD.setValuedFormula (Total.arrow H (map.code.edge edge)) := by
  apply congrArg (Formula.mk (σ := Predicates.signature) .setValued)
  exact (congrArg (fun b => b.comp map.toPrefunctor) (Supported.unary_setValued G edge)).symm.trans
    ((congrArg (BendPredicateSignature.bindingEquiv .setValued H) (unary_map map edge)).trans
      (Supported.unary_setValued H (map.code.edge edge)))

-- [proof->req~formalcd-referent-descent~1]
theorem defaults_descend (defaults : SourceDefaults metadata W formulas) :
    (raw metadata W formulas vv ev inc).Defaults := by
  apply (Total.defaults_exact W (used ends vertices edges) _ _).mpr
  constructor
  · intro edge mode
    obtain ⟨i,hi⟩ := defaults.inclusion (edges.representative edge) mode
    refine ⟨i,?_⟩
    exact (congrArg (fun φ => φ.translate (labelMap vv ev inc).toPrefunctor) hi).trans
      ((W.embed_translate _ _).symm.trans
        ((congrArg W.embed (inclusion_translate (labelMap vv ev inc) (edges.representative edge))).trans
          (congrArg (fun e : UE => (W.embed (FormalCD.inclusionFormula (G := (used ends vertices edges).carrier) (Total.arrow (used ends vertices edges) e)) : Formula W.signature (used ends vertices edges).carrier))
            (ev.section_law edge))))
  · intro edge mode
    obtain ⟨i,hi⟩ := defaults.ordinary (edges.representative edge) mode
    refine ⟨i,?_⟩
    exact (congrArg (fun φ => φ.translate (labelMap vv ev inc).toPrefunctor) hi).trans
      ((W.embed_translate _ _).symm.trans
        ((congrArg W.embed (setValued_translate (labelMap vv ev inc) (edges.representative edge))).trans
          (congrArg (fun e : UE => (W.embed (FormalCD.setValuedFormula (G := (used ends vertices edges).carrier) (Total.arrow (used ends vertices edges) e)) : Formula W.signature (used ends vertices edges).carrier))
            (ev.section_law edge))))

-- [proof->req~formalcd-referent-descent~1]
theorem raw_wellFormed (registry : BendStructure.Registry Id)
    (naming : Naming registry fv metadata) (defaults : SourceDefaults metadata W formulas) :
    (raw metadata W formulas vv ev inc).WellFormed registry :=
  ⟨naming_descends vv registry naming W _,defaults_descend metadata W formulas vv ev inc defaults⟩

-- [impl->req~formalcd-referent-descent~1]
def cd (registry : BendStructure.Registry Id)
    (naming : Naming registry fv metadata) (defaults : SourceDefaults metadata W formulas) :
    BendStructure.CD W registry :=
  ⟨raw metadata W formulas vv ev inc,raw_wellFormed metadata W formulas vv ev inc registry naming defaults⟩

-- [proof->req~formalcd-referent-descent~1]
theorem cd_raw (registry : BendStructure.Registry Id)
    (naming : Naming registry fv metadata) (defaults : SourceDefaults metadata W formulas) :
    (cd metadata W formulas vv ev inc registry naming defaults).raw = raw metadata W formulas vv ev inc := rfl

end Raw
section Ordinary
open CategoryTheory DPGraph DPGraph.BendMorphism BendStructure
variable {V E CV CE : Type} {Id : Type} {ι : Sort j}
  (registry : BendStructure.Registry Id) (ends : E → V × V) (fv : V → CV) (fe : E → CE)
  (metadata : Total.Metadata (origin ends) Id)

/-- The original Gluing module is small-universe; only this source comparison
uses that boundary. The descent constructions above retain independent universes. -/
def ordinaryMetadata : FormalCD.Gluing.Metadata V E registry.decode where
  className v := BendName.decode (metadata.className v)
  mapName e := BendName.decode (metadata.mapName e)
  predefined := metadata.predefined
  mode := metadata.mode

-- [proof->req~formalcd-referent-descent~1]
theorem ordinary_compatible :
    FormalCD.Gluing.Compatible ends fv fe (ordinaryMetadata registry ends metadata) ↔
      DPGraph.Gluing.Incidence ends fv fe ∧ MetadataCompatible fv fe metadata := by
  constructor
  · intro h
    exact ⟨h.toIncidence,⟨fun x y e => (BendName.same_exact _ _).mpr (h.class_name x y e),
      fun x y e => (BendName.same_exact _ _).mpr (h.map_name x y e),h.predefined,h.mode⟩⟩
  · rintro ⟨inc,h⟩
    exact ⟨inc,fun x y e => (BendName.same_exact _ _).mp (h.class_name x y e),
      fun x y e => (BendName.same_exact _ _).mp (h.map_name x y e),h.predefined,h.mode⟩

-- [proof->req~formalcd-referent-descent~1]
theorem ordinary_naming :
    FormalCD.Gluing.Naming fv (ordinaryMetadata registry ends metadata) ↔ Naming registry fv metadata := by
  constructor
  · intro h
    exact ⟨fun x i e => (BendName.same_exact _ _).mpr (h.predefined_name x i e),
      fun x e bad => h.user_name x e ((registry.reserved_exact _).mp bad),h.unique_predefined,
      fun e hmode => (BendName.same_exact _ _).mpr (by simpa only [ordinaryMetadata,BendName.decode_encode] using h.inclusion_name e hmode)⟩
  · intro h
    exact ⟨fun x i e => (BendName.same_exact _ _).mp (h.predefined_name x i e),
      fun x e bad => h.user_name x e ((registry.reserved_exact _).mpr bad),h.unique_predefined,
      fun e hmode => by simpa only [ordinaryMetadata,BendName.decode_encode] using (BendName.same_exact _ _).mp (h.inclusion_name e hmode)⟩

variable (W : Vocabulary.{0,0,0}) (formulas : ι → Formula W.signature (origin ends).carrier)

-- [proof->req~formalcd-referent-descent~1]
theorem ordinary_defaults :
    FormalCD.Gluing.Defaults ends (ordinaryMetadata registry ends metadata) formulas ↔
      SourceDefaults metadata W formulas := by
  constructor <;> intro h <;> exact ⟨h.inclusion,h.ordinary⟩

-- [proof->req~formalcd-referent-descent~1]
theorem ordinary_raw
    (h : FormalCD.Gluing.Compatible ends fv fe (ordinaryMetadata registry ends metadata)) :
    (raw metadata W formulas (Image.canonical_valid fv) (Image.canonical_valid fe) h.toIncidence).decode registry =
      FormalCD.Gluing.raw ends fv fe (ordinaryMetadata registry ends metadata) h formulas := by
  unfold raw Total.raw BendStructure.Raw.decode FormalCD.Gluing.raw DPGraph.Gluing.diagram
  dsimp only
  rw [canonical_label]
  rfl

-- [proof->req~formalcd-referent-descent~1]
theorem ordinary_cd
    (h : FormalCD.Gluing.Compatible ends fv fe (ordinaryMetadata registry ends metadata))
    (hn : FormalCD.Gluing.Naming fv (ordinaryMetadata registry ends metadata))
    (hd : FormalCD.Gluing.Defaults ends (ordinaryMetadata registry ends metadata) formulas) :
    (cd metadata W formulas (Image.canonical_valid fv) (Image.canonical_valid fe) h.toIncidence registry
      ((ordinary_naming registry ends fv metadata).mp hn)
      ((ordinary_defaults registry ends metadata W formulas).mp hd)).decode =
      FormalCD.Gluing.cd h formulas hn hd := by
  have ext (a b : CDOver W registry.decode) (he : a.toRawOver = b.toRawOver) : a = b := by
    cases a; cases b; cases he; rfl
  exact ext _ _ (ordinary_raw registry ends fv fe metadata W formulas h)

end Ordinary

section Presentation
open CategoryTheory DPGraph DPGraph.BendMorphism BendStructure
variable {V : Type v} {E : Type e} {CV : Type cv} {CE : Type ce}
  {UV : Type uv} {UE : Type ue} {Id : Type p}
  {ends : E → V × V} {fv : V → CV} {fe : E → CE}
  {vertices : Image V CV UV} {edges : Image E CE UE}
  (metadata : Total.Metadata (origin ends) Id)
  (vv : Image.Valid fv vertices) (ev : Image.Valid fe edges)
  (inc : DPGraph.Gluing.Incidence ends fv fe)
  (compatible : MetadataCompatible fv fe metadata)

include compatible

/-- Arbitrary supplied presentations agree with the standard Used carrier on
all four metadata values, under the exact original-referent equivalence. -/
-- [proof->req~formalcd-referent-descent~1]
theorem presentation_class_name (u : UV) :
    BendName.Same
      ((descendMetadata (Image.canonical fv) (Image.canonical fe) metadata).className ((Image.usedEquiv vv) u))
      ((descendMetadata vertices edges metadata).className u) :=
  compatible.class_name _ _ ((DPGraph.Gluing.representative_spec _ _).trans (Image.representative_spec vv u).symm)

-- [proof->req~formalcd-referent-descent~1]
theorem presentation_map_name (e : UE) :
    BendName.Same
      ((descendMetadata (Image.canonical fv) (Image.canonical fe) metadata).mapName ((Image.usedEquiv ev) e))
      ((descendMetadata vertices edges metadata).mapName e) :=
  compatible.map_name _ _ ((DPGraph.Gluing.representative_spec _ _).trans (Image.representative_spec ev e).symm)

-- [proof->req~formalcd-referent-descent~1]
theorem presentation_predefined (u : UV) :
    (descendMetadata (Image.canonical fv) (Image.canonical fe) metadata).predefined ((Image.usedEquiv vv) u) =
      (descendMetadata vertices edges metadata).predefined u :=
  compatible.predefined _ _ ((DPGraph.Gluing.representative_spec _ _).trans (Image.representative_spec vv u).symm)

-- [proof->req~formalcd-referent-descent~1]
theorem presentation_mode (e : UE) :
    (descendMetadata (Image.canonical fv) (Image.canonical fe) metadata).mode ((Image.usedEquiv ev) e) =
      (descendMetadata vertices edges metadata).mode e :=
  compatible.mode _ _ ((DPGraph.Gluing.representative_spec _ _).trans (Image.representative_spec ev e).symm)

omit compatible in
-- [proof->req~dpgraph-declaration-image~1]
theorem presentation_formula {σ : Signature.{s,va,ua}} (φ : Formula σ (origin ends).carrier) :
    (φ.translate (labelMap vv ev inc).toPrefunctor).translate (toUsed vv ev inc).toPrefunctor =
      φ.translate (labelMap (Image.canonical_valid fv) (Image.canonical_valid fe) inc).toPrefunctor := by
  exact (Formula.translate_comp _ _ _).trans
    (congrArg (fun m => φ.translate m) ((Map.same_iff_prefunctor _ _).mp (label_to_used vv ev inc)))

end Presentation
section Resources
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPushoutData BendStructure
open FormalCD.BendVocabulary
variable {V : Type v} {E : Type e} {CV : Type cv} {CE : Type ce}
  {UV : Type uv} {UE : Type ue} {Id : Type p}
  {ends : E → V × V} {fv : V → CV} {fe : E → CE}
  {vertices : Image V CV UV} {edges : Image E CE UE}
  {S : Type s} {A : S → Graph.{va,ua}} {J : S → Type j}

/-- The two endpoint descriptions can be queried live at every actual edge. -/
structure ShapeLive (G : Graph.{v,e}) where
  source : ∀ edge, {v // v = G.source edge}
  target : ∀ edge, {v // v = G.target edge}

def shapeLive (G : Graph.{v,e}) : ShapeLive G :=
  ⟨fun edge => ⟨G.source edge,rfl⟩,fun edge => ⟨G.target edge,rfl⟩⟩

/-- The exact fixed-image resources used by the four naming proofs. -/
structure NamingInputs (fv : V → CV) (fe : E → CE)
    (vertices : Image V CV UV) (edges : Image E CE UE) where
  canonical : Image.Live fv vertices
  user : Image.Live fv vertices
  first : Image.Live fv vertices
  second : Image.Live fv vertices
  labels : Image.Live fv vertices
  inclusion : Image.Live fe edges

-- [proof->req~formalcd-referent-descent~1]
theorem naming_inputs_exact : Nonempty (NamingInputs fv fe vertices edges) ↔
    Image.Valid fv vertices ∧ Image.Valid fe edges := by
  constructor
  · rintro ⟨inputs⟩
    exact ⟨(Image.live_exact _ _).mp ⟨inputs.canonical⟩,(Image.live_exact _ _).mp ⟨inputs.inclusion⟩⟩
  · rintro ⟨vv,ev⟩
    obtain ⟨v⟩ := (Image.live_exact _ _).mpr vv
    obtain ⟨e⟩ := (Image.live_exact _ _).mpr ev
    exact ⟨⟨v,v,v,v,v,e⟩⟩

/-- The actual representative and its exact returned used identity are retained. -/
structure RepresentativeAt (image : Image V CV UV) (u : UV) where
  value : V
  exact : value = image.representative u
  label : image.label value = u

-- [proof->req~formalcd-referent-descent~1]
theorem representative_at_exact (image : Image V CV UV) (u : UV) :
    Nonempty (RepresentativeAt image u) ↔ image.label (image.representative u) = u := by
  constructor
  · rintro ⟨r⟩
    exact (congrArg image.label r.exact).symm.trans r.label
  · intro h
    exact ⟨⟨image.representative u,rfl,h⟩⟩

/-- Independent default consumers certify the same images, maps and target. -/
structure DefaultInputs (d : Description S A) (fe : E → CE)
    (ends : E → V × V) (vertices : Image V CV UV) (edges : Image E CE UE) where
  inclusion_rep : Image.Live fe edges
  ordinary_rep : Image.Live fe edges
  inclusion_project : d.At .inclusion
  inclusion_target : d.At .inclusion
  ordinary_project : d.At .setValued
  ordinary_target : d.At .setValued
  inclusion_shape : ShapeLive (used ends vertices edges)
  ordinary_shape : ShapeLive (used ends vertices edges)
  inclusion_map : Code.Realization (labelCode ends vertices edges)
  ordinary_map : Code.Realization (labelCode ends vertices edges)

-- [proof->req~formalcd-referent-descent~1]
theorem default_inputs_exact (d : Description S A) (valid : d.Valid) :
    Nonempty (DefaultInputs d fe ends vertices edges) ↔
      Image.Valid fe edges ∧ (labelCode ends vertices edges).Valid := by
  constructor
  · rintro ⟨inputs⟩
    exact ⟨(Image.live_exact _ _).mp ⟨inputs.inclusion_rep⟩,
      (Code.realization_iff_valid _).mp ⟨inputs.inclusion_map⟩⟩
  · rintro ⟨ev,mapValid⟩
    obtain ⟨edgeLive⟩ := (Image.live_exact _ _).mpr ev
    obtain ⟨live⟩ := (d.live_exact).mpr valid
    obtain ⟨mapLive⟩ := (Code.realization_iff_valid _).mpr mapValid
    exact ⟨⟨edgeLive,edgeLive,live.arities .inclusion,live.arities .inclusion,
      live.arities .setValued,live.arities .setValued,shapeLive _,shapeLive _,mapLive,mapLive⟩⟩

def bankFormulas (bank : Bank A (origin ends) J) : (Σ p, J p) → Formula (signatureOf A) (origin ends).carrier :=
  fun i => bank.formula i.1 i.2

-- [proof->req~dpgraph-declaration-image~1]
theorem bank_formulas_exact (bank : Bank A (origin ends) J) :
    Set.range (bankFormulas bank) = bank.obj.declarations := by
  ext φ
  constructor
  · rintro ⟨⟨p,i⟩,rfl⟩
    exact bank.formula_declared p i
  · intro member
    obtain ⟨i,hi⟩ := (bank.declarations_exact φ).mp member
    refine ⟨⟨φ.symbol,i⟩,?_⟩
    cases φ
    exact congrArg (Formula.mk _) hi

/-- Native declared membership retains an actual original index and a full
binding equality, together with live incidence-valid map realization. -/
structure Declared (bank : Bank A (origin ends) J)
    (formula : FormulaCode.Certified S A (origin ends)) where
  valid : Code.Realization formula.val.binding
  index : J formula.val.symbol
  same : (bank.code formula.val.symbol index).Same formula.val.binding

-- [proof->req~formalcd-referent-descent~1]
theorem declared_exact (bank : Bank A (origin ends) J)
    (formula : FormulaCode.Certified S A (origin ends)) :
    Nonempty (Declared bank formula) ↔ FormulaCode.toFormula formula ∈ bank.obj.declarations := by
  constructor
  · rintro ⟨witness⟩
    apply (bank.declarations_exact _).mpr
    exact ⟨witness.index,(Map.same_iff_prefunctor (bank.map formula.val.symbol witness.index)
      ⟨formula.val.binding,formula.property⟩).mp witness.same⟩
  · intro member
    obtain ⟨index,same⟩ := (bank.declarations_exact _).mp member
    obtain ⟨realization⟩ := (Code.realization_iff_valid _).mpr formula.property
    exact ⟨⟨realization,index,(Map.same_iff_prefunctor (bank.map formula.val.symbol index)
      ⟨formula.val.binding,formula.property⟩).mpr same⟩⟩

structure SourceDefaultsLive (d : Description S A) (valid : d.Valid)
    (metadata : Total.Metadata (origin ends) Id) (bank : Bank A (origin ends) J) where
  inclusion : ∀ edge, metadata.mode edge = .inclusion →
    Declared bank (d.embedCertified valid (Supported.inclusion (origin ends) edge))
  ordinary : ∀ edge, metadata.mode edge = .ordinary →
    Declared bank (d.embedCertified valid (Supported.setValued (origin ends) edge))

-- [proof->req~formalcd-referent-descent~1]
theorem source_defaults_live_exact (d : Description S A) (valid : d.Valid)
    (metadata : Total.Metadata (origin ends) Id) (bank : Bank A (origin ends) J) :
    Nonempty (SourceDefaultsLive d valid metadata bank) ↔
      SourceDefaults metadata (d.toVocabulary valid) (bankFormulas bank) := by
  have hi (edge : E) :
      Nonempty (Declared bank (d.embedCertified valid (Supported.inclusion (origin ends) edge))) ↔
        (d.toVocabulary valid).embed (FormalCD.inclusionFormula (Total.arrow (origin ends) edge)) ∈ Set.range (bankFormulas bank) := by
    rw [declared_exact,Supported.inclusion_action,bank_formulas_exact]
    rfl
  have ho (edge : E) :
      Nonempty (Declared bank (d.embedCertified valid (Supported.setValued (origin ends) edge))) ↔
        (d.toVocabulary valid).embed (FormalCD.setValuedFormula (Total.arrow (origin ends) edge)) ∈ Set.range (bankFormulas bank) := by
    rw [declared_exact,Supported.setValued_action,bank_formulas_exact]
    rfl
  constructor
  · rintro ⟨defaults⟩
    exact ⟨fun edge mode => (hi edge).mp ⟨defaults.inclusion edge mode⟩,
      fun edge mode => (ho edge).mp ⟨defaults.ordinary edge mode⟩⟩
  · intro defaults
    exact ⟨⟨fun edge mode => Classical.choice ((hi edge).mpr (defaults.inclusion edge mode)),
      fun edge mode => Classical.choice ((ho edge).mpr (defaults.ordinary edge mode))⟩⟩

/-- Mathematical input banks are already certified typed banks. `original_valid`
retains their separate native live realization; it does not assert source CD validity. -/
structure BuildInputs (d : Description S A) (valid : d.Valid)
    (registry : BendStructure.Registry Id) (metadata : Total.Metadata (origin ends) Id)
    (bank : Bank A (origin ends) J)
    (fv : V → CV) (fe : E → CE) (vertices : Image V CV UV) (edges : Image E CE UE) where
  supported : d.Live
  signature : SignatureEvidence A
  original_valid : Bank.Live bank.code
  graph_inputs : DPGraph.BendReferentImage.Inputs ends fv fe vertices edges
  target_live : ShapeLive (used ends vertices edges)
  compatible : MetadataCompatible fv fe metadata
  naming_inputs : NamingInputs fv fe vertices edges
  source_naming : Naming registry fv metadata
  default_inputs : DefaultInputs d fe ends vertices edges
  source_defaults : SourceDefaultsLive d valid metadata bank

/-- Every extra live field is evidence about the fixed descriptions. The only
semantic hypotheses are the original image/incidence, compatibility, naming and
effective-default conditions, at an explicitly supported vocabulary. -/
-- [proof->req~formalcd-referent-descent~1]
theorem build_inputs_exact (d : Description S A) (valid : d.Valid)
    (registry : BendStructure.Registry Id) (metadata : Total.Metadata (origin ends) Id)
    (bank : Bank A (origin ends) J) :
    Nonempty (BuildInputs d valid registry metadata bank fv fe vertices edges) ↔
      Image.Valid fv vertices ∧ Image.Valid fe edges ∧ DPGraph.Gluing.Incidence ends fv fe ∧
      MetadataCompatible fv fe metadata ∧ Naming registry fv metadata ∧
      SourceDefaults metadata (d.toVocabulary valid) (bankFormulas bank) := by
  constructor
  · rintro ⟨inputs⟩
    obtain ⟨vv,ev,inc⟩ := (DPGraph.BendReferentImage.inputs_exact _ _ _ _ _).mp ⟨inputs.graph_inputs⟩
    exact ⟨vv,ev,inc,inputs.compatible,inputs.source_naming,
      (source_defaults_live_exact d valid metadata bank).mp ⟨inputs.source_defaults⟩⟩
  · rintro ⟨vv,ev,inc,compatible,naming,defaults⟩
    obtain ⟨live⟩ := (d.live_exact).mpr valid
    obtain ⟨bankLive⟩ := (Bank.live_exact bank.code).mpr bank.valid
    obtain ⟨graphInputs⟩ := (DPGraph.BendReferentImage.inputs_exact _ _ _ _ _).mpr ⟨vv,ev,inc⟩
    obtain ⟨namingInputs⟩ := naming_inputs_exact.mpr ⟨vv,ev⟩
    obtain ⟨defaultInputs⟩ := (default_inputs_exact d valid).mpr ⟨ev,(labelMap vv ev inc).valid⟩
    obtain ⟨defaultSource⟩ := (source_defaults_live_exact d valid metadata bank).mpr defaults
    exact ⟨⟨live,signatureEvidence A,bankLive,graphInputs,shapeLive _,compatible,
      namingInputs,naming,defaultInputs,defaultSource⟩⟩

variable (d : Description S A) (valid : d.Valid)
  (registry : BendStructure.Registry Id) (metadata : Total.Metadata (origin ends) Id)
  (bank : Bank A (origin ends) J)
  (inputs : BuildInputs d valid registry metadata bank fv fe vertices edges)

include inputs in
-- [proof->req~formalcd-referent-descent~1]
theorem vertex_valid : Image.Valid fv vertices :=
  (Image.live_exact _ _).mp ⟨inputs.graph_inputs.vertex_map⟩

include inputs in
-- [proof->req~formalcd-referent-descent~1]
theorem edge_valid : Image.Valid fe edges :=
  (Image.live_exact _ _).mp ⟨inputs.graph_inputs.edge_map⟩

noncomputable def bankRaw : BendStructure.Raw (d.toVocabulary valid) Id :=
  Total.raw (d.toVocabulary valid) (used ends vertices edges)
    ((bank.translate (labelMap (vertex_valid d valid registry metadata bank inputs)
      (edge_valid d valid registry metadata bank inputs) inputs.graph_inputs.incidence)).obj.declarations)
    (descendMetadata vertices edges metadata)

-- [proof->req~formalcd-referent-descent~1]
theorem bankRaw_exact : bankRaw d valid registry metadata bank inputs =
    raw metadata (d.toVocabulary valid) (bankFormulas bank)
      (vertex_valid d valid registry metadata bank inputs) (edge_valid d valid registry metadata bank inputs)
      inputs.graph_inputs.incidence := by
  apply congrArg (fun declared => Total.raw (d.toVocabulary valid) (used ends vertices edges) declared
    (descendMetadata vertices edges metadata))
  rw [Bank.translate_declarations,← bank_formulas_exact]
  ext φ
  constructor
  · rintro ⟨ψ,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨bankFormulas bank i,⟨i,rfl⟩,rfl⟩

/-- Actual public output: the same supported vocabulary, translated bank and
representative-evaluated metadata; no defaults are inserted. -/
-- [impl->req~formalcd-referent-descent~1]
noncomputable def build : BendStructure.Supported.CD d registry where
  vocabulary := inputs.supported
  diagram := ⟨bankRaw d valid registry metadata bank inputs,by
    rw [bankRaw_exact]
    exact raw_wellFormed metadata (d.toVocabulary valid) (bankFormulas bank)
      (vertex_valid d valid registry metadata bank inputs) (edge_valid d valid registry metadata bank inputs)
      inputs.graph_inputs.incidence registry inputs.source_naming
        ((source_defaults_live_exact d valid metadata bank).mp ⟨inputs.source_defaults⟩)⟩

-- [proof->req~formalcd-referent-descent~1]
theorem build_metadata :
    (build d valid registry metadata bank inputs).diagram.raw.className = descend vertices metadata.className ∧
    (∀ {a b} (edge : a ⟶ b),
      (build d valid registry metadata bank inputs).diagram.raw.mapName edge = descend edges metadata.mapName edge.val) ∧
    (build d valid registry metadata bank inputs).diagram.raw.predefined = descend vertices metadata.predefined ∧
    (∀ {a b} (edge : a ⟶ b),
      (build d valid registry metadata bank inputs).diagram.raw.mode edge = descend edges metadata.mode edge.val) :=
  ⟨rfl,fun _ => rfl,rfl,fun _ => rfl⟩

-- [proof->req~dpgraph-declaration-image~1]
theorem build_declarations :
    (build d valid registry metadata bank inputs).diagram.raw.object.declarations =
      (fun φ => φ.translate (labelMap (vertex_valid d valid registry metadata bank inputs)
        (edge_valid d valid registry metadata bank inputs) inputs.graph_inputs.incidence).toPrefunctor) ''
        bank.obj.declarations := Bank.translate_declarations bank _

-- [proof->req~formalcd-referent-descent~1]
theorem build_labels (v : V) (e : E) :
    BendName.Same ((build d valid registry metadata bank inputs).diagram.raw.className (vertices.label v)) (metadata.className v) ∧
    BendName.Same ((build d valid registry metadata bank inputs).diagram.raw.mapName
      (Total.arrow (used ends vertices edges) (edges.label e))) (metadata.mapName e) ∧
    (build d valid registry metadata bank inputs).diagram.raw.predefined (vertices.label v) = metadata.predefined v ∧
    (build d valid registry metadata bank inputs).diagram.raw.mode
      (Total.arrow (used ends vertices edges) (edges.label e)) = metadata.mode e :=
  ⟨class_name_label (vertex_valid d valid registry metadata bank inputs) inputs.compatible v,
    map_name_label (edge_valid d valid registry metadata bank inputs) inputs.compatible e,
    predefined_label (vertex_valid d valid registry metadata bank inputs) inputs.compatible v,
    mode_label (edge_valid d valid registry metadata bank inputs) inputs.compatible e⟩

end Resources
end FormalCD.BendReferentDescent
