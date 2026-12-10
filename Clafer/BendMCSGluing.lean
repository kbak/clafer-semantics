module
public import Clafer.BendMCSFormulas
public import Clafer.MCS.Gluing
public import DPGraph.BendReferentImage

/-! SoSyM §6.2.5 and accepted Q4: exact used-referent presentations of
MCS role graphs. Referents determine identification; names do not. -/
@[expose] public section
namespace Clafer.BendMCSGluing
open CategoryTheory DPGraph BendMorphism BendReferentImage BendMCSFamilies
open BendPredicateSignature FormalCD.BendVocabulary

variable {C V CR MR UV UE : Type} {f : BendMCSFamilies.Code C}

-- [impl->req~clafer-gluing-identity~1]
structure Code (f : BendMCSFamilies.Code C) (V CR MR UV UE : Type) where
  classes : Image V CR UV
  maps : Image (MapId f) MR UE

def endpoints (r : Roles f V) (m : MapId f) : V × V := (r.source m,r.target m)
-- [impl->req~clafer-gluing-identity~1]
abbrev Incidence (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) :=
  DPGraph.Gluing.Incidence (endpoints r) l.class_referent l.map_referent

-- [proof->req~clafer-gluing-identity~1]
theorem incidence_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) :
    Incidence r l ↔ MCS.Gluing.Incidence r.decode (BendMCSLabels.decode l) := by
  constructor
  · intro h
    constructor
    · intro m n same
      have eq := h.source ((mapIdentityEquiv f).symm m) ((mapIdentityEquiv f).symm n) same
      simpa only [BendMCSLabels.decode,endpoints,Roles.source_exact,Equiv.apply_symm_apply] using eq
    · intro m n same
      have eq := h.target ((mapIdentityEquiv f).symm m) ((mapIdentityEquiv f).symm n) same
      simpa only [BendMCSLabels.decode,endpoints,Roles.target_exact,Equiv.apply_symm_apply] using eq
  · intro h
    constructor
    · intro m n same
      have eq := h.source (mapIdentityEquiv f m) (mapIdentityEquiv f n)
        (by simpa only [BendMCSLabels.decode,Equiv.symm_apply_apply] using same)
      simpa only [BendMCSLabels.decode,endpoints,Roles.source_exact] using eq
    · intro m n same
      have eq := h.target (mapIdentityEquiv f m) (mapIdentityEquiv f n)
        (by simpa only [BendMCSLabels.decode,Equiv.symm_apply_apply] using same)
      simpa only [BendMCSLabels.decode,endpoints,Roles.target_exact] using eq

-- [impl->req~clafer-gluing-identity~1]
def graph (r : Roles f V) (code : Code f V CR MR UV UE) : Graph :=
  used (endpoints r) code.classes code.maps
abbrev label (r : Roles f V) (code : Code f V CR MR UV UE) :
    BendMorphism.Code r.graph (graph r code) :=
  labelCode (endpoints r) code.classes code.maps
abbrev Inputs (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) :=
  BendReferentImage.Inputs (endpoints r) l.class_referent l.map_referent code.classes code.maps

-- [proof->req~clafer-gluing-identity~1]
theorem inputs_exact (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) : Nonempty (Inputs r l code) ↔
    Image.Valid l.class_referent code.classes ∧ Image.Valid l.map_referent code.maps ∧ Incidence r l :=
  BendReferentImage.inputs_exact _ _ _ _ _

-- [proof->req~clafer-gluing-identity~1]
theorem label_valid (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) (inputs : Inputs r l code) : (label r code).Valid := by
  obtain ⟨hv,he,hi⟩ := (inputs_exact r l code).mp ⟨inputs⟩
  exact (BendReferentImage.labelMap hv he hi).valid

-- [proof->req~clafer-gluing-identity~1]
theorem class_identity_exact (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) (valid : Image.Valid l.class_referent code.classes) (v w : V) :
    code.classes.label v = code.classes.label w ↔ l.class_referent v = l.class_referent w :=
  Image.label_eq_iff valid v w

-- [proof->req~clafer-gluing-identity~1]
theorem map_identity_exact (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) (valid : Image.Valid l.map_referent code.maps) (m n : MapId f) :
    code.maps.label m = code.maps.label n ↔ l.map_referent m = l.map_referent n :=
  Image.label_eq_iff valid m n

noncomputable def canonical (l : BendMCSLabels.Labels f V CR MR) :
    Code f V CR MR (DPGraph.Gluing.Used l.class_referent) (DPGraph.Gluing.Used l.map_referent) :=
  ⟨Image.canonical l.class_referent,Image.canonical l.map_referent⟩

-- [proof->req~clafer-gluing-identity~1]
theorem canonical_inputs (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR)
    (incidence : Incidence r l) : Nonempty (Inputs r l (canonical l)) :=
  (inputs_exact r l (canonical l)).mpr ⟨Image.canonical_valid _,Image.canonical_valid _,incidence⟩

/-- The source occurrence equivalence only changes the presentation of map
roles; it leaves the retained referent and used carrier untouched. -/
def originalMapImage (code : Code f V CR MR UV UE) : Image f.decode.MapId MR UE :=
  ⟨fun m => code.maps.label ((mapIdentityEquiv f).symm m),code.maps.referent,
    fun used => mapIdentityEquiv f (code.maps.representative used)⟩
-- [proof->req~clafer-gluing-identity~1]
theorem originalMapImage_valid (l : BendMCSLabels.Labels f V CR MR)
    (code : Code f V CR MR UV UE) (h : Image.Valid l.map_referent code.maps) :
    Image.Valid (BendMCSLabels.decode l).mapReferent (originalMapImage code) where
  factor m := h.factor ((mapIdentityEquiv f).symm m)
  injective := h.injective
  section_law x := by
    change code.maps.label ((mapIdentityEquiv f).symm (mapIdentityEquiv f (code.maps.representative x))) = x
    rw [Equiv.symm_apply_apply,h.section_law]

section Fixed
variable (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (code : Code f V CR MR UV UE)
  (cv : Image.Valid l.class_referent code.classes) (mv : Image.Valid l.map_referent code.maps) (inc : Incidence r l)

noncomputable def classEquiv : UV ≃ MCS.Gluing.Class (BendMCSLabels.decode l) := Image.usedEquiv cv
noncomputable def mapEquiv : UE ≃ MCS.Gluing.Map (BendMCSLabels.decode l) := Image.usedEquiv (originalMapImage_valid l code mv)
-- [proof->req~clafer-gluing-identity~1]
theorem class_value (v : UV) : (classEquiv l code cv v).val = code.classes.referent v := rfl
-- [proof->req~clafer-gluing-identity~1]
theorem map_value (m : UE) : (mapEquiv l code mv m).val = code.maps.referent m := rfl
-- [proof->req~clafer-gluing-identity~1]
theorem map_label (m : MapId f) : mapEquiv l code mv (code.maps.label m) =
    MCS.Gluing.mapLabel (BendMCSLabels.decode l) (mapIdentityEquiv f m) := by
  apply Subtype.ext
  exact (mv.factor m).trans (congrArg l.map_referent ((mapIdentityEquiv f).symm_apply_apply m).symm)

/-- The ordinary graph's full used arrows are retained, not endpoint pairs. -/
noncomputable abbrev ordinaryGraph : Graph.{0,0} :=
  ⟨MCS.Gluing.Class (BendMCSLabels.decode l),MCS.Gluing.Map (BendMCSLabels.decode l),
    MCS.Gluing.source r.decode (BendMCSLabels.decode l),MCS.Gluing.target r.decode (BendMCSLabels.decode l)⟩

-- [proof->req~clafer-gluing-identity~1]
include inc in
theorem source_exact (m : UE) :
    (ordinaryGraph r l).source (mapEquiv l code mv m) = classEquiv l code cv ((graph r code).source m) := by
  have observed : MCS.Gluing.mapLabel (BendMCSLabels.decode l) (mapIdentityEquiv f (code.maps.representative m)) = mapEquiv l code mv m := by
    apply Subtype.ext
    change l.map_referent ((mapIdentityEquiv f).symm (mapIdentityEquiv f (code.maps.representative m))) = code.maps.referent m
    rw [Equiv.symm_apply_apply]
    exact Image.representative_spec mv m
  change MCS.Gluing.source r.decode (BendMCSLabels.decode l) _ = _
  rw [← observed,MCS.Gluing.source_label ((incidence_exact r l).mp inc)]
  apply Subtype.ext
  change l.class_referent (r.decode.source (mapIdentityEquiv f (code.maps.representative m))) = code.classes.referent (code.classes.label (r.source (code.maps.representative m)))
  rw [← Roles.source_exact,cv.factor]
-- [proof->req~clafer-gluing-identity~1]
include inc in
theorem target_exact (m : UE) :
    (ordinaryGraph r l).target (mapEquiv l code mv m) = classEquiv l code cv ((graph r code).target m) := by
  have observed : MCS.Gluing.mapLabel (BendMCSLabels.decode l) (mapIdentityEquiv f (code.maps.representative m)) = mapEquiv l code mv m := by
    apply Subtype.ext
    change l.map_referent ((mapIdentityEquiv f).symm (mapIdentityEquiv f (code.maps.representative m))) = code.maps.referent m
    rw [Equiv.symm_apply_apply]
    exact Image.representative_spec mv m
  change MCS.Gluing.target r.decode (BendMCSLabels.decode l) _ = _
  rw [← observed,MCS.Gluing.target_label ((incidence_exact r l).mp inc)]
  apply Subtype.ext
  change l.class_referent (r.decode.target (mapIdentityEquiv f (code.maps.representative m))) = code.classes.referent (code.classes.label (r.target (code.maps.representative m)))
  rw [← Roles.target_exact,cv.factor]

-- [proof->req~clafer-gluing-identity~1]
noncomputable def graphEquiv : GraphEquiv (graph r code) (ordinaryGraph r l) :=
  ⟨classEquiv l code cv,mapEquiv l code mv,source_exact r l code cv mv inc,target_exact r l code cv mv inc⟩

abbrev labelMap : Map r.graph (graph r code) :=
  BendReferentImage.labelMap cv mv inc
-- [proof->req~clafer-gluing-identity~1]
include l cv mv inc in
theorem endpoint_equations (m : MapId f) :
    (graph r code).source (code.maps.label m) = code.classes.label (r.source m) ∧
    (graph r code).target (code.maps.label m) = code.classes.label (r.target m) :=
  ⟨(labelMap r l code cv mv inc).valid.1 m,(labelMap r l code cv mv inc).valid.2 m⟩
-- [proof->req~clafer-gluing-identity~1]
include cv mv in
theorem label_valid_iff : (label r code).Valid ↔ Incidence r l := BendReferentImage.incidence_exact cv mv

/-- Complete labeled arrows agree exactly at used-map identity. -/
def fullArrow (m : MapId f) : FormalCD.Metamodel.ArrowData (graph r code).carrier :=
  ⟨(graph r code).source (code.maps.label m),(graph r code).target (code.maps.label m),code.maps.label m,rfl,rfl⟩
-- [proof->req~clafer-gluing-identity~1]
include mv in
theorem fullArrow_exact (m n : MapId f) : fullArrow r code m = fullArrow r code n ↔ l.map_referent m = l.map_referent n := by
  constructor
  · intro same
    exact (map_identity_exact l code mv m n).mp (congrArg (fun a => a.2.2.val) same)
  · intro same
    have equal := (map_identity_exact l code mv m n).mpr same
    exact congrArg (fun e : UE => (⟨(graph r code).source e,(graph r code).target e,e,rfl,rfl⟩ : FormalCD.Metamodel.ArrowData (graph r code).carrier)) equal

theorem ordinary_cast_value {a b a' b' : (ordinaryGraph r l).carrier}
    (m : a ⟶ b) (ha : a = a') (hb : b = b') : (Quiver.homOfEq m ha hb).val = m.val := by cases ha;cases hb;rfl
-- [proof->req~clafer-gluing-identity~1]
theorem label_exact :
    ((labelMap r l code cv mv inc).comp (graphEquiv r l code cv mv inc).toMap).toPrefunctor =
      r.toOriginal.comp (MCS.Gluing.label r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc)) := by
  apply Prefunctor.ext' (F := ((labelMap r l code cv mv inc).comp (graphEquiv r l code cv mv inc).toMap).toPrefunctor)
    (G := r.toOriginal.comp (MCS.Gluing.label r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc)))
    (fun v => Image.usedEquiv_label cv v)
  rintro a b ⟨m,hs,ht⟩
  apply Subtype.ext
  rw [ordinary_cast_value]
  exact map_label l code mv m

end Fixed

namespace Translate
open BendMCSFormulas
variable {C F S : Type} {A : S → Graph.{0,0}} {G H : Graph.{0,0}}
-- [impl->req~clafer-gluing-declarations~1]
def code (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) : BendMCSFormulas.Code C F S A H :=
  ⟨bank.owner,fun i => FormulaCode.translate (bank.formula i) map⟩
-- [proof->req~clafer-gluing-declarations~1]
theorem owner (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (i : F) : (code bank map).owner i = bank.owner i := rfl
-- [proof->req~clafer-gluing-declarations~1]
theorem same (map : BendMorphism.Code G H) {a b : FormulaCode S A G} (h : FormulaCode.Same a b) :
    FormulaCode.Same (a.translate map) (b.translate map) :=
  (FormulaCode.same_exact _ _).mpr (congrArg (fun f => f.translate map) ((FormulaCode.same_exact _ _).mp h))
-- [proof->req~clafer-gluing-declarations~1]
theorem member_exact (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (query : FormulaCode S A H) :
    Nonempty ((code bank map).Member query) ↔
      ∃ original,Nonempty (bank.Member original) ∧ FormulaCode.Same (original.translate map) query := by
  rw [BendMCSFormulas.Code.member_exact]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨bank.formula i,⟨bank.contains i⟩,(FormulaCode.same_exact _ _).mpr h⟩
  · rintro ⟨original,member,equal⟩
    obtain ⟨i,rfl⟩ := (BendMCSFormulas.Code.member_exact _ _).mp member
    exact ⟨i,(FormulaCode.same_exact _ _).mp equal⟩
-- [proof->req~clafer-gluing-declarations~1]
theorem translate_toFormula (source : FormulaCode.Certified S A G) (map : Map G H) :
    FormulaCode.toFormula ⟨source.val.translate map.code,FormulaCode.translate_valid source map⟩ =
      (FormulaCode.toFormula source).translate map.toPrefunctor := rfl

-- [impl->req~clafer-gluing-declarations~1]
def object (bank : BendMCSFormulas.Code C F S A G) (valid : ∀ i,(bank.formula i).Valid) : DPGraph (signatureOf A) :=
  ⟨G.carrier,Set.range (fun i => FormulaCode.toFormula ⟨bank.formula i,valid i⟩)⟩
theorem translated_valid (bank : BendMCSFormulas.Code C F S A G) (valid : ∀ i,(bank.formula i).Valid) (map : Map G H) :
    ∀ i,((code bank map.code).formula i).Valid := fun i => FormulaCode.translate_valid ⟨bank.formula i,valid i⟩ map
-- [proof->req~clafer-gluing-declarations~1]
theorem declarations_exact (bank : BendMCSFormulas.Code C F S A G) (valid : ∀ i,(bank.formula i).Valid) (map : Map G H) :
    (object (code bank map.code) (translated_valid bank valid map)).declarations =
      (fun φ => φ.translate map.toPrefunctor) '' (object bank valid).declarations := by
  ext query
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨FormulaCode.toFormula ⟨bank.formula i,valid i⟩,⟨i,rfl⟩,(translate_toFormula _ map).symm⟩
  · rintro ⟨φ,⟨i,rfl⟩,rfl⟩
    exact ⟨i,translate_toFormula ⟨bank.formula i,valid i⟩ map⟩
-- [proof->req~clafer-gluing-declarations~1]
theorem member_declared (bank : BendMCSFormulas.Code C F S A G) (valid : ∀ i,(bank.formula i).Valid) (query : FormulaCode.Certified S A G) :
    Nonempty (bank.Member query.val) ↔ FormulaCode.toFormula query ∈ (object bank valid).declarations := by
  rw [BendMCSFormulas.Code.member_exact]
  constructor
  · rintro ⟨i,h⟩;exact ⟨i,congrArg FormulaCode.toFormula (Subtype.ext h)⟩
  · rintro ⟨i,h⟩
    exact ⟨i,congrArg Subtype.val (FormulaCode.equivalence.injective h)⟩
-- [impl->req~clafer-gluing-declarations~1]
def hom (bank : BendMCSFormulas.Code C F S A G) (valid : ∀ i,(bank.formula i).Valid) (map : Map G H) :
    Hom (object bank valid) (object (code bank map.code) (translated_valid bank valid map)) where
  toPrefunctor := map.toPrefunctor
  preserves := by
    intro φ member
    rw [declarations_exact bank valid map]
    exact ⟨φ,member,rfl⟩
-- [proof->req~clafer-gluing-declarations~1]
theorem vertex_action (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (i : F)
    (v : (A (bank.formula i).symbol).Vertex) :
    ((code bank map).formula i).binding.vertex v = map.vertex ((bank.formula i).binding.vertex v) := rfl
-- [proof->req~clafer-gluing-declarations~1]
theorem arrow_action (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (i : F)
    (e : (A (bank.formula i).symbol).Edge) :
    ((code bank map).formula i).binding.edge e = map.edge ((bank.formula i).binding.edge e) := rfl

/-- Native source arity observers and independent map certificates refer to
identical data. They are available for any ordinary full map. -/
def ShapeLive (G : Graph.{0,0}) :=
  (∀ e,{v : G.Vertex // v = G.source e}) × (∀ e,{v : G.Vertex // v = G.target e})
def SignatureLive (A : S → Graph.{0,0}) := ∀ p,ShapeLive (A p)
structure Resources (A : S → Graph.{0,0}) (map : BendMorphism.Code G H) where
  signature : SignatureLive A
  maps : BendReferentImage.HomInputs map
-- [proof->req~clafer-gluing-declarations~1]
theorem resources_exact (A : S → Graph.{0,0}) (map : BendMorphism.Code G H) : Nonempty (Resources A map) ↔ map.Valid := by
  constructor
  · rintro ⟨h⟩;exact (BendReferentImage.homInputs_exact map).mp ⟨h.maps⟩
  · intro h
    obtain ⟨maps⟩ := (BendReferentImage.homInputs_exact map).mpr h
    exact ⟨⟨fun p => ⟨fun e => ⟨(A p).source e,rfl⟩,fun e => ⟨(A p).target e,rfl⟩⟩,maps⟩⟩
structure Preimage (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (query : FormulaCode S A H) where
  id : F
  original : FormulaCode S A G
  observed : original = bank.formula id
  same : FormulaCode.Same (original.translate map) query
-- [proof->req~clafer-gluing-declarations~1]
theorem preimage_exact (bank : BendMCSFormulas.Code C F S A G) (map : BendMorphism.Code G H) (query : FormulaCode S A H) :
    Nonempty (Preimage bank map query) ↔ Nonempty ((code bank map).Member query) := by
  rw [BendMCSFormulas.Code.member_exact]
  constructor
  · rintro ⟨h⟩
    exact ⟨h.id,(congrArg (fun f => f.translate map) h.observed).symm.trans ((FormulaCode.same_exact _ _).mp h.same)⟩
  · rintro ⟨i,same⟩
    exact ⟨⟨i,bank.formula i,rfl,(FormulaCode.same_exact _ _).mpr same⟩⟩
-- [proof->req~clafer-gluing-declarations~1]
def source_observations (bank : BendMCSFormulas.Code C F S A G) :
    ∀ i,{original : FormulaCode S A G // original = bank.formula i} := bank.observed
end Translate

section Comparison
variable {F S : Type} {A : S → Graph.{0,0}}
variable (r : Roles f V) (l : BendMCSLabels.Labels f V CR MR) (code : Code f V CR MR UV UE)
  (cv : Image.Valid l.class_referent code.classes) (mv : Image.Valid l.map_referent code.maps) (inc : Incidence r l)

noncomputable def presentationFormulaEquiv :
    FormulaCode.Certified S A (graph r code) ≃ Formula (signatureOf A) (ordinaryGraph r l).carrier :=
  FormulaCode.equivalence.trans
    { toFun φ := φ.translate (graphEquiv r l code cv mv inc).toMap.toPrefunctor
      invFun φ := φ.translate (graphEquiv r l code cv mv inc).fromMap.toPrefunctor
      left_inv φ := by
        change (φ.translate _).translate _ = φ
        rw [Formula.translate_comp,← Map.to_comp,GraphEquiv.left_inverse,Map.to_id,Formula.translate_id]
      right_inv φ := by
        change (φ.translate _).translate _ = φ
        rw [Formula.translate_comp,← Map.to_comp,GraphEquiv.right_inverse,Map.to_id,Formula.translate_id] }

noncomputable def resultFormulaEquiv :
    FormulaCode.Certified S A (graph r code) ≃ Formula (signatureOf A) (MCS.Gluing.graph r.decode (BendMCSLabels.decode l)) :=
  (presentationFormulaEquiv r l code cv mv inc).trans (by exact Equiv.refl _)

-- [proof->req~clafer-gluing-declarations~1]
theorem translated_formula_exact (source : FormulaCode.Certified S A r.graph) :
    resultFormulaEquiv r l code cv mv inc
      ⟨source.val.translate (label r code),FormulaCode.translate_valid source (labelMap r l code cv mv inc)⟩ =
      (BendMCSFormulas.formulaEquiv r source).translate (MCS.Gluing.label r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc)) := by
  change (FormulaCode.toFormula ⟨source.val.translate (labelMap r l code cv mv inc).code,_⟩).translate _ =
    ((FormulaCode.toFormula source).translate r.toOriginal).translate _
  have first := Translate.translate_toFormula source (labelMap r l code cv mv inc)
  have second := Formula.translate_comp (FormulaCode.toFormula source)
    (labelMap r l code cv mv inc).toPrefunctor (graphEquiv r l code cv mv inc).toMap.toPrefunctor
  have third := congrArg (fun m => (FormulaCode.toFormula source).translate m) (label_exact r l code cv mv inc)
  have last := Formula.translate_comp (FormulaCode.toFormula source) r.toOriginal
    (MCS.Gluing.label r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc))
  exact (congrArg (fun φ => φ.translate (graphEquiv r l code cv mv inc).toMap.toPrefunctor) first).trans
    (second.trans (third.trans last.symm))

-- [impl->req~clafer-gluing-declarations~1]
def output (bank : BendMCSFormulas.Bank r F S A) : DPGraph (signatureOf A) :=
  Translate.object (Translate.code bank.code (label r code)) (Translate.translated_valid bank.code bank.bindings (labelMap r l code cv mv inc))
-- [proof->req~clafer-gluing-declarations~1]
theorem output_declared (bank : BendMCSFormulas.Bank r F S A) (query : FormulaCode.Certified S A (graph r code)) :
    FormulaCode.toFormula query ∈ (output r l code cv mv inc bank).declarations ↔
      resultFormulaEquiv r l code cv mv inc query ∈
        (MCS.Gluing.diagram r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc) bank.decode).declarations := by
  change (∃ i,FormulaCode.toFormula ⟨_,_⟩ = FormulaCode.toFormula query) ↔ _
  change _ ↔ ∃ i, (bank.decode.formula i).translate (MCS.Gluing.label r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc)) = _
  constructor
  · rintro ⟨i,h⟩
    have equal := FormulaCode.equivalence.injective h
    refine ⟨i,?_⟩
    exact (translated_formula_exact r l code cv mv inc ⟨bank.code.formula i,bank.bindings i⟩).symm.trans
      (congrArg (resultFormulaEquiv r l code cv mv inc) equal)
  · rintro ⟨i,h⟩
    have equal := (resultFormulaEquiv r l code cv mv inc).injective
      ((translated_formula_exact r l code cv mv inc ⟨bank.code.formula i,bank.bindings i⟩).trans h)
    exact ⟨i,congrArg FormulaCode.toFormula equal⟩

-- [impl->req~clafer-gluing-declarations~1]
def labelHom (bank : BendMCSFormulas.Bank r F S A) :
    Hom (Translate.object bank.code bank.bindings) (output r l code cv mv inc bank) :=
  Translate.hom bank.code bank.bindings (labelMap r l code cv mv inc)
-- [proof->req~clafer-gluing-declarations~1]
theorem labelHom_action (bank : BendMCSFormulas.Bank r F S A) :
    (labelHom r l code cv mv inc bank).toPrefunctor.comp (graphEquiv r l code cv mv inc).toMap.toPrefunctor =
      r.toOriginal.comp (MCS.Gluing.labelHom r.decode (BendMCSLabels.decode l) ((incidence_exact r l).mp inc) bank.decode).toPrefunctor := by
  exact label_exact r l code cv mv inc
end Comparison

/-- The endpoint evaluator uses independent callbacks for the same source and
used-carrier descriptions, without any finiteness or incidence premise. -/
structure GraphResources (r : Roles f V) (code : Code f V CR MR UV UE) where
  original : r.Endpoints
  source_representatives : ∀ e,{m : MapId f // m = code.maps.representative e}
  target_representatives : ∀ e,{m : MapId f // m = code.maps.representative e}
  source_labels : ∀ v,{x : UV // x = code.classes.label v}
  target_labels : ∀ v,{x : UV // x = code.classes.label v}
-- [proof->req~clafer-gluing-identity~1]
def graph_resources (r : Roles f V) (code : Code f V CR MR UV UE) : GraphResources r code :=
  ⟨r.endpoints,fun e => ⟨code.maps.representative e,rfl⟩,fun e => ⟨code.maps.representative e,rfl⟩,
    fun v => ⟨code.classes.label v,rfl⟩,fun v => ⟨code.classes.label v,rfl⟩⟩

end Clafer.BendMCSGluing
