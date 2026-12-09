module

public import DPGraph.Gluing
public import DPGraph.BendPushoutData

/-!
# Exact image presentations for used referents

SoSyM Appendix 2 Definitions 6–10, §6.2.5 and abstract B.5. Native image carriers
are supplied with live representatives and an injective embedding into the
original referent carrier. This is an exact presentation of the used referents,
not a quotient by endpoint pairs. Every arbitrary referent map admits such a
presentation mathematically, using the existing `Gluing.Used` subtype and Lean's
standard choice. No native generic quotient or choice constructor is claimed.

Independent native certificates refer to the same fixed descriptions. Their
nonemptiness is proved equivalent to the ordinary image/incidence laws. The
mathematical carriers and semantic graph have independent universes; Bend's
native interface remains at its established single universe. This is a model
of the representation, not a verified translation of Bend source.
-/

@[expose] public section

universe a b h v e cv ce uv ue s av ae j ov oe

namespace DPGraph.BendReferentImage

open CategoryTheory BendMorphism BendPushoutData

-- [impl->req~dpgraph-referent-image~1]
structure Image (A : Type a) (B : Type b) (H : Type h) where
  label : A → H
  referent : H → B
  representative : H → A

namespace Image

variable {A : Type a} {B : Type b} {H : Type h} {f : A → B}

structure Valid (f : A → B) (c : Image A B H) : Prop where
  factor : ∀ x, c.referent (c.label x) = f x
  injective : Function.Injective c.referent
  section_law : ∀ x, c.label (c.representative x) = x

/-- The same functions are queried independently; no certificate changes codes. -/
structure Live (f : A → B) (c : Image A B H) where
  labels : ∀ x y, {p : H × H // c.label x = p.1 ∧ c.label y = p.2}
  referents : ∀ x, {y // y = c.referent x}
  representatives : ∀ x, {y // y = c.representative x}
  factor : ∀ x y, c.referent (c.label x) = f x ∧ c.referent (c.label y) = f y
  injective : Function.Injective c.referent
  section_law : ∀ x, c.label (c.representative x) = x

-- [proof->req~dpgraph-referent-image~1]
theorem live_exact (f : A → B) (c : Image A B H) : Nonempty (Live f c) ↔ Valid f c := by
  constructor
  · rintro ⟨r⟩
    exact ⟨fun x => (r.factor x x).1,r.injective,r.section_law⟩
  · intro r
    exact ⟨⟨fun x y => ⟨(c.label x,c.label y),rfl,rfl⟩,
      fun x => ⟨c.referent x,rfl⟩,fun x => ⟨c.representative x,rfl⟩,
      fun x y => ⟨r.factor x,r.factor y⟩,r.injective,r.section_law⟩⟩

variable {c : Image A B H} (valid : Valid f c)
include valid

-- [proof->req~dpgraph-referent-image~1]
theorem label_eq_iff (x y : A) : c.label x = c.label y ↔ f x = f y := by
  constructor
  · intro h
    rw [← valid.factor x,← valid.factor y,h]
  · intro h
    apply valid.injective
    rw [valid.factor x,valid.factor y,h]

-- [proof->req~dpgraph-referent-image~1]
theorem label_surjective : Function.Surjective c.label :=
  fun h => ⟨c.representative h,valid.section_law h⟩

-- [proof->req~dpgraph-referent-image~1]
theorem representative_spec (h : H) : f (c.representative h) = c.referent h := by
  rw [← valid.factor,valid.section_law]

/-- The exact original referent value is retained, including parallel arrows. -/
-- [proof->req~dpgraph-referent-image~1]
theorem range_exact : Set.range c.referent = Set.range f := by
  ext b
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨c.representative h,(Image.representative_spec valid) h⟩
  · rintro ⟨x,rfl⟩
    exact ⟨c.label x,valid.factor x⟩

noncomputable def usedEquiv : H ≃ Gluing.Used f where
  toFun h := ⟨c.referent h,by exact ⟨c.representative h,Image.representative_spec valid h⟩⟩
  invFun h := c.label (Gluing.representative f h)
  left_inv h := by
    apply valid.injective
    exact (valid.factor _).trans (Gluing.representative_spec f _)
  right_inv h := by
    apply Subtype.ext
    exact (valid.factor _).trans (Gluing.representative_spec f h)

@[simp] theorem usedEquiv_value (h : H) : ((Image.usedEquiv valid) h).val = c.referent h := rfl

-- [proof->req~dpgraph-referent-image~1]
@[simp] theorem usedEquiv_label (x : A) : (Image.usedEquiv valid) (c.label x) = Gluing.identify f x :=
  Subtype.ext (valid.factor x)

omit valid
noncomputable def canonical (f : A → B) : Image A B (Gluing.Used f) :=
  ⟨Gluing.identify f,Subtype.val,Gluing.representative f⟩

-- [proof->req~dpgraph-referent-image~1]
theorem canonical_valid (f : A → B) : Valid f (canonical f) :=
  ⟨fun _ => rfl,Subtype.val_injective,fun h => Subtype.ext (Gluing.representative_spec f h)⟩

/-- Arbitrary maps, including infinite maps and undecidable ranges, are covered. -/
-- [proof->req~dpgraph-referent-image~1]
theorem every_map (f : A → B) : Nonempty (Live f (canonical f)) :=
  (live_exact _ _).mpr (canonical_valid f)

end Image
open Image

variable {V : Type v} {E : Type e} {CV : Type cv} {CE : Type ce}
  {UV : Type uv} {UE : Type ue}
  (ends : E → V × V) (fv : V → CV) (fe : E → CE)
  (vertices : Image V CV UV) (edges : Image E CE UE)

-- [impl->req~dpgraph-referent-image~1]
abbrev origin : Graph.{v,e} := ⟨V,E,fun x => (ends x).1,fun x => (ends x).2⟩

-- [impl->req~dpgraph-referent-image~1]
abbrev used : Graph.{uv,ue} :=
  ⟨UV,UE,fun x => vertices.label (ends (edges.representative x)).1,
    fun x => vertices.label (ends (edges.representative x)).2⟩

def labelCode : Code (origin ends) (used ends vertices edges) :=
  ⟨vertices.label,edges.label⟩

/-- Native paired endpoint evaluations and three vertex consumers add no law. -/
structure Inputs where
  vertex_map : Image.Live fv vertices
  vertex_source : Image.Live fv vertices
  vertex_target : Image.Live fv vertices
  edge_map : Image.Live fe edges
  endpoints : ∀ x y, {p : (V × V) × (V × V) // p = (ends x,ends y)}
  incidence : Gluing.Incidence ends fv fe

-- [proof->req~dpgraph-referent-image~1]
theorem inputs_exact : Nonempty (Inputs ends fv fe vertices edges) ↔
    Image.Valid fv vertices ∧ Image.Valid fe edges ∧ Gluing.Incidence ends fv fe := by
  constructor
  · rintro ⟨r⟩
    exact ⟨(Image.live_exact _ _).mp ⟨r.vertex_map⟩,
      (Image.live_exact _ _).mp ⟨r.edge_map⟩,r.incidence⟩
  · rintro ⟨hv,he,hi⟩
    obtain ⟨lv⟩ := (Image.live_exact _ _).mpr hv
    obtain ⟨le⟩ := (Image.live_exact _ _).mpr he
    exact ⟨⟨lv,lv,lv,le,fun x y => ⟨(ends x,ends y),rfl⟩,hi⟩⟩

variable {ends fv fe vertices edges}
  (vv : Image.Valid fv vertices) (ev : Image.Valid fe edges)
  (inc : Gluing.Incidence ends fv fe)
include vv ev inc

-- [proof->req~dpgraph-referent-image~1]
theorem source_label (e : E) :
    (used ends vertices edges).source (edges.label e) = vertices.label (ends e).1 := by
  apply ((Image.label_eq_iff vv) _ _).mpr
  exact inc.source _ _ (((Image.representative_spec ev) _).trans (ev.factor e))

-- [proof->req~dpgraph-referent-image~1]
theorem target_label (e : E) :
    (used ends vertices edges).target (edges.label e) = vertices.label (ends e).2 := by
  apply ((Image.label_eq_iff vv) _ _).mpr
  exact inc.target _ _ (((Image.representative_spec ev) _).trans (ev.factor e))

/-- Any two occurrence representatives of a used arrow yield the same endpoints. -/
-- [proof->req~dpgraph-referent-image~1]
theorem representative_independent {x y : E} (h : edges.label x = edges.label y) :
    vertices.label (ends x).1 = vertices.label (ends y).1 ∧
      vertices.label (ends x).2 = vertices.label (ends y).2 := by
  have he := ((Image.label_eq_iff ev) _ _).mp h
  exact ⟨((Image.label_eq_iff vv) _ _).mpr (inc.source x y he),
    ((Image.label_eq_iff vv) _ _).mpr (inc.target x y he)⟩

-- [proof->req~dpgraph-morphisms~1]
def labelMap : Map (origin ends) (used ends vertices edges) :=
  ⟨labelCode ends vertices edges,source_label vv ev inc,target_label vv ev inc⟩

-- [proof->req~dpgraph-referent-image~1]
theorem labeling_surjective :
    Function.Surjective (labelMap vv ev inc).code.vertex ∧
    Function.Surjective (labelMap vv ev inc).code.edge :=
  ⟨(Image.label_surjective vv),(Image.label_surjective ev)⟩

-- [proof->req~dpgraph-referent-image~1]
theorem labeling_exact (x y : V) (a b : E) :
    ((labelMap vv ev inc).code.vertex x = (labelMap vv ev inc).code.vertex y ↔ fv x = fv y) ∧
    ((labelMap vv ev inc).code.edge a = (labelMap vv ev inc).code.edge b ↔ fe a = fe b) :=
  ⟨(Image.label_eq_iff vv) x y,(Image.label_eq_iff ev) a b⟩

omit inc in
/-- Conversely, validity of this exact label forces the original consistency law. -/
-- [proof->req~dpgraph-referent-image~1]
theorem incidence_exact : (labelCode ends vertices edges).Valid ↔ Gluing.Incidence ends fv fe := by
  constructor
  · intro valid
    constructor
    · intro x y same
      apply ((Image.label_eq_iff vv) _ _).mp
      exact (valid.1 x).symm.trans ((congrArg (used ends vertices edges).source
        (((Image.label_eq_iff ev) _ _).mpr same)).trans (valid.1 y))
    · intro x y same
      apply ((Image.label_eq_iff vv) _ _).mp
      exact (valid.2 x).symm.trans ((congrArg (used ends vertices edges).target
        (((Image.label_eq_iff ev) _ _).mpr same)).trans (valid.2 y))
  · intro h
    exact (labelMap vv ev h).valid

noncomputable abbrev canonicalGraph :=
  used ends (Image.canonical fv) (Image.canonical fe)

noncomputable def toUsedCode : Code (used ends vertices edges) (canonicalGraph (ends := ends) (fv := fv) (fe := fe)) :=
  ⟨(Image.usedEquiv vv),(Image.usedEquiv ev)⟩

-- [proof->req~dpgraph-referent-image~1]
theorem toUsed_valid : (toUsedCode vv ev (ends := ends)).Valid := by
  constructor
  · intro h
    apply Subtype.ext
    change fv (ends (Gluing.representative fe ((Image.usedEquiv ev) h))).1 =
      vertices.referent (vertices.label (ends (edges.representative h)).1)
    rw [vv.factor]
    apply inc.source
    exact (Gluing.representative_spec _ _).trans ((Image.representative_spec ev) h).symm
  · intro h
    apply Subtype.ext
    change fv (ends (Gluing.representative fe ((Image.usedEquiv ev) h))).2 =
      vertices.referent (vertices.label (ends (edges.representative h)).2)
    rw [vv.factor]
    apply inc.target
    exact (Gluing.representative_spec _ _).trans ((Image.representative_spec ev) h).symm

noncomputable def toUsed : Map (used ends vertices edges) (canonicalGraph (ends := ends) (fv := fv) (fe := fe)) :=
  ⟨toUsedCode vv ev,toUsed_valid vv ev inc⟩

noncomputable def fromUsed : Map (canonicalGraph (ends := ends) (fv := fv) (fe := fe)) (used ends vertices edges) where
  code := ⟨(Image.usedEquiv vv).symm,(Image.usedEquiv ev).symm⟩
  valid := by
    constructor
    · intro h
      change Gluing.Used fe at h
      apply (Image.usedEquiv vv).injective
      change (Image.usedEquiv vv) ((used ends vertices edges).source ((Image.usedEquiv ev).symm h)) =
        (Image.usedEquiv vv) ((Image.usedEquiv vv).symm ((canonicalGraph (ends := ends) (fv := fv) (fe := fe)).source h))
      rw [(Image.usedEquiv vv).apply_symm_apply]
      have hx := (toUsed_valid vv ev inc).1 ((Image.usedEquiv ev).symm h)
      change (canonicalGraph (ends := ends) (fv := fv) (fe := fe)).source ((Image.usedEquiv ev) ((Image.usedEquiv ev).symm h)) =
        (Image.usedEquiv vv) ((used ends vertices edges).source ((Image.usedEquiv ev).symm h)) at hx
      rw [(Image.usedEquiv ev).apply_symm_apply] at hx
      exact hx.symm
    · intro h
      change Gluing.Used fe at h
      apply (Image.usedEquiv vv).injective
      change (Image.usedEquiv vv) ((used ends vertices edges).target ((Image.usedEquiv ev).symm h)) =
        (Image.usedEquiv vv) ((Image.usedEquiv vv).symm ((canonicalGraph (ends := ends) (fv := fv) (fe := fe)).target h))
      rw [(Image.usedEquiv vv).apply_symm_apply]
      have hx := (toUsed_valid vv ev inc).2 ((Image.usedEquiv ev).symm h)
      change (canonicalGraph (ends := ends) (fv := fv) (fe := fe)).target ((Image.usedEquiv ev) ((Image.usedEquiv ev).symm h)) =
        (Image.usedEquiv vv) ((used ends vertices edges).target ((Image.usedEquiv ev).symm h)) at hx
      rw [(Image.usedEquiv ev).apply_symm_apply] at hx
      exact hx.symm

-- [proof->req~dpgraph-referent-image~1]
theorem full_roundtrip :
    ((toUsed vv ev inc).comp (fromUsed vv ev inc)).Same (Map.id (used ends vertices edges)) ∧
    ((fromUsed vv ev inc).comp (toUsed vv ev inc)).Same (Map.id (canonicalGraph (ends := ends) (fv := fv) (fe := fe))) := by
  exact ⟨⟨(Image.usedEquiv vv).symm_apply_apply,(Image.usedEquiv ev).symm_apply_apply⟩,
    ⟨(Image.usedEquiv vv).apply_symm_apply,(Image.usedEquiv ev).apply_symm_apply⟩⟩

/-- Every point and original arrow referent agrees with the existing construction. -/
-- [proof->req~dpgraph-referent-image~1]
theorem label_to_used : ((labelMap vv ev inc).comp (toUsed vv ev inc)).Same
    (labelMap (Image.canonical_valid fv) (Image.canonical_valid fe) inc) :=
  ⟨(Image.usedEquiv_label vv),(Image.usedEquiv_label ev)⟩

-- [proof->req~dpgraph-referent-image~1]
omit vv ev in
theorem canonical_label :
    (labelMap (Image.canonical_valid fv) (Image.canonical_valid fe) inc).toPrefunctor =
      Gluing.label ends fv fe inc := by
  apply Prefunctor.ext (fun _ => rfl)
  intro x y a
  apply Subtype.ext
  rfl

omit vv ev inc
section Declarations
variable {S : Type s} {A : S → Graph.{av,ae}} {J : S → Type j}
  {G : Graph.{v,e}} {H : Graph.{uv,ue}} (bank : Bank A G J) (map : Map G H)

-- [impl->req~dpgraph-declaration-image~1]
def image := bank.translate map

-- [proof->req~dpgraph-declaration-image~1]
theorem declarations_exact : (image bank map).obj.declarations =
    (fun φ => φ.translate map.toPrefunctor) '' bank.obj.declarations :=
  bank.translate_declarations map

-- [impl->req~dpgraph-morphisms~1]
def imageHom : Hom bank.obj (image bank map).obj where
  toPrefunctor := map.toPrefunctor
  preserves := by
    intro φ hφ
    rw [declarations_exact]
    exact ⟨φ,hφ,rfl⟩

/-- Native stored and preservation certificates are about precisely one map. -/
structure HomInputs (c : Code G H) where
  stored : Code.Realization c
  preservation : Code.Realization c

-- [proof->req~dpgraph-declaration-image~1]
theorem homInputs_exact (c : Code G H) : Nonempty (HomInputs c) ↔ c.Valid := by
  constructor
  · rintro ⟨h⟩
    exact (Code.realization_iff_valid c).mp ⟨h.stored⟩
  · intro h
    obtain ⟨r⟩ := (Code.realization_iff_valid c).mpr h
    exact ⟨⟨r,r⟩⟩

variable {Ω : Quiv.{oe,ov}} (I : Interpretation (signatureOf A) Ω)

-- [proof->req~dpgraph-declaration-image~1]
theorem model_iff (m : H.carrier ⥤q Ω) :
    I.IsModel (image bank map).obj m ↔ I.IsModel bank.obj (map.toPrefunctor.comp m) :=
  I.isModel_iff_of_declarations_image (S := bank.obj) (T := (image bank map).obj) map.toPrefunctor (declarations_exact bank map) m

-- [proof->req~dpgraph-declaration-image~1]
def reflectModel (m : H.carrier ⥤q Ω) (holds : I.IsModel bank.obj (map.toPrefunctor.comp m)) :
    I.Model (image bank map).obj := ⟨m,(model_iff bank map I m).mpr holds⟩

-- [proof->req~dpgraph-declaration-image~1]
theorem reflected_action (m : H.carrier ⥤q Ω) (holds) :
    (reflectModel bank map I m holds).val = m := rfl

-- [proof->req~dpgraph-declaration-image~1]
theorem reduct_action (m : I.Model (image bank map).obj) :
    (I.reduct (imageHom bank map) m).val = map.toPrefunctor.comp m.val := rfl

end Declarations
end DPGraph.BendReferentImage
