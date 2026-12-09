module

public import DPGraph.BendPushoutUniversal
public import DPGraph.Pushout.Models

/-!
# Whole-model amalgamation through a supplied carrier mediator

Derived from SoSyM B.4 Definitions 9–10 and abstract B.5 Theorem 3.
The forward operation is exactly the two canonical whole-model reducts. The
inverse satisfies the exact translated declaration union using the supplied
carrier mediator and full-binding equality; no extra invariance of meanings is
assumed. Live native consumers receive independent certificates of the same
fixed model maps. The correspondence proves this adds no mathematical premise.

The local mediator result allows independent semantic universes. The global
model equivalence places the semantic graph in the carrier universes, exactly
as `Pushout.modelEquiv` requires. Native Bend retains its single-universe
interface. These are mathematical representation theorems, not a verified
translation of source code or an assertion about concrete Clafer gluing.
-/

@[expose] public section

universe s av ae v e w f j k n

namespace DPGraph.BendModelAmalgamation

open CategoryTheory CategoryTheory.Limits BendMorphism BendPushoutData BendPushoutUniversal

variable {S : Type s} {A : S → Graph.{av,ae}}
  {G : Graph.{v,e}} {Ω : Graph.{w,f}}
  (I : Interpretation (signatureOf A) Ω.carrier)
  (P : (p : S) → Set (Map (A p) G))

/-- Forward restriction consumes two certificates of one fixed whole model. -/
structure ModelInputs (m : Map G Ω) where
  left_valid : Code.Realization m.code
  right_valid : Code.Realization m.code
  left_holds : BendRestriction.IsModel I P m
  right_holds : BendRestriction.IsModel I P m

-- [proof->req~dpgraph-model-amalgamation~1]
theorem modelInputs_exact (m : Map G Ω) :
    Nonempty (ModelInputs I P m) ↔ BendRestriction.IsModel I P m := by
  constructor
  · rintro ⟨h⟩
    exact h.left_holds
  · intro h
    obtain ⟨valid⟩ := (Code.realization_iff_valid m.code).mpr m.valid
    exact ⟨valid,valid,h,h⟩

section Mediation

variable {Y Z W : Graph.{v,e}} {J : S → Type j} {K : S → Type k}
  (left : Bank A Y J) (right : Bank A Z K) (l : Map Y W) (r : Map Z W)

abbrev unionBank : Bank A W (fun p => J p ⊕ K p) := (left.translate l).union (right.translate r)

variable (pl : BendRestriction.Model I left.meaning) (pr : BendRestriction.Model I right.meaning)
  (h : Mediation l.code r.code pl.val.code pr.val.code)

/-- Satisfaction of both translated images follows from actual factorization. -/
-- [proof->req~dpgraph-model-amalgamation~1]
theorem mediator_satisfies :
    I.IsModel (unionObj left right l r) h.map.toPrefunctor := by
  intro φ hφ
  rw [unionObj_declarations] at hφ
  rcases hφ with ⟨ψ,hψ,rfl⟩ | ⟨ψ,hψ,rfl⟩
  · apply (I.satisfies_translate ψ l.toPrefunctor h.map.toPrefunctor).mpr
    have factor : l.toPrefunctor.comp h.map.toPrefunctor = pl.val.toPrefunctor := by
      simpa only [Map.to_comp] using
        (Map.same_iff_prefunctor (l.comp h.map) pl.val).mp h.left_factor
    rw [factor]
    exact (BendRestriction.toModel pl).property ψ hψ
  · apply (I.satisfies_translate ψ r.toPrefunctor h.map.toPrefunctor).mpr
    have factor : r.toPrefunctor.comp h.map.toPrefunctor = pr.val.toPrefunctor := by
      simpa only [Map.to_comp] using
        (Map.same_iff_prefunctor (r.comp h.map) pr.val).mp h.right_factor
    rw [factor]
    exact (BendRestriction.toModel pr).property ψ hψ

-- [impl->req~dpgraph-model-amalgamation~1]
def amalgamate : BendRestriction.Model I (unionBank left right l r).meaning :=
  ⟨h.map,(BendRestriction.isModel_exact I _ _).mpr
    (mediator_satisfies I left right l r pl pr h)⟩

-- [proof->req~dpgraph-model-amalgamation~1]
theorem amalgamate_action : (amalgamate I left right l r pl pr h).val.code = h.code := rfl

-- [proof->req~dpgraph-model-amalgamation~1]
theorem amalgamate_left :
    BendRestriction.reduct (inl left right l r) (amalgamate I left right l r pl pr h) = pl := by
  apply Subtype.ext
  apply (Map.same_iff_eq _ _).mp
  change ((Map.fromPrefunctor l.toPrefunctor).comp h.map).Same pl.val
  rw [Map.from_to]
  exact h.left_factor

-- [proof->req~dpgraph-model-amalgamation~1]
theorem amalgamate_right :
    BendRestriction.reduct (inr left right l r) (amalgamate I left right l r pl pr h) = pr := by
  apply Subtype.ext
  apply (Map.same_iff_eq _ _).mp
  change ((Map.fromPrefunctor r.toPrefunctor).comp h.map).Same pr.val
  rw [Map.from_to]
  exact h.right_factor

/-- Uniqueness compares the full original map, including unmentioned actions. -/
-- [proof->req~dpgraph-model-amalgamation~1]
theorem amalgamate_unique (m : BendRestriction.Model I (unionBank left right l r).meaning)
    (hl : (l.comp m.val).Same pl.val) (hr : (r.comp m.val).Same pr.val) :
    m = amalgamate I left right l r pl pr h := by
  apply Subtype.ext
  exact h.full_unique m.val hl hr

end Mediation

section Models

variable {X Y Z W : Graph.{v,e}} {J : S → Type j} {K : S → Type k} {N : S → Type n}
  (common : Bank A X N) (left : Bank A Y J) (right : Bank A Z K)
  (F : Hom common.obj left.obj) (D : Hom common.obj right.obj)
  (c : BendPushoutData.CarrierCocone common F D)

abbrev Models := BendRestriction.Model I (unionBank left right c.leftMap c.rightMap).meaning
abbrev Components := CompatibleModels common left right F D I

/-- The forward operation returns the two actual whole-model restrictions. -/
-- [impl->req~dpgraph-model-amalgamation~1]
def restrict (m : Models I common left right F D c) : Components I common left right F D := by
  let ml := BendRestriction.reduct (inl left right c.leftMap c.rightMap) m
  let mr := BendRestriction.reduct (inr left right c.leftMap c.rightMap) m
  refine ⟨(ml,mr),?_⟩
  apply (compatible_exact common left right F D I ml mr).mpr
  rw [BendRestriction.reduct_exact,BendRestriction.reduct_exact,
    ← I.reduct_comp,← I.reduct_comp,c.injections_commute]

-- [proof->req~dpgraph-model-amalgamation~1]
theorem restrict_left (m : Models I common left right F D c) :
    (restrict I common left right F D c m).val.1 =
      BendRestriction.reduct (inl left right c.leftMap c.rightMap) m := rfl

-- [proof->req~dpgraph-model-amalgamation~1]
theorem restrict_right (m : Models I common left right F D c) :
    (restrict I common left right F D c m).val.2 =
      BendRestriction.reduct (inr left right c.leftMap c.rightMap) m := rfl

variable (universal : UniversalAt (Map.fromPrefunctor F.toPrefunctor).code
  (Map.fromPrefunctor D.toPrefunctor).code c.leftMap.code c.rightMap.code Ω)

/-- Each compatible pair supplies exactly the local carrier-universal inputs. -/
noncomputable def componentInputs (p : Components I common left right F D) :
    Inputs (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      p.val.1.val.code p.val.2.val.code :=
  Classical.choice ((inputs_exact _ _ _ _).mpr ⟨p.val.1.val.valid,p.val.2.val.valid,p.property⟩)

noncomputable def mediation (p : Components I common left right F D) :
    Mediation c.leftMap.code c.rightMap.code p.val.1.val.code p.val.2.val.code :=
  universal (endpoints Ω) p.val.1.val.code p.val.2.val.code (componentInputs I common left right F D p)

-- [impl->req~dpgraph-model-amalgamation~1]
noncomputable def combine (p : Components I common left right F D) : Models I common left right F D c :=
  amalgamate I left right c.leftMap c.rightMap p.val.1 p.val.2
    (mediation I common left right F D c universal p)

-- [proof->req~dpgraph-model-amalgamation~1]
theorem combine_left (p : Components I common left right F D) :
    BendRestriction.reduct (inl left right c.leftMap c.rightMap)
      (combine I common left right F D c universal p) = p.val.1 :=
  amalgamate_left I left right c.leftMap c.rightMap _ _ _

-- [proof->req~dpgraph-model-amalgamation~1]
theorem combine_right (p : Components I common left right F D) :
    BendRestriction.reduct (inr left right c.leftMap c.rightMap)
      (combine I common left right F D c universal p) = p.val.2 :=
  amalgamate_right I left right c.leftMap c.rightMap _ _ _

-- [proof->req~dpgraph-model-amalgamation~1]
theorem restrict_combine (p : Components I common left right F D) :
    restrict I common left right F D c (combine I common left right F D c universal p) = p := by
  apply Subtype.ext
  exact Prod.ext (combine_left I common left right F D c universal p)
    (combine_right I common left right F D c universal p)

-- [proof->req~dpgraph-model-amalgamation~1]
theorem combine_restrict (m : Models I common left right F D c) :
    combine I common left right F D c universal (restrict I common left right F D c m) = m := by
  apply Eq.symm
  apply amalgamate_unique I left right c.leftMap c.rightMap
  · change (c.leftMap.comp m.val).Same ((Map.fromPrefunctor c.leftMap.toPrefunctor).comp m.val)
    rw [Map.from_to]
    exact (Map.same_iff_eq _ _).mpr rfl
  · change (c.rightMap.comp m.val).Same ((Map.fromPrefunctor c.rightMap.toPrefunctor).comp m.val)
    rw [Map.from_to]
    exact (Map.same_iff_eq _ _).mpr rfl

-- [proof->req~dpgraph-model-amalgamation~1]
noncomputable def modelEquiv : Models I common left right F D c ≃ Components I common left right F D where
  toFun := restrict I common left right F D c
  invFun := combine I common left right F D c universal
  left_inv := combine_restrict I common left right F D c universal
  right_inv := restrict_combine I common left right F D c universal

end Models

section Ordinary

variable {X Y Z : Graph.{v,e}} {Ω : Graph.{v,e}} {J : S → Type j} {K : S → Type k} {N : S → Type n}
  (I : Interpretation (signatureOf A) Ω.carrier)
  (common : Bank A X N) (left : Bank A Y J) (right : Bank A Z K)
  (F : Hom common.obj left.obj) (D : Hom common.obj right.obj)
  (c : BendPushoutData.CarrierCocone common F D)
  (hc : IsColimit c.toCarrierCocone)

/-- The ordinary supplied colimit provides the native local property at Ω. -/
-- [proof->req~dpgraph-model-amalgamation~1]
noncomputable def ofColimit : UniversalAt (Map.fromPrefunctor F.toPrefunctor).code
    (Map.fromPrefunctor D.toPrefunctor).code c.leftMap.code c.rightMap.code Ω := by
  apply Classical.choice
  apply (universalAt_exact _ _ _ _ Ω).mpr
  intro dl dr hs
  have square : F.toPrefunctor.comp dl.toPrefunctor = D.toPrefunctor.comp dr.toPrefunctor := by
    have hh := (Map.same_iff_prefunctor
      ((Map.fromPrefunctor F.toPrefunctor).comp dl)
      ((Map.fromPrefunctor D.toPrefunctor).comp dr)).mp hs
    simpa only [Map.to_comp,Map.to_from] using hh
  let d := PushoutCocone.IsColimit.desc (C := Quiv.{e,v}) hc dl.toPrefunctor dr.toPrefunctor square
  let m : Map c.point Ω := Map.fromPrefunctor d
  have mm : m.toPrefunctor = d := Map.to_from (G := c.point) (H := Ω) d
  have hl : (c.leftMap.comp m).Same dl := by
    apply (Map.same_iff_prefunctor _ _).mpr
    rw [Map.to_comp,mm]
    exact PushoutCocone.IsColimit.inl_desc (C := Quiv.{e,v}) hc _ _ square
  have hr : (c.rightMap.comp m).Same dr := by
    apply (Map.same_iff_prefunctor _ _).mpr
    rw [Map.to_comp,mm]
    exact PushoutCocone.IsColimit.inr_desc (C := Quiv.{e,v}) hc _ _ square
  refine ⟨m,⟨hl,hr⟩,?_⟩
  intro candidate hcandidate
  apply Map.equivalence.injective
  apply PushoutCocone.IsColimit.hom_ext hc
  · exact ((Map.same_iff_prefunctor (c.leftMap.comp candidate) dl).mp hcandidate.1).trans
      ((Map.same_iff_prefunctor (c.leftMap.comp m) dl).mp hl).symm
  · exact ((Map.same_iff_prefunctor (c.rightMap.comp candidate) dr).mp hcandidate.2).trans
      ((Map.same_iff_prefunctor (c.rightMap.comp m) dr).mp hr).symm

/-- Decode the exact same full map on the ordinary translated-union object. -/
def ordinaryModel (m : Models I common left right F D c) :
    I.Model (Pushout.obj F D c.toCarrierCocone) :=
  ⟨m.val.toPrefunctor,by
    intro φ hφ
    apply (BendRestriction.toModel m).property φ
    rw [unionObj_declarations]
    exact hφ⟩

-- [proof->req~dpgraph-model-amalgamation~1]
theorem restrict_exact (m : Models I common left right F D c) :
    toCompatible common left right F D I (restrict I common left right F D c m) =
      Pushout.modelEquiv F D c.toCarrierCocone I hc (ordinaryModel I common left right F D c m) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change ((Map.fromPrefunctor c.leftMap.toPrefunctor).comp m.val).toPrefunctor = _
    rw [Map.to_comp,Map.to_from,Pushout.modelEquiv_fst]
    rfl
  · change ((Map.fromPrefunctor c.rightMap.toPrefunctor).comp m.val).toPrefunctor = _
    rw [Map.to_comp,Map.to_from,Pushout.modelEquiv_snd]
    rfl

/-- The native inverse is precisely the inverse of the accepted model equivalence. -/
-- [proof->req~dpgraph-model-amalgamation~1]
theorem combine_exact (p : Components I common left right F D) :
    ordinaryModel I common left right F D c
      (combine I common left right F D c (ofColimit common left right F D c hc) p) =
      (Pushout.modelEquiv F D c.toCarrierCocone I hc).symm (toCompatible common left right F D I p) := by
  apply (Pushout.modelEquiv F D c.toCarrierCocone I hc).injective
  rw [← restrict_exact,restrict_combine,Equiv.apply_symm_apply]

end Ordinary

end DPGraph.BendModelAmalgamation
