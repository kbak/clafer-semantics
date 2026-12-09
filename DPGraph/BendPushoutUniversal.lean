module

public import DPGraph.BendPushoutData
public import DPGraph.Pushout.Universal

/-!
# Full-map pushout universality

Derived from SoSyM B.4 Definitions 9–10 and the B.5 representation, matching
`DPGraph.Pushout.isColimit`. The supplied carrier property quantifies over all
valid competing maps and compares every vertex and edge, including isolated
vertices and edges absent from declarations. Declarations are exactly the two
translated images; no inference closure or model amalgamation is assumed.

Native consumers receive independent live certificates about fixed codes and
fixed equations. The exact nonemptiness theorems below explain this resource
packaging without asserting that opaque native callbacks can be copied.
The original span maps are supplied as actual certified maps or DP morphisms;
`Universal` alone does not certify its raw source-map parameters. Local mediation
and declaration transport have independent target universes.
The global comparison uses an ambient arrow bound closed under total-edge
flattening, `max v e`; it includes every quiver at that bound. Native Bend retains
its established single-universe interface. No carrier is assumed finite,
decidable or injectively embedded.
-/

@[expose] public section

universe s av ae v e tv te xv xe yv ye zv ze wv we j k m

namespace DPGraph.BendPushoutUniversal

open CategoryTheory CategoryTheory.Limits BendMorphism BendPushoutData

variable {X : Graph.{xv,xe}} {Y : Graph.{yv,ye}} {Z : Graph.{zv,ze}}
  {W : Graph.{wv,we}} {T : Graph.{tv,te}}

/-- Live endpoint evaluation for a fixed total graph shape. -/
structure Endpoints (G : Graph.{v,e}) where
  source : ∀ a, {x // x = G.source a}
  target : ∀ a, {x // x = G.target a}

def endpoints (G : Graph.{v,e}) : Endpoints G :=
  ⟨fun a => ⟨G.source a,rfl⟩,fun a => ⟨G.target a,rfl⟩⟩

-- [proof->req~dpgraph-pushout-universal~1]
theorem endpoints_exact (G : Graph.{v,e}) : Nonempty (Endpoints G) := ⟨endpoints G⟩

/-- Two consumers use the same target legs and the same compatibility equation. -/
structure Inputs (f : Code X Y) (g : Code X Z) (dl : Code Y T) (dr : Code Z T) where
  left : Code.Realization dl
  left_again : Code.Realization dl
  right : Code.Realization dr
  right_again : Code.Realization dr
  square : (f.comp dl).Same (g.comp dr)
  square_again : (f.comp dl).Same (g.comp dr)

-- [proof->req~dpgraph-pushout-universal~1]
theorem inputs_exact (f : Code X Y) (g : Code X Z) (dl : Code Y T) (dr : Code Z T) :
    Nonempty (Inputs f g dl dr) ↔ dl.Valid ∧ dr.Valid ∧ (f.comp dl).Same (g.comp dr) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(Code.realization_iff_valid _).mp ⟨h.left⟩,
      (Code.realization_iff_valid _).mp ⟨h.right⟩,h.square⟩
  · rintro ⟨hl,hr,hs⟩
    obtain ⟨l⟩ := (Code.realization_iff_valid _).mpr hl
    obtain ⟨r⟩ := (Code.realization_iff_valid _).mpr hr
    exact ⟨l,l,r,r,hs,hs⟩

/-- Retained and translated evidence always concern the one returned map. -/
-- [impl->req~dpgraph-pushout-universal~1]
structure Certificate (l : Code Y W) (r : Code Z W) (dl : Code Y T) (dr : Code Z T)
    (code : Code W T) where
  retained : Code.Realization code
  translated : Code.Realization code
  left : (l.comp code).Same dl
  right : (r.comp code).Same dr
  left_transport : (l.comp code).Same dl
  right_transport : (r.comp code).Same dr
  unique : ∀ candidate : Code W T, candidate.Valid →
    (l.comp candidate).Same dl → (r.comp candidate).Same dr → candidate.Same code

-- [proof->req~dpgraph-pushout-universal~1]
theorem certificate_exact (l : Code Y W) (r : Code Z W) (dl : Code Y T) (dr : Code Z T)
    (code : Code W T) : Nonempty (Certificate l r dl dr code) ↔
      code.Valid ∧ (l.comp code).Same dl ∧ (r.comp code).Same dr ∧
        ∀ candidate : Code W T, candidate.Valid →
          (l.comp candidate).Same dl → (r.comp candidate).Same dr → candidate.Same code := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(Code.realization_iff_valid _).mp ⟨h.retained⟩,h.left,h.right,h.unique⟩
  · rintro ⟨hv,hl,hr,hu⟩
    obtain ⟨h⟩ := (Code.realization_iff_valid _).mpr hv
    exact ⟨h,h,hl,hr,hl,hr,hu⟩

-- [impl->req~dpgraph-pushout-universal~1]
structure Mediation (l : Code Y W) (r : Code Z W) (dl : Code Y T) (dr : Code Z T) where
  code : Code W T
  evidence : Certificate l r dl dr code

namespace Mediation
variable {l : Code Y W} {r : Code Z W} {dl : Code Y T} {dr : Code Z T}

def map (h : Mediation l r dl dr) : Map W T :=
  ⟨h.code,(Code.realization_iff_valid _).mp ⟨h.evidence.retained⟩⟩

-- [proof->req~dpgraph-pushout-universal~1]
theorem left_factor (h : Mediation l r dl dr) : (l.comp h.map.code).Same dl := h.evidence.left

-- [proof->req~dpgraph-pushout-universal~1]
theorem right_factor (h : Mediation l r dl dr) : (r.comp h.map.code).Same dr := h.evidence.right

-- [proof->req~dpgraph-pushout-universal~1]
theorem full_unique (h : Mediation l r dl dr) (candidate : Map W T)
    (hl : (l.comp candidate.code).Same dl) (hr : (r.comp candidate.code).Same dr) :
    candidate = h.map := (Map.same_iff_eq _ _).mp (h.evidence.unique candidate.code candidate.valid hl hr)

end Mediation

-- [proof->req~dpgraph-pushout-universal~1]
theorem mediation_exact (l : Code Y W) (r : Code Z W) (dl : Code Y T) (dr : Code Z T) :
    Nonempty (Mediation l r dl dr) ↔
      ∃! h : Map W T, (l.comp h.code).Same dl ∧ (r.comp h.code).Same dr := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.map,⟨h.left_factor,h.right_factor⟩,fun m hm => h.full_unique m hm.1 hm.2⟩
  · rintro ⟨h,⟨hl,hr⟩,hu⟩
    have unique : ∀ candidate : Code W T, candidate.Valid →
        (l.comp candidate).Same dl → (r.comp candidate).Same dr → candidate.Same h.code := by
      intro candidate hv hcl hcr
      exact (Map.same_iff_eq (⟨candidate,hv⟩ : Map W T) h).mpr (hu ⟨candidate,hv⟩ ⟨hcl,hcr⟩)
    obtain ⟨hc⟩ := (certificate_exact l r dl dr h.code).mpr ⟨h.valid,hl,hr,unique⟩
    exact ⟨⟨h.code,hc⟩⟩

/-- Supplied universality at one arbitrary target graph. -/
def UniversalAt (f : Code X Y) (g : Code X Z) (l : Code Y W) (r : Code Z W)
    (T : Graph.{tv,te}) := Endpoints T →
  ∀ dl : Code Y T, ∀ dr : Code Z T, Inputs f g dl dr → Mediation l r dl dr

-- [proof->req~dpgraph-pushout-universal~1]
theorem universalAt_exact (f : Code X Y) (g : Code X Z) (l : Code Y W) (r : Code Z W)
    (T : Graph.{tv,te}) : Nonempty (UniversalAt f g l r T) ↔
      ∀ dl : Map Y T, ∀ dr : Map Z T, (f.comp dl.code).Same (g.comp dr.code) →
        ∃! h : Map W T, (l.comp h.code).Same dl.code ∧ (r.comp h.code).Same dr.code := by
  classical
  constructor
  · rintro ⟨h⟩ dl dr hs
    obtain ⟨inputs⟩ := (inputs_exact f g dl.code dr.code).mpr ⟨dl.valid,dr.valid,hs⟩
    exact (mediation_exact _ _ _ _).mp ⟨h (endpoints T) dl.code dr.code inputs⟩
  · intro h
    refine ⟨fun _ dl dr inputs => Classical.choice ((mediation_exact _ _ _ _).mpr ?_)⟩
    exact h ⟨dl,(Code.realization_iff_valid _).mp ⟨inputs.left⟩⟩
      ⟨dr,(Code.realization_iff_valid _).mp ⟨inputs.right⟩⟩ inputs.square

/-- Independent bank certificates retain every binding from the fixed bank. -/
structure BankInputs {S : Type s} (A : S → Graph.{av,ae}) (G : Graph.{v,e})
    (J : S → Type j) (code : ∀ p, J p → Code (A p) G) where
  declarations : Bank.Live code
  realizations : Bank.Live code

-- [proof->req~dpgraph-pushout-universal~1]
theorem bankInputs_exact {S : Type s} (A : S → Graph.{av,ae}) (G : Graph.{v,e})
    (J : S → Type j) (code : ∀ p, J p → Code (A p) G) :
    Nonempty (BankInputs A G J code) ↔ ∀ p i, (code p i).Valid := by
  constructor
  · rintro ⟨h⟩
    exact (Bank.live_exact code).mp ⟨h.declarations⟩
  · intro h
    obtain ⟨live⟩ := (Bank.live_exact code).mpr h
    exact ⟨live,live⟩

section DeclarationLifting
variable {S : Type s} {A : S → Graph.{av,ae}} {J : S → Type j} {K : S → Type k}
  {Y Z W : Graph.{v,e}} {T : Graph.{tv,te}}
  (left : Bank A Y J) (right : Bank A Z K)
  (l : Map Y W) (r : Map Z W)
  (Q : Set (Formula (signatureOf A) T.carrier))

abbrev target : DPGraph (signatureOf A) := ⟨T.carrier,Q⟩

/-- Every ordinary declaration set has a full-code-extensional presentation. -/
def TargetMember (p : S) (c : Code (A p) T) : Prop :=
  ∃ h : c.Valid, (⟨p,(⟨c,h⟩ : Map (A p) T).toPrefunctor⟩ : Formula (signatureOf A) T.carrier) ∈ Q

-- [proof->req~dpgraph-morphisms~1]
theorem targetMember_respects (p : S) (c d : Code (A p) T) (h : c.Same d) :
    TargetMember Q p c ↔ TargetMember Q p d := by rw [(Code.same_iff_eq _ _).mp h]

-- [proof->req~dpgraph-pushout-universal~1]
theorem targetMember_exact (p : S) (c : Map (A p) T) :
    TargetMember Q p c.code ↔ (⟨p,c.toPrefunctor⟩ : Formula (signatureOf A) T.carrier) ∈ Q :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨c.valid,h⟩⟩

variable (dl : Hom left.obj (target Q)) (dr : Hom right.obj (target Q))

abbrev leftCode : Code Y T := (Map.fromPrefunctor dl.toPrefunctor).code
abbrev rightCode : Code Z T := (Map.fromPrefunctor dr.toPrefunctor).code

/-- A carrier mediator preserves both translated declaration images. -/
-- [impl->req~dpgraph-pushout-universal~1]
def lift (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr)) :
    Hom (unionObj left right l r) (target Q) where
  toPrefunctor := h.map.toPrefunctor
  preserves := by
    intro φ hφ
    rw [unionObj_declarations] at hφ
    rcases hφ with ⟨ψ,hψ,rfl⟩ | ⟨ψ,hψ,rfl⟩
    · change (ψ.translate l.toPrefunctor).translate h.map.toPrefunctor ∈ Q
      rw [Formula.translate_comp]
      have hf : l.toPrefunctor.comp h.map.toPrefunctor = dl.toPrefunctor := by
        have hh := (Map.same_iff_prefunctor (l.comp h.map) (Map.fromPrefunctor dl.toPrefunctor)).mp h.left_factor
        simpa only [Map.to_comp,Map.to_from] using hh
      rw [hf]
      exact dl.preserves hψ
    · change (ψ.translate r.toPrefunctor).translate h.map.toPrefunctor ∈ Q
      rw [Formula.translate_comp]
      have hf : r.toPrefunctor.comp h.map.toPrefunctor = dr.toPrefunctor := by
        have hh := (Map.same_iff_prefunctor (r.comp h.map) (Map.fromPrefunctor dr.toPrefunctor)).mp h.right_factor
        simpa only [Map.to_comp,Map.to_from] using hh
      rw [hf]
      exact dr.preserves hψ

-- [proof->req~dpgraph-pushout-universal~1]
theorem lift_action (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr)) :
    (lift left right l r Q dl dr h).toPrefunctor = h.map.toPrefunctor := rfl

-- [proof->req~dpgraph-pushout-universal~1]
theorem lift_left (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr)) :
    (inl left right l r).comp (lift left right l r Q dl dr h) = dl := by
  apply Hom.ext
  change l.toPrefunctor.comp h.map.toPrefunctor = dl.toPrefunctor
  have hh := (Map.same_iff_prefunctor (l.comp h.map) (Map.fromPrefunctor dl.toPrefunctor)).mp h.left_factor
  simpa only [Map.to_comp,Map.to_from] using hh

-- [proof->req~dpgraph-pushout-universal~1]
theorem lift_right (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr)) :
    (inr left right l r).comp (lift left right l r Q dl dr h) = dr := by
  apply Hom.ext
  change r.toPrefunctor.comp h.map.toPrefunctor = dr.toPrefunctor
  have hh := (Map.same_iff_prefunctor (r.comp h.map) (Map.fromPrefunctor dr.toPrefunctor)).mp h.right_factor
  simpa only [Map.to_comp,Map.to_from] using hh

/-- Uniqueness uses all map actions, not just those observed by declarations. -/
-- [proof->req~dpgraph-pushout-universal~1]
theorem lift_unique (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr))
    (candidate : Hom (unionObj left right l r) (target Q))
    (hl : (inl left right l r).comp candidate = dl) (hr : (inr left right l r).comp candidate = dr) :
    candidate = lift left right l r Q dl dr h := by
  apply Hom.ext
  let c : Map W T := Map.fromPrefunctor candidate.toPrefunctor
  have hcl : (l.code.comp c.code).Same (leftCode left Q dl) := by
    apply (Map.same_iff_prefunctor (l.comp c) (Map.fromPrefunctor dl.toPrefunctor)).mpr
    simpa only [c,Map.to_comp,Map.to_from,Hom.comp,inl] using congrArg Hom.toPrefunctor hl
  have hcr : (r.code.comp c.code).Same (rightCode right Q dr) := by
    apply (Map.same_iff_prefunctor (r.comp c) (Map.fromPrefunctor dr.toPrefunctor)).mpr
    simpa only [c,Map.to_comp,Map.to_from,Hom.comp,inr] using congrArg Hom.toPrefunctor hr
  have hh := congrArg Map.toPrefunctor (h.full_unique c hcl hcr)
  simpa only [c,Map.to_from,lift] using hh

-- [proof->req~dpgraph-pushout-universal~1]
theorem lifted_unique_mediator
    (h : Mediation l.code r.code (leftCode left Q dl) (rightCode right Q dr)) :
    ∃! candidate : Hom (unionObj left right l r) (target Q),
      (inl left right l r).comp candidate = dl ∧ (inr left right l r).comp candidate = dr :=
  ⟨lift left right l r Q dl dr h,⟨lift_left left right l r Q dl dr h,lift_right left right l r Q dl dr h⟩,
    fun candidate hh => lift_unique left right l r Q dl dr h candidate hh.1 hh.2⟩

/-- Native build's independent consumers all refer to the fixed banks and legs. -/
structure LiftInputs {X : Graph.{xv,xe}} (fc : Code X Y) (gc : Code X Z) where
  signature : SignatureEvidence A
  left_bank : BankInputs A Y J left.code
  right_bank : BankInputs A Z K right.code
  endpoints : Endpoints T
  targets : Inputs fc gc (leftCode left Q dl) (rightCode right Q dr)

-- [proof->req~dpgraph-pushout-universal~1]
theorem liftInputs_exact {X : Graph.{xv,xe}} (fc : Code X Y) (gc : Code X Z) :
    Nonempty (LiftInputs left right Q dl dr fc gc) ↔
      (fc.comp (leftCode left Q dl)).Same (gc.comp (rightCode right Q dr)) := by
  constructor
  · rintro ⟨h⟩
    exact h.targets.square
  · intro h
    obtain ⟨lb⟩ := (bankInputs_exact A Y J left.code).mpr left.valid
    obtain ⟨rb⟩ := (bankInputs_exact A Z K right.code).mpr right.valid
    obtain ⟨inputs⟩ := (inputs_exact fc gc (leftCode left Q dl) (rightCode right Q dr)).mpr
      ⟨(Map.fromPrefunctor dl.toPrefunctor).valid,(Map.fromPrefunctor dr.toPrefunctor).valid,h⟩
    exact ⟨signatureEvidence A,lb,rb,endpoints T,inputs⟩

/-- Actual supplied carrier descent is the declaration-preserving mediator. -/
-- [impl->req~dpgraph-pushout-universal~1]
def buildAt {X : Graph.{xv,xe}} (fc : Code X Y) (gc : Code X Z)
    (h : UniversalAt fc gc l.code r.code T) (inputs : LiftInputs left right Q dl dr fc gc) :
    Hom (unionObj left right l r) (target Q) :=
  lift left right l r Q dl dr
    (h inputs.endpoints (leftCode left Q dl) (rightCode right Q dr) inputs.targets)

-- [proof->req~dpgraph-pushout-universal~1]
theorem buildAt_action {X : Graph.{xv,xe}} (fc : Code X Y) (gc : Code X Z)
    (h : UniversalAt fc gc l.code r.code T) (inputs : LiftInputs left right Q dl dr fc gc) :
    (buildAt left right l r Q dl dr fc gc h inputs).toPrefunctor =
      (h inputs.endpoints (leftCode left Q dl) (rightCode right Q dr) inputs.targets).map.toPrefunctor := rfl

end DeclarationLifting

namespace Flatten

/-- Total-edge maps and ordinary maps into an arbitrary quiver have identical actions. -/
def toQuiver {G : Graph.{v,e}} {Q : Quiv.{te,tv}} (m : Map G (Graph.ofQuiver Q)) : G.carrier ⥤q Q :=
  m.toPrefunctor.comp (Graph.toOriginal Q)

def fromQuiver {G : Graph.{v,e}} {Q : Quiv.{te,tv}} (m : G.carrier ⥤q Q) : Map G (Graph.ofQuiver Q) :=
  Map.fromPrefunctor (m.comp (Graph.fromOriginal Q))

-- [proof->req~dpgraph-morphisms~1]
theorem to_from {G : Graph.{v,e}} {Q : Quiv.{te,tv}} (m : G.carrier ⥤q Q) :
    toQuiver (fromQuiver m) = m := by
  unfold toQuiver fromQuiver
  rw [Map.to_from,Prefunctor.comp_assoc,Graph.original_roundtrip,Prefunctor.comp_id]

-- [proof->req~dpgraph-morphisms~1]
theorem from_to {G : Graph.{v,e}} {Q : Quiv.{te,tv}} (m : Map G (Graph.ofQuiver Q)) :
    fromQuiver (toQuiver m) = m := by
  apply Map.equivalence.injective
  change (fromQuiver (toQuiver m)).toPrefunctor = m.toPrefunctor
  unfold toQuiver fromQuiver
  rw [Map.to_from,Prefunctor.comp_assoc,Graph.flattened_roundtrip,Prefunctor.comp_id]

-- [proof->req~dpgraph-morphisms~1]
theorem compose {G : Graph.{v,e}} {H : Graph.{wv,we}} {Q : Quiv.{te,tv}}
    (f : Map G H) (m : Map H (Graph.ofQuiver Q)) :
    toQuiver (f.comp m) = f.toPrefunctor.comp (toQuiver m) := by
  unfold toQuiver
  rw [Map.to_comp,Prefunctor.comp_assoc]

end Flatten

section Global

variable {X Y Z W : Graph.{v,max v e}}
  (f : Map X Y) (g : Map X Z) (l : Map Y W) (r : Map Z W)
  (square : (f.comp l).Same (g.comp r))

-- [impl->req~dpgraph-pushout-universal~1]
structure Universal (fc : Code X Y) (gc : Code X Z) (lc : Code Y W) (rc : Code Z W) where
  endpoints : Endpoints W
  left_valid : Code.Realization lc
  right_valid : Code.Realization rc
  square : (fc.comp lc).Same (gc.comp rc)
  descend : ∀ T : Graph.{v,max v e}, UniversalAt fc gc lc rc T

def carrierCocone : PushoutCocone (C := Quiv.{max v e,v}) f.toPrefunctor g.toPrefunctor :=
  PushoutCocone.mk l.toPrefunctor r.toPrefunctor (by
    change f.toPrefunctor.comp l.toPrefunctor = g.toPrefunctor.comp r.toPrefunctor
    have hs := (Map.same_iff_prefunctor _ _).mp square
    simpa only [Map.to_comp] using hs)

-- [proof->req~dpgraph-pushout-universal~1]
noncomputable def ofIsColimit (hc : IsColimit (carrierCocone f g l r square)) :
    Universal f.code g.code l.code r.code where
  endpoints := endpoints W
  left_valid := Classical.choice ((Code.realization_iff_valid _).mpr l.valid)
  right_valid := Classical.choice ((Code.realization_iff_valid _).mpr r.valid)
  square := square
  descend T := by
    classical
    apply Classical.choice
    apply (universalAt_exact _ _ _ _ T).mpr
    intro dl dr hs
    let d : PushoutCocone (C := Quiv.{max v e,v}) f.toPrefunctor g.toPrefunctor :=
      PushoutCocone.mk dl.toPrefunctor dr.toPrefunctor (by
        change f.toPrefunctor.comp dl.toPrefunctor = g.toPrefunctor.comp dr.toPrefunctor
        have hh := (Map.same_iff_prefunctor (f.comp dl) (g.comp dr)).mp hs
        simpa only [Map.to_comp] using hh)
    let m : Map W T := Map.fromPrefunctor (hc.desc d)
    have hl : (l.comp m).Same dl := by
      apply (Map.same_iff_prefunctor _ _).mpr
      change l.toPrefunctor.comp (Map.fromPrefunctor (G := W) (H := T) (hc.desc d)).toPrefunctor = dl.toPrefunctor
      exact (congrArg (fun t : W.carrier ⥤q T.carrier => l.toPrefunctor.comp t)
        (Map.to_from (G := W) (H := T) (hc.desc d))).trans (hc.fac d WalkingSpan.left)
    have hr : (r.comp m).Same dr := by
      apply (Map.same_iff_prefunctor _ _).mpr
      change r.toPrefunctor.comp (Map.fromPrefunctor (G := W) (H := T) (hc.desc d)).toPrefunctor = dr.toPrefunctor
      exact (congrArg (fun t : W.carrier ⥤q T.carrier => r.toPrefunctor.comp t)
        (Map.to_from (G := W) (H := T) (hc.desc d))).trans (hc.fac d WalkingSpan.right)
    refine ⟨m,⟨hl,hr⟩,?_⟩
    intro candidate hh
    apply Map.equivalence.injective
    apply PushoutCocone.IsColimit.hom_ext hc
    · exact ((Map.same_iff_prefunctor (l.comp candidate) dl).mp hh.1).trans
        ((Map.same_iff_prefunctor (l.comp m) dl).mp hl).symm
    · exact ((Map.same_iff_prefunctor (r.comp candidate) dr).mp hh.2).trans
        ((Map.same_iff_prefunctor (r.comp m) dr).mp hr).symm

/-- A native mediator acts on an arbitrary ordinary target through exact flattening. -/
noncomputable def ordinaryMediation (h : Universal f.code g.code l.code r.code)
    (d : PushoutCocone (C := Quiv.{max v e,v}) f.toPrefunctor g.toPrefunctor) :
    Mediation l.code r.code (Flatten.fromQuiver d.inl).code (Flatten.fromQuiver d.inr).code := by
  let dl := Flatten.fromQuiver d.inl
  let dr := Flatten.fromQuiver d.inr
  have hs : (f.comp dl).Same (g.comp dr) := by
    apply (Map.same_iff_prefunctor _ _).mpr
    simp only [dl,dr,Flatten.fromQuiver,Map.to_comp,Map.to_from,← Prefunctor.comp_assoc]
    exact congrArg (fun t => t.comp (Graph.fromOriginal d.pt)) d.condition
  let inputs := Classical.choice ((inputs_exact f.code g.code dl.code dr.code).mpr ⟨dl.valid,dr.valid,hs⟩)
  exact h.descend (Graph.ofQuiver d.pt) (endpoints _) dl.code dr.code inputs

-- [proof->req~dpgraph-pushout-universal~1]
noncomputable def toIsColimit (h : Universal f.code g.code l.code r.code) :
    IsColimit (carrierCocone f g l r square) := by
  apply PushoutCocone.isColimitAux'
  intro d
  let m := ordinaryMediation f g l r h d
  let result := Flatten.toQuiver m.map
  have hl : l.toPrefunctor.comp result = d.inl := by
    rw [← Flatten.compose]
    have he := congrArg Flatten.toQuiver ((Map.same_iff_eq (l.comp m.map) (Flatten.fromQuiver d.inl)).mp m.left_factor)
    exact he.trans (Flatten.to_from d.inl)
  have hr : r.toPrefunctor.comp result = d.inr := by
    rw [← Flatten.compose]
    have he := congrArg Flatten.toQuiver ((Map.same_iff_eq (r.comp m.map) (Flatten.fromQuiver d.inr)).mp m.right_factor)
    exact he.trans (Flatten.to_from d.inr)
  refine ⟨result,hl,hr,?_⟩
  intro candidate hcl hcr
  let c := Flatten.fromQuiver candidate
  have hcle : (l.comp c).Same (Flatten.fromQuiver d.inl) := by
    apply (Map.same_iff_prefunctor _ _).mpr
    simp only [c,Flatten.fromQuiver,Map.to_comp,Map.to_from]
    exact congrArg (fun t => t.comp (Graph.fromOriginal d.pt)) hcl
  have hcre : (r.comp c).Same (Flatten.fromQuiver d.inr) := by
    apply (Map.same_iff_prefunctor _ _).mpr
    simp only [c,Flatten.fromQuiver,Map.to_comp,Map.to_from]
    exact congrArg (fun t => t.comp (Graph.fromOriginal d.pt)) hcr
  have he := congrArg Flatten.toQuiver (m.full_unique c hcle hcre)
  exact (Flatten.to_from candidate).symm.trans he

-- [proof->req~dpgraph-pushout-universal~1]
theorem universal_exact : Nonempty (Universal f.code g.code l.code r.code) ↔
    Nonempty (IsColimit (carrierCocone f g l r square)) :=
  ⟨fun ⟨h⟩ => ⟨toIsColimit f g l r square h⟩,
   fun ⟨h⟩ => ⟨ofIsColimit f g l r square h⟩⟩

end Global

/-- Changing only proof-equivalent source-map descriptions preserves the ordinary property. -/
theorem mk_colimit_congr {X Y Z W : Quiv.{e,v}}
    {f f' : X ⟶ Y} {g g' : X ⟶ Z} (hf : f = f') (hg : g = g')
    (l : Y ⟶ W) (r : Z ⟶ W) (hs : f ≫ l = g ≫ r) (hs' : f' ≫ l = g' ≫ r) :
    Nonempty (IsColimit (PushoutCocone.mk l r hs)) ↔
      Nonempty (IsColimit (PushoutCocone.mk l r hs')) := by
  cases hf
  cases hg
  rfl

section DPColimit

variable {S : Type s} {A : S → Graph.{av,ae}} {J : S → Type j} {K : S → Type k} {M : S → Type m}
  {X Y Z : Graph.{v,max v e}}
  (common : Bank A X M) (left : Bank A Y J) (right : Bank A Z K)
  (F : Hom common.obj left.obj) (D : Hom common.obj right.obj)
  (c : BendPushoutData.CarrierCocone common F D)

/-- Ordinary carrier universality and the native resource package are exact at
the same closed universe bound. -/
-- [proof->req~dpgraph-pushout-universal~1]
theorem carrier_exact :
    Nonempty (Universal (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      c.leftMap.code c.rightMap.code) ↔ Nonempty (IsColimit c.toCarrierCocone) := by
  have hh := universal_exact (Map.fromPrefunctor F.toPrefunctor) (Map.fromPrefunctor D.toPrefunctor)
    c.leftMap c.rightMap c.commutes
  exact hh.trans (mk_colimit_congr (Map.to_from (G := X) (H := Y) F.toPrefunctor)
    (Map.to_from (G := X) (H := Z) D.toPrefunctor) c.leftMap.toPrefunctor c.rightMap.toPrefunctor _ _)

noncomputable def carrierColimit
    (h : Universal (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      c.leftMap.code c.rightMap.code) : IsColimit c.toCarrierCocone :=
  Classical.choice ((carrier_exact common left right F D c).mp ⟨h⟩)

/-- The bank union and ordinary pushout object differ only in declaration notation. -/
def objectIso : unionObj left right c.leftMap c.rightMap ≅ Pushout.obj F D c.toCarrierCocone where
  hom :=
    { toPrefunctor := Prefunctor.id _
      preserves := by
        intro φ hφ
        change φ.translate (Prefunctor.id _) ∈ _
        rw [Formula.translate_id]
        change φ ∈ (Pushout.obj F D c.toCarrierCocone).declarations
        rw [unionObj_declarations] at hφ
        exact hφ }
  inv :=
    { toPrefunctor := Prefunctor.id _
      preserves := by
        intro φ hφ
        change φ.translate (Prefunctor.id _) ∈ _
        rw [Formula.translate_id]
        change φ ∈ (unionObj left right c.leftMap c.rightMap).declarations
        rw [unionObj_declarations]
        exact hφ }
  hom_inv_id := Hom.ext (Prefunctor.id_comp _)
  inv_hom_id := Hom.ext (Prefunctor.id_comp _)

/-- Its identity carrier action keeps every original vertex and edge. -/
-- [proof->req~dpgraph-pushout-data~1]
theorem objectIso_action : (objectIso common left right F D c).hom.toPrefunctor = Prefunctor.id c.point.carrier := rfl

noncomputable def coconeIso : c.cocone ≅ Pushout.cocone F D c.toCarrierCocone :=
  PushoutCocone.ext (objectIso common left right F D c)
    (Hom.ext (Prefunctor.comp_id _)) (Hom.ext (Prefunctor.comp_id _))

/-- The checked native lifting has precisely the ordinary DP-graph colimit property. -/
-- [proof->req~dpgraph-pushout-universal~1]
noncomputable def isColimit
    (h : Universal (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      c.leftMap.code c.rightMap.code) : IsColimit c.cocone :=
  (Pushout.isColimit F D c.toCarrierCocone (carrierColimit common left right F D c h)).ofIsoColimit
    (coconeIso common left right F D c).symm

/-- Explicit correspondence with the preexisting ordinary theorem. -/
-- [proof->req~dpgraph-pushout-universal~1]
theorem colimit_correspondence
    (h : Universal (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      c.leftMap.code c.rightMap.code) :
    isColimit common left right F D c h =
      (Pushout.isColimit F D c.toCarrierCocone (carrierColimit common left right F D c h)).ofIsoColimit
        (coconeIso common left right F D c).symm := rfl

/-- The actual lifted native mediator agrees with ordinary colimit descent;
uniqueness makes this independent of the chosen resource certificates. -/
-- [proof->req~dpgraph-pushout-universal~1]
theorem lift_eq_desc
    (h : Universal (Map.fromPrefunctor F.toPrefunctor).code (Map.fromPrefunctor D.toPrefunctor).code
      c.leftMap.code c.rightMap.code)
    {T : Graph.{v,max v e}} (Q : Set (Formula (signatureOf A) T.carrier))
    (dl : Hom left.obj (target Q)) (dr : Hom right.obj (target Q))
    (compatible : F.comp dl = D.comp dr)
    (mediator : Mediation c.leftMap.code c.rightMap.code (leftCode left Q dl) (rightCode right Q dr)) :
    lift left right c.leftMap c.rightMap Q dl dr mediator =
      (isColimit common left right F D c h).desc
        (PushoutCocone.mk dl dr compatible) := by
  let hc := isColimit common left right F D c h
  let d : PushoutCocone (C := DPGraph.{s,ae,av,max v e,v} (signatureOf A)) F D :=
    PushoutCocone.mk dl dr compatible
  apply PushoutCocone.IsColimit.hom_ext hc
  · exact (lift_left left right c.leftMap c.rightMap Q dl dr mediator).trans
      (hc.fac d WalkingSpan.left).symm
  · exact (lift_right left right c.leftMap c.rightMap Q dl dr mediator).trans
      (hc.fac d WalkingSpan.right).symm

end DPColimit

end DPGraph.BendPushoutUniversal
