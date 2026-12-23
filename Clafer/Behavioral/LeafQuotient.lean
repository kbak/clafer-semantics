module

public import Clafer.Behavioral.CapacityPoolRestriction

/-!
# Identity-unobservable single-leaf (`0..1` / `1..1`) quotient and syntactic bridges

Formalizes Theorem 3 for `SingleLeaf` declarations (at-most-one concrete leaves, covering
both `0..1` optional and `1..1` mandatory single leaves): canonical 1-slot-per-parent
collapse `collapseLeaf`, preservation of `Structural.Valid` (including `xor`/`or` groups),
`Modifiers.Holds`, and T1 `WithinScope` (`collapseLeaf_everLive_le`), global-scope latch
elimination when `K ≤ S` (`canonicalLeaf_drop_leaf_scope_iff`), and syntactic observation
bridges connecting `LeafUnobservableObsOn` directly to `Observation.sets` and
`PartialObservation.primitives` (`leaf_quotient_sets_asserts_and_possible_iff`,
`leaf_quotient_primitives_asserts_and_possible_iff`).
-/

@[expose] public section
namespace Clafer.Behavioral.CapacityBounds

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Semantics

universe u

/-! ## 4. Identity-unobservable single-leaf (`0..1` / `1..1`) quotient and syntactic bridges -/

section SingleLeafCollapse

-- [impl->req~behavioral-k-induction~1]
/-- Structural characterization of an at-most-one (`0..1` optional or `1..1` mandatory)
concrete leaf declaration `d` under declared parent `c`: no concrete subtypes, no child
declarations (including under supertypes), no outgoing or incoming references
(including under supertypes), and multiplicity upper bound `≤ 1`. -/
structure SingleLeaf {k : Nat} (m : Structural.Core k) (d c : Fin k) : Prop where
  parent_eq : m.family.parent d = some c
  not_root : d ≠ m.family.root
  concrete : m.authoredAbstract d = false
  no_subtypes : ∀ a, m.toEffectiveCore.Ancestor a d → a = d
  no_children : ∀ e a, m.toEffectiveCore.Ancestor d a → m.family.parent e ≠ some a
  no_outgoing_ref : ∀ a, m.toEffectiveCore.Ancestor d a → m.family.reference a = .basic
  no_incoming_ref : ∀ e a, m.toEffectiveCore.Ancestor d a → (m.family.reference e).target ≠ some a
  upper_le_one : ∃ hi, (m.family.multiplicity d).upper = .finite hi ∧ hi ≤ 1

/-- Canonical 1-slot-per-parent assignment for a single-leaf declaration `d` under
declared parent `c`: assigns each identity `p` of type `c` one canonical
`d`-identity `slot p` owned by `p` inside the fixed pool `ids`. -/
structure LeafCanon {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (d c : Fin k) where
  slot : U → U
  slot_type : ∀ p, m.toEffectiveCore.Ancestor (ids.directType p) c → ids.directType (slot p) = d
  slot_parent : ∀ p, m.toEffectiveCore.Ancestor (ids.directType p) c → ids.parent (slot p) = some p

-- [proof->req~behavioral-k-induction~1]
theorem LeafCanon.slot_inj {k : Nat} {U : Type u} {m : Structural.Core k}
    {ids : Identities (Fin k) U} {d c : Fin k} (canon : LeafCanon m ids d c)
    {p₁ p₂ : U} (h₁ : m.toEffectiveCore.Ancestor (ids.directType p₁) c)
    (h₂ : m.toEffectiveCore.Ancestor (ids.directType p₂) c)
    (heq : canon.slot p₁ = canon.slot p₂) : p₁ = p₂ :=
  Option.some.inj ((canon.slot_parent p₁ h₁).symm.trans (congrArg ids.parent heq |>.trans (canon.slot_parent p₂ h₂)))

-- [impl->req~behavioral-k-induction~1]
/-- Canonical per-parent leaf collapse: keeps all non-`d` live objects and all
dereference links unchanged, and maps every parent `p`'s live `d`-child at time `t`
to the single canonical identity `canon.slot p`. -/
def collapseLeaf {k : Nat} {U : Type u} {m : Structural.Core k} {d c : Fin k}
    (τ : Trace (Fin k) U) (canon : LeafCanon m τ.identities d c) : Trace (Fin k) U where
  identities := τ.identities
  live t :=
    {x | x ∈ τ.live t ∧ τ.identities.directType x ≠ d} ∪
    {y | ∃ p, y = canon.slot p ∧
      ∃ z ∈ τ.live t, τ.identities.directType z = d ∧ τ.identities.parent z = some p}
  deref := τ.deref

/-- A trace uses at most one `d`-identity per parent across all time `t : Nat`. -/
def SingleSlotCap {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (d : Fin k) : Prop :=
  ∀ p, (EverLiveUnder m τ d p).encard ≤ 1

/-- A trace only ever instantiates the canonical `d`-slot `canon.slot p` under each
parent `p`. -/
def CanonicalLeaf {k : Nat} {U : Type u} {m : Structural.Core k} {d c : Fin k}
    (τ : Trace (Fin k) U) (canon : LeafCanon m τ.identities d c) : Prop :=
  ∀ t x, x ∈ τ.live t → τ.identities.directType x = d →
    ∃ p, x = canon.slot p ∧ τ.identities.parent x = some p

section CollapseLeafProofs

variable {k : Nat} {U : Type u} {m : Structural.Core k} {d c : Fin k}
variable (hleaf : SingleLeaf m d c)
include hleaf

private theorem parent_directType_ne_leaf {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    {x p : U} (hp : τ.identities.parent x = some p) :
    τ.identities.directType p ≠ d := by
  intro hd
  obtain ⟨a, hpar, hanc⟩ := hv.identities.parent_typed x p hp
  rw [hd] at hanc
  exact hleaf.no_children (τ.identities.directType x) a hanc hpar

private theorem leaf_parent_type {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    {z p : U} (hzd : τ.identities.directType z = d) (hp : τ.identities.parent z = some p) :
    m.toEffectiveCore.Ancestor (τ.identities.directType p) c := by
  obtain ⟨c', hc', hanc⟩ := hv.identities.parent_typed z p hp
  rw [hzd] at hc'
  have heq : c' = c := Option.some.inj (hc'.symm.trans hleaf.parent_eq)
  exact heq ▸ hanc

private theorem leaf_heads_subsingleton {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (t : Nat) (p : U) :
    (ReferenceObservation.heads (Structural.current m τ t) d p).Subsingleton := by
  intro x hx y hy
  obtain ⟨_, c', hc', hpc'⟩ := (hv.states t).typed.1 d p x hx
  have hcc' : c = c' := Option.some.inj (hleaf.parent_eq.symm.trans hc')
  rcases hcc' with rfl
  obtain ⟨hi, hhi, hle1⟩ := hleaf.upper_le_one
  have hcard : (ReferenceObservation.heads (Structural.current m τ t) d p).encard ≤ 1 :=
    le_trans (inRange_encard_le_upper ((hv.states t).multiplicities d c hleaf.parent_eq p hpc') hhi)
      (Nat.cast_le.mpr hle1)
  exact Set.encard_le_one_iff_subsingleton.mp hcard hx hy

-- [proof->req~behavioral-k-induction~1]
theorem collapseLeaf_live_nonLeaf {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) {x : U}
    (hne : τ.identities.directType x ≠ d) :
    x ∈ (collapseLeaf τ canon).live t ↔ x ∈ τ.live t := by
  constructor
  · rintro (⟨hx, _⟩ | ⟨p, rfl, z, _, hzd, hpz⟩)
    · exact hx
    · exfalso
      exact hne (canon.slot_type p (leaf_parent_type hleaf hv hzd hpz))
  · intro hx
    exact Or.inl ⟨hx, hne⟩

omit hleaf in
theorem collapseLeaf_live_leaf {τ : Trace (Fin k) U}
    (canon : LeafCanon m τ.identities d c) (t : Nat) {x : U}
    (hd : τ.identities.directType x = d) :
    x ∈ (collapseLeaf τ canon).live t ↔
      ∃ p, x = canon.slot p ∧
        ∃ z ∈ τ.live t, τ.identities.directType z = d ∧ τ.identities.parent z = some p := by
  constructor
  · rintro (⟨_, hne⟩ | h)
    · exact (hne hd).elim
    · exact h
  · intro h
    exact Or.inr h

theorem collapseLeaf_canonical {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) :
    CanonicalLeaf (collapseLeaf τ canon) canon := by
  intro t x hx hd
  obtain ⟨p, rfl, z, _, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hd).mp hx
  exact ⟨p, rfl, canon.slot_parent p (leaf_parent_type hleaf hv hzd hpz)⟩

theorem collapseLeaf_singleSlotCap {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) :
    SingleSlotCap m.toEffectiveCore (collapseLeaf τ canon) d := by
  intro p
  have hsub : EverLiveUnder m.toEffectiveCore (collapseLeaf τ canon) d p ⊆ {canon.slot p} := by
    rintro x ⟨⟨⟨t, hxt⟩, hanc⟩, hpx⟩
    have hxd : τ.identities.directType x = d := hleaf.no_subtypes _ hanc
    obtain ⟨p', rfl, z, _, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
    have hpp' : p' = p := Option.some.inj
      ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans hpx)
    subst hpp'
    exact Set.mem_singleton _
  calc (EverLiveUnder m.toEffectiveCore (collapseLeaf τ canon) d p).encard
      ≤ ({canon.slot p} : Set U).encard := Set.encard_le_encard hsub
    _ = 1 := by simp

theorem collapseLeaf_heads_nonempty_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (p : U) :
    (ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p).Nonempty ↔
      (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty := by
  have hpar_ne : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  constructor
  · rintro ⟨x, ⟨_, hxt, hpx⟩, hanc, _⟩
    have hxd : τ.identities.directType x = d := hleaf.no_subtypes _ hanc
    obtain ⟨p', rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
    have hpp' : p' = p := Option.some.inj
      ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans hpx)
    subst hpp'
    exact ⟨z, ⟨hv.parent_live t z p' hzt hpz, hzt, hpz⟩, hzd ▸ Relation.ReflTransGen.refl, hpar_ne⟩
  · rintro ⟨z, ⟨hpt, hzt, hpz⟩, hanc, _⟩
    have hzd : τ.identities.directType z = d := hleaf.no_subtypes _ hanc
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hzd hpz
    have hpne : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpz
    refine ⟨canon.slot p, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr hpt,
      Or.inr ⟨p, rfl, z, hzt, hzd, hpz⟩, canon.slot_parent p hpc⟩, ?_, hpar_ne⟩
    change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) d
    rw [canon.slot_type p hpc]
    exact Relation.ReflTransGen.refl

theorem collapseLeaf_heads_leaf_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (p : U) :
    ∀ x, x ∈ ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p ↔
      x = canon.slot p ∧ (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty := by
  have hpar_ne : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  intro x
  constructor
  · intro hx
    have hxd : τ.identities.directType x = d := hleaf.no_subtypes _ hx.2.1
    obtain ⟨p', rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hx.1.2.1
    have hpp' : p' = p := Option.some.inj
      ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans hx.1.2.2)
    subst hpp'
    exact ⟨rfl, (collapseLeaf_heads_nonempty_iff hleaf hv canon t p').mp ⟨canon.slot p', hx⟩⟩
  · rintro ⟨rfl, ⟨z, ⟨hpt, hzt, hpz⟩, hanc, _⟩⟩
    have hzd : τ.identities.directType z = d := hleaf.no_subtypes _ hanc
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hzd hpz
    have hpne : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpz
    refine ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr hpt,
      Or.inr ⟨p, rfl, z, hzt, hzd, hpz⟩, canon.slot_parent p hpc⟩, ?_, hpar_ne⟩
    change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) d
    rw [canon.slot_type p hpc]
    exact Relation.ReflTransGen.refl

theorem collapseLeaf_heads_encard_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (p : U) :
    (ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p).encard =
      (ReferenceObservation.heads (Structural.current m τ t) d p).encard := by
  by_cases hne : (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hss := leaf_heads_subsingleton hleaf hv t p
    have h1 : ReferenceObservation.heads (Structural.current m τ t) d p = {z} :=
      Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (hss hx hz))
        (Set.singleton_subset_iff.mpr hz)
    have h2 : ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p =
        {canon.slot p} := by
      ext x
      rw [collapseLeaf_heads_leaf_eq hleaf hv canon t p]
      have hne' : (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty := ⟨z, hz⟩
      simp [hne']
    rw [h1, h2]
    simp
  · have h1 : ReferenceObservation.heads (Structural.current m τ t) d p = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have h2 : ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp
        (fun h => hne ((collapseLeaf_heads_nonempty_iff hleaf hv canon t p).mp h))
    rw [h1, h2]

theorem collapseLeaf_nonLeaf_heads_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) {e : Fin k}
    (hne : ¬ m.toEffectiveCore.Ancestor d e) (p : U) :
    ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) e p =
      ReferenceObservation.heads (Structural.current m τ t) e p := by
  ext x
  simp only [ReferenceObservation.heads, Structural.current, Trace.raw, Trace.ParentAt,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hpt, hxt, hpx⟩, hanc, hpar⟩
    have hxd : τ.identities.directType x ≠ d := fun hd => hne (hd ▸ hanc)
    have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpx
    exact ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt,
      (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt, hpx⟩, hanc, hpar⟩
  · rintro ⟨⟨hpt, hxt, hpx⟩, hanc, hpar⟩
    have hxd : τ.identities.directType x ≠ d := fun hd => hne (hd ▸ hanc)
    have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpx
    exact ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mpr hpt,
      (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr hxt, hpx⟩, hanc, hpar⟩

/-- Per-state bijection between `(τ.raw t).head d` and `((collapseLeaf τ canon).raw t).head d`. -/
theorem collapseLeaf_extent_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) :
    Nonempty
      ({x // x ∈ (τ.raw m.toEffectiveCore t).head d} ≃
       {x // x ∈ ((collapseLeaf τ canon).raw m.toEffectiveCore t).head d}) := by
  classical
  have hpar_ne : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  have hp_of : ∀ x : {x // x ∈ (τ.raw m.toEffectiveCore t).head d},
      ∃ p, τ.identities.parent x.val = some p := fun x => by
    have hne_root : x.val ≠ τ.identities.root := by
      intro hrt
      have hxd : τ.identities.directType x.val = d := hleaf.no_subtypes _ x.property.2
      exact hleaf.not_root (hxd.symm.trans (hrt ▸ hv.identities.root_type))
    exact hv.identities.parent_exists x.val hne_root
  let toFun : {x // x ∈ (τ.raw m.toEffectiveCore t).head d} →
      {x // x ∈ ((collapseLeaf τ canon).raw m.toEffectiveCore t).head d} := fun x =>
    let p := Classical.choose (hp_of x)
    have hp : τ.identities.parent x.val = some p := Classical.choose_spec (hp_of x)
    have hxd : τ.identities.directType x.val = d := hleaf.no_subtypes _ x.property.2
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hxd hp
    ⟨canon.slot p, Or.inr ⟨p, rfl, x.val, x.property.1, hxd, hp⟩,
      by change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) d
         rw [canon.slot_type p hpc]; exact Relation.ReflTransGen.refl⟩
  refine ⟨Equiv.ofBijective toFun ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hval : (toFun x).val = (toFun y).val := congrArg Subtype.val hxy
    have hpx : τ.identities.parent x.val = some (Classical.choose (hp_of x)) :=
      Classical.choose_spec (hp_of x)
    have hpy : τ.identities.parent y.val = some (Classical.choose (hp_of y)) :=
      Classical.choose_spec (hp_of y)
    have hxd : τ.identities.directType x.val = d := hleaf.no_subtypes _ x.property.2
    have hyd : τ.identities.directType y.val = d := hleaf.no_subtypes _ y.property.2
    have hpeq : Classical.choose (hp_of x) = Classical.choose (hp_of y) :=
      canon.slot_inj (leaf_parent_type hleaf hv hxd hpx) (leaf_parent_type hleaf hv hyd hpy) hval
    let p := Classical.choose (hp_of x)
    have hpy' : τ.identities.parent y.val = some p := by rw [hpy, ← hpeq]
    have hxm : x.val ∈ ReferenceObservation.heads (Structural.current m τ t) d p :=
      ⟨⟨hv.parent_live t x.val p x.property.1 hpx, x.property.1, hpx⟩, x.property.2, hpar_ne⟩
    have hym : y.val ∈ ReferenceObservation.heads (Structural.current m τ t) d p :=
      ⟨⟨hv.parent_live t y.val p y.property.1 hpy', y.property.1, hpy'⟩, y.property.2, hpar_ne⟩
    exact Subtype.ext (leaf_heads_subsingleton hleaf hv t p hxm hym)
  · rintro ⟨y, hyt, hanc⟩
    have hyd : τ.identities.directType y = d := hleaf.no_subtypes _ hanc
    obtain ⟨p, rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hyd).mp hyt
    let x : {x // x ∈ (τ.raw m.toEffectiveCore t).head d} :=
      ⟨z, hzt, hzd ▸ Relation.ReflTransGen.refl⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hpx : τ.identities.parent z = some (Classical.choose (hp_of x)) :=
      Classical.choose_spec (hp_of x)
    have hpeq : Classical.choose (hp_of x) = p := Option.some.inj (hpx.symm.trans hpz)
    simp [toFun, hpeq]

/-- Per-state total extent `#d` is preserved identically by `collapseLeaf`. -/
theorem collapseLeaf_extent_encard_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) :
    (((collapseLeaf τ canon).raw m.toEffectiveCore t).head d).encard =
      ((τ.raw m.toEffectiveCore t).head d).encard := by
  obtain ⟨e⟩ := collapseLeaf_extent_equiv hleaf hv canon t
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact (ENat.card_congr e).symm

/-- Monotone shrinkage of `EverLive`: `collapseLeaf` never increases the trace-wide
extent of ANY declaration `e`, so T1 `WithinScope` is preserved automatically. -/
theorem collapseLeaf_everLive_le {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (e : Fin k) :
    (EverLive m.toEffectiveCore (collapseLeaf τ canon) e).encard ≤
      (EverLive m.toEffectiveCore τ e).encard := by
  classical
  have hstep : ∀ x : {x // x ∈ EverLive m.toEffectiveCore (collapseLeaf τ canon) e},
      ∃ z ∈ EverLive m.toEffectiveCore τ e,
        τ.identities.directType z = τ.identities.directType x.val ∧
        (τ.identities.directType x.val ≠ d → z = x.val) ∧
        (τ.identities.directType x.val = d → τ.identities.parent z = τ.identities.parent x.val) := by
    rintro ⟨x, ⟨t, hxt⟩, hanc⟩
    by_cases hxd : τ.identities.directType x = d
    · obtain ⟨p, rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
      have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
        leaf_parent_type hleaf hv hzd hpz
      have hdt : τ.identities.directType (canon.slot p) = d := canon.slot_type p hpc
      refine ⟨z, ⟨⟨t, hzt⟩, hzd.symm ▸ hdt ▸ hanc⟩, hzd.trans hdt.symm,
        fun hne => (hne hdt).elim, fun _ => hpz.trans (canon.slot_parent p hpc).symm⟩
    · refine ⟨x, ⟨⟨t, (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt⟩, hanc⟩,
        rfl, fun _ => rfl, fun hd => (hxd hd).elim⟩
  let f : {x // x ∈ EverLive m.toEffectiveCore (collapseLeaf τ canon) e} →
      {z // z ∈ EverLive m.toEffectiveCore τ e} := fun x =>
    ⟨Classical.choose (hstep x), (Classical.choose_spec (hstep x)).1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : (f x).val = (f y).val := congrArg Subtype.val hxy
    have hx := (Classical.choose_spec (hstep x)).2
    have hy := (Classical.choose_spec (hstep y)).2
    by_cases hxd : τ.identities.directType x.val = d
    · have hyd : τ.identities.directType y.val = d := by
        have := hy.1.symm.trans (congrArg τ.identities.directType hval.symm |>.trans hx.1)
        exact this.trans hxd
      obtain ⟨t₁, hxt₁⟩ := x.property.1
      obtain ⟨t₂, hyt₂⟩ := y.property.1
      obtain ⟨p₁, hx_eq, z₁, _, hz₁d, hpz₁⟩ := (collapseLeaf_live_leaf canon t₁ hxd).mp hxt₁
      obtain ⟨p₂, hy_eq, z₂, _, hz₂d, hpz₂⟩ := (collapseLeaf_live_leaf canon t₂ hyd).mp hyt₂
      have hpar_eq : τ.identities.parent x.val = τ.identities.parent y.val :=
        (hx.2.2 hxd).symm.trans (congrArg τ.identities.parent hval |>.trans (hy.2.2 hyd))
      have hp₁ : τ.identities.parent x.val = some p₁ :=
        hx_eq ▸ canon.slot_parent p₁ (leaf_parent_type hleaf hv hz₁d hpz₁)
      have hp₂ : τ.identities.parent y.val = some p₂ :=
        hy_eq ▸ canon.slot_parent p₂ (leaf_parent_type hleaf hv hz₂d hpz₂)
      have hpeq : p₁ = p₂ := Option.some.inj (hp₁.symm.trans (hpar_eq.trans hp₂))
      exact Subtype.ext (hx_eq.trans (congrArg canon.slot hpeq |>.trans hy_eq.symm))
    · have hyd : τ.identities.directType y.val ≠ d := by
        intro hd
        have := hx.1.symm.trans (congrArg τ.identities.directType hval |>.trans hy.1)
        exact hxd (this.trans hd)
      exact Subtype.ext ((hx.2.1 hxd).symm.trans (hval.trans (hy.2.1 hyd)))
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hf_inj

theorem collapseLeaf_withinScope {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {scopes : Fin k → Option Nat}
    (hs : WithinScope m.toEffectiveCore τ scopes) :
    WithinScope m.toEffectiveCore (collapseLeaf τ canon) scopes :=
  fun e n hen => le_trans (collapseLeaf_everLive_le hleaf hv canon e) (hs e n hen)

/-- Global `everAlive` latch elimination condition: on any `CanonicalLeaf` trace,
`EverLive d` injects into `EverLive c` via `canon.slot`, so `EverLive d ≤ EverLive c`.
Thus whenever `scopes c = some K`, `scopes d = some S`, and `K ≤ S`, T1 scope on `d`
holds automatically without a per-declaration `everAlive` latch on `d`. -/
theorem canonicalLeaf_everLive_le_parent {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (hcan : CanonicalLeaf τ canon) :
    (EverLive m.toEffectiveCore τ d).encard ≤ (EverLive m.toEffectiveCore τ c).encard := by
  have hsub : EverLive m.toEffectiveCore τ d ⊆ canon.slot '' EverLive m.toEffectiveCore τ c := by
    rintro x ⟨⟨t, hxt⟩, hanc⟩
    have hxd : τ.identities.directType x = d := hleaf.no_subtypes _ hanc
    obtain ⟨p, rfl, hp⟩ := hcan t x hxt hxd
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hxd hp
    exact ⟨p, ⟨⟨t, hv.parent_live t (canon.slot p) p hxt hp⟩, hpc⟩, rfl⟩
  calc (EverLive m.toEffectiveCore τ d).encard
      ≤ (canon.slot '' EverLive m.toEffectiveCore τ c).encard := Set.encard_le_encard hsub
    _ ≤ (EverLive m.toEffectiveCore τ c).encard := Set.encard_image_le _ _

theorem canonicalLeaf_drop_leaf_scope_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (hcan : CanonicalLeaf τ canon)
    (scopes : Fin k → Option Nat) {K S : Nat}
    (hK : scopes c = some K) (hS : scopes d = some S) (hKS : K ≤ S) :
    WithinScope m.toEffectiveCore τ scopes ↔
      WithinScope m.toEffectiveCore τ (Function.update scopes d none) := by
  constructor
  · intro hs e n hen
    by_cases hed : e = d
    · subst hed; simp at hen
    · exact hs e n (by simpa [Function.update, hed] using hen)
  · intro hs e n hen
    by_cases hed : e = d
    · rcases hed with rfl
      have hnS : n = S := Option.some.inj (hen.symm.trans hS)
      subst hnS
      have hcd : c ≠ e := fun hcd =>
        hleaf.no_children e e Relation.ReflTransGen.refl (hcd ▸ hleaf.parent_eq)
      have hc_bound : (EverLive m.toEffectiveCore τ c).encard ≤ K :=
        hs c K (by simp [Function.update, hcd, hK])
      exact le_trans (canonicalLeaf_everLive_le_parent hleaf hv canon hcan)
        (le_trans hc_bound (Nat.cast_le.mpr hKS))
    · exact hs e n (by simpa [Function.update, hed] using hen)

private theorem collapseLeaf_contains_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (e : Fin k) (p : U) :
    Nonempty ({x // (τ.raw m.toEffectiveCore t).contains e p x} ≃
      {x // ((collapseLeaf τ canon).raw m.toEffectiveCore t).contains e p x}) := by
  classical
  have hpar_d : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  by_cases hde : m.toEffectiveCore.Ancestor d e ∧ m.family.parent e ≠ none ∧
      (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty
  · obtain ⟨hanc_de, hpar_e, z₀, hz₀⟩ := hde
    have hzd₀ : τ.identities.directType z₀ = d := hleaf.no_subtypes _ hz₀.2.1
    have hpne : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hz₀.1.2.2
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hzd₀ hz₀.1.2.2
    have hss := leaf_heads_subsingleton hleaf hv t p
    have hcanon_in : ((collapseLeaf τ canon).raw m.toEffectiveCore t).contains e p (canon.slot p) := by
      refine ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr hz₀.1.1,
        Or.inr ⟨p, rfl, z₀, hz₀.1.2.1, hzd₀, hz₀.1.2.2⟩, canon.slot_parent p hpc⟩, ?_, hpar_e⟩
      change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) e
      rw [canon.slot_type p hpc]
      exact hanc_de
    have hz₀_in : (τ.raw m.toEffectiveCore t).contains e p z₀ :=
      ⟨hz₀.1, hzd₀ ▸ hanc_de, hpar_e⟩
    let toFun : {x // (τ.raw m.toEffectiveCore t).contains e p x} →
        {x // ((collapseLeaf τ canon).raw m.toEffectiveCore t).contains e p x} := fun x =>
      if hxd : τ.identities.directType x.val = d then ⟨canon.slot p, hcanon_in⟩
      else ⟨x.val, ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr x.property.1.1,
        (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr x.property.1.2.1,
        x.property.1.2.2⟩, x.property.2.1, x.property.2.2⟩⟩
    let invFun : {x // ((collapseLeaf τ canon).raw m.toEffectiveCore t).contains e p x} →
        {x // (τ.raw m.toEffectiveCore t).contains e p x} := fun x =>
      if hxd : τ.identities.directType x.val = d then ⟨z₀, hz₀_in⟩
      else ⟨x.val, ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mp x.property.1.1,
        (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp x.property.1.2.1,
        x.property.1.2.2⟩, x.property.2.1, x.property.2.2⟩⟩
    refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      by_cases hxd : τ.identities.directType x.val = d
      · have hxm : x.val ∈ ReferenceObservation.heads (Structural.current m τ t) d p :=
          ⟨x.property.1, by change m.toEffectiveCore.Ancestor (τ.identities.directType x.val) d; rw [hxd]; exact Relation.ReflTransGen.refl, hpar_d⟩
        have hxz : x.val = z₀ := hss hxm hz₀
        dsimp only [toFun, invFun]
        rw [dite_eq_left_of_eq_true (eq_true hxd), dite_eq_left_of_eq_true (eq_true (canon.slot_type p hpc))]
        exact hxz.symm
      · dsimp only [toFun, invFun]
        rw [dite_eq_right_of_eq_false (eq_false hxd), dite_eq_right_of_eq_false (eq_false hxd)]
    · intro x
      apply Subtype.ext
      by_cases hxd : τ.identities.directType x.val = d
      · obtain ⟨p', hx_eq, z, _, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp x.property.1.2.1
        have hpp' : p' = p := Option.some.inj
          ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans
            (hx_eq ▸ x.property.1.2.2))
        subst hpp'
        dsimp only [toFun, invFun]
        rw [dite_eq_left_of_eq_true (eq_true hxd), dite_eq_left_of_eq_true (eq_true hzd₀)]
        exact hx_eq.symm
      · dsimp only [toFun, invFun]
        rw [dite_eq_right_of_eq_false (eq_false hxd), dite_eq_right_of_eq_false (eq_false hxd)]
  · have heq : ∀ x, (τ.raw m.toEffectiveCore t).contains e p x ↔
        ((collapseLeaf τ canon).raw m.toEffectiveCore t).contains e p x := by
      intro x
      constructor
      · intro hx
        have hxd : τ.identities.directType x ≠ d := by
          intro hd
          have hanc_de : m.toEffectiveCore.Ancestor d e := by rw [← hd]; exact hx.2.1
          have hanc_xd : m.toEffectiveCore.Ancestor (τ.identities.directType x) d := by
            rw [hd]; exact Relation.ReflTransGen.refl
          exact hde ⟨hanc_de, hx.2.2, ⟨x, hx.1, hanc_xd, hpar_d⟩⟩
        have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hx.1.2.2
        exact ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mpr hx.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr hx.1.2.1, hx.1.2.2⟩,
          hx.2.1, hx.2.2⟩
      · intro hx
        have hxd : τ.identities.directType x ≠ d := by
          intro hd
          have hanc_de : m.toEffectiveCore.Ancestor d e := by rw [← hd]; exact hx.2.1
          have hanc_xd : m.toEffectiveCore.Ancestor (τ.identities.directType x) d := by
            rw [hd]; exact Relation.ReflTransGen.refl
          have hxm : x ∈ ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p :=
            ⟨hx.1, hanc_xd, hpar_d⟩
          exact hde ⟨hanc_de, hx.2.2,
            (collapseLeaf_heads_nonempty_iff hleaf hv canon t p).mp ⟨x, hxm⟩⟩
        have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hx.1.2.2
        exact ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hx.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hx.1.2.1, hx.1.2.2⟩,
          hx.2.1, hx.2.2⟩
    exact ⟨Equiv.subtypeEquivRight heq⟩

private theorem collapseLeaf_childObjects_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (e : Fin k) (p : U) :
    Nonempty ({y // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e p y} ≃
      {y // Semantics.Groups.ChildObjects m.family ((collapseLeaf τ canon).raw m.toEffectiveCore t) e p y}) := by
  classical
  have hpar_d : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  by_cases hchild : (∃ a, Semantics.Groups.Ancestor m.family e a ∧
      ∃ c', m.family.parent c' = some a ∧ m.toEffectiveCore.Ancestor d c') ∧
      (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty
  · obtain ⟨⟨a₀, ha₀, c₀, hc₀, hanc_dc₀⟩, z₀, hz₀⟩ := hchild
    have hzd₀ : τ.identities.directType z₀ = d := hleaf.no_subtypes _ hz₀.2.1
    have hpne : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hz₀.1.2.2
    have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
      leaf_parent_type hleaf hv hzd₀ hz₀.1.2.2
    have hss := leaf_heads_subsingleton hleaf hv t p
    have hpar_c₀ : m.family.parent c₀ ≠ none := by rw [hc₀]; exact Option.some_ne_none _
    have hcanon_in : Semantics.Groups.ChildObjects m.family
        ((collapseLeaf τ canon).raw m.toEffectiveCore t) e p (canon.slot p) := by
      refine ⟨a₀, ha₀, c₀, hc₀, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr hz₀.1.1,
        Or.inr ⟨p, rfl, z₀, hz₀.1.2.1, hzd₀, hz₀.1.2.2⟩, canon.slot_parent p hpc⟩, ?_, hpar_c₀⟩
      change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) c₀
      rw [canon.slot_type p hpc]
      exact hanc_dc₀
    have hz₀_in : Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e p z₀ :=
      ⟨a₀, ha₀, c₀, hc₀, hz₀.1, hzd₀ ▸ hanc_dc₀, hpar_c₀⟩
    let toFun : {y // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e p y} →
        {y // Semantics.Groups.ChildObjects m.family ((collapseLeaf τ canon).raw m.toEffectiveCore t) e p y} := fun y =>
      if hyd : τ.identities.directType y.val = d then ⟨canon.slot p, hcanon_in⟩
      else ⟨y.val, by
        obtain ⟨a, ha, c', hc', hyc⟩ := y.property
        exact ⟨a, ha, c', hc', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mpr hyc.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mpr hyc.1.2.1, hyc.1.2.2⟩,
          hyc.2.1, hyc.2.2⟩⟩
    let invFun : {y // Semantics.Groups.ChildObjects m.family ((collapseLeaf τ canon).raw m.toEffectiveCore t) e p y} →
        {y // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e p y} := fun y =>
      if hyd : τ.identities.directType y.val = d then ⟨z₀, hz₀_in⟩
      else ⟨y.val, by
        obtain ⟨a, ha, c', hc', hyc⟩ := y.property
        exact ⟨a, ha, c', hc', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpne).mp hyc.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mp hyc.1.2.1, hyc.1.2.2⟩,
          hyc.2.1, hyc.2.2⟩⟩
    refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
    · intro y
      apply Subtype.ext
      by_cases hyd : τ.identities.directType y.val = d
      · obtain ⟨_, _, _, _, hyc⟩ := y.property
        have hym : y.val ∈ ReferenceObservation.heads (Structural.current m τ t) d p :=
          ⟨hyc.1, by change m.toEffectiveCore.Ancestor (τ.identities.directType y.val) d; rw [hyd]; exact Relation.ReflTransGen.refl, hpar_d⟩
        have hyz : y.val = z₀ := hss hym hz₀
        dsimp only [toFun, invFun]
        rw [dite_eq_left_of_eq_true (eq_true hyd), dite_eq_left_of_eq_true (eq_true (canon.slot_type p hpc))]
        exact hyz.symm
      · dsimp only [toFun, invFun]
        rw [dite_eq_right_of_eq_false (eq_false hyd), dite_eq_right_of_eq_false (eq_false hyd)]
    · intro y
      apply Subtype.ext
      by_cases hyd : τ.identities.directType y.val = d
      · obtain ⟨_, _, _, _, hyc⟩ := y.property
        obtain ⟨p', hy_eq, z, _, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hyd).mp hyc.1.2.1
        have hpp' : p' = p := Option.some.inj
          ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans
            (hy_eq ▸ hyc.1.2.2))
        subst hpp'
        dsimp only [toFun, invFun]
        rw [dite_eq_left_of_eq_true (eq_true hyd), dite_eq_left_of_eq_true (eq_true hzd₀)]
        exact hy_eq.symm
      · dsimp only [toFun, invFun]
        rw [dite_eq_right_of_eq_false (eq_false hyd), dite_eq_right_of_eq_false (eq_false hyd)]
  · have heq : ∀ y, Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e p y ↔
        Semantics.Groups.ChildObjects m.family ((collapseLeaf τ canon).raw m.toEffectiveCore t) e p y := by
      intro y
      constructor
      · rintro ⟨a, ha, c', hc', hyc⟩
        have hyd : τ.identities.directType y ≠ d := by
          intro hd
          have hanc_dc' : m.toEffectiveCore.Ancestor d c' := by rw [← hd]; exact hyc.2.1
          have hanc_yd : m.toEffectiveCore.Ancestor (τ.identities.directType y) d := by
            rw [hd]; exact Relation.ReflTransGen.refl
          exact hchild ⟨⟨a, ha, c', hc', hanc_dc'⟩, ⟨y, hyc.1, hanc_yd, hpar_d⟩⟩
        have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hyc.1.2.2
        exact ⟨a, ha, c', hc', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mpr hyc.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mpr hyc.1.2.1, hyc.1.2.2⟩,
          hyc.2.1, hyc.2.2⟩
      · rintro ⟨a, ha, c', hc', hyc⟩
        have hyd : τ.identities.directType y ≠ d := by
          intro hd
          have hanc_dc' : m.toEffectiveCore.Ancestor d c' := by rw [← hd]; exact hyc.2.1
          have hanc_yd : m.toEffectiveCore.Ancestor (τ.identities.directType y) d := by
            rw [hd]; exact Relation.ReflTransGen.refl
          have hym : y ∈ ReferenceObservation.heads (Structural.current m (collapseLeaf τ canon) t) d p :=
            ⟨hyc.1, hanc_yd, hpar_d⟩
          exact hchild ⟨⟨a, ha, c', hc', hanc_dc'⟩,
            (collapseLeaf_heads_nonempty_iff hleaf hv canon t p).mp ⟨y, hym⟩⟩
        have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hyc.1.2.2
        exact ⟨a, ha, c', hc', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hyc.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mp hyc.1.2.1, hyc.1.2.2⟩,
          hyc.2.1, hyc.2.2⟩
    exact ⟨Equiv.subtypeEquivRight heq⟩

/-- `collapseLeaf` preserves `Structural.Valid` completely (including multiplicities,
inheritance, abstract covers, references, keys, reachability, and `xor`/`or` groups). -/
theorem collapseLeaf_structuralValid {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) :
    Structural.Valid m (collapseLeaf τ canon) := by
  let τ' := collapseLeaf τ canon
  have hroot_ne : τ.identities.directType τ.identities.root ≠ d := by
    rw [hv.identities.root_type]; exact hleaf.not_root.symm
  have hlive_parent : ∀ t x p, x ∈ τ'.live t → τ.identities.parent x = some p → p ∈ τ'.live t := by
    intro t x p hxt hpx
    have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpx
    rw [collapseLeaf_live_nonLeaf hleaf hv canon t hpd]
    by_cases hxd : τ.identities.directType x = d
    · obtain ⟨p', rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
      have hpp' : p' = p := Option.some.inj
        ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans hpx)
      subst hpp'
      exact hv.parent_live t z p' hzt hpz
    · exact hv.parent_live t x p ((collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt) hpx
  have hhead_d_witness : ∀ t x, x ∈ τ'.live t → τ.identities.directType x = d →
      ∃ z ∈ τ.live t, τ.identities.directType z = d := fun t x hxt hxd => by
    obtain ⟨_, _, z, hzt, hzd, _⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
    exact ⟨z, hzt, hzd⟩
  refine ⟨⟨hv.identities.root_type, hv.identities.root_only, hv.identities.concrete,
    hv.identities.root_parent, hv.identities.parent_exists, hv.identities.parent_typed⟩,
    fun t => (collapseLeaf_live_nonLeaf hleaf hv canon t hroot_ne).mpr (hv.root_live t),
    hlive_parent, fun t => ?_⟩
  have hst := hv.states t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. typed
  · constructor
    · intro e p x ⟨⟨hpt, hxt, hpx⟩, hanc, hpar⟩
      have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpx
      have hpt_orig : p ∈ τ.live t := (collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt
      refine ⟨⟨hxt, hanc⟩, ?_⟩
      by_cases hxd : τ.identities.directType x = d
      · obtain ⟨p', rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
        have hpp' : p' = p := Option.some.inj
          ((canon.slot_parent p' (leaf_parent_type hleaf hv hzd hpz)).symm.trans hpx)
        subst hpp'
        have hz_cont : (τ.raw m.toEffectiveCore t).contains e p' z :=
          ⟨⟨hpt_orig, hzt, hpz⟩, hzd.symm ▸ hxd ▸ hanc, hpar⟩
        obtain ⟨_, c', hc', hpc'⟩ := hst.typed.1 e p' z hz_cont
        exact ⟨c', hc', hpt, hpc'.2⟩
      · have hx_cont : (τ.raw m.toEffectiveCore t).contains e p x :=
          ⟨⟨hpt_orig, (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt, hpx⟩, hanc, hpar⟩
        obtain ⟨_, c', hc', hpc'⟩ := hst.typed.1 e p x hx_cont
        exact ⟨c', hc', hpt, hpc'.2⟩
    · intro e x y hlink
      obtain ⟨hx_head, c', hc', hy_head⟩ := hst.typed.2 e x y hlink
      have hxd : τ.identities.directType x ≠ d := by
        intro hd
        have hbas := hleaf.no_outgoing_ref e (hd ▸ hx_head.2)
        simp [hbas, MCS.ReferenceTo.target] at hc'
      have hyd : τ.identities.directType y ≠ d := by
        intro hd
        exact hleaf.no_incoming_ref e c' (hd ▸ hy_head.2) hc'
      exact ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr hx_head.1, hx_head.2⟩,
        c', hc', (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mpr hy_head.1, hy_head.2⟩
  -- 2. root_head
  · intro x
    constructor
    · rintro ⟨hxt, hanc⟩
      by_cases hxd : τ.identities.directType x = d
      · obtain ⟨z, hzt, hzd⟩ := hhead_d_witness t x hxt hxd
        have hzr : z = τ.identities.root := (hst.root_head z).mp ⟨hzt, hzd.symm ▸ hxd ▸ hanc⟩
        exact (hleaf.not_root (hzd.symm.trans (hzr ▸ hv.identities.root_type))).elim
      · exact (hst.root_head x).mp ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt, hanc⟩
    · rintro rfl
      exact ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hroot_ne).mpr (hv.root_live t),
        hv.identities.root_type ▸ Relation.ReflTransGen.refl⟩
  -- 3. root_separate
  · intro e he ⟨_, hanc⟩
    exact hst.root_separate e he ⟨hv.root_live t, hanc⟩
  -- 4. inherits
  · intro e a hsup x ⟨hxt, hanc⟩
    exact ⟨hxt, hanc.tail hsup⟩
  -- 5. abstracts
  · intro a habs
    constructor
    · intro x ⟨hxt, hanc⟩
      by_cases hxd : τ.identities.directType x = d
      · obtain ⟨z, hzt, hzd⟩ := hhead_d_witness t x hxt hxd
        obtain ⟨c', hc', _, hzc'⟩ := (hst.abstracts a habs).1 z ⟨hzt, hzd.symm ▸ hxd ▸ hanc⟩
        exact ⟨c', hc', hxt, hxd.symm ▸ hzd ▸ hzc'⟩
      · obtain ⟨c', hc', _, hxc'⟩ := (hst.abstracts a habs).1 x
          ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt, hanc⟩
        exact ⟨c', hc', hxt, hxc'⟩
    · intro c₁ c₂ hc₁ hc₂ hne x ⟨⟨hxt, hx₁⟩, ⟨_, hx₂⟩⟩
      by_cases hxd : τ.identities.directType x = d
      · obtain ⟨z, hzt, hzd⟩ := hhead_d_witness t x hxt hxd
        exact (hst.abstracts a habs).2 c₁ c₂ hc₁ hc₂ hne z
          ⟨⟨hzt, hzd.symm ▸ hxd ▸ hx₁⟩, ⟨hzt, hzd.symm ▸ hxd ▸ hx₂⟩⟩
      · have hxt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt
        exact (hst.abstracts a habs).2 c₁ c₂ hc₁ hc₂ hne x ⟨⟨hxt0, hx₁⟩, ⟨hxt0, hx₂⟩⟩
  -- 6. parents
  · intro e c' hpar x ⟨hxt, hanc⟩
    have hne_root : x ≠ τ.identities.root := by
      intro hrt
      subst hrt
      exact hst.root_separate e (fun hed => by
        rw [hed] at hpar hanc
        obtain ⟨p, hp, _⟩ := hst.parents m.family.root c' hpar τ.identities.root ⟨hv.root_live t, hanc⟩
        exact Option.some_ne_none p (hp.1.2.2.symm.trans hv.identities.root_parent))
        ⟨hv.root_live t, hanc⟩
    obtain ⟨p, hp⟩ := hv.identities.parent_exists x hne_root
    have hpar_ne : m.family.parent e ≠ none := by rw [hpar]; exact Option.some_ne_none _
    refine ⟨p, ⟨⟨hlive_parent t x p hxt hp, hxt, hp⟩, hanc, hpar_ne⟩, ?_⟩
    intro q hq
    exact Option.some.inj (hq.1.2.2.symm.trans hp)
  -- 7. references
  · intro e c' href x ⟨hxt, hanc⟩
    have hxd : τ.identities.directType x ≠ d := by
      intro hd
      have hbas := hleaf.no_outgoing_ref e (hd ▸ hanc)
      simp [hbas, MCS.ReferenceTo.target] at href
    exact hst.references e c' href x ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt, hanc⟩
  -- 8. coherent
  · exact hst.coherent
  -- 9. keys
  · intro e o hown hkind p y x z hcx hlx hcz hlz
    have hno_d : ∀ u, InheritedReference.deref m.family (τ'.raw m.toEffectiveCore t) e u y →
        τ.identities.directType u ≠ d := by
      intro u hu hd
      obtain ⟨o', hown', hu', _⟩ := hu
      have hbas := hleaf.no_outgoing_ref o' ((hd ▸ hu'.2).trans hown'.ancestor)
      exact hown'.has_reference hbas
    have hxd : τ.identities.directType x ≠ d := hno_d x hlx
    have hzd : τ.identities.directType z ≠ d := hno_d z hlz
    have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hcx.1.2.2
    have hcx0 : (τ.raw m.toEffectiveCore t).contains e p x :=
      ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hcx.1.1,
        (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hcx.1.2.1, hcx.1.2.2⟩,
        hcx.2.1, hcx.2.2⟩
    have hcz0 : (τ.raw m.toEffectiveCore t).contains e p z :=
      ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hcz.1.1,
        (collapseLeaf_live_nonLeaf hleaf hv canon t hzd).mp hcz.1.2.1, hcz.1.2.2⟩,
        hcz.2.1, hcz.2.2⟩
    have hlx0 : InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) e x y := by
      obtain ⟨o', hown', hx', hlink⟩ := hlx
      exact ⟨o', hown', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hx'.1, hx'.2⟩, hlink⟩
    have hlz0 : InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) e z y := by
      obtain ⟨o', hown', hz', hlink⟩ := hlz
      exact ⟨o', hown', ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hzd).mp hz'.1, hz'.2⟩, hlink⟩
    exact hst.keys e o hown hkind p y x z hcx0 hlx0 hcz0 hlz0
  -- 10. multiplicities
  · intro e c' hpar p ⟨hpt, hanc⟩
    have hpd : τ.identities.directType p ≠ d := by
      intro hd
      exact hleaf.no_children e c' (hd ▸ hanc) hpar
    have hp0 : p ∈ (τ.raw m.toEffectiveCore t).head c' :=
      ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt, hanc⟩
    obtain ⟨eqv⟩ := collapseLeaf_contains_equiv hleaf hv canon t e p
    exact (DPGraph.Predicates.inRange_iff _ eqv).mp (hst.multiplicities e c' hpar p hp0)
  -- 11. groups
  · intro e hconc ⟨p, hpt, hanc⟩
    by_cases hpd : τ.identities.directType p = d
    · obtain ⟨z, hzt, hzd⟩ := hhead_d_witness t p hpt hpd
      have hz_head : z ∈ (τ.raw m.toEffectiveCore t).head e := ⟨hzt, hzd.symm ▸ hpd ▸ hanc⟩
      have hemp1 : ∀ y, ¬ Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e z y := by
        rintro y ⟨a, ha, c', hc', hyc⟩
        obtain ⟨a', hpa', hanc_z⟩ := hv.identities.parent_typed y z hyc.1.2.2
        rw [hzd] at hanc_z
        exact hleaf.no_children (τ.identities.directType y) a' hanc_z hpa'
      have hemp2 : ∀ y, ¬ Semantics.Groups.ChildObjects m.family (τ'.raw m.toEffectiveCore t) e p y := by
        rintro y ⟨a, ha, c', hc', hyc⟩
        obtain ⟨a', hpa', hanc_p⟩ := hv.identities.parent_typed y p hyc.1.2.2
        rw [hpd] at hanc_p
        exact hleaf.no_children (τ.identities.directType y) a' hanc_p hpa'
      let eqv : {y // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) e z y} ≃
          {y // Semantics.Groups.ChildObjects m.family (τ'.raw m.toEffectiveCore t) e p y} :=
        { toFun := fun y => (hemp1 y.val y.property).elim
          invFun := fun y => (hemp2 y.val y.property).elim
          left_inv := fun y => (hemp1 y.val y.property).elim
          right_inv := fun y => (hemp2 y.val y.property).elim }
      exact (DPGraph.Predicates.inRange_iff _ eqv).mp (hst.groups e hconc ⟨z, hz_head⟩)
    · have hp0 : p ∈ (τ.raw m.toEffectiveCore t).head e :=
        ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt, hanc⟩
      obtain ⟨eqv⟩ := collapseLeaf_childObjects_equiv hleaf hv canon t e p
      exact (DPGraph.Predicates.inRange_iff _ eqv).mp (hst.groups e hconc ⟨p, hp0⟩)
  -- 12. disjoint
  · intro e₁ e₂ x ⟨hxt, hx₁⟩ ⟨_, hx₂⟩
    by_cases hxd : τ.identities.directType x = d
    · obtain ⟨z, hzt, hzd⟩ := hhead_d_witness t x hxt hxd
      exact hst.disjoint e₁ e₂ z ⟨hzt, hzd.symm ▸ hxd ▸ hx₁⟩ ⟨hzt, hzd.symm ▸ hxd ▸ hx₂⟩
    · have hxt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt
      exact hst.disjoint e₁ e₂ x ⟨hxt0, hx₁⟩ ⟨hxt0, hx₂⟩
  -- 13. reachable
  · intro x hxt
    have hreach_nonLeaf : ∀ u, u ∈ τ.live t → τ.identities.directType u ≠ d →
        (τ'.raw m.toEffectiveCore t).Reaches u := by
      intro u hut hud
      have hr : (τ.raw m.toEffectiveCore t).Reaches u := hst.reachable u hut
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b w _ hbw ih =>
        obtain ⟨e, he⟩ := hbw
        have hbd : τ.identities.directType b ≠ d := parent_directType_ne_leaf hleaf hv he.1.2.2
        have hrb : (τ'.raw m.toEffectiveCore t).Reaches b := ih he.1.1 hbd
        refine hrb.tail ⟨e, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hbd).mpr he.1.1,
          (collapseLeaf_live_nonLeaf hleaf hv canon t hud).mpr he.1.2.1, he.1.2.2⟩,
          he.2.1, he.2.2⟩
    by_cases hxd : τ.identities.directType x = d
    · obtain ⟨p, rfl, z, hzt, hzd, hpz⟩ := (collapseLeaf_live_leaf canon t hxd).mp hxt
      have hpd : τ.identities.directType p ≠ d := parent_directType_ne_leaf hleaf hv hpz
      have hpc : m.toEffectiveCore.Ancestor (τ.identities.directType p) c :=
        leaf_parent_type hleaf hv hzd hpz
      have hpt : p ∈ τ.live t := hv.parent_live t z p hzt hpz
      have hpar_ne : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
      refine (hreach_nonLeaf p hpt hpd).tail ⟨d, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mpr hpt,
        hxt, canon.slot_parent p hpc⟩, ?_, hpar_ne⟩
      change m.toEffectiveCore.Ancestor (τ.identities.directType (canon.slot p)) d
      rw [canon.slot_type p hpc]
      exact Relation.ReflTransGen.refl
    · exact hreach_nonLeaf x ((collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt) hxd

private theorem collapseLeaf_inheritedDeref_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (e : Fin k) (x y : U) :
    InheritedReference.deref m.family ((collapseLeaf τ canon).raw m.toEffectiveCore t) e x y ↔
      InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) e x y := by
  constructor
  · rintro ⟨o, hown, hx, hlink⟩
    have hxd : τ.identities.directType x ≠ d := by
      intro hd
      exact hown.has_reference (hleaf.no_outgoing_ref o ((hd ▸ hx.2).trans hown.ancestor))
    exact ⟨o, hown, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hx.1, hx.2⟩, hlink⟩
  · rintro ⟨o, hown, hx, hlink⟩
    have hxd : τ.identities.directType x ≠ d := by
      intro hd
      exact hown.has_reference (hleaf.no_outgoing_ref o ((hd ▸ hx.2).trans hown.ancestor))
    exact ⟨o, hown, ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr hx.1, hx.2⟩, hlink⟩

private theorem inheritedDeref_target_ne_leaf {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    {t : Nat} {e : Fin k} {x y : U}
    (hl : InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) e x y) :
    τ.identities.directType y ≠ d := by
  intro hyd
  obtain ⟨o, _, _, hlink⟩ := hl
  obtain ⟨_, c', hc', hy⟩ := (hv.states t).typed.2 o x y hlink
  exact hleaf.no_incoming_ref o c' (hyd ▸ hy.2) hc'

/-- `collapseLeaf` preserves `Modifiers.Holds` across every declaration (including
`initial`, `final`, `finalref`, and `finaltarget`). -/
theorem collapseLeaf_modifiersHolds {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {declared : Fin k → Set Modifiers.Modifier}
    (hmod : Modifiers.Holds m τ declared) :
    Modifiers.Holds m (collapseLeaf τ canon) declared := by
  let τ' := collapseLeaf τ canon
  have hpar_d : m.family.parent d ≠ none := by rw [hleaf.parent_eq]; exact Option.some_ne_none _
  have hcur_deref : ∀ t e x y,
      (Structural.current m τ' t).deref e x y ↔ (Structural.current m τ t).deref e x y :=
    fun t e x y => collapseLeaf_inheritedDeref_iff hleaf hv canon t e x y
  intro e
  refine ⟨?_, ?_, ?_, ?_⟩
  -- initial
  · intro hinit t p ⟨c', hc', hpt, hanc⟩ hstarts
    have hpd : τ.identities.directType p ≠ d := by
      intro hd; exact hleaf.no_children e c' (hd ▸ hanc) hc'
    have hp_orig : p ∈ Modifiers.parents m τ e t :=
      ⟨c', hc', (collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt, hanc⟩
    have hstarts_orig : τ.Starts t p := by
      refine ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hstarts.1, ?_⟩
      rcases hstarts.2 with rfl | ⟨j, rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl, fun hj => hnot ((collapseLeaf_live_nonLeaf hleaf hv canon j hpd).mpr hj)⟩
    obtain ⟨x, hx⟩ := (hmod e).1 hinit t p hp_orig hstarts_orig
    obtain ⟨eqv⟩ := collapseLeaf_contains_equiv hleaf hv canon t e p
    exact ⟨(eqv ⟨x, hx⟩).val, (eqv ⟨x, hx⟩).property⟩
  -- final
  · intro hfin
    refine ⟨fun p => (Modifiers.stable_iff_adjacent _ _).mpr fun t hpt hpt1 => ?_,
            fun x hanc => (Modifiers.stable_iff_adjacent _ _).mpr fun t hxt hxt1 => ?_⟩
    · by_cases hpd : τ.identities.directType p = d
      · ext x
        constructor <;> intro hx <;>
          exact (parent_directType_ne_leaf hleaf hv hx.1.2.2 hpd).elim
      · have hpt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt
        have hpt10 := (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hpd).mp hpt1
        have heq_orig := (Modifiers.stable_iff_adjacent _ _).mp (((hmod e).2.1 hfin).1 p) t hpt0 hpt10
        ext x
        by_cases hxd : τ.identities.directType x = d
        · by_cases hde : m.toEffectiveCore.Ancestor d e ∧ m.family.parent e ≠ none
          · have hiff_t : x ∈ ReferenceObservation.heads (Structural.current m τ' t) e p ↔
                x ∈ ReferenceObservation.heads (Structural.current m τ' t) d p := by
              constructor
              · intro hx; exact ⟨hx.1, hxd ▸ Relation.ReflTransGen.refl, hpar_d⟩
              · intro hx; exact ⟨hx.1, hxd ▸ hde.1, hde.2⟩
            have hiff_t1 : x ∈ ReferenceObservation.heads (Structural.current m τ' (t + 1)) e p ↔
                x ∈ ReferenceObservation.heads (Structural.current m τ' (t + 1)) d p := by
              constructor
              · intro hx; exact ⟨hx.1, hxd ▸ Relation.ReflTransGen.refl, hpar_d⟩
              · intro hx; exact ⟨hx.1, hxd ▸ hde.1, hde.2⟩
            rw [hiff_t, hiff_t1, collapseLeaf_heads_leaf_eq hleaf hv canon t p,
              collapseLeaf_heads_leaf_eq hleaf hv canon (t + 1) p]
            apply and_congr_right
            intro _
            constructor
            · rintro ⟨z, hz⟩
              have hze : z ∈ ReferenceObservation.heads (Structural.current m τ t) e p :=
                ⟨hz.1, (hleaf.no_subtypes _ hz.2.1) ▸ hde.1, hde.2⟩
              have hze1 : z ∈ ReferenceObservation.heads (Structural.current m τ (t + 1)) e p :=
                heq_orig ▸ hze
              exact ⟨z, hze1.1, hz.2.1, hpar_d⟩
            · rintro ⟨z, hz⟩
              have hze1 : z ∈ ReferenceObservation.heads (Structural.current m τ (t + 1)) e p :=
                ⟨hz.1, (hleaf.no_subtypes _ hz.2.1) ▸ hde.1, hde.2⟩
              have hze : z ∈ ReferenceObservation.heads (Structural.current m τ t) e p :=
                heq_orig.symm ▸ hze1
              exact ⟨z, hze.1, hz.2.1, hpar_d⟩
          · constructor <;> intro hx <;> exact (hde ⟨hxd ▸ hx.2.1, hx.2.2⟩).elim
        · have hiff_t : x ∈ ReferenceObservation.heads (Structural.current m τ' t) e p ↔
              x ∈ ReferenceObservation.heads (Structural.current m τ t) e p := by
            constructor
            · intro hx; exact ⟨⟨hpt0, (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hx.1.2.1,
                hx.1.2.2⟩, hx.2.1, hx.2.2⟩
            · intro hx; exact ⟨⟨hpt, (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr hx.1.2.1,
                hx.1.2.2⟩, hx.2.1, hx.2.2⟩
          have hiff_t1 : x ∈ ReferenceObservation.heads (Structural.current m τ' (t + 1)) e p ↔
              x ∈ ReferenceObservation.heads (Structural.current m τ (t + 1)) e p := by
            constructor
            · intro hx; exact ⟨⟨hpt10, (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hxd).mp hx.1.2.1,
                hx.1.2.2⟩, hx.2.1, hx.2.2⟩
            · intro hx; exact ⟨⟨hpt1, (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hxd).mpr hx.1.2.1,
                hx.1.2.2⟩, hx.2.1, hx.2.2⟩
          rw [hiff_t, hiff_t1, heq_orig]
    · by_cases hxd : τ.identities.directType x = d
      · ext y
        simp only [Set.mem_ofPred_eq]
        change (Structural.current m τ' t).deref e x y ↔ (Structural.current m τ' (t + 1)).deref e x y
        rw [hcur_deref t, hcur_deref (t + 1)]
        constructor <;> rintro ⟨o, hown, hx', _⟩ <;>
          exact (hown.has_reference (hleaf.no_outgoing_ref o ((hxd ▸ hx'.2).trans hown.ancestor))).elim
      · have hxt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt
        have hxt10 := (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hxd).mp hxt1
        have heq_orig := (Modifiers.stable_iff_adjacent _ _).mp (((hmod e).2.1 hfin).2 x hanc) t hxt0 hxt10
        ext y
        simp only [Set.mem_ofPred_eq]
        change (Structural.current m τ' t).deref e x y ↔ (Structural.current m τ' (t + 1)).deref e x y
        rw [hcur_deref t, hcur_deref (t + 1)]
        exact Set.ext_iff.mp heq_orig y
  -- finalref
  · intro hfr x hanc
    rw [Modifiers.stable_iff_adjacent]
    intro t hxt hxt1
    by_cases hxd : τ.identities.directType x = d
    · ext y
      simp only [Set.mem_ofPred_eq]
      change (Structural.current m τ' t).deref e x y ↔ (Structural.current m τ' (t + 1)).deref e x y
      rw [hcur_deref t, hcur_deref (t + 1)]
      constructor <;> rintro ⟨o, hown, hx', _⟩ <;>
        exact (hown.has_reference (hleaf.no_outgoing_ref o ((hxd ▸ hx'.2).trans hown.ancestor))).elim
    · have hxt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mp hxt
      have hxt10 := (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hxd).mp hxt1
      have heq_orig := (Modifiers.stable_iff_adjacent _ _).mp ((hmod e).2.2.1 hfr x hanc) t hxt0 hxt10
      ext y
      simp only [Set.mem_ofPred_eq]
      change (Structural.current m τ' t).deref e x y ↔ (Structural.current m τ' (t + 1)).deref e x y
      rw [hcur_deref t, hcur_deref (t + 1)]
      exact Set.ext_iff.mp heq_orig y
  -- finaltarget
  · intro hft p
    rw [Modifiers.stable_iff_adjacent]
    intro t hpt hpt1
    by_cases hpd : τ.identities.directType p = d
    · ext y
      constructor <;> rintro ⟨x, hx, _⟩ <;>
        exact (parent_directType_ne_leaf hleaf hv hx.1.2.2 hpd).elim
    · have hpt0 := (collapseLeaf_live_nonLeaf hleaf hv canon t hpd).mp hpt
      have hpt10 := (collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hpd).mp hpt1
      have heq_orig := (Modifiers.stable_iff_adjacent _ _).mp ((hmod e).2.2.2 hft p) t hpt0 hpt10
      have htarg : ∀ j, p ∈ τ.live j →
          ReferenceObservation.targets (Structural.current m τ' j) e p =
          ReferenceObservation.targets (Structural.current m τ j) e p := fun j hpj => by
        ext y
        constructor
        · rintro ⟨x, hx, hderef⟩
          have hd0 : (Structural.current m τ j).deref e x y := (hcur_deref j e x y).mp hderef
          have ⟨o, hown, hx0, _⟩ := hd0
          have hxd : τ.identities.directType x ≠ d := fun hd =>
            hown.has_reference (hleaf.no_outgoing_ref o ((hd ▸ hx0.2).trans hown.ancestor))
          exact ⟨x, ⟨⟨hpj, (collapseLeaf_live_nonLeaf hleaf hv canon j hxd).mp hx.1.2.1, hx.1.2.2⟩,
            hx.2.1, hx.2.2⟩, hd0⟩
        · rintro ⟨x, hx, hderef⟩
          have ⟨o, hown, hx0, _⟩ := hderef
          have hxd : τ.identities.directType x ≠ d := fun hd =>
            hown.has_reference (hleaf.no_outgoing_ref o ((hd ▸ hx0.2).trans hown.ancestor))
          exact ⟨x, ⟨⟨(collapseLeaf_live_nonLeaf hleaf hv canon j hpd).mpr hpj,
            (collapseLeaf_live_nonLeaf hleaf hv canon j hxd).mpr hx.1.2.1, hx.1.2.2⟩,
            hx.2.1, hx.2.2⟩, (hcur_deref j e x y).mpr hderef⟩
      rw [htarg t hpt0, htarg (t + 1) hpt10, heq_orig]

/-! ### Formula-preservation / bisimulation for identity-unobservable leaves -/

-- [impl->req~behavioral-k-induction~1]
/-- An environment carries no `d`-identities (neither `this` nor any bound set). -/
def LeafUnobservableEnv {k : Nat} {U : Type u} (ids : Identities (Fin k) U) (d : Fin k)
    {n : Nat} (ρ : Environment U n) : Prop :=
  ids.directType ρ.this ≠ d ∧ ∀ (i : Fin n) x, x ∈ ρ.lookup i → ids.directType x ≠ d

/-- Predicate stating that every atom of a formula satisfies `PA` and every quantifier
or `letSet` domain satisfies `PD`. -/
noncomputable def FormulaAll {A D : Nat → Type} (PA : ∀ {n}, A n → Prop) (PD : ∀ {n}, D n → Prop) {n : Nat} :
    Formula A D n → Prop
  | .truth => True
  | .atom a => PA a
  | .not a => FormulaAll PA PD a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b
  | .strongUntil a b | .weakUntil a b | .since a b | .triggered a b =>
      FormulaAll PA PD a ∧ FormulaAll PA PD b
  | .ite cnd a b => FormulaAll PA PD cnd ∧ FormulaAll PA PD a ∧ FormulaAll PA PD b
  | .next a | .eventually a | .always a | .previous a | .weakPrevious a
  | .once a | .historically a | .initially a | .finally a =>
      FormulaAll PA PD a
  | .quant _ dom a | .letSet dom a => PD dom ∧ FormulaAll PA PD a

/-- Predicate-indexed leaf unobservability: on every `d`-free environment, atoms in `PA`
agree across `O₁` and `O₂`, and domains in `PD` agree and never yield `d`-identities. -/
structure LeafUnobservableObsOn {A D : Nat → Type} {k : Nat} {U : Type u}
    (PA : ∀ {n}, A n → Prop) (PD : ∀ {n}, D n → Prop)
    (ids : Identities (Fin k) U) (d : Fin k)
    (O₁ O₂ : PartialObservation A D U) : Prop where
  atom_eq : ∀ {n} (a : A n), PA a → ∀ (ρ : Environment U n) (t : Nat),
    LeafUnobservableEnv ids d ρ → O₁.atom a ρ t = O₂.atom a ρ t
  domain_eq : ∀ {n} (dom : D n), PD dom → ∀ (ρ : Environment U n) (t : Nat),
    LeafUnobservableEnv ids d ρ → O₁.domain dom ρ t = O₂.domain dom ρ t
  domain_no_leaf : ∀ {n} (dom : D n), PD dom → ∀ (ρ : Environment U n) (t : Nat) (S : Set U),
    LeafUnobservableEnv ids d ρ → O₁.domain dom ρ t = some S →
    ∀ x ∈ S, ids.directType x ≠ d

/-- Total-language leaf unobservability (`PA = True`, `PD = True`). For concrete
syntactic Clafer observations (`Observation.sets` and `PartialObservation.primitives`),
see the syntactic predicates `LeafUnobservableSetFormula` / `LeafUnobservablePrimFormula`
and `LeafUnobservableObsOn` bridges below. -/
abbrev LeafUnobservableObs {A D : Nat → Type} {k : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (d : Fin k)
    (O₁ O₂ : PartialObservation A D U) : Prop :=
  LeafUnobservableObsOn (fun {_} _ => True) (fun {_} _ => True) ids d O₁ O₂

/-- A constraint's attachment contexts are `d`-leaf-unobservable when they agree across
the collapse and never attach directly to a `d`-identity. -/
def LeafUnobservableContext {k : Nat} {U : Type u} (ids : Identities (Fin k) U) (d : Fin k)
    (ctx₁ ctx₂ : Nat → Set U) : Prop :=
  (∀ t, ctx₁ t = ctx₂ t) ∧ ∀ t x, x ∈ ctx₁ t → ids.directType x ≠ d

omit hleaf in
private theorem formulaAll_trivial {A D : Nat → Type} {n : Nat} (a : Formula A D n) :
    FormulaAll (fun {_} _ => True) (fun {_} _ => True) a := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih | next _ ih | eventually _ ih | always _ ih
  | previous _ ih | weakPrevious _ ih | once _ ih | historically _ ih
  | initially _ ih | «finally» _ ih => exact ih
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb
  | strongUntil _ _ iha ihb | weakUntil _ _ iha ihb | since _ _ iha ihb | triggered _ _ iha ihb =>
    exact ⟨iha, ihb⟩
  | ite _ _ _ ihc iha ihb => exact ⟨ihc, iha, ihb⟩
  | quant _ _ _ ih | letSet _ _ ih => exact ⟨trivial, ih⟩

omit hleaf in
private theorem leafUnobservableEnv_push {ids : Identities (Fin k) U} {n : Nat}
    {ρ : Environment U n} {S : Set U}
    (hρ : LeafUnobservableEnv ids d ρ) (hS : ∀ x ∈ S, ids.directType x ≠ d) :
    LeafUnobservableEnv ids d (ρ.push S) := by
  refine ⟨hρ.1, fun i x hx => ?_⟩
  cases i using Fin.cases with
  | zero => exact hS x (by simpa [Environment.push_zero] using hx)
  | succ j => exact hρ.2 j x (by simpa [Environment.push_succ] using hx)

private theorem collapseLeaf_parentPresent_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (x : U) (t : Nat) :
    (collapseLeaf τ canon).ParentPresent x t ↔ τ.ParentPresent x t := by
  simp only [Trace.ParentPresent, collapseLeaf]
  constructor
  · rintro (rfl | ⟨p, hp, hpt⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, (collapseLeaf_live_nonLeaf hleaf hv canon t
        (parent_directType_ne_leaf hleaf hv hp)).mp hpt⟩
  · rintro (rfl | ⟨p, hp, hpt⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, (collapseLeaf_live_nonLeaf hleaf hv canon t
        (parent_directType_ne_leaf hleaf hv hp)).mpr hpt⟩

private theorem collapseLeaf_starts_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {x : U} (hx : τ.identities.directType x ≠ d) (t : Nat) :
    (collapseLeaf τ canon).Starts t x ↔ τ.Starts t x := by
  cases t with
  | zero => simp [collapseLeaf_live_nonLeaf hleaf hv canon 0 hx]
  | succ t =>
    simp [collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hx,
      collapseLeaf_live_nonLeaf hleaf hv canon t hx]

private theorem collapseLeaf_ends_iff {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {x : U} (hx : τ.identities.directType x ≠ d) (t : Nat) :
    (collapseLeaf τ canon).Ends t x ↔ τ.Ends t x := by
  simp [Trace.Ends, collapseLeaf_live_nonLeaf hleaf hv canon t hx,
    collapseLeaf_live_nonLeaf hleaf hv canon (t + 1) hx]

private theorem collapseLeaf_parentPresent_fun {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (x : U) :
    (collapseLeaf τ canon).ParentPresent x = τ.ParentPresent x := by
  funext j; exact propext (collapseLeaf_parentPresent_iff hleaf hv canon x j)

-- [proof->req~behavioral-k-induction~1]
/-- Predicate-indexed formula bisimulation under `collapseLeaf`: strict `Defined`,
`raw`, signed `denote`, and `Satisfies` are invariant (`↔`) for every formula in
`FormulaAll PA PD` under any `LeafUnobservableObsOn PA PD` observation. -/
theorem collapseLeaf_defined_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObsOn PA PD τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (ha : FormulaAll PA PD a)
    (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
    a.Defined (collapseLeaf τ canon) O₂ ρ t ↔ a.Defined τ O₁ ρ t := by
  induction a generalizing t with
  | truth => rfl
  | atom a =>
    simp only [Formula.Defined, hobs.atom_eq a ha ρ t hρ]
  | not a ih => exact ih ha ρ t hρ
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    exact and_congr (iha ha.1 ρ t hρ) (ihb ha.2 ρ t hρ)
  | ite cnd a b ihc iha ihb =>
    exact and_congr (ihc ha.1 ρ t hρ) (and_congr (iha ha.2.1 ρ t hρ) (ihb ha.2.2 ρ t hρ))
  | next a ih =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact imp_congr_right fun _ => ih ha ρ (t + 1) hρ
  | eventually a ih | always a ih =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ih ha ρ j hρ
  | strongUntil a b iha ihb | weakUntil a b iha ihb =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ =>
      and_congr (iha ha.1 ρ j hρ) (ihb ha.2 ρ j hρ)
  | previous a ih | weakPrevious a ih =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    apply Lifetime.weakPrevious_congr
    cases t with
    | zero => trivial
    | succ t => exact fun _ => ih ha ρ t hρ
  | once a ih | historically a ih =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.historically_congr fun j _ _ => ih ha ρ j hρ
  | since a b iha ihb | triggered a b iha ihb =>
    simp only [Formula.Defined, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.historically_congr fun j _ _ => and_congr (iha ha.1 ρ j hρ) (ihb ha.2 ρ j hρ)
  | initially a ih =>
    simp only [Formula.Defined, collapseLeaf_starts_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun _ => ih ha ρ t hρ
  | «finally» a ih =>
    simp only [Formula.Defined, collapseLeaf_ends_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun _ => ih ha ρ t hρ
  | quant q dom a ih =>
    simp only [Formula.Defined, ← hobs.domain_eq dom ha.1 ρ t hρ]
    refine exists_congr fun S => and_congr_right fun hS => forall_congr' fun x =>
      imp_congr_right fun hx => ih ha.2 (ρ.push {x}) t
        (leafUnobservableEnv_push hρ fun y hy =>
          Set.mem_singleton_iff.mp hy ▸ hobs.domain_no_leaf dom ha.1 ρ t S hρ hS x hx)
  | letSet dom a ih =>
    simp only [Formula.Defined, ← hobs.domain_eq dom ha.1 ρ t hρ]
    refine exists_congr fun S => and_congr_right fun hS =>
      ih ha.2 (ρ.push S) t (leafUnobservableEnv_push hρ (hobs.domain_no_leaf dom ha.1 ρ t S hρ hS))

theorem collapseLeaf_raw_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObsOn PA PD τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (ha : FormulaAll PA PD a)
    (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) (hdef : a.Defined τ O₁ ρ t) :
    a.raw (collapseLeaf τ canon) O₂.canonical ρ t ↔ a.raw τ O₁.canonical ρ t := by
  induction a generalizing t with
  | truth => rfl
  | atom a =>
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete,
      hobs.atom_eq a ha ρ t hρ]
  | not a ih => exact not_congr (ih ha ρ t hρ hdef)
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    simp only [Formula.raw, iha ha.1 ρ t hρ hdef.1, ihb ha.2 ρ t hρ hdef.2]
  | ite cnd a b ihc iha ihb =>
    simp only [Formula.raw, ihc ha.1 ρ t hρ hdef.1, iha ha.2.1 ρ t hρ hdef.2.1,
      ihb ha.2.2 ρ t hρ hdef.2.2]
  | next a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.next_congr fun hp => ih ha ρ (t + 1) hρ (hdef hp)
  | eventually a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.eventually_congr fun j hj hp => ih ha ρ j hρ (hdef j hj hp)
  | always a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.always_congr fun j hj hp => ih ha ρ j hρ (hdef j hj hp)
  | strongUntil a b iha ihb =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.until_congr (fun j hj hp => iha ha.1 ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ha.2 ρ j hρ (hdef j hj hp).2)
  | weakUntil a b iha ihb =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.weakUntil_congr (fun j hj hp => iha ha.1 ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ha.2 ρ j hρ (hdef j hj hp).2)
  | previous a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    apply Lifetime.previous_congr
    cases t with | zero => trivial | succ t => exact fun hp => ih ha ρ t hρ (hdef hp)
  | weakPrevious a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    apply Lifetime.weakPrevious_congr
    cases t with | zero => trivial | succ t => exact fun hp => ih ha ρ t hρ (hdef hp)
  | once a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.once_congr fun j hj hp => ih ha ρ j hρ (hdef j hj hp)
  | historically a ih =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.historically_congr fun j hj hp => ih ha ρ j hρ (hdef j hj hp)
  | since a b iha ihb =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.since_congr (fun j hj hp => iha ha.1 ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ha.2 ρ j hρ (hdef j hj hp).2)
  | triggered a b iha ihb =>
    simp only [Formula.raw, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.triggered_congr (fun j hj hp => iha ha.1 ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ha.2 ρ j hρ (hdef j hj hp).2)
  | initially a ih =>
    simp only [Formula.raw, collapseLeaf_starts_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun hs => ih ha ρ t hρ (hdef hs)
  | «finally» a ih =>
    simp only [Formula.raw, collapseLeaf_ends_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun he => ih ha ρ t hρ (hdef he)
  | quant q dom a ih =>
    obtain ⟨S, hS, hbodies⟩ := hdef
    have hS2 : O₂.domain dom ρ t = some S := (hobs.domain_eq dom ha.1 ρ t hρ).symm.trans hS
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    exact q.congr S fun x hx => ih ha.2 (ρ.push {x}) t
      (leafUnobservableEnv_push hρ fun y hy =>
        Set.mem_singleton_iff.mp hy ▸ hobs.domain_no_leaf dom ha.1 ρ t S hρ hS x hx) (hbodies x hx)
  | letSet dom a ih =>
    obtain ⟨S, hS, hbody⟩ := hdef
    have hS2 : O₂.domain dom ρ t = some S := (hobs.domain_eq dom ha.1 ρ t hρ).symm.trans hS
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    exact ih ha.2 (ρ.push S) t (leafUnobservableEnv_push hρ (hobs.domain_no_leaf dom ha.1 ρ t S hρ hS)) hbody

theorem collapseLeaf_denote_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObsOn PA PD τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (ha : FormulaAll PA PD a)
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) (hdef : a.Defined τ O₁ ρ t) :
    a.denote (collapseLeaf τ canon) O₂.canonical s ρ t ↔ a.denote τ O₁.canonical s ρ t := by
  induction a generalizing s t with
  | truth => rfl
  | atom a =>
    simp only [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
      hobs.atom_eq a ha ρ t hρ]
  | not a ih => exact ih ha (!s) ρ t hρ hdef
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    cases s <;> simp only [Formula.denote, Bool.false_eq_true, ite_true, ite_false,
      iha ha.1 true ρ t hρ hdef.1, iha ha.1 false ρ t hρ hdef.1,
      ihb ha.2 true ρ t hρ hdef.2, ihb ha.2 false ρ t hρ hdef.2]
  | ite cnd a b ihc iha ihb =>
    cases s <;> simp only [Formula.denote, Bool.false_eq_true, ite_true, ite_false,
      ihc ha.1 true ρ t hρ hdef.1, ihc ha.1 false ρ t hρ hdef.1,
      iha ha.2.1 true ρ t hρ hdef.2.1, iha ha.2.1 false ρ t hρ hdef.2.1,
      ihb ha.2.2 true ρ t hρ hdef.2.2, ihb ha.2.2 false ρ t hρ hdef.2.2]
  | next a ih =>
    simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this]
    exact Lifetime.next_congr fun hp => ih ha s ρ (t + 1) hρ (hdef hp)
  | eventually a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.always_congr fun j hj hp => ih ha false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.eventually_congr fun j hj hp => ih ha true ρ j hρ (hdef j hj hp)
  | always a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.eventually_congr fun j hj hp => ih ha false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.always_congr fun j hj hp => ih ha true ρ j hρ (hdef j hj hp)
  | strongUntil a b iha ihb =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.weakUntil_congr (fun j hj hp => ihb ha.2 false ρ j hρ (hdef j hj hp).2)
        (fun j hj hp => and_congr (iha ha.1 false ρ j hρ (hdef j hj hp).1)
          (ihb ha.2 false ρ j hρ (hdef j hj hp).2))
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.until_congr (fun j hj hp => iha ha.1 true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 true ρ j hρ (hdef j hj hp).2)
  | weakUntil a b iha ihb =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.until_congr (fun j hj hp => ihb ha.2 false ρ j hρ (hdef j hj hp).2)
        (fun j hj hp => and_congr (iha ha.1 false ρ j hρ (hdef j hj hp).1)
          (ihb ha.2 false ρ j hρ (hdef j hj hp).2))
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.weakUntil_congr (fun j hj hp => iha ha.1 true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 true ρ j hρ (hdef j hj hp).2)
  | previous a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      apply Lifetime.weakPrevious_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih ha false ρ t hρ (hdef hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      apply Lifetime.previous_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih ha true ρ t hρ (hdef hp)
  | weakPrevious a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      apply Lifetime.previous_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih ha false ρ t hρ (hdef hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      apply Lifetime.weakPrevious_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih ha true ρ t hρ (hdef hp)
  | once a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.historically_congr fun j hj hp => ih ha false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.once_congr fun j hj hp => ih ha true ρ j hρ (hdef j hj hp)
  | historically a ih =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.once_congr fun j hj hp => ih ha false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.historically_congr fun j hj hp => ih ha true ρ j hρ (hdef j hj hp)
  | since a b iha ihb =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.triggered_congr (fun j hj hp => iha ha.1 false ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 false ρ j hρ (hdef j hj hp).2)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.since_congr (fun j hj hp => iha ha.1 true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 true ρ j hρ (hdef j hj hp).2)
  | triggered a b iha ihb =>
    cases s
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.since_congr (fun j hj hp => iha ha.1 false ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 false ρ j hρ (hdef j hj hp).2)
    · simp only [Formula.denote, collapseLeaf_parentPresent_fun hleaf hv canon ρ.this, ↓reduceIte]
      exact Lifetime.triggered_congr (fun j hj hp => iha ha.1 true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb ha.2 true ρ j hρ (hdef j hj hp).2)
  | initially a ih =>
    simp only [Formula.denote, collapseLeaf_starts_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun hs => ih ha s ρ t hρ (hdef hs)
  | «finally» a ih =>
    simp only [Formula.denote, collapseLeaf_ends_iff hleaf hv canon hρ.1 t]
    exact imp_congr_right fun he => ih ha s ρ t hρ (hdef he)
  | quant q dom a ih =>
    obtain ⟨S, hS, hbodies⟩ := hdef
    have hS2 : O₂.domain dom ρ t = some S := (hobs.domain_eq dom ha.1 ρ t hρ).symm.trans hS
    have hdom1 : O₁.canonical.domain dom ρ t = S := by
      simp [PartialObservation.canonical, PartialObservation.complete, hS]
    have hdom2 : O₂.canonical.domain dom ρ t = S := by
      simp [PartialObservation.canonical, PartialObservation.complete, hS2]
    have hno := hobs.domain_no_leaf dom ha.1 ρ t S hρ hS
    have hsigned (s' : Bool) (x : U) (hx : x ∈ S) :=
      ih ha.2 s' (ρ.push {x}) t (leafUnobservableEnv_push hρ fun y hy => Set.mem_singleton_iff.mp hy ▸ hno x hx)
        (hbodies x hx)
    have hpairs (s' : Bool) (x : U) :
        (x ∈ S ∧ a.denote (collapseLeaf τ canon) O₂.canonical s' (ρ.push {x}) t) ↔
        (x ∈ S ∧ a.denote τ O₁.canonical s' (ρ.push {x}) t) := and_congr_right (hsigned s' x)
    have hraw (q' : Quantifier) := q'.congr S fun x hx =>
      collapseLeaf_raw_iff_on hleaf hv canon hobs a ha.2 (ρ.push {x}) t
        (leafUnobservableEnv_push hρ fun y hy => Set.mem_singleton_iff.mp hy ▸ hno x hx) (hbodies x hx)
    cases q <;> cases s <;>
      simp (config := {contextual := true}) only [Formula.denote, hdom1, hdom2,
        Bool.false_eq_true, ite_true, ite_false, hsigned, hpairs, polarity, hraw]
  | letSet dom a ih =>
    obtain ⟨S, hS, hbody⟩ := hdef
    have hS2 : O₂.domain dom ρ t = some S := (hobs.domain_eq dom ha.1 ρ t hρ).symm.trans hS
    simp only [Formula.denote, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    exact ih ha.2 s (ρ.push S) t (leafUnobservableEnv_push hρ (hobs.domain_no_leaf dom ha.1 ρ t S hρ hS)) hbody

theorem collapseLeaf_satisfies_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObsOn PA PD τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (ha : FormulaAll PA PD a)
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) :
    a.Satisfies (collapseLeaf τ canon) O₂ s ρ t ↔ a.Satisfies τ O₁ s ρ t := by
  constructor
  · rintro ⟨hdef2, hden2⟩
    have hdef1 := (collapseLeaf_defined_iff_on hleaf hv canon hobs a ha ρ t hρ).mp hdef2
    exact ⟨hdef1, (collapseLeaf_denote_iff_on hleaf hv canon hobs a ha s ρ t hρ hdef1).mp hden2⟩
  · rintro ⟨hdef1, hden1⟩
    exact ⟨(collapseLeaf_defined_iff_on hleaf hv canon hobs a ha ρ t hρ).mpr hdef1,
      (collapseLeaf_denote_iff_on hleaf hv canon hobs a ha s ρ t hρ hdef1).mpr hden1⟩

theorem collapseLeaf_constraint_holds_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObsOn PA PD τ.identities d O₁ O₂)
    (cs : Properties.Constraint (Fin k) A D U) (hbody : FormulaAll PA PD cs.body)
    (hctx : LeafUnobservableContext τ.identities d (cs.contexts τ) (cs.contexts (collapseLeaf τ canon))) :
    cs.Holds (collapseLeaf τ canon) O₂ ↔ cs.Holds τ O₁ := by
  constructor
  · intro h2 t x hx hlive
    have hne : τ.identities.directType x ≠ d := hctx.2 t x hx
    have hρ : LeafUnobservableEnv τ.identities d (.closed x) :=
      ⟨hne, fun i => Fin.elim0 i⟩
    have hsat := h2 t x (hctx.1 t ▸ hx) ((collapseLeaf_live_nonLeaf hleaf hv canon t hne).mpr hlive)
    exact (collapseLeaf_satisfies_iff_on hleaf hv canon hobs cs.body hbody true (.closed x) t hρ).mp hsat
  · intro h1 t x hx hlive
    have hx1 : x ∈ cs.contexts τ t := (hctx.1 t).symm ▸ hx
    have hne : τ.identities.directType x ≠ d := hctx.2 t x hx1
    have hρ : LeafUnobservableEnv τ.identities d (.closed x) :=
      ⟨hne, fun i => Fin.elim0 i⟩
    have hsat := h1 t x hx1 ((collapseLeaf_live_nonLeaf hleaf hv canon t hne).mp hlive)
    exact (collapseLeaf_satisfies_iff_on hleaf hv canon hobs cs.body hbody true (.closed x) t hρ).mpr hsat

/-- Specialization of `collapseLeaf_defined_iff_on` to total `LeafUnobservableObs`. -/
theorem collapseLeaf_defined_iff {A D : Nat → Type} {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObs τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) :
    a.Defined (collapseLeaf τ canon) O₂ ρ t ↔ a.Defined τ O₁ ρ t :=
  collapseLeaf_defined_iff_on hleaf hv canon hobs a (formulaAll_trivial a) ρ t hρ

theorem collapseLeaf_denote_iff {A D : Nat → Type} {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObs τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) (hdef : a.Defined τ O₁ ρ t) :
    a.denote (collapseLeaf τ canon) O₂.canonical s ρ t ↔ a.denote τ O₁.canonical s ρ t :=
  collapseLeaf_denote_iff_on hleaf hv canon hobs a (formulaAll_trivial a) s ρ t hρ hdef

theorem collapseLeaf_satisfies_iff {A D : Nat → Type} {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObs τ.identities d O₁ O₂)
    {n : Nat} (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) :
    a.Satisfies (collapseLeaf τ canon) O₂ s ρ t ↔ a.Satisfies τ O₁ s ρ t :=
  collapseLeaf_satisfies_iff_on hleaf hv canon hobs a (formulaAll_trivial a) s ρ t hρ

theorem collapseLeaf_constraint_holds_iff {A D : Nat → Type} {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {O₁ O₂ : PartialObservation A D U}
    (hobs : LeafUnobservableObs τ.identities d O₁ O₂)
    (cs : Properties.Constraint (Fin k) A D U)
    (hctx : LeafUnobservableContext τ.identities d (cs.contexts τ) (cs.contexts (collapseLeaf τ canon))) :
    cs.Holds (collapseLeaf τ canon) O₂ ↔ cs.Holds τ O₁ :=
  collapseLeaf_constraint_holds_iff_on hleaf hv canon hobs cs (formulaAll_trivial cs.body) hctx

/-- Theorem 3 (Identity-unobservable single-leaf quotient, predicate-indexed form):
restricting to 1 canonical slot per parent (`SingleSlotCap` / `CanonicalLeaf`) while
retaining the global T1 `WithinScope` check on `d` is ALWAYS sound (exact `Asserts`
and `Possible` equivalence) for formulas in `FormulaAll PA PD` under any
`LeafUnobservableObsOn PA PD` observation — even when `K > S`!
(When `K ≤ S`, `canonicalLeaf_drop_leaf_scope_iff` additionally drops the global
`WithinScope` check on `d`.) -/
theorem leaf_quotient_asserts_and_possible_iff_on {A D : Nat → Type}
    {PA : ∀ {n}, A n → Prop} {PD : ∀ {n}, D n → Prop}
    (ids : Identities (Fin k) U) (canon : LeafCanon m ids d c)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : Trace (Fin k) U → PartialObservation A D U)
    (constraints : Set (Properties.Constraint (Fin k) A D U))
    (hobs : ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
      LeafUnobservableObsOn PA PD τ.identities d (obs τ)
        (obs (collapseLeaf τ (hids ▸ canon))))
    (hcs_form : ∀ cs ∈ constraints, FormulaAll PA PD cs.body)
    (hcs_ctx : ∀ cs ∈ constraints, ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
      LeafUnobservableContext τ.identities d (cs.contexts τ)
        (cs.contexts (collapseLeaf τ (hids ▸ canon)))) :
    let adm : Set (Trace (Fin k) U) :=
      {τ | τ.identities = ids ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
    let admCap : Set (Trace (Fin k) U) :=
      {τ | τ ∈ adm ∧ SingleSlotCap m.toEffectiveCore τ d ∧
        ∃ h : τ.identities = ids, CanonicalLeaf τ (h ▸ canon)}
    let mdl : Properties.Model (Fin k) A D U := ⟨adm, obs, constraints⟩
    let mdlCap : Properties.Model (Fin k) A D U := ⟨admCap, obs, constraints⟩
    (∀ a : Properties.Constraint (Fin k) A D U,
      FormulaAll PA PD a.body →
      (∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d (a.contexts τ)
          (a.contexts (collapseLeaf τ (hids ▸ canon)))) →
      (mdl.Asserts a ↔ mdlCap.Asserts a)) ∧
    (∀ sc : Set (Properties.Constraint (Fin k) A D U),
      (∀ cs ∈ sc, FormulaAll PA PD cs.body) →
      (∀ cs ∈ sc, ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d (cs.contexts τ)
          (cs.contexts (collapseLeaf τ (hids ▸ canon)))) →
      (mdl.Possible sc ↔ mdlCap.Possible sc)) := by
  intro adm admCap mdl mdlCap
  have hcollapse : ∀ τ, mdl.Satisfies τ →
      ∃ h : τ.identities = ids,
        let τ' := collapseLeaf τ (h ▸ canon)
        mdlCap.Satisfies τ' := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hsat⟩
    refine ⟨hids, ?_⟩
    cases hids
    have hvalid' := collapseLeaf_structuralValid hleaf hv canon
    have hmod' := collapseLeaf_modifiersHolds hleaf hv canon hmod
    have hsc' := collapseLeaf_withinScope hleaf hv canon hsc
    have hcap' := collapseLeaf_singleSlotCap hleaf hv canon
    have hcan' := collapseLeaf_canonical hleaf hv canon
    refine ⟨⟨⟨rfl, hvalid', hmod', hsc'⟩, hcap', rfl, hcan'⟩, fun cs hmem => ?_⟩
    exact (collapseLeaf_constraint_holds_iff_on hleaf hv canon (hobs τ rfl hv) cs
      (hcs_form cs hmem) (hcs_ctx cs hmem τ rfl hv)).mpr (hsat cs hmem)
  constructor
  · intro a ha_form ha_ctx
    constructor
    · intro hall τ hcap
      exact hall τ ⟨hcap.1.1, hcap.2⟩
    · intro hall τ hsat
      obtain ⟨hids, hsat'⟩ := hcollapse τ hsat
      cases hids
      have hv := hsat.1.2.1
      have ha' := hall (collapseLeaf τ canon) hsat'
      exact (collapseLeaf_constraint_holds_iff_on hleaf hv canon (hobs τ rfl hv) a
        ha_form (ha_ctx τ rfl hv)).mp ha'
  · intro sc hsc_form hsc_ctx
    constructor
    · rintro ⟨τ, hsat, hsc_holds⟩
      obtain ⟨hids, hsat'⟩ := hcollapse τ hsat
      cases hids
      have hv := hsat.1.2.1
      refine ⟨collapseLeaf τ canon, hsat', fun cs hmem => ?_⟩
      exact (collapseLeaf_constraint_holds_iff_on hleaf hv canon (hobs τ rfl hv) cs
        (hsc_form cs hmem) (hsc_ctx cs hmem τ rfl hv)).mpr (hsc_holds cs hmem)
    · rintro ⟨τ, hcap, hsc_holds⟩
      exact ⟨τ, ⟨hcap.1.1, hcap.2⟩, hsc_holds⟩

/-- Abstract `LeafUnobservableObs` specialization of Theorem 3. -/
theorem leaf_quotient_asserts_and_possible_iff {A D : Nat → Type}
    (ids : Identities (Fin k) U) (canon : LeafCanon m ids d c)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : Trace (Fin k) U → PartialObservation A D U)
    (constraints : Set (Properties.Constraint (Fin k) A D U))
    (hobs : ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
      LeafUnobservableObs τ.identities d (obs τ)
        (obs (collapseLeaf τ (hids ▸ canon))))
    (hcs : ∀ cs ∈ constraints, ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
      LeafUnobservableContext τ.identities d (cs.contexts τ)
        (cs.contexts (collapseLeaf τ (hids ▸ canon)))) :
    let adm : Set (Trace (Fin k) U) :=
      {τ | τ.identities = ids ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
    let admCap : Set (Trace (Fin k) U) :=
      {τ | τ ∈ adm ∧ SingleSlotCap m.toEffectiveCore τ d ∧
        ∃ h : τ.identities = ids, CanonicalLeaf τ (h ▸ canon)}
    let mdl : Properties.Model (Fin k) A D U := ⟨adm, obs, constraints⟩
    let mdlCap : Properties.Model (Fin k) A D U := ⟨admCap, obs, constraints⟩
    (∀ a : Properties.Constraint (Fin k) A D U,
      (∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d (a.contexts τ)
          (a.contexts (collapseLeaf τ (hids ▸ canon)))) →
      (mdl.Asserts a ↔ mdlCap.Asserts a)) ∧
    (∀ sc : Set (Properties.Constraint (Fin k) A D U),
      (∀ cs ∈ sc, ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d (cs.contexts τ)
          (cs.contexts (collapseLeaf τ (hids ▸ canon)))) →
      (mdl.Possible sc ↔ mdlCap.Possible sc)) := by
  obtain ⟨hA, hP⟩ := leaf_quotient_asserts_and_possible_iff_on hleaf ids canon declared scopes obs
    constraints hobs (fun cs _ => formulaAll_trivial cs.body) hcs
  exact ⟨fun a ha => hA a (formulaAll_trivial a.body) ha,
    fun sc hsc => hP sc (fun cs _ => formulaAll_trivial cs.body) hsc⟩

/-! ### Syntactic bridges connecting Theorem 3 to `Observation.sets` and `PartialObservation.primitives` -/

omit hleaf in
-- [impl->req~behavioral-k-induction~1]
/-- Syntactic set expressions guaranteed to evaluate identically and yield no
`d`-identities under `collapseLeaf` on any `d`-free environment. -/
inductive LeafFreeSetExpr {k : Nat} (m : Structural.Core k) (d : Fin k) :
    {n : Nat} → SetExpr (Fin k) n → Prop
  | empty : LeafFreeSetExpr m d .empty
  | this : LeafFreeSetExpr m d .this
  | root : LeafFreeSetExpr m d .root
  | var (v : Fin n) : LeafFreeSetExpr m d (.var v)
  | extent {e : Fin k} : ¬ m.toEffectiveCore.Ancestor d e → LeafFreeSetExpr m d (.extent e)
  | union {a b : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d b → LeafFreeSetExpr m d (.union a b)
  | inter {a b : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d b → LeafFreeSetExpr m d (.inter a b)
  | diff {a b : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d b → LeafFreeSetExpr m d (.diff a b)
  | step_parent {a : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d (.step .parent a)
  | step_child {e : Fin k} {a : SetExpr (Fin k) n} :
      ¬ m.toEffectiveCore.Ancestor d e → LeafFreeSetExpr m d a →
      LeafFreeSetExpr m d (.step (.child e) a)
  | step_deref {e : Fin k} {a : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d (.step (.deref e) a)
  | thisStep_parent : LeafFreeSetExpr m d (.thisStep .parent)
  | thisStep_child {e : Fin k} :
      ¬ m.toEffectiveCore.Ancestor d e → LeafFreeSetExpr m d (.thisStep (.child e))
  | thisStep_deref (e : Fin k) : LeafFreeSetExpr m d (.thisStep (.deref e))

omit hleaf in
/-- Syntactic set expressions whose presence (`Nonempty`) and cardinality (`finiteCard`)
are preserved by `collapseLeaf`: any `LeafFreeSetExpr`, global extent `e` (including `d`),
or child navigation `a.e` / `this.e` (including `p.d`, `this.d`, `Vehicle.phase.d`) from a
`LeafFreeSetExpr`. -/
inductive LeafCountableSetExpr {k : Nat} (m : Structural.Core k) (d : Fin k) :
    {n : Nat} → SetExpr (Fin k) n → Prop
  | leafFree {a : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafCountableSetExpr m d a
  | extent (e : Fin k) : LeafCountableSetExpr m d (.extent e)
  | step_child (e : Fin k) {a : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafCountableSetExpr m d (.step (.child e) a)
  | thisStep_child (e : Fin k) : LeafCountableSetExpr m d (.thisStep (.child e))

omit hleaf in
/-- Syntactic `SetAtom` fragment that does not observe `d`-identities: allows presence
(`some p.d`, `no p.d` via `¬ some p.d`, `some d`, `no d`) on `LeafCountableSetExpr`, while
restricting set equality and inclusion (`=`, `⊆`) to `LeafFreeSetExpr`. -/
inductive LeafUnobservableSetAtom {k : Nat} (m : Structural.Core k) (d : Fin k) :
    {n : Nat} → SetAtom (Fin k) n → Prop
  | inhabited {a : SetExpr (Fin k) n} :
      LeafCountableSetExpr m d a → LeafUnobservableSetAtom m d (.inhabited a)
  | equal {a b : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d b → LeafUnobservableSetAtom m d (.equal a b)
  | subset {a b : SetExpr (Fin k) n} :
      LeafFreeSetExpr m d a → LeafFreeSetExpr m d b → LeafUnobservableSetAtom m d (.subset a b)

omit hleaf in
/-- Syntactic `Observation.sets` formula fragment free of `d`-identity observations
(no `d`-identity equality/subset, no quantifying over or `let`-binding `d`). -/
abbrev LeafUnobservableSetFormula {k : Nat} (m : Structural.Core k) (d : Fin k)
    {n : Nat} (f : Formula (SetAtom (Fin k)) (SetExpr (Fin k)) n) : Prop :=
  FormulaAll (LeafUnobservableSetAtom m d) (LeafFreeSetExpr m d) f

mutual
  /-- Syntactic `CollectionExpr` fragment evaluating identically and `d`-free under `collapseLeaf`. -/
  inductive LeafFreeCollectionExpr {k : Nat} (m : Structural.Core k) (d : Fin k) :
      {n : Nat} → CollectionExpr (Fin k) n → Prop
    | set {a : SetExpr (Fin k) n} :
        LeafFreeSetExpr m d a → LeafFreeCollectionExpr m d (.set a)
    | literal (i : Int) : LeafFreeCollectionExpr m d (.literal i)
    | integer {a : IntegerExpr (Fin k) n} :
        LeafUnobservableIntExpr m d a → LeafFreeCollectionExpr m d (.integer a)
    | extreme (op : Aggregate.Extreme) {a : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d (.extreme op a)
    | union {a b : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d b →
        LeafFreeCollectionExpr m d (.union a b)
    | inter {a b : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d b →
        LeafFreeCollectionExpr m d (.inter a b)
    | diff {a b : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d b →
        LeafFreeCollectionExpr m d (.diff a b)

  /-- Syntactic `IntegerExpr` fragment invariant under `collapseLeaf`: allows literals,
  `coerce`/`extract` on `LeafFreeCollectionExpr`, `#(...)` (`cardinality`) on any
  `LeafFreeCollectionExpr` OR any `LeafCountableSetExpr` (including `#(p.d)` and `#d`),
  arithmetic, negation, and `sum`/`product` folds over `LeafFreeCollectionList`. -/
  inductive LeafUnobservableIntExpr {k : Nat} (m : Structural.Core k) (d : Fin k) :
      {n : Nat} → IntegerExpr (Fin k) n → Prop
    | literal (i : Int) : LeafUnobservableIntExpr m d (.literal i)
    | coerce {a : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafUnobservableIntExpr m d (.coerce a)
    | extract {a : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafUnobservableIntExpr m d (.extract a)
    | cardinality_free {a : CollectionExpr (Fin k) n} :
        LeafFreeCollectionExpr m d a → LeafUnobservableIntExpr m d (.cardinality a)
    | cardinality_countable {e : SetExpr (Fin k) n} :
        LeafCountableSetExpr m d e → LeafUnobservableIntExpr m d (.cardinality (.set e))
    | binary (op : Arithmetic.Binary) {a b : IntegerExpr (Fin k) n} :
        LeafUnobservableIntExpr m d a → LeafUnobservableIntExpr m d b →
        LeafUnobservableIntExpr m d (.binary op a b)
    | negate {a : IntegerExpr (Fin k) n} :
        LeafUnobservableIntExpr m d a → LeafUnobservableIntExpr m d (.negate a)
    | fold (op : Aggregate.Fold) {doms : CollectionList (Fin k) n}
        {body : IntegerExpr (Fin k) (n + 1)} :
        LeafFreeCollectionList m d doms → LeafUnobservableIntExpr m d body →
        LeafUnobservableIntExpr m d (.fold op doms body)

  /-- Syntactic `CollectionList` fragment whose operands are all `LeafFreeCollectionExpr`. -/
  inductive LeafFreeCollectionList {k : Nat} (m : Structural.Core k) (d : Fin k) :
      {n : Nat} → CollectionList (Fin k) n → Prop
    | nil : LeafFreeCollectionList m d .nil
    | cons {head : CollectionExpr (Fin k) n} {tail : CollectionList (Fin k) n} :
        LeafFreeCollectionExpr m d head → LeafFreeCollectionList m d tail →
        LeafFreeCollectionList m d (.cons head tail)
end

omit hleaf in
/-- Syntactic `PrimitiveExpression.Atom` fragment that does not observe `d`-identities:
permits presence (`some p.d`, `no p.d`, `some d`, `no d`) and integer/cardinality
comparisons (`#(p.d)`, `#d`, arithmetic, folds), while forbidding `d`-identity equality
and subset comparisons. -/
inductive LeafUnobservablePrimAtom {k : Nat} (m : Structural.Core k) (d : Fin k) :
    {n : Nat} → PrimitiveExpression.Atom (Fin k) n → Prop
  | inhabited_countable {e : SetExpr (Fin k) n} :
      LeafCountableSetExpr m d e → LeafUnobservablePrimAtom m d (.inhabited (.set e))
  | inhabited_free {a : CollectionExpr (Fin k) n} :
      LeafFreeCollectionExpr m d a → LeafUnobservablePrimAtom m d (.inhabited a)
  | equal {a b : CollectionExpr (Fin k) n} :
      LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d b →
      LeafUnobservablePrimAtom m d (.equal a b)
  | subset {a b : CollectionExpr (Fin k) n} :
      LeafFreeCollectionExpr m d a → LeafFreeCollectionExpr m d b →
      LeafUnobservablePrimAtom m d (.subset a b)
  | integerEqual {a b : IntegerExpr (Fin k) n} :
      LeafUnobservableIntExpr m d a → LeafUnobservableIntExpr m d b →
      LeafUnobservablePrimAtom m d (.integerEqual a b)
  | less {a b : IntegerExpr (Fin k) n} :
      LeafUnobservableIntExpr m d a → LeafUnobservableIntExpr m d b →
      LeafUnobservablePrimAtom m d (.less a b)

omit hleaf in
/-- Syntactic `PartialObservation.primitives` formula fragment free of `d`-identity
observations (allows `some p.d`, `no p.d`, `#(p.d)`, `#d`, and arithmetic over them,
while forbidding `d`-identity equality/subset and quantifying over or `let`-binding `d`). -/
abbrev LeafUnobservablePrimFormula {k : Nat} (m : Structural.Core k) (d : Fin k)
    {n : Nat} (f : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) n) : Prop :=
  FormulaAll (LeafUnobservablePrimAtom m d) (LeafFreeCollectionExpr m d) f

-- [proof->req~behavioral-k-induction~1]
theorem collapseLeaf_leafFreeSetExpr_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {n : Nat} {a : SetExpr (Fin k) n}
    (ha : LeafFreeSetExpr m d a) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) :
    Structural.eval m (collapseLeaf τ canon) a ρ t = Structural.eval m τ a ρ t ∧
    ∀ x ∈ Structural.eval m τ a ρ t, τ.identities.directType x ≠ d := by
  let τ' := collapseLeaf τ canon
  have hv' := collapseLeaf_structuralValid hleaf hv canon
  have hstep_parent : ∀ (A : Set U),
      Step.image m.toEffectiveCore (Structural.observed m τ') t .parent A =
        Step.image m.toEffectiveCore (Structural.observed m τ) t .parent A ∧
      ∀ p ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t .parent A,
        τ.identities.directType p ≠ d := by
    intro A
    refine ⟨?_, fun p ⟨_, _, hp, _⟩ => parent_directType_ne_leaf hleaf hv hp⟩
    ext p
    simp only [Step.image, Step.relation, Structural.observed, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxA, hp, hpt⟩
      exact ⟨x, hxA, hp, (collapseLeaf_live_nonLeaf hleaf hv canon t
        (parent_directType_ne_leaf hleaf hv hp)).mp hpt⟩
    · rintro ⟨x, hxA, hp, hpt⟩
      exact ⟨x, hxA, hp, (collapseLeaf_live_nonLeaf hleaf hv canon t
        (parent_directType_ne_leaf hleaf hv hp)).mpr hpt⟩
  have hstep_child : ∀ {e : Fin k} (_ : ¬ m.toEffectiveCore.Ancestor d e) (A : Set U),
      Step.image m.toEffectiveCore (Structural.observed m τ') t (.child e) A =
        Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e) A ∧
      ∀ x ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e) A,
        τ.identities.directType x ≠ d := by
    intro e hne A
    refine ⟨?_, fun x ⟨_, _, hcont⟩ hd => hne (hd ▸ hcont.2.1)⟩
    ext x
    simp only [Step.image, Step.relation, Structural.observed_contains, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hpA, hcont⟩
      have hmem : x ∈ ReferenceObservation.heads (Structural.current m τ' t) e p := hcont
      rw [collapseLeaf_nonLeaf_heads_eq hleaf hv canon t hne p] at hmem
      exact ⟨p, hpA, hmem⟩
    · rintro ⟨p, hpA, hcont⟩
      have hmem : x ∈ ReferenceObservation.heads (Structural.current m τ t) e p := hcont
      rw [← collapseLeaf_nonLeaf_heads_eq hleaf hv canon t hne p] at hmem
      exact ⟨p, hpA, hmem⟩
  have hstep_deref : ∀ (e : Fin k) (A : Set U),
      Step.image m.toEffectiveCore (Structural.observed m τ') t (.deref e) A =
        Step.image m.toEffectiveCore (Structural.observed m τ) t (.deref e) A ∧
      ∀ y ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.deref e) A,
        τ.identities.directType y ≠ d := by
    intro e A
    refine ⟨?_, ?_⟩
    · ext y
      dsimp only [τ']
      simp only [Step.image, Set.mem_ofPred_eq,
        Structural.observed_deref m (collapseLeaf τ canon) hv' t e,
        Structural.observed_deref m τ hv t e,
        collapseLeaf_inheritedDeref_iff hleaf hv canon t e]
    · rintro y ⟨x, _, hrel⟩
      exact inheritedDeref_target_ne_leaf hleaf hv ((Structural.observed_deref m τ hv t e x y).mp hrel)
  induction ha with
  | empty => exact ⟨rfl, fun _ h => h.elim⟩
  | this =>
    refine ⟨?_, fun x hx => hx.1.symm ▸ hρ.1⟩
    ext x
    simp only [Structural.eval, SetExpr.eval, Structural.observed, Set.mem_ofPred_eq]
    exact and_congr_right fun hx => hx ▸ collapseLeaf_live_nonLeaf hleaf hv canon t hρ.1
  | root =>
    refine ⟨rfl, fun x hx => ?_⟩
    rw [show Structural.eval m τ .root ρ t = {τ.identities.root} from rfl, Set.mem_singleton_iff] at hx
    rw [hx, hv.identities.root_type]
    exact hleaf.not_root.symm
  | var v => exact ⟨rfl, fun x hx => hρ.2 v x hx⟩
  | extent hne =>
    refine ⟨?_, fun x hx hd => hne (hd ▸ hx.2)⟩
    ext x
    simp only [Structural.eval, SetExpr.eval, Trace.raw, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxt, hanc⟩ => ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t
        (fun hd => hne (hd ▸ hanc))).mp hxt, hanc⟩,
      fun ⟨hxt, hanc⟩ => ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t
        (fun hd => hne (hd ▸ hanc))).mpr hxt, hanc⟩⟩
  | union _ _ iha ihb =>
    refine ⟨?_, fun x hx => hx.elim (iha.2 x) (ihb.2 x)⟩
    change Structural.eval m τ' _ ρ t ∪ Structural.eval m τ' _ ρ t =
      Structural.eval m τ _ ρ t ∪ Structural.eval m τ _ ρ t
    rw [iha.1, ihb.1]
  | inter _ _ iha ihb =>
    refine ⟨?_, fun x hx => iha.2 x hx.1⟩
    change Structural.eval m τ' _ ρ t ∩ Structural.eval m τ' _ ρ t =
      Structural.eval m τ _ ρ t ∩ Structural.eval m τ _ ρ t
    rw [iha.1, ihb.1]
  | diff _ _ iha ihb =>
    refine ⟨?_, fun x hx => iha.2 x hx.1⟩
    change Structural.eval m τ' _ ρ t \ Structural.eval m τ' _ ρ t =
      Structural.eval m τ _ ρ t \ Structural.eval m τ _ ρ t
    rw [iha.1, ihb.1]
  | step_parent _ iha =>
    obtain ⟨heq, hno⟩ := hstep_parent (Structural.eval m τ _ ρ t)
    refine ⟨?_, hno⟩
    change Step.image m.toEffectiveCore (Structural.observed m τ') t .parent
      (Structural.eval m τ' _ ρ t) = _
    rw [iha.1]; exact heq
  | step_child hne _ iha =>
    obtain ⟨heq, hno⟩ := hstep_child hne (Structural.eval m τ _ ρ t)
    refine ⟨?_, hno⟩
    change Step.image m.toEffectiveCore (Structural.observed m τ') t (.child _)
      (Structural.eval m τ' _ ρ t) = _
    rw [iha.1]; exact heq
  | step_deref _ iha =>
    obtain ⟨heq, hno⟩ := hstep_deref _ (Structural.eval m τ _ ρ t)
    refine ⟨?_, hno⟩
    change Step.image m.toEffectiveCore (Structural.observed m τ') t (.deref _)
      (Structural.eval m τ' _ ρ t) = _
    rw [iha.1]; exact heq
  | thisStep_parent => exact hstep_parent {ρ.this}
  | thisStep_child hne => exact hstep_child hne {ρ.this}
  | thisStep_deref e => exact hstep_deref e {ρ.this}

private theorem collapseLeaf_head_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (e : Fin k) :
    Nonempty ({x // x ∈ (τ.raw m.toEffectiveCore t).head e} ≃
      {x // x ∈ ((collapseLeaf τ canon).raw m.toEffectiveCore t).head e}) := by
  classical
  by_cases hde : m.toEffectiveCore.Ancestor d e
  · obtain ⟨ed⟩ := collapseLeaf_extent_equiv hleaf hv canon t
    let toF : {x // x ∈ (τ.raw m.toEffectiveCore t).head e} →
        {x // x ∈ ((collapseLeaf τ canon).raw m.toEffectiveCore t).head e} := fun x =>
      if hxd : τ.identities.directType x.val = d then
        let y := ed ⟨x.val, x.property.1, hxd ▸ Relation.ReflTransGen.refl⟩
        ⟨y.val, y.property.1, y.property.2.trans hde⟩
      else
        ⟨x.val, (collapseLeaf_live_nonLeaf hleaf hv canon t hxd).mpr x.property.1, x.property.2⟩
    let invF : {x // x ∈ ((collapseLeaf τ canon).raw m.toEffectiveCore t).head e} →
        {x // x ∈ (τ.raw m.toEffectiveCore t).head e} := fun y =>
      if hyd : τ.identities.directType y.val = d then
        let x := ed.symm ⟨y.val, y.property.1,
          by change m.toEffectiveCore.Ancestor (τ.identities.directType y.val) d; rw [hyd]; exact Relation.ReflTransGen.refl⟩
        ⟨x.val, x.property.1, x.property.2.trans hde⟩
      else
        ⟨y.val, (collapseLeaf_live_nonLeaf hleaf hv canon t hyd).mp y.property.1, y.property.2⟩
    refine ⟨⟨toF, invF, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      by_cases hxd : τ.identities.directType x.val = d
      · have hdt : τ.identities.directType (ed ⟨x.val, x.property.1, hxd ▸ Relation.ReflTransGen.refl⟩).val = d :=
          hleaf.no_subtypes _ (ed ⟨x.val, x.property.1, hxd ▸ Relation.ReflTransGen.refl⟩).property.2
        dsimp only [toF, invF]
        rw [dite_eq_left_of_eq_true (eq_true hxd), dite_eq_left_of_eq_true (eq_true hdt)]
        have h1 : (ed.symm (ed ⟨x.val, x.property.1, hxd ▸ Relation.ReflTransGen.refl⟩)).val = x.val :=
          congrArg Subtype.val (ed.symm_apply_apply ⟨x.val, x.property.1, hxd ▸ Relation.ReflTransGen.refl⟩)
        exact h1
      · dsimp only [toF, invF]
        rw [dite_eq_right_of_eq_false (eq_false hxd), dite_eq_right_of_eq_false (eq_false hxd)]
    · intro y
      apply Subtype.ext
      by_cases hyd : τ.identities.directType y.val = d
      · have hy_anc : m.toEffectiveCore.Ancestor ((collapseLeaf τ canon).identities.directType y.val) d := by
          change m.toEffectiveCore.Ancestor (τ.identities.directType y.val) d
          rw [hyd]; exact Relation.ReflTransGen.refl
        have hdt : τ.identities.directType (ed.symm ⟨y.val, y.property.1, hy_anc⟩).val = d :=
          hleaf.no_subtypes _ (ed.symm ⟨y.val, y.property.1, hy_anc⟩).property.2
        dsimp only [toF, invF]
        rw [dite_eq_left_of_eq_true (eq_true hyd), dite_eq_left_of_eq_true (eq_true hdt)]
        have h1 : (ed (ed.symm ⟨y.val, y.property.1, hy_anc⟩)).val = y.val :=
          congrArg Subtype.val (ed.apply_symm_apply ⟨y.val, y.property.1, hy_anc⟩)
        exact h1
      · dsimp only [toF, invF]
        rw [dite_eq_right_of_eq_false (eq_false hyd), dite_eq_right_of_eq_false (eq_false hyd)]
  · refine ⟨Equiv.subtypeEquivRight fun x => ?_⟩
    constructor
    · rintro ⟨hxt, hanc⟩
      exact ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t (fun hd => hde (hd ▸ hanc))).mpr hxt, hanc⟩
    · rintro ⟨hxt, hanc⟩
      exact ⟨(collapseLeaf_live_nonLeaf hleaf hv canon t (fun hd => hde (hd ▸ hanc))).mp hxt, hanc⟩

private theorem collapseLeaf_stepChild_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (t : Nat) (e : Fin k) (A : Set U) :
    Nonempty
      ({x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e) A} ≃
       {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m (collapseLeaf τ canon)) t (.child e) A}) := by
  classical
  let τ' := collapseLeaf τ canon
  let fiber (p : U) := Classical.choice (collapseLeaf_contains_equiv hleaf hv canon t e p)
  let toF : {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e) A} →
      {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ') t (.child e) A} := fun x =>
    let p := Classical.choose x.property
    let hp := Classical.choose_spec x.property
    let y := fiber p ⟨x.val, hp.2⟩
    ⟨y.val, ⟨p, hp.1, y.property⟩⟩
  let invF : {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ') t (.child e) A} →
      {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e) A} := fun y =>
    let p := Classical.choose y.property
    let hp := Classical.choose_spec y.property
    let x := (fiber p).symm ⟨y.val, hp.2⟩
    ⟨x.val, ⟨p, hp.1, x.property⟩⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    let p := Classical.choose x.property
    have hp := Classical.choose_spec x.property
    let y := toF x
    let p' := Classical.choose y.property
    have hp' := Classical.choose_spec y.property
    have hpar_y1 : τ.identities.parent y.val = some p := (fiber p ⟨x.val, hp.2⟩).property.1.2.2
    have hpar_y2 : τ.identities.parent y.val = some p' := hp'.2.1.2.2
    have hpp' : p' = p := Option.some.inj (hpar_y2.symm.trans hpar_y1)
    have heq_y : ∀ {q : U} (hq : q = p) (hyq : (τ'.raw m.toEffectiveCore t).contains e q y.val),
        ((fiber q).symm ⟨y.val, hyq⟩).val = x.val := by
      rintro q rfl hyq
      exact congrArg Subtype.val ((fiber p).symm_apply_apply ⟨x.val, hp.2⟩)
    exact heq_y hpp' hp'.2
  · intro y
    apply Subtype.ext
    let p := Classical.choose y.property
    have hp := Classical.choose_spec y.property
    let x := invF y
    let p' := Classical.choose x.property
    have hp' := Classical.choose_spec x.property
    have hpar_x1 : τ.identities.parent x.val = some p := ((fiber p).symm ⟨y.val, hp.2⟩).property.1.2.2
    have hpar_x2 : τ.identities.parent x.val = some p' := hp'.2.1.2.2
    have hpp' : p' = p := Option.some.inj (hpar_x2.symm.trans hpar_x1)
    have heq_x : ∀ {q : U} (hq : q = p) (hxq : (τ.raw m.toEffectiveCore t).contains e q x.val),
        (fiber q ⟨x.val, hxq⟩).val = y.val := by
      rintro q rfl hxq
      exact congrArg Subtype.val ((fiber p).apply_symm_apply ⟨y.val, hp.2⟩)
    exact heq_x hpp' hp'.2

/-- Every `LeafCountableSetExpr` evaluates to sets in bijection across `collapseLeaf`,
immediately preserving both presence (`Nonempty`) and `finiteCard` (`#(...)`). -/
theorem collapseLeaf_leafCountableSetExpr_equiv {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {n : Nat} {a : SetExpr (Fin k) n}
    (ha : LeafCountableSetExpr m d a) (ρ : Environment U n) (t : Nat)
    (hρ : LeafUnobservableEnv τ.identities d ρ) :
    Nonempty
      ({x // x ∈ Structural.eval m τ a ρ t} ≃
       {x // x ∈ Structural.eval m (collapseLeaf τ canon) a ρ t}) := by
  cases ha with
  | leafFree hf =>
    have heq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hf ρ t hρ).1
    exact ⟨Equiv.subtypeEquivRight fun x => by rw [heq]⟩
  | extent e =>
    exact collapseLeaf_head_equiv hleaf hv canon t e
  | step_child e hf =>
    have heq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hf ρ t hρ).1
    change Nonempty
      ({x // x ∈ Step.image m.toEffectiveCore (Structural.observed m τ) t (.child e)
          (Structural.eval m τ _ ρ t)} ≃
       {x // x ∈ Step.image m.toEffectiveCore (Structural.observed m (collapseLeaf τ canon)) t (.child e)
          (Structural.eval m (collapseLeaf τ canon) _ ρ t)})
    rw [heq]
    exact collapseLeaf_stepChild_equiv hleaf hv canon t e _
  | thisStep_child e =>
    exact collapseLeaf_stepChild_equiv hleaf hv canon t e {ρ.this}

omit hleaf in
private theorem finiteCard_eq_of_equiv {A : Type u} {S T : Set A}
    (e : {x // x ∈ S} ≃ {x // x ∈ T}) :
    Constraints.finiteCard S = Constraints.finiteCard T := by
  classical
  have hfin : S.Finite ↔ T.Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact ⟨fun h => @Finite.of_equiv _ _ h e, fun h => @Finite.of_equiv _ _ h e.symm⟩
  by_cases hS : S.Finite
  · have hT : T.Finite := hfin.mp hS
    rw [Constraints.finiteCard_finite S hS, Constraints.finiteCard_finite T hT]
    have hcard : S.ncard = T.ncard := by
      have hen : S.encard = T.encard := by
        rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
        exact ENat.card_congr e
      have h1 : (S.ncard : ENat) = S.encard := hS.cast_ncard_eq
      have h2 : (T.ncard : ENat) = T.encard := hT.cast_ncard_eq
      exact Nat.cast_injective (h1.trans (hen.trans h2.symm))
    rw [hcard]
  · have hT : ¬ T.Finite := fun h => hS (hfin.mpr h)
    rw [Constraints.finiteCard_infinite S hS, Constraints.finiteCard_infinite T hT]

theorem collapseLeaf_leafCountableSetExpr_nonempty_iff {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {n : Nat} {a : SetExpr (Fin k) n} (ha : LeafCountableSetExpr m d a)
    (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
    (Structural.eval m (collapseLeaf τ canon) a ρ t).Nonempty ↔
      (Structural.eval m τ a ρ t).Nonempty := by
  obtain ⟨e⟩ := collapseLeaf_leafCountableSetExpr_equiv hleaf hv canon ha ρ t hρ
  constructor
  · rintro ⟨y, hy⟩; exact ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property⟩
  · rintro ⟨x, hx⟩; exact ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩

theorem collapseLeaf_leafCountableSetExpr_finiteCard_eq {τ : Trace (Fin k) U}
    (hv : Structural.Valid m τ) (canon : LeafCanon m τ.identities d c)
    {n : Nat} {a : SetExpr (Fin k) n} (ha : LeafCountableSetExpr m d a)
    (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
    Constraints.finiteCard (Structural.eval m (collapseLeaf τ canon) a ρ t) =
      Constraints.finiteCard (Structural.eval m τ a ρ t) := by
  obtain ⟨e⟩ := collapseLeaf_leafCountableSetExpr_equiv hleaf hv canon ha ρ t hρ
  exact (finiteCard_eq_of_equiv e).symm

/-- Real `Observation.sets` satisfies `LeafUnobservableObsOn` on the syntactic
`LeafUnobservableSetAtom` / `LeafFreeSetExpr` fragment. -/
theorem leafUnobservableObsOn_sets {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) :
    LeafUnobservableObsOn (LeafUnobservableSetAtom m d) (LeafFreeSetExpr m d)
      τ.identities d
      (.ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ)))
      (.ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m (collapseLeaf τ canon)))) where
  atom_eq a ha ρ t hρ := by
    simp only [PartialObservation.ofTotal, Observation.sets]
    congr 1
    cases ha with
    | inhabited hc =>
      exact propext (collapseLeaf_leafCountableSetExpr_nonempty_iff hleaf hv canon hc ρ t hρ).symm
    | equal hfa hfb =>
      have ha_eq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hfa ρ t hρ).1
      have hb_eq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hfb ρ t hρ).1
      change (Structural.eval m τ _ ρ t = Structural.eval m τ _ ρ t) =
        (Structural.eval m (collapseLeaf τ canon) _ ρ t = Structural.eval m (collapseLeaf τ canon) _ ρ t)
      rw [ha_eq, hb_eq]
    | subset hfa hfb =>
      have ha_eq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hfa ρ t hρ).1
      have hb_eq := (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hfb ρ t hρ).1
      change (Structural.eval m τ _ ρ t ⊆ Structural.eval m τ _ ρ t) =
        (Structural.eval m (collapseLeaf τ canon) _ ρ t ⊆ Structural.eval m (collapseLeaf τ canon) _ ρ t)
      rw [ha_eq, hb_eq]
  domain_eq dom hdom ρ t hρ := by
    simp only [PartialObservation.ofTotal, Observation.sets]
    congr 1
    exact (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hdom ρ t hρ).1.symm
  domain_no_leaf dom hdom ρ t S hρ hS x hx := by
    simp only [PartialObservation.ofTotal, Observation.sets, Option.some.injEq] at hS
    subst hS
    exact (collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hdom ρ t hρ).2 x hx

mutual
  theorem collapseLeaf_leafFreeCollectionExpr_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
      (canon : LeafCanon m τ.identities d c) (R : Constraints.IntegerRealization U)
      (hR : ∀ x ∈ R.domain, τ.identities.directType x ≠ d) {n : Nat}
      {a : CollectionExpr (Fin k) n} (ha : LeafFreeCollectionExpr m d a)
      (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
      PrimitiveExpression.collection m.toEffectiveCore
        (Structural.observed m (collapseLeaf τ canon)) R ρ t a =
      PrimitiveExpression.collection m.toEffectiveCore (Structural.observed m τ) R ρ t a ∧
      ∀ S, PrimitiveExpression.collection m.toEffectiveCore (Structural.observed m τ) R ρ t a = some S →
        ∀ x ∈ S, τ.identities.directType x ≠ d := by
    cases a with
    | set s =>
      cases ha with
      | set hfs =>
        obtain ⟨heq, hno⟩ := collapseLeaf_leafFreeSetExpr_eq hleaf hv canon hfs ρ t hρ
        refine ⟨congrArg some heq, fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Option.some.injEq] at hS
        subst hS
        exact hno x hx
    | literal i =>
      refine ⟨rfl, fun S hS x hx => ?_⟩
      simp only [PrimitiveExpression.collection, Option.some.injEq] at hS
      subst hS
      rw [Set.mem_singleton_iff.mp hx]
      exact hR (R.encode i) ⟨i, rfl⟩
    | integer ia =>
      cases ha with
      | integer hi =>
        have heq := collapseLeaf_leafUnobservableIntExpr_eq hv canon R hR hi ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collection, heq], fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Option.map_eq_some_iff] at hS
        obtain ⟨v, _, rfl⟩ := hS
        rw [Set.mem_singleton_iff.mp hx]
        exact hR (R.encode v.down) ⟨v.down, rfl⟩
    | extreme op ca =>
      cases ha with
      | extreme _ hfa =>
        obtain ⟨heq, hno⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collection, heq], fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Option.bind_eq_some_iff] at hS
        obtain ⟨T, hT, hsel⟩ := hS
        exact hno T hT x (Aggregate.select_subset op R hsel hx)
    | union ca cb =>
      cases ha with
      | union hfa hfb =>
        obtain ⟨heqa, hnoa⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        obtain ⟨heqb, hnob⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfb ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collection, heqa, heqb], fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Constraints.lift₂, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hS
        obtain ⟨A, hA, B, hB, rfl⟩ := hS
        exact hx.elim (hnoa A hA x) (hnob B hB x)
    | inter ca cb =>
      cases ha with
      | inter hfa hfb =>
        obtain ⟨heqa, hnoa⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        obtain ⟨heqb, _⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfb ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collection, heqa, heqb], fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Constraints.lift₂, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hS
        obtain ⟨A, hA, _, _, rfl⟩ := hS
        exact hnoa A hA x hx.1
    | diff ca cb =>
      cases ha with
      | diff hfa hfb =>
        obtain ⟨heqa, hnoa⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        obtain ⟨heqb, _⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfb ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collection, heqa, heqb], fun S hS x hx => ?_⟩
        simp only [PrimitiveExpression.collection, Constraints.lift₂, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hS
        obtain ⟨A, hA, _, _, rfl⟩ := hS
        exact hnoa A hA x hx.1
  termination_by sizeOf a

  theorem collapseLeaf_leafUnobservableIntExpr_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
      (canon : LeafCanon m τ.identities d c) (R : Constraints.IntegerRealization U)
      (hR : ∀ x ∈ R.domain, τ.identities.directType x ≠ d) {n : Nat}
      {a : IntegerExpr (Fin k) n} (ha : LeafUnobservableIntExpr m d a)
      (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
      PrimitiveExpression.integerValue m.toEffectiveCore
        (Structural.observed m (collapseLeaf τ canon)) R ρ t a =
      PrimitiveExpression.integerValue m.toEffectiveCore (Structural.observed m τ) R ρ t a := by
    cases a with
    | literal i => rfl
    | coerce ca =>
      cases ha with
      | coerce hfa =>
        obtain ⟨heq, _⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        simp only [PrimitiveExpression.integerValue, heq]
    | extract ca =>
      cases ha with
      | extract hfa =>
        obtain ⟨heq, _⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        simp only [PrimitiveExpression.integerValue, heq]
    | cardinality ca =>
      cases ha with
      | cardinality_free hfa =>
        obtain ⟨heq, _⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hfa ρ t hρ
        simp only [PrimitiveExpression.integerValue, heq]
      | cardinality_countable hc =>
        simp only [PrimitiveExpression.integerValue, PrimitiveExpression.collection, Option.bind_some]
        exact collapseLeaf_leafCountableSetExpr_finiteCard_eq hleaf hv canon hc ρ t hρ
    | binary op ia ib =>
      cases ha with
      | binary _ hia hib =>
        have ha_eq := collapseLeaf_leafUnobservableIntExpr_eq hv canon R hR hia ρ t hρ
        have hb_eq := collapseLeaf_leafUnobservableIntExpr_eq hv canon R hR hib ρ t hρ
        simp only [PrimitiveExpression.integerValue, ha_eq, hb_eq]
    | negate ia =>
      cases ha with
      | negate hia =>
        have ha_eq := collapseLeaf_leafUnobservableIntExpr_eq hv canon R hR hia ρ t hρ
        simp only [PrimitiveExpression.integerValue, ha_eq]
    | fold op doms body =>
      cases ha with
      | fold _ hdoms hbody =>
        obtain ⟨heq_l, hno_l⟩ := collapseLeaf_leafFreeCollectionList_eq hv canon R hR hdoms ρ t hρ
        simp only [PrimitiveExpression.integerValue, heq_l]
        cases hls : PrimitiveExpression.collections m.toEffectiveCore (Structural.observed m τ) R ρ t doms with
        | none => rfl
        | some sets =>
          simp only [Option.bind_some]
          congr 1
          have hbody_eq : ∀ ix ∈ PrimitiveExpression.occurrences sets,
              (PrimitiveExpression.integerValue m.toEffectiveCore
                (Structural.observed m (collapseLeaf τ canon)) R (ρ.push {ix.2}) t body).map ULift.down =
              (PrimitiveExpression.integerValue m.toEffectiveCore
                (Structural.observed m τ) R (ρ.push {ix.2}) t body).map ULift.down := by
            intro ix hix
            have hρ' : LeafUnobservableEnv τ.identities d (ρ.push {ix.2}) :=
              leafUnobservableEnv_push hρ fun y hy =>
                Set.mem_singleton_iff.mp hy ▸ hno_l sets hls ix.1 ix.2 hix
            rw [collapseLeaf_leafUnobservableIntExpr_eq hv canon R hR hbody (ρ.push {ix.2}) t hρ']
          by_cases hfin : (PrimitiveExpression.occurrences sets).Finite
          · by_cases hdef : ∀ ix ∈ PrimitiveExpression.occurrences sets,
                ((PrimitiveExpression.integerValue m.toEffectiveCore
                  (Structural.observed m τ) R (ρ.push {ix.2}) t body).map ULift.down).isSome
            · have hdef' : ∀ ix ∈ PrimitiveExpression.occurrences sets,
                  ((PrimitiveExpression.integerValue m.toEffectiveCore
                    (Structural.observed m (collapseLeaf τ canon)) R (ρ.push {ix.2}) t body).map ULift.down).isSome :=
                fun ix hix => (hbody_eq ix hix) ▸ hdef ix hix
              rw [Aggregate.fold_finite op hfin _ hdef', Aggregate.fold_finite op hfin _ hdef]
              congr 1
              cases op with
              | sum =>
                exact Finset.sum_congr rfl fun ix hix =>
                  congrArg (fun o => o.getD 0) (hbody_eq ix (hfin.mem_toFinset.mp hix))
              | product =>
                exact Finset.prod_congr rfl fun ix hix =>
                  congrArg (fun o => o.getD 0) (hbody_eq ix (hfin.mem_toFinset.mp hix))
            · push Not at hdef
              obtain ⟨ix, hix, hnone⟩ := hdef
              have hnone1 : (PrimitiveExpression.integerValue m.toEffectiveCore
                  (Structural.observed m τ) R (ρ.push {ix.2}) t body).map ULift.down = none := by
                cases h : (PrimitiveExpression.integerValue m.toEffectiveCore
                  (Structural.observed m τ) R (ρ.push {ix.2}) t body).map ULift.down <;> simp_all
              have hnone2 : (PrimitiveExpression.integerValue m.toEffectiveCore
                  (Structural.observed m (collapseLeaf τ canon)) R (ρ.push {ix.2}) t body).map ULift.down = none :=
                (hbody_eq ix hix).trans hnone1
              rw [Aggregate.fold_missing op _ hix hnone2, Aggregate.fold_missing op _ hix hnone1]
          · rw [Aggregate.fold_infinite op hfin, Aggregate.fold_infinite op hfin]
  termination_by sizeOf a

  theorem collapseLeaf_leafFreeCollectionList_eq {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
      (canon : LeafCanon m τ.identities d c) (R : Constraints.IntegerRealization U)
      (hR : ∀ x ∈ R.domain, τ.identities.directType x ≠ d) {n : Nat}
      {l : CollectionList (Fin k) n} (hl : LeafFreeCollectionList m d l)
      (ρ : Environment U n) (t : Nat) (hρ : LeafUnobservableEnv τ.identities d ρ) :
      PrimitiveExpression.collections m.toEffectiveCore
        (Structural.observed m (collapseLeaf τ canon)) R ρ t l =
      PrimitiveExpression.collections m.toEffectiveCore (Structural.observed m τ) R ρ t l ∧
      ∀ sets, PrimitiveExpression.collections m.toEffectiveCore (Structural.observed m τ) R ρ t l = some sets →
        ∀ (i : Fin sets.length) x, x ∈ sets[i] → τ.identities.directType x ≠ d := by
    have _ := hleaf
    cases l with
    | nil =>
      refine ⟨rfl, fun sets hsets i => ?_⟩
      simp only [PrimitiveExpression.collections, Option.some.injEq] at hsets
      subst hsets
      exact Fin.elim0 i
    | cons hd tl =>
      cases hl with
      | cons hhd htl =>
        obtain ⟨heq_h, hno_h⟩ := collapseLeaf_leafFreeCollectionExpr_eq hv canon R hR hhd ρ t hρ
        obtain ⟨heq_t, hno_t⟩ := collapseLeaf_leafFreeCollectionList_eq hv canon R hR htl ρ t hρ
        refine ⟨by simp only [PrimitiveExpression.collections, heq_h, heq_t], fun sets hsets i x hx => ?_⟩
        simp only [PrimitiveExpression.collections, Constraints.lift₂, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hsets
        obtain ⟨S, hS, rest, hrest, rfl⟩ := hsets
        cases i using Fin.cases with
        | zero => exact hno_h S hS x hx
        | succ j => exact hno_t rest hrest j x hx
  termination_by sizeOf l
end

/-- Real `PartialObservation.primitives` satisfies `LeafUnobservableObsOn` on the
syntactic `LeafUnobservablePrimAtom` / `LeafFreeCollectionExpr` fragment (including
`some p.d`, `no p.d`, `#(p.d)`, `#d`, and arithmetic over them). -/
theorem leafUnobservableObsOn_primitives {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (R : Constraints.IntegerRealization U)
    (hR : ∀ x ∈ R.domain, τ.identities.directType x ≠ d) :
    LeafUnobservableObsOn (LeafUnobservablePrimAtom m d) (LeafFreeCollectionExpr m d)
      τ.identities d
      (PartialObservation.primitives m τ R)
      (PartialObservation.primitives m (collapseLeaf τ canon) R) where
  atom_eq a ha ρ t hρ := by
    cases ha with
    | inhabited_countable hc =>
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval,
        PrimitiveExpression.collection, Option.map_some]
      congr 1
      exact propext (collapseLeaf_leafCountableSetExpr_nonempty_iff hleaf hv canon hc ρ t hρ).symm
    | inhabited_free hf =>
      have heq := (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hf ρ t hρ).1
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval, heq]
    | equal hfa hfb =>
      have heqa := (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hfa ρ t hρ).1
      have heqb := (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hfb ρ t hρ).1
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval, heqa, heqb]
    | subset hfa hfb =>
      have heqa := (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hfa ρ t hρ).1
      have heqb := (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hfb ρ t hρ).1
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval, heqa, heqb]
    | integerEqual hia hib =>
      have heqa := collapseLeaf_leafUnobservableIntExpr_eq hleaf hv canon R hR hia ρ t hρ
      have heqb := collapseLeaf_leafUnobservableIntExpr_eq hleaf hv canon R hR hib ρ t hρ
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval,
        PrimitiveExpression.integer, heqa, heqb]
    | less hia hib =>
      have heqa := collapseLeaf_leafUnobservableIntExpr_eq hleaf hv canon R hR hia ρ t hρ
      have heqb := collapseLeaf_leafUnobservableIntExpr_eq hleaf hv canon R hR hib ρ t hρ
      simp only [PartialObservation.primitives, PrimitiveExpression.Atom.eval,
        PrimitiveExpression.integer, heqa, heqb]
  domain_eq dom hdom ρ t hρ :=
    (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hdom ρ t hρ).1.symm
  domain_no_leaf dom hdom ρ t S hρ hS x hx :=
    (collapseLeaf_leafFreeCollectionExpr_eq hleaf hv canon R hR hdom ρ t hρ).2 S hS x hx

/-- `Constraint.root` is always a `LeafUnobservableContext` for any `SingleLeaf`. -/
theorem collapseLeaf_root_leafUnobservableContext {A D : Nat → Type}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) (body : Formula A D 0) :
    LeafUnobservableContext τ.identities d
      ((Properties.Constraint.root body).contexts τ)
      ((Properties.Constraint.root body).contexts (collapseLeaf τ canon)) := by
  refine ⟨fun _ => rfl, fun _ x hx => ?_⟩
  simp only [Properties.Constraint.root, Set.mem_singleton_iff] at hx
  rw [hx, hv.identities.root_type]
  exact hleaf.not_root.symm

/-- `Constraint.nested m e body` is a `LeafUnobservableContext` whenever `e` is not `d`
or a supertype of `d` (`¬ m.toEffectiveCore.Ancestor d e`). -/
theorem collapseLeaf_nested_leafUnobservableContext {A D : Nat → Type}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (canon : LeafCanon m τ.identities d c) {e : Fin k}
    (hne : ¬ m.toEffectiveCore.Ancestor d e) (body : Formula A D 0) :
    LeafUnobservableContext τ.identities d
      ((Properties.Constraint.nested m e body).contexts τ)
      ((Properties.Constraint.nested m e body).contexts (collapseLeaf τ canon)) := by
  refine ⟨fun t => ?_, fun t x hx hd => hne (hd ▸ hx.2)⟩
  ext x
  simp only [Properties.Constraint.nested, Trace.raw, Set.mem_ofPred_eq]
  exact and_congr_left fun hanc =>
    (collapseLeaf_live_nonLeaf hleaf hv canon t (fun hd => hne (hd ▸ hanc))).symm

omit hleaf in
/-- Syntactic attachment safety condition: a `ConstraintSpec` does not attach directly
to `d` or a supertype of `d`. -/
def LeafFreeAttachment {k : Nat} (m : Structural.Core k) (d : Fin k) : Attachment k → Prop
  | .root => True
  | .nested e => ¬ m.toEffectiveCore.Ancestor d e

/-- End-to-end syntactic Theorem 3 for real `Observation.sets` models (no abstract
`LeafUnobservableObs` hypothesis): restricting to 1 canonical slot per parent while
keeping the global T1 `WithinScope` check on `d` preserves `Asserts` and `Possible`
for every `LeafUnobservableSetFormula` attached at a `LeafFreeAttachment`. -/
theorem leaf_quotient_sets_asserts_and_possible_iff
    (ids : Identities (Fin k) U) (canon : LeafCanon m ids d c)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (hspecs : ∀ sp ∈ specs, LeafFreeAttachment m d sp.attachment ∧
      LeafUnobservableSetFormula m d sp.body) :
    let adm : Set (Trace (Fin k) U) :=
      {τ | τ.identities = ids ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
    let admCap : Set (Trace (Fin k) U) :=
      {τ | τ ∈ adm ∧ SingleSlotCap m.toEffectiveCore τ d ∧
        ∃ h : τ.identities = ids, CanonicalLeaf τ (h ▸ canon)}
    let obs : Trace (Fin k) U → PartialObservation (SetAtom (Fin k)) (SetExpr (Fin k)) U :=
      fun τ => .ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ))
    let mdl : Properties.Model (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U :=
      ⟨adm, obs, ConstraintSpec.toConstraint m '' specs⟩
    let mdlCap : Properties.Model (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U :=
      ⟨admCap, obs, ConstraintSpec.toConstraint m '' specs⟩
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      LeafFreeAttachment m d a.attachment → LeafUnobservableSetFormula m d a.body →
      (mdl.Asserts (a.toConstraint m) ↔ mdlCap.Asserts (a.toConstraint m))) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      (∀ sp ∈ sc, LeafFreeAttachment m d sp.attachment ∧ LeafUnobservableSetFormula m d sp.body) →
      (mdl.Possible (ConstraintSpec.toConstraint m '' sc) ↔
        mdlCap.Possible (ConstraintSpec.toConstraint m '' sc))) := by
  intro adm admCap obs mdl mdlCap
  have hctx : ∀ sp : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      LeafFreeAttachment m d sp.attachment →
      ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d
          ((sp.toConstraint (U := U) m).contexts τ)
          ((sp.toConstraint (U := U) m).contexts (collapseLeaf τ (hids ▸ canon))) := by
    rintro ⟨att, body⟩ hatt τ hids hv
    cases att with
    | root => exact collapseLeaf_root_leafUnobservableContext hleaf hv (hids ▸ canon) body
    | nested e => exact collapseLeaf_nested_leafUnobservableContext hleaf hv (hids ▸ canon) hatt body
  obtain ⟨hA, hP⟩ := leaf_quotient_asserts_and_possible_iff_on hleaf ids canon declared scopes obs
    (ConstraintSpec.toConstraint m '' specs)
    (fun τ hids hv => leafUnobservableObsOn_sets hleaf hv (hids ▸ canon))
    (by rintro _ ⟨sp, hsp, rfl⟩; simpa using (hspecs sp hsp).2)
    (by rintro _ ⟨sp, hsp, rfl⟩ τ hids hv; exact hctx sp (hspecs sp hsp).1 τ hids hv)
  refine ⟨fun a ha_att ha_form => hA (a.toConstraint m) (by simpa using ha_form) (hctx a ha_att),
    fun sc hsc => hP (ConstraintSpec.toConstraint m '' sc)
      (by rintro _ ⟨sp, hsp, rfl⟩; simpa using (hsc sp hsp).2)
      (by rintro _ ⟨sp, hsp, rfl⟩ τ hids hv; exact hctx sp (hsc sp hsp).1 τ hids hv)⟩

/-- End-to-end syntactic Theorem 3 for real `PartialObservation.primitives` models
(supporting `some p.d`, `no p.d`, `#(p.d)`, `#d`, arithmetic, comparisons, and folds):
restricting to 1 canonical slot per parent while keeping the global T1 `WithinScope`
check on `d` preserves `Asserts` and `Possible` for every `LeafUnobservablePrimFormula`
attached at a `LeafFreeAttachment`. -/
theorem leaf_quotient_primitives_asserts_and_possible_iff
    (ids : Identities (Fin k) U) (canon : LeafCanon m ids d c)
    (R : Constraints.IntegerRealization U)
    (hR : ∀ x ∈ R.domain, ids.directType x ≠ d)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k))))
    (hspecs : ∀ sp ∈ specs, LeafFreeAttachment m d sp.attachment ∧
      LeafUnobservablePrimFormula m d sp.body) :
    let adm : Set (Trace (Fin k) U) :=
      {τ | τ.identities = ids ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
    let admCap : Set (Trace (Fin k) U) :=
      {τ | τ ∈ adm ∧ SingleSlotCap m.toEffectiveCore τ d ∧
        ∃ h : τ.identities = ids, CanonicalLeaf τ (h ▸ canon)}
    let obs : Trace (Fin k) U → PartialObservation (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U :=
      fun τ => PartialObservation.primitives m τ R
    let mdl : Properties.Model (Fin k) (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U :=
      ⟨adm, obs, ConstraintSpec.toConstraint m '' specs⟩
    let mdlCap : Properties.Model (Fin k) (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U :=
      ⟨admCap, obs, ConstraintSpec.toConstraint m '' specs⟩
    (∀ a : ConstraintSpec k (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)),
      LeafFreeAttachment m d a.attachment → LeafUnobservablePrimFormula m d a.body →
      (mdl.Asserts (a.toConstraint m) ↔ mdlCap.Asserts (a.toConstraint m))) ∧
    (∀ sc : Set (ConstraintSpec k (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k))),
      (∀ sp ∈ sc, LeafFreeAttachment m d sp.attachment ∧ LeafUnobservablePrimFormula m d sp.body) →
      (mdl.Possible (ConstraintSpec.toConstraint m '' sc) ↔
        mdlCap.Possible (ConstraintSpec.toConstraint m '' sc))) := by
  intro adm admCap obs mdl mdlCap
  have hctx : ∀ sp : ConstraintSpec k (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)),
      LeafFreeAttachment m d sp.attachment →
      ∀ τ (hids : τ.identities = ids), Structural.Valid m τ →
        LeafUnobservableContext τ.identities d
          ((sp.toConstraint (U := U) m).contexts τ)
          ((sp.toConstraint (U := U) m).contexts (collapseLeaf τ (hids ▸ canon))) := by
    rintro ⟨att, body⟩ hatt τ hids hv
    cases att with
    | root => exact collapseLeaf_root_leafUnobservableContext hleaf hv (hids ▸ canon) body
    | nested e => exact collapseLeaf_nested_leafUnobservableContext hleaf hv (hids ▸ canon) hatt body
  obtain ⟨hA, hP⟩ := leaf_quotient_asserts_and_possible_iff_on hleaf ids canon declared scopes obs
    (ConstraintSpec.toConstraint m '' specs)
    (fun τ hids hv => leafUnobservableObsOn_primitives hleaf hv (hids ▸ canon) R (hids ▸ hR))
    (by rintro _ ⟨sp, hsp, rfl⟩; simpa using (hspecs sp hsp).2)
    (by rintro _ ⟨sp, hsp, rfl⟩ τ hids hv; exact hctx sp (hspecs sp hsp).1 τ hids hv)
  refine ⟨fun a ha_att ha_form => hA (a.toConstraint m) (by simpa using ha_form) (hctx a ha_att),
    fun sc hsc => hP (ConstraintSpec.toConstraint m '' sc)
      (by rintro _ ⟨sp, hsp, rfl⟩; simpa using (hsc sp hsp).2)
      (by rintro _ ⟨sp, hsp, rfl⟩ τ hids hv; exact hctx sp (hsc sp hsp).1 τ hids hv)⟩

end CollapseLeafProofs

end SingleLeafCollapse

end Clafer.Behavioral.CapacityBounds
