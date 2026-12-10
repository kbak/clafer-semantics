module

public import Clafer.Semantics.Normalization
public import Clafer.Semantics.Abstracts
public import Clafer.Semantics.AbstractMultiplicity
public import Clafer.Semantics.Reachability
public import Clafer.Semantics.Renaming
public import Clafer.BendCompile

/-!
# Structural effective core, relational satisfaction, local MCS bridge and normalization

SoSyM §§5.2–5.5, §6.1–6.2, Table 3/A.1, Appendix 5 and B.1–B.5 (with #87 and #193),
mirroring `bend/Clafer/structural_semantics/`. Proves mathematical correspondence
between the affine Bend 2 formulations (copyable `EffectiveCore` erasure, finite
resource tuples, pairwise-uniqueness parent/dereference obligations, indexed
branch-selected reference-set key antecedents, batched fiber/table witnesses,
aggregate abstract multiplicity, containment reachability, ambient object
renaming, local MCS formula-bank equivalence, and `SpanModel` normalization) and
the canonical `Clafer.Semantics` definitions and theorems.
-/

@[expose] public noncomputable section

namespace Clafer.BendStructuralSemantics
open CategoryTheory DPGraph DPGraph.Predicates DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendName
open Clafer.MCS Clafer.Compile Clafer.Semantics
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels
open Clafer.BendCompileLocal Clafer.BendCompileStructure Clafer.BendCompile

/-! ## Finite independent resource supplies (`Structural.Copies`) -/

noncomputable def Copies : Nat → Prop → Prop
  | 0, _ => True
  | k + 1, P => P ∧ Copies k P

theorem copies_of (k : Nat) {P : Prop} (h : P) : Copies k P := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨h, ih⟩

theorem copies_head {k : Nat} {P : Prop} (h : Copies (k + 1) P) : P :=
  h.1

theorem copies_iff {k : Nat} {P : Prop} (hk : 0 < k) : Copies k P ↔ P := by
  cases k with
  | zero => cases hk
  | succ k => exact ⟨fun h => h.1, fun h => copies_of (k + 1) h⟩

/-! ## Effective structural core & erasure (`Core.bend`) -/

-- [impl->req~clafer-effective-core~1]
structure BendCore (n : Nat) where
  family : BendMCSFamilies.Code (Index n)
  id : Index n → DeclId
  group : Index n → Range

namespace BendCore

-- [impl->req~clafer-effective-core~1]
noncomputable def decodeWith {n m : Nat} (e : Index n ≃ Fin m) (core : BendCore n) :
    EffectiveCore m where
  family := reindexFamily e core.family.decode
  id d := core.id (e.symm d)
  group d := core.group (e.symm d)

noncomputable def decode {n : Nat} (core : BendCore n) : EffectiveCore n :=
  core.decodeWith (finEquiv n)

@[simp] theorem decodeWith_id {n m : Nat} (e : Index n ≃ Fin m) (core : BendCore n)
    (d : Fin m) : (core.decodeWith e).id d = core.id (e.symm d) :=
  rfl

@[simp] theorem decodeWith_group {n m : Nat} (e : Index n ≃ Fin m) (core : BendCore n)
    (d : Fin m) : (core.decodeWith e).group d = core.group (e.symm d) :=
  rfl

-- [proof->req~clafer-structural-satisfaction~1]
theorem ancestor_iff_bounded {n : Nat} (m : EffectiveCore n) (d e : Fin n) :
    m.Ancestor d e ↔ ∃ k : Fin n, (m.next^[k.val]) d = e := by
  rw [m.ancestor_iff_iterate]
  exact ⟨EffectiveCore.iterate_bounded m.next d e, fun ⟨k, hk⟩ => ⟨k.val, hk⟩⟩

end BendCore

-- [impl->req~clafer-effective-core~1]
noncomputable def erase {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (_inp : BendCompileStructure.Input a) : BendCore a.entries.length where
  family := familyCode a rootFallback
  id := BendCompileStructure.sourceId a
  group c := (listAt a.entries c).declaration.group.effective.range

-- [proof->req~clafer-effective-core~1]
theorem erase_decodeWith_eq {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) :
    (erase rootFallback inp).decodeWith (occToDecode a) =
      EffectiveCore.erase (BendCompileStructure.decodeInput inp) := by
  have hfam := familyCode_decode_eq rootFallback (BendCompileStructure.decodeInput inp)
  have hid : (fun d : Fin a.decode.entries.length =>
      BendCompileStructure.sourceId a ((occToDecode a).symm d)) =
      Clafer.Compile.sourceId a.decode := by
    funext d
    let c := (occToDecode a).symm d
    have hc : occToDecode a c = d := (occToDecode a).apply_symm_apply d
    have hloc := listAt_entries_decode a c
    rw [hc] at hloc
    change (listAt a.entries c).declaration.id = (a.decode.at d).declaration.id
    rw [← hloc]
    rfl
  have hgrp : (fun d : Fin a.decode.entries.length =>
      (listAt a.entries ((occToDecode a).symm d)).declaration.group.effective.range) =
      (fun d : Fin a.decode.entries.length =>
        (a.decode.at d).declaration.group.effective.range) := by
    funext d
    let c := (occToDecode a).symm d
    have hc : occToDecode a c = d := (occToDecode a).apply_symm_apply d
    have hloc := listAt_entries_decode a c
    rw [hc] at hloc
    change (listAt a.entries c).declaration.group.effective.range =
      (a.decode.at d).declaration.group.effective.range
    rw [← hloc]
    rfl
  unfold BendCore.decodeWith erase EffectiveCore.erase
  simp only [hfam, hid, hgrp]

-- [proof->req~clafer-effective-core~1]
theorem erase_wellFormed {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) :
    ((erase rootFallback inp).decodeWith (occToDecode a)).WellFormed := by
  rw [erase_decodeWith_eq]
  exact EffectiveCore.erase_wellFormed (BendCompileStructure.decodeInput inp)

-- [proof->req~clafer-effective-core~1]
theorem erase_shape {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) (c : Occ a) :
    (((erase rootFallback inp).decodeWith (occToDecode a)).family.shape (occToDecode a c)) =
      (a.decode.at (occToDecode a c)).shape := by
  rw [erase_decodeWith_eq]
  exact EffectiveCore.erase_shape (BendCompileStructure.decodeInput inp) (occToDecode a c)

/-! ## Pairwise-uniqueness & branch-selected `Structural` clauses (`Structural.bend`) -/

-- [impl->req~clafer-structural-satisfaction~1]
def BendUniqueParent {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x : U) : Prop :=
  ∃ p, s.contains d p x ∧ ∀ p₁ p₂, s.contains d p₁ x → s.contains d p₂ x → p₁ = p₂

def BendParents {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d c, m.family.parent d = some c → ∀ x, x ∈ s.head d → BendUniqueParent s d x

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendUniqueParent_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x : U) :
    BendUniqueParent s d x ↔ ∃! p, s.contains d p x := by
  constructor
  · rintro ⟨p, hpx, huniq⟩
    exact ⟨p, hpx, fun p' hp' => huniq p' p hp' hpx⟩
  · rintro ⟨p, hpx, huniq⟩
    exact ⟨p, hpx, fun p₁ p₂ h₁ h₂ => (huniq p₁ h₁).trans (huniq p₂ h₂).symm⟩

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendParents_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) :
    BendParents m s ↔ s.Parents m := by
  unfold BendParents Configuration.Parents
  simp only [bendUniqueParent_iff]

-- [impl->req~clafer-structural-satisfaction~1]
def BendUniqueDeref {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x : U) : Prop :=
  ∃ t, s.deref d x t ∧ ∀ t₁ t₂, s.deref d x t₁ → s.deref d x t₂ → t₁ = t₂

def BendReferences {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d c, (m.family.reference d).target = some c → ∀ x, x ∈ s.head d → BendUniqueDeref s d x

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendUniqueDeref_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x : U) :
    BendUniqueDeref s d x ↔ ∃! t, s.deref d x t := by
  constructor
  · rintro ⟨t, hxt, huniq⟩
    exact ⟨t, hxt, fun t' ht' => huniq t' t ht' hxt⟩
  · rintro ⟨t, hxt, huniq⟩
    exact ⟨t, hxt, fun t₁ t₂ h₁ h₂ => (huniq t₁ h₁).trans (huniq t₂ h₂).symm⟩

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendReferences_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) :
    BendReferences m s ↔ s.References m := by
  unfold BendReferences Configuration.References
  simp only [bendUniqueDeref_iff]

/-- Indexed branch selector matching `Choice.Select(2n, ...)` in `Structural.KeyAntecedent`:
an affine callback is consumed in one selected branch without duplication. -/
-- [impl->req~clafer-structural-satisfaction~1]
def BendKeyBranch {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x y : U) : Fin 2 → Prop
  | ⟨0, _⟩ => ∃ p, s.contains d p x ∧ s.contains d p y
  | ⟨1, _⟩ => ∃ t, s.deref d x t ∧ s.deref d y t

def BendKeyAntecedent {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d : Fin n) (x y : U) : Prop :=
  x ∈ s.head d ∧ y ∈ s.head d ∧ ∀ j : Fin 2, BendKeyBranch s d x y j

def BendKeys {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d, (m.family.reference d).kind = .referenceSet →
    ∀ x y, BendKeyAntecedent s d x y → x = y

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendKeys_iff_of_typed {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) :
    BendKeys m s ↔ s.Keys m := by
  constructor
  · intro h d hk p t x y hpx hxt hpy hyt
    apply h d hk x y
    refine ⟨(typed.1 d p x hpx).1, (typed.1 d p y hpy).1, ?_⟩
    intro j
    fin_cases j
    · exact ⟨p, hpx, hpy⟩
    · exact ⟨t, hxt, hyt⟩
  · intro h d hk x y ⟨_, _, hsel⟩
    obtain ⟨p, hpx, hpy⟩ := hsel ⟨0, by decide⟩
    obtain ⟨t, hxt, hyt⟩ := hsel ⟨1, by decide⟩
    exact h d hk p t x y hpx hxt hpy hyt

/-! ## Abstract coverage tables, reachability & ambient object renaming -/

def AbstractCoverTable {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d, m.family.isAbstract d = true →
    ∀ x, x ∈ s.head d → ∃ c, m.family.super c = some d ∧ x ∈ s.head c

def ParentStepTable {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d p, m.family.parent d = some p →
    ∀ x, x ∈ s.head d → ∃ y, s.contains d y x ∧ y ∈ s.head p

theorem abstractCoverTable_of_abstracts {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (ha : s.Abstracts m) :
    AbstractCoverTable m s :=
  fun d hd => (ha d hd).1

theorem parentStepTable_of_typed_parents {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) (parents : s.Parents m) :
    ParentStepTable m s := by
  intro d p hp x hx
  obtain ⟨y, hy, _⟩ := parents d p hp x hx
  obtain ⟨_, c, hc, hcy⟩ := typed.1 d y x hy
  have hcp : c = p := Option.some.inj (hc.symm.trans hp)
  subst hcp
  exact ⟨y, hy, hcy⟩

-- [proof->req~clafer-structural-satisfaction~1]
theorem reachability_from_tables {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (wf : m.WellFormed) (sup : m.Supported)
    (rooted : s.Rooted m) (covTab : AbstractCoverTable m s)
    (parTab : ParentStepTable m s) (x : U) : s.Reaches x := by
  have hconc : ∀ {d : Fin n} {z : U}, z ∈ s.head d →
      ∃ c, z ∈ s.head c ∧ m.family.isAbstract c = false := by
    intro d z hz
    classical
    obtain ⟨rank, hr⟩ := wf.1.super_rank
    let members := Finset.univ.filter (fun c => z ∈ s.head c)
    obtain ⟨c, hc, hmax⟩ := members.exists_max_image rank ⟨d, by simp [members, hz]⟩
    have hcz : z ∈ s.head c := (Finset.mem_filter.mp hc).2
    refine ⟨c, hcz, ?_⟩
    cases hab : m.family.isAbstract c with
    | false => rfl
    | true =>
      obtain ⟨e, he, hez⟩ := covTab c hab z hcz
      have hle := hmax e (by simp [members, hez])
      have hlt := hr e c he
      omega
  have hwalk : ∀ k, ∀ d, ∀ (depth : Fin n → Nat),
      (∀ a b, m.family.parent a = some b → depth b < depth a) →
      depth d = k → ∀ z, z ∈ s.head d → m.family.isAbstract d = false → s.Reaches z := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d depth hr hdepth z hz hd
      by_cases hroot : d = m.family.root
      · subst hroot
        have he := (rooted.1 z).mp hz
        subst he
        exact Relation.ReflTransGen.refl
      · cases hp : m.family.parent d with
        | none =>
          have hab := wf.1.parentless_abstract d hp hroot
          simp [hd] at hab
        | some p =>
          obtain ⟨y, hy, hyp⟩ := parTab d p hp z hz
          have hpa : m.family.isAbstract p = false := by
            cases ha : m.family.isAbstract p with
            | false => rfl
            | true => exact ((sup.2.1 p ha).2.2.1 d hp).elim
          have hyreach := ih (depth p) (by have := hr d p hp; omega) p depth hr rfl y hyp hpa
          exact hyreach.tail ⟨d, hy⟩
  rcases rooted.2.2 x with rfl | ⟨d, _, hd⟩
  · exact Relation.ReflTransGen.refl
  · obtain ⟨c, hc, ha⟩ := hconc hd
    obtain ⟨depth, hr⟩ := wf.1.parent_rank
    exact hwalk (depth c) c depth hr rfl x hc ha

-- [impl->req~clafer-structural-satisfaction~1]
structure AmbientBijection (U V : Type) where
  forth : U → V
  back : V → U

namespace AmbientBijection

def Rel {U V : Type} (bij : AmbientBijection U V) (u : U) (v : V) : Prop :=
  bij.forth u = v ∧ bij.back v = u

def Valid {U V : Type} (bij : AmbientBijection U V) : Prop :=
  (∀ us : List U, ∃ vs : List V, List.Forall₂ bij.Rel us vs) ∧
  (∀ vs : List V, ∃ us : List U, List.Forall₂ bij.Rel us vs)

def ofEquiv {U V : Type} (e : U ≃ V) : AmbientBijection U V :=
  ⟨e.toFun, e.invFun⟩

-- [proof->req~clafer-structural-satisfaction~1]
theorem valid_iff {U V : Type} (bij : AmbientBijection U V) :
    bij.Valid ↔ (∀ u, bij.back (bij.forth u) = u) ∧ (∀ v, bij.forth (bij.back v) = v) := by
  constructor
  · rintro ⟨hf, hb⟩
    refine ⟨?_, ?_⟩
    · intro u
      obtain ⟨vs, hrel⟩ := hf [u]
      cases hrel with
      | cons hu _ => exact hu.1 ▸ hu.2
    · intro v
      obtain ⟨us, hrel⟩ := hb [v]
      cases hrel with
      | cons hv _ => exact hv.2 ▸ hv.1
  · rintro ⟨hleft, hright⟩
    refine ⟨?_, ?_⟩
    · intro us
      refine ⟨us.map bij.forth, ?_⟩
      induction us with
      | nil => exact .nil
      | cons u ut ih => exact .cons ⟨rfl, hleft u⟩ ih
    · intro vs
      refine ⟨vs.map bij.back, ?_⟩
      induction vs with
      | nil => exact .nil
      | cons v vt ih => exact .cons ⟨hright v, rfl⟩ ih

noncomputable def toEquiv {U V : Type} (bij : AmbientBijection U V) (hv : bij.Valid) :
    U ≃ V where
  toFun := bij.forth
  invFun := bij.back
  left_inv := (bij.valid_iff.mp hv).1
  right_inv := (bij.valid_iff.mp hv).2

theorem ofEquiv_valid {U V : Type} (e : U ≃ V) : (ofEquiv e).Valid :=
  (ofEquiv e).valid_iff.mpr ⟨e.left_inv, e.right_inv⟩

end AmbientBijection

-- [proof->req~clafer-structural-satisfaction~1]
theorem structural_rename_correspondence {n : Nat} {U V : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (bij : AmbientBijection U V)
    (bvs : Copies 18 bij.Valid) :
    StructuralSatisfies m (s.rename (bij.toEquiv (copies_head bvs))) ↔
      StructuralSatisfies m s :=
  structural_rename m s (bij.toEquiv (copies_head bvs))

/-! ## Aggregate abstract multiplicity (`AbstractMultiplicity.bend`) -/

-- [impl->req~abstract-multiplicity~1]
def BatchHeadSubset {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d a : Fin n) : Prop :=
  ∀ xs : List {x : U // x ∈ s.head d},
    ∃ ys : List {x : U // x ∈ s.head a},
      List.Forall₂ (fun x y => x.val = y.val) xs ys

-- [proof->req~abstract-multiplicity~1]
theorem batchHeadSubset_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (d a : Fin n) :
    BatchHeadSubset s d a ↔ s.head d ⊆ s.head a := by
  constructor
  · intro h x hx
    obtain ⟨ys, hrel⟩ := h [⟨x, hx⟩]
    rcases ys with _ | ⟨y, _⟩
    · cases hrel
    · cases hrel with
      | cons hxy _ =>
        have hval : x = y.val := hxy
        rw [hval]
        exact y.property
  · intro hsub xs
    refine ⟨xs.map (fun x => ⟨x.val, hsub x.property⟩), ?_⟩
    induction xs with
    | nil => exact .nil
    | cons x xt ih => exact .cons rfl ih

-- [proof->req~abstract-multiplicity~1]
theorem subview_upper_batch {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    {d a : Fin n} {lo hi : Nat} (subset : BatchHeadSubset s d a)
    (bound : AbstractMultiplicity.Global s a ⟨lo, .finite hi⟩) :
    Nonempty ({x // x ∈ s.head d} ↪ Fin hi) :=
  AbstractMultiplicity.subview_upper s ((batchHeadSubset_iff s d a).mp subset) bound

/-! ## Batched relational interpretation witnesses & local MCS bridge (`Interpret.bend`, `Bridge.bend`) -/

def BatchContainsHeads {n : Nat} {U : Type} (s : Configuration (Fin n) U) : Prop :=
  ∀ d p (ys : List {x : U // s.contains d p x}),
    ∀ y ∈ ys, y.val ∈ s.head d

theorem batchContainsHeads_of_typed {n : Nat} {U : Type} {m : EffectiveCore n}
    {s : Configuration (Fin n) U} (typed : s.Typed m) :
    BatchContainsHeads s :=
  fun d p _ y _ => (typed.1 d p y.val y.property).1

structure DerefStep {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (d : Fin n) (x : U) where
  target : U
  in_deref : s.deref d x target
  in_target_head : target ∈ s.head ((m.family.reference d).target.getD d)

def BatchDerefTargets {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d t, (m.family.reference d).target = some t →
    ∀ xs : List U, (∀ x ∈ xs, x ∈ s.head d) →
      ∃ steps : List (Σ x : U, DerefStep m s d x),
        steps.map Sigma.fst = xs

theorem batchDerefTargets_of_typed_refs {n : Nat} {U : Type} {m : EffectiveCore n}
    {s : Configuration (Fin n) U} (typed : s.Typed m) (refs : s.References m) :
    BatchDerefTargets m s := by
  intro d t ht xs hxs
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xt ih =>
    obtain ⟨rest, hrest⟩ := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
    have hx : x ∈ s.head d := hxs x List.mem_cons_self
    obtain ⟨tu, hxt, _⟩ := refs d t ht x hx
    obtain ⟨_, c, hc, hct⟩ := typed.2 d x tu hxt
    have hct_eq : c = t := Option.some.inj (hc.symm.trans ht)
    subst hct_eq
    have hmem : tu ∈ s.head ((m.family.reference d).target.getD d) := by
      simpa [ht] using hct
    exact ⟨⟨x, ⟨tu, hxt, hmem⟩⟩ :: rest, congrArg (List.cons x) hrest⟩

def BendLocalConditions {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  s.Inherits m ∧ BendParents m s ∧ BendReferences m s ∧ BendKeys m s ∧ s.Multiplicities m

theorem bendLocalConditions_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) :
    BendLocalConditions m s ↔ s.LocalConditions m := by
  unfold BendLocalConditions Configuration.LocalConditions
  rw [bendParents_iff, bendReferences_iff, bendKeys_iff_of_typed m s typed]

-- [impl->req~clafer-structural-satisfaction~1]
def BendStructuralSatisfies {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) : Prop :=
  s.Typed m ∧ s.Rooted m ∧ s.Inherits m ∧ s.Abstracts m ∧
    BendParents m s ∧ BendReferences m s ∧ BendKeys m s ∧
    s.Multiplicities m ∧ s.Groups m ∧ s.DeclarationDisjoint m

-- [proof->req~clafer-structural-satisfaction~1]
theorem bendStructuralSatisfies_iff {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) :
    BendStructuralSatisfies m s ↔ StructuralSatisfies m s := by
  constructor
  · rintro ⟨ht, hro, hinh, hab, hpa, hre, hke, hmu, hgr, hdd⟩
    exact ⟨ht, hro, hinh, hab,
      (bendParents_iff m s).mp hpa,
      (bendReferences_iff m s).mp hre,
      (bendKeys_iff_of_typed m s ht).mp hke,
      hmu, hgr, hdd⟩
  · rintro ⟨ht, hro, hinh, hab, hpa, hre, hke, hmu, hgr, hdd⟩
    exact ⟨ht, hro, hinh, hab,
      (bendParents_iff m s).mpr hpa,
      (bendReferences_iff m s).mpr hre,
      (bendKeys_iff_of_typed m s ht).mpr hke,
      hmu, hgr, hdd⟩

-- [proof->req~clafer-structural-satisfaction~1]
theorem structural_model_correspondence {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (wf : m.WellFormed) (sup : m.Supported) :
    BendStructuralSatisfies m s ↔
      s.Typed m ∧ s.GlobalConditions m ∧
        (interpretation U).IsModel (localFormulas m.family).diagram (s.interpret m) := by
  rw [bendStructuralSatisfies_iff]
  exact s.structural_model_iff m wf sup

-- [proof->req~clafer-effective-core~1]
theorem erasure_correspondence_bend {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a)
    (h : Clafer.Semantics.ConstraintFree a.decode)
    (sup : ((erase rootFallback inp).decodeWith (occToDecode a)).Supported)
    {U : Type} (s : Configuration a.decode.Occurrence U) :
    SatisfiesAST (BendCompileStructure.decodeInput inp) h s ↔
      BendStructuralSatisfies ((erase rootFallback inp).decodeWith (occToDecode a)) s := by
  rw [bendStructuralSatisfies_iff, erase_decodeWith_eq]
  exact Clafer.Semantics.erasure_correspondence (BendCompileStructure.decodeInput inp)
    h (by rwa [← erase_decodeWith_eq]) s

/-! ## `SpanModel` table alignment, inverse witness extraction & normalization (`Normalization.bend`) -/

structure ModelTable {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U) where
  extent : Fin n → Set U
  head : ∀ d : Fin n, Span (extent ((m.family.parent d).getD d)) (extent d)
  deref : ∀ d : Fin n, Span (extent d) (extent ((m.family.reference d).target.getD d))

def TableAligned {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U)
    (tab : ModelTable m g) : Prop :=
  (∀ d, tab.extent d = SpanModel.extent m g d) ∧
  (∃ h_ext : tab.extent = SpanModel.extent m g,
    (∀ d, h_ext ▸ tab.head d = SpanModel.head m g d) ∧
    (∀ d, h_ext ▸ tab.deref d = SpanModel.deref m g d))

def canonicalModelTable {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U) :
    ModelTable m g where
  extent := SpanModel.extent m g
  head := SpanModel.head m g
  deref := SpanModel.deref m g

theorem canonicalModelTable_aligned {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U) :
    TableAligned m g (canonicalModelTable m g) :=
  ⟨fun _ => rfl, ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩

noncomputable def normalizeTable {n : Nat} {U : Type} {m : EffectiveCore n}
    {g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U}
    (tab : ModelTable m g) (root : U) : Configuration (Fin n) U where
  root := root
  head := tab.extent
  contains d := SpanModel.ambient (tab.head d)
  deref d := SpanModel.ambient (tab.deref d)

theorem normalizeTable_eq {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U)
    (tab : ModelTable m g) (root : U) (aligned : TableAligned m g tab) :
    normalizeTable tab root = SpanModel.normalize m g root := by
  rcases tab with ⟨ext_f, head_f, deref_f⟩
  obtain ⟨_, ⟨h_ext, h_head, h_deref⟩⟩ := aligned
  dsimp at h_ext
  subst h_ext
  have hh : head_f = SpanModel.head m g := funext h_head
  have hd : deref_f = SpanModel.deref m g := funext h_deref
  subst hh
  subst hd
  rfl

def LocalInverseWitnesses {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U) : Prop :=
  ∀ (d : Fin n) (hp : (m.family.shape d).hasParent = true),
    Inverse (SpanModel.map m g d ⟨.head, hp⟩) (SpanModel.map m g d ⟨.parent, hp⟩)

theorem localInverseWitnesses_of_model {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U)
    (model : (interpretation U).IsModel (localFormulas m.family).diagram g) :
    LocalInverseWitnesses m g :=
  fun d hp => SpanModel.holds m g model (.inverse d hp)

-- [proof->req~clafer-structural-satisfaction~1]
theorem normalize_satisfies_bend {n : Nat} {U : Type} (m : EffectiveCore n)
    (wf : m.WellFormed) (sup : m.Supported)
    (g : m.family.canonicalRoles.graph ⥤q semanticGraph.{0,0} U)
    (tab : ModelTable m g) (root : U) (aligned : TableAligned m g tab)
    (glob : (normalizeTable tab root).GlobalConditions m)
    (models : Copies 63 ((interpretation U).IsModel (localFormulas m.family).diagram g))
    (_iws : Copies 16 (LocalInverseWitnesses m g)) :
    BendStructuralSatisfies m (normalizeTable tab root) := by
  rw [bendStructuralSatisfies_iff, normalizeTable_eq m g tab root aligned]
  have glob_norm : (SpanModel.normalize m g root).GlobalConditions m := by
    rwa [← normalizeTable_eq m g tab root aligned]
  exact SpanModel.normalize_satisfies m g root (copies_head models) wf sup glob_norm

end Clafer.BendStructuralSemantics
