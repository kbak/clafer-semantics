module

public import Clafer.Semantics.RealizationLocal
public import Clafer.Semantics.RealizationCompatibility
public import Clafer.BendCompileGroups

/-!
# Selected inherited realization core, local-bank model and compatibility

SoSyM §5.3.4–5.3.5, §5.5, §6.2.4–6.2.5, Appendices 5–6, and the accepted
D2/D4/D6 clarification in `docs/inherited-realization.md`, mirroring
`bend/Clafer/inherited_realization/`.

Proves mathematical correspondence between the Bend representations:
- `BendRealizationCore` retaining authored abstractness provenance alongside
  `BendStructuralSemantics.BendCore` (`ofInput`, `forget_input`, `ofInput_decodeWith_eq`),
- `BendSelected` and explicit finite realization rank `BendRank` (D2/D4),
- `BendAbstracts` (`ExplicitCoverTable` and `ExplicitSiblingDisjoint`, Q8) and
  `BendGroups` (`BendHolds` on realized ordinary fields, D6),
- `BendSatisfies` whole-model satisfaction with #87 declaration disjointness,
- contextual views `BendView`, `BendContains`, `BendDeref` and contextual laws
  (parent coverage, sibling-alternative disjointness, parametric constraint transport,
  unique ownership/dereference, inherited child-view identity),
- restricted span views `headView`, `derefView`, `parentView`, `targetView`, and
  link-preserving Q1 forgetful injection `targetLink`,
- grounded containment reachability (`reaches_from_tables`, `reaches`),
- local-bank model equivalence beyond the guarded leaf-super fragment
  (`local_model`, `local_model_iff`, `satisfies_local_model_iff`), and
- compatibility with the guarded supported structural checker (`strict_ancestor_abstract`,
  `guarded_flags`, `guarded_groups`, `guarded_compatibility`,
  `supported_input_compatibility`, `supported_checker_compatibility`),

and the canonical definitions and theorems in `Clafer.Semantics.Realization`.
-/

@[expose] public noncomputable section

namespace Clafer.BendInheritedRealization
open CategoryTheory DPGraph DPGraph.Predicates DPGraph.BendMultiplicityBounds
open DPGraph.BendPredicateSignature
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Semantics.Realization
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendCompileStructure Clafer.BendStructuralSemantics Clafer.BendCompileGroups

/-! ## Section 1: Inherited-Realization Core & Authored Provenance -/

-- [impl->req~clafer-inherited-realization~1]
/-- Inherited-realization core retaining authored abstractness provenance alongside
the erased Bend structural core (D2 in `docs/inherited-realization.md`).
Authored abstractness is read from retained AST metadata, never reconstructed
from the erased effective `isAbstract` flag. -/
structure BendRealizationCore (n : Nat) where
  effective : BendCore n
  explicitAbstract : Index n → Bool

namespace BendRealizationCore

-- [impl->req~clafer-inherited-realization~1]
/-- Decode a Bend inherited-realization core along an explicit index equivalence. -/
def decodeWith {n m : Nat} (e : Index n ≃ Fin m) (core : BendRealizationCore n) :
    Realization.Core m where
  toEffectiveCore := core.effective.decodeWith e
  explicitAbstract d := core.explicitAbstract (e.symm d)

/-- Decode a Bend inherited-realization core along the canonical `Index n ≃ Fin n` equivalence. -/
def decode {n : Nat} (core : BendRealizationCore n) : Realization.Core n :=
  core.decodeWith (finEquiv n)

@[simp] theorem decodeWith_toEffectiveCore {n m : Nat} (e : Index n ≃ Fin m)
    (core : BendRealizationCore n) :
    (core.decodeWith e).toEffectiveCore = core.effective.decodeWith e := rfl

@[simp] theorem decode_toEffectiveCore {n : Nat} (core : BendRealizationCore n) :
    core.decode.toEffectiveCore = core.effective.decode := rfl

@[simp] theorem decodeWith_explicitAbstract {n m : Nat} (e : Index n ≃ Fin m)
    (core : BendRealizationCore n) (d : Fin m) :
    (core.decodeWith e).explicitAbstract d = core.explicitAbstract (e.symm d) := rfl

@[simp] theorem decode_explicitAbstract {n : Nat} (core : BendRealizationCore n) (d : Fin n) :
    core.decode.explicitAbstract d = core.explicitAbstract ((finEquiv n).symm d) := rfl

-- [impl->req~clafer-inherited-realization~1]
/-- Project a resolved Bend AST compile input to `BendRealizationCore`, retaining
each declaration's original `authoredAbstract` flag without reconstructing it
from effective `isAbstract` (SoSyM §5.3.4–5.3.5, D2). -/
def ofInput {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) : BendRealizationCore a.entries.length where
  effective := BendStructuralSemantics.erase rootFallback inp
  explicitAbstract c := (listAt a.entries c).declaration.authoredAbstract

-- [proof->req~clafer-inherited-realization~1]
@[simp] theorem forget_input {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) :
    (ofInput rootFallback inp).effective = BendStructuralSemantics.erase rootFallback inp := rfl

-- [proof->req~clafer-inherited-realization~1]
/-- Decoding `BendRealizationCore.ofInput` along `occToDecode` agrees identically
with canonical `Realization.Core.ofInput` on the decoded Compile input. -/
theorem ofInput_decodeWith_eq {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) :
    (ofInput rootFallback inp).decodeWith (occToDecode a) =
      Realization.Core.ofInput (BendCompileStructure.decodeInput inp) := by
  have heff := erase_decodeWith_eq rootFallback inp
  have hexp : (fun d : Fin a.decode.entries.length =>
      (listAt a.entries ((occToDecode a).symm d)).declaration.authoredAbstract) =
      (fun d : Fin a.decode.entries.length =>
        (a.decode.at d).declaration.authoredAbstract) := by
    funext d
    let c := (occToDecode a).symm d
    have hc : occToDecode a c = d := (occToDecode a).apply_symm_apply d
    have hloc := listAt_entries_decode a c
    rw [hc] at hloc
    change (listAt a.entries c).declaration.authoredAbstract =
      (a.decode.at d).declaration.authoredAbstract
    rw [← hloc]
    rfl
  unfold decodeWith ofInput Realization.Core.ofInput
  simp only [heff, hexp]

-- [proof->req~clafer-inherited-realization~1]
theorem forget_input_decodeWith {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a) :
    ((ofInput rootFallback inp).decodeWith (occToDecode a)).toEffectiveCore =
      EffectiveCore.erase (BendCompileStructure.decodeInput inp) := by
  rw [ofInput_decodeWith_eq]
  exact Realization.Core.forget_input (BendCompileStructure.decodeInput inp)

end BendRealizationCore

/-! ## Section 2: Selected Realization Fragment & Finite Rank (`BendSelected`, `BendRank`) -/

-- [impl->req~clafer-inherited-realization~1]
/-- Explicit finite realization rank witness excluding recursive realization islands
(SoSyM §5.3.4–5.3.5, `docs/inherited-realization.md` D2/D4). Rank strictly
decreases from an explicit abstract type to each direct subtype and from an
ordinary declaration to its parent. -/
structure BendRank {n : Nat} (m : Realization.Core n) where
  rank : Fin n → Nat
  sub_lt : ∀ d c, m.explicitAbstract d = true → m.family.super c = some d → rank c < rank d
  parent_lt : ∀ d p, m.explicitAbstract d = false → m.family.parent d = some p → rank p < rank d

-- [impl->req~clafer-inherited-realization~1]
/-- Bend formulation of the Appendix 6 selected realization fragment (`Core.Selected`):
only parentless explicit abstracts, basic explicit super targets, parented
references, and a finite realization rank are admitted (D2/D4). -/
def BendSelected {n : Nat} (m : Realization.Core n) : Prop :=
  (∀ d, m.explicitAbstract d = true →
    m.family.isAbstract d = true ∧ m.family.parent d = none) ∧
  (∀ d, m.family.parent d = none → m.family.isAbstract d = true →
    m.explicitAbstract d = true) ∧
  (∀ d c, m.family.super d = some c →
    m.explicitAbstract c = true ∧ m.family.reference c = .basic) ∧
  (∀ d t, (m.family.reference d).target = some t → ∃ p, m.family.parent d = some p) ∧
  Nonempty (BendRank m)

-- [proof->req~clafer-inherited-realization~1]
/-- Exact equivalence between `BendSelected` and canonical `Realization.Core.Selected`. -/
theorem bendSelected_iff {n : Nat} (m : Realization.Core n) :
    BendSelected m ↔ m.Selected := by
  unfold BendSelected Realization.Core.Selected
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · constructor
    · intro h d t ht
      obtain ⟨p, hp⟩ := h d t ht
      simp [hp]
    · intro h d t ht
      have hsome := h d t ht
      cases hp : m.family.parent d with
      | none => simp [hp] at hsome
      | some p => exact ⟨p, rfl⟩
  · constructor
    · rintro ⟨⟨rk, hsub, hpar⟩⟩
      exact ⟨rk, hsub, hpar⟩
    · rintro ⟨rk, hsub, hpar⟩
      exact ⟨⟨rk, hsub, hpar⟩⟩

/-! ## Section 3: Explicit Abstracts, Realized-Field Groups & Whole Satisfaction -/

-- [impl->req~clafer-inherited-realization~1]
/-- Explicit-abstract coverage table: every object in an authored explicit
abstract head is covered by at least one direct explicit subtype head (D2, Q8).
Ordinary effective-abstract field templates are not emptied by this clause. -/
def ExplicitCoverTable {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d, m.explicitAbstract d = true →
    ∀ x, x ∈ s.head d → ∃ c, m.family.super c = some d ∧ x ∈ s.head c

-- [impl->req~clafer-inherited-realization~1]
/-- Common-target direct subtype disjointness for authored explicit abstracts
(SoSyM §5.3.4/§5.5, accepted Q8). -/
def ExplicitSiblingDisjoint {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d, m.explicitAbstract d = true →
    ∀ c e, m.family.super c = some d → m.family.super e = some d → c ≠ e →
      ∀ x, ¬ (x ∈ s.head c ∧ x ∈ s.head e)

-- [impl->req~clafer-inherited-realization~1]
/-- Bend explicit-abstract satisfaction separating cover table from sibling
disjointness, matching canonical `Realization.Abstracts`. -/
def BendAbstracts {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) : Prop :=
  ExplicitCoverTable m s ∧ ExplicitSiblingDisjoint m s

-- [proof->req~clafer-inherited-realization~1]
theorem bendAbstracts_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) :
    BendAbstracts m s ↔ Realization.Abstracts m s := by
  unfold BendAbstracts ExplicitCoverTable ExplicitSiblingDisjoint Realization.Abstracts
  constructor
  · rintro ⟨hcov, hdisj⟩ d hd
    exact ⟨hcov d hd, hdisj d hd⟩
  · intro h
    exact ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩

-- [proof->req~clafer-inherited-realization~1]
theorem bendAbstracts_generic {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore) :
    BendAbstracts m s ↔
      ∀ d, m.explicitAbstract d = true →
        Cover (s.abstractFan m.toEffectiveCore inh d) ∧
        DPGraph.Predicates.Disjoint (s.abstractFan m.toEffectiveCore inh d) :=
  (bendAbstracts_iff m s).trans (Realization.abstracts_generic m s inh)

-- [proof->req~clafer-inherited-realization~1]
/-- An authored explicit abstract leaf with no direct subtypes has empty extent (D2). -/
theorem explicit_leaf_empty {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (h : BendAbstracts m s) (d : Fin n)
    (hd : m.explicitAbstract d = true) (leaf : ∀ c, m.family.super c ≠ some d) :
    s.head d = ∅ :=
  Realization.explicit_leaf_empty m s ((bendAbstracts_iff m s).mp h) d hd leaf

-- [impl->req~clafer-inherited-realization~1]
/-- Bend realized-field group obligation: enforces `BendHolds` (key-head `Bounds`
over the ambient union of own and inherited child heads) on every declaration
with `explicitAbstract d = false`, including effectively abstract ordinary fields
such as `options.size` (D6 in `docs/inherited-realization.md`). -/
def BendGroups {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) : Prop :=
  ∀ d, m.explicitAbstract d = false → BendHolds m.family s d

-- [proof->req~clafer-inherited-realization~1]
theorem bendGroups_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) :
    BendGroups m s ↔ Realization.Groups m s := by
  unfold BendGroups Realization.Groups
  exact forall_congr' (fun d => imp_congr_right (fun _ => bendHolds_iff m.family s d))

-- [impl->req~clafer-inherited-realization~1]
/-- Bend whole-model satisfaction for selected inherited realization: combines
typedness, rootedness, `BendLocalConditions`, `BendAbstracts`, `BendGroups`,
and #87 `DeclarationDisjoint` (SoSyM §5.3.4–5.3.5, §5.5, Appendix 6, D2/D4/D6). -/
def BendSatisfies {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) : Prop :=
  s.Typed m.toEffectiveCore ∧ s.Rooted m.toEffectiveCore ∧
  BendLocalConditions m.toEffectiveCore s ∧ BendAbstracts m s ∧ BendGroups m s ∧
  s.DeclarationDisjoint m.toEffectiveCore

-- [proof->req~clafer-inherited-realization~1]
theorem bendSatisfies_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) :
    BendSatisfies m s ↔ Realization.Satisfies m s := by
  unfold BendSatisfies Realization.Satisfies
  constructor
  · rintro ⟨ht, hro, hloc, habs, hgrp, hdd⟩
    exact ⟨ht, hro,
      (bendLocalConditions_iff m.toEffectiveCore s ht).mp hloc,
      (bendAbstracts_iff m s).mp habs,
      (bendGroups_iff m s).mp hgrp,
      hdd⟩
  · rintro ⟨ht, hro, hloc, habs, hgrp, hdd⟩
    exact ⟨ht, hro,
      (bendLocalConditions_iff m.toEffectiveCore s ht).mpr hloc,
      (bendAbstracts_iff m s).mpr habs,
      (bendGroups_iff m s).mpr hgrp,
      hdd⟩

/-! ## Section 4: Contextual Views, Containment, Dereference & Contextual Laws -/

-- [impl->req~clafer-inherited-realization~1]
/-- Constructive witness that ambient object `x` belongs to the contextual view
of field `f` at context `q`: `x` is an existing member of `s.head f` owned by
an existing `owner ∈ s.head q` (D4 in `docs/inherited-realization.md`). -/
structure ViewWitness {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (x : U) : Type where
  in_field : x ∈ s.head f
  owner : U
  contains_owner : s.contains f owner x
  owner_in_context : owner ∈ s.head q

-- [impl->req~clafer-inherited-realization~1]
/-- Contextual classification of existing objects of field `f` at context `q`,
never a newly allocated occurrence (`Realization.View`, D4). -/
def BendView {n : Nat} {U : Type} (s : Configuration (Fin n) U) (f q : Fin n) : Set U :=
  {x | Nonempty (ViewWitness s f q x)}

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted containment relation matching `Realization.Contains`. -/
def BendContains {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (p x : U) : Prop :=
  p ∈ s.head q ∧ s.contains f p x

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted dereference relation matching `Realization.Deref`. -/
def BendDeref {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (x t : U) : Prop :=
  x ∈ BendView s f q ∧ s.deref f x t

-- [proof->req~clafer-inherited-realization~1]
theorem bendView_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (x : U) :
    x ∈ BendView s f q ↔ x ∈ Realization.View s f q := by
  constructor
  · rintro ⟨⟨hxf, p, hpx, hpq⟩⟩
    exact ⟨hxf, p, hpx, hpq⟩
  · rintro ⟨hxf, p, hpx, hpq⟩
    exact ⟨⟨hxf, p, hpx, hpq⟩⟩

-- [proof->req~clafer-inherited-realization~1]
theorem bendView_eq {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) :
    BendView s f q = Realization.View s f q :=
  Set.ext (bendView_iff s f q)

-- [proof->req~clafer-inherited-realization~1]
theorem bendContains_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (p x : U) :
    BendContains s f q p x ↔ Realization.Contains s f q p x := Iff.rfl

-- [proof->req~clafer-inherited-realization~1]
theorem bendDeref_iff {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (x t : U) :
    BendDeref s f q x t ↔ Realization.Deref s f q x t := by
  unfold BendDeref Realization.Deref
  rw [bendView_iff]

theorem bendDeref_eq {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) :
    BendDeref s f q = Realization.Deref s f q := by
  funext x t
  exact propext (bendDeref_iff s f q x t)

-- [proof->req~clafer-inherited-realization~1]
theorem ancestor_subset {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    {q p : Fin n} (path : BendAncestor m.family q p) :
    s.head q ⊆ s.head p :=
  Realization.ancestor_subset m s inh path.toAncestor

theorem view_subset {n : Nat} {U : Type} (s : Configuration (Fin n) U) (f q : Fin n) :
    BendView s f q ⊆ s.head f := by
  rw [bendView_eq]
  exact Realization.view_subset s f q

theorem view_mono {n : Nat} {U : Type} (s : Configuration (Fin n) U) (f : Fin n)
    {q p : Fin n} (h : s.head q ⊆ s.head p) :
    BendView s f q ⊆ BendView s f p := by
  rw [bendView_eq, bendView_eq]
  exact Realization.view_mono s f h

theorem same_parent_fiber {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q p : Fin n) (x : U) (hq : x ∈ s.head q) (hp : x ∈ s.head p) :
    BendContains s f q x = BendContains s f p x :=
  Realization.same_parent_fiber s f q p x hq hp

-- [proof->req~clafer-inherited-realization~1]
/-- Disjoint parent alternatives partition owned field fibers; ancestor and
descendant views may still intersect (D4). -/
theorem disjoint_views {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (parents : BendParents m.toEffectiveCore s)
    {f p q r : Fin n} (hf : m.family.parent f = some p)
    (disj : _root_.Disjoint (s.head q) (s.head r)) :
    _root_.Disjoint (BendView s f q) (BendView s f r) := by
  rw [bendView_eq, bendView_eq]
  exact Realization.disjoint_views m s ((bendParents_iff m.toEffectiveCore s).mp parents) hf disj

-- [proof->req~clafer-inherited-realization~1]
/-- Context coverage of a field is derived from actual parent coverage (D4). -/
theorem view_cover {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (typed : s.Typed m.toEffectiveCore)
    (parents : BendParents m.toEffectiveCore s) {f p : Fin n}
    (hf : m.family.parent f = some p) {I : Type} (contexts : I → Fin n)
    (cover : ∀ x, x ∈ s.head p → ∃ j, x ∈ s.head (contexts j)) :
    ∀ x, x ∈ s.head f → ∃ j, x ∈ BendView s f (contexts j) := by
  intro x hx
  obtain ⟨j, hj⟩ := Realization.view_cover m s typed
    ((bendParents_iff m.toEffectiveCore s).mp parents) hf contexts cover x hx
  exact ⟨j, (bendView_iff s f (contexts j) x).mpr hj⟩

-- [proof->req~clafer-inherited-realization~1]
/-- Explicit abstract parent coverage yields coverage of each owned field by
direct explicit subtype views (D2/D4). -/
theorem abstract_parent_cover {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (typed : s.Typed m.toEffectiveCore)
    (parents : BendParents m.toEffectiveCore s) (abs : BendAbstracts m s)
    {f p : Fin n} (hf : m.family.parent f = some p)
    (hp : m.explicitAbstract p = true) :
    ∀ x, x ∈ s.head f → ∃ c, m.family.super c = some p ∧ x ∈ BendView s f c := by
  intro x hx
  obtain ⟨c, hc, hvc⟩ := Realization.abstract_parent_cover m s typed
    ((bendParents_iff m.toEffectiveCore s).mp parents)
    ((bendAbstracts_iff m s).mp abs) hf hp x hx
  exact ⟨c, hc, (bendView_iff s f c x).mpr hvc⟩

-- [proof->req~clafer-inherited-realization~1]
/-- Parametric scope transport to subtypes along `BendAncestor`, without
assuming a general expression evaluator (D4/D6). -/
theorem constraint_on_subtype {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    {q p : Fin n} (path : BendAncestor m.family q p)
    (body : U → Prop) (h : ∀ x, x ∈ s.head p → body x) :
    ∀ x, x ∈ s.head q → body x :=
  Realization.constraint_on_subtype m s inh path.toAncestor body h

-- [proof->req~clafer-inherited-realization~1]
/-- Parametric scope transport to contextual field views (D4/D6). -/
theorem constraint_on_view {n : Nat} {U : Type} (s : Configuration (Fin n) U)
    (f q : Fin n) (body : U → Prop) (h : ∀ x, x ∈ s.head f → body x) :
    ∀ x, x ∈ BendView s f q → body x := by
  rw [bendView_eq]
  exact Realization.constraint_on_view s f q body h

-- [proof->req~clafer-inherited-realization~1]
theorem context_parents_unique {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (parents : BendParents m.toEffectiveCore s)
    {f p q : Fin n} (hf : m.family.parent f = some p) {x : U}
    (hx : x ∈ BendView s f q) :
    ∃ y, BendContains s f q y x ∧
      ∀ y₁ y₂, BendContains s f q y₁ x → BendContains s f q y₂ x → y₁ = y₂ := by
  obtain ⟨y, hy, huniq⟩ := Realization.context_parents m s
    ((bendParents_iff m.toEffectiveCore s).mp parents) hf ((bendView_iff s f q x).mp hx)
  exact ⟨y, hy, fun y₁ y₂ h₁ h₂ => (huniq y₁ h₁).trans (huniq y₂ h₂).symm⟩

-- [proof->req~clafer-inherited-realization~1]
theorem context_parents {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (parents : BendParents m.toEffectiveCore s)
    {f p q : Fin n} (hf : m.family.parent f = some p) {x : U}
    (hx : x ∈ BendView s f q) :
    ∃! y, BendContains s f q y x :=
  Realization.context_parents m s
    ((bendParents_iff m.toEffectiveCore s).mp parents) hf ((bendView_iff s f q x).mp hx)

-- [proof->req~clafer-inherited-realization~1]
theorem context_references_unique {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (refs : BendReferences m.toEffectiveCore s)
    {f t q : Fin n} (hf : (m.family.reference f).target = some t) {x : U}
    (hx : x ∈ BendView s f q) :
    ∃ y, BendDeref s f q x y ∧
      ∀ y₁ y₂, BendDeref s f q x y₁ → BendDeref s f q x y₂ → y₁ = y₂ := by
  obtain ⟨y, hy, huniq⟩ := Realization.context_references m s
    ((bendReferences_iff m.toEffectiveCore s).mp refs) hf ((bendView_iff s f q x).mp hx)
  refine ⟨y, (bendDeref_iff s f q x y).mpr hy, fun y₁ y₂ h₁ h₂ => ?_⟩
  exact (huniq y₁ ((bendDeref_iff s f q x y₁).mp h₁)).trans
    (huniq y₂ ((bendDeref_iff s f q x y₂).mp h₂)).symm

-- [proof->req~clafer-inherited-realization~1]
theorem context_references {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (refs : BendReferences m.toEffectiveCore s)
    {f t q : Fin n} (hf : (m.family.reference f).target = some t) {x : U}
    (hx : x ∈ BendView s f q) :
    ∃! y, BendDeref s f q x y := by
  rw [bendDeref_eq]
  exact Realization.context_references m s
    ((bendReferences_iff m.toEffectiveCore s).mp refs) hf ((bendView_iff s f q x).mp hx)

-- [proof->req~clafer-inherited-realization~1]
theorem context_multiplicity {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    (mult : s.Multiplicities m.toEffectiveCore) {f p q : Fin n}
    (hf : m.family.parent f = some p) (path : BendAncestor m.family q p)
    (x : U) (hx : x ∈ s.head q) :
    InRange (m.family.multiplicity f) {y : U // BendContains s f q x y} :=
  Realization.context_multiplicity m s inh mult hf path.toAncestor x hx

private def subtypeHeadEquiv {U : Type} (P : U → Prop) :
    Head (Subtype.val : {y : U // P y} → U) ≃ {y : U // P y} where
  toFun u := ⟨u.val, by
    obtain ⟨h, hh⟩ := u.property
    exact hh ▸ h.property⟩
  invFun u := ⟨u.val, ⟨u, rfl⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

-- [proof->req~clafer-inherited-realization~1]
/-- Key-head `Bounds` formulation of contextual multiplicity matching Bend's
cardinal-bound interface. -/
theorem context_multiplicity_bounds {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    (mult : s.Multiplicities m.toEffectiveCore) {f p q : Fin n}
    (hf : m.family.parent f = some p) (path : BendAncestor m.family q p)
    (x : U) (hx : x ∈ s.head q) :
    Nonempty (Bounds (m.family.multiplicity f)
      (Subtype.val : {y : U // BendContains s f q x y} → U)) := by
  rw [bounds_exact]
  exact (inRange_iff _ (subtypeHeadEquiv (BendContains s f q x))).mpr
    (context_multiplicity m s inh mult hf path x hx)

-- [proof->req~clafer-inherited-realization~1]
/-- Contextual dereference selects the exact same target as the original map (D4). -/
theorem deref_agrees {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (refs : BendReferences m.toEffectiveCore s)
    {f q t : Fin n} (hf : (m.family.reference f).target = some t)
    {x y z : U} (hv : BendDeref s f q x y) (hz : s.deref f x z) :
    y = z :=
  Realization.deref_agrees m s ((bendReferences_iff m.toEffectiveCore s).mp refs) hf
    ((bendDeref_iff s f q x y).mp hv) hz

-- [proof->req~clafer-inherited-realization~1]
/-- Distinct realized owners cannot share an owned occurrence (D4). -/
theorem owner_agrees {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (parents : BendParents m.toEffectiveCore s)
    {f p : Fin n} (hf : m.family.parent f = some p) {x y z : U}
    (hx : x ∈ s.head f) (hy : s.contains f y x) (hz : s.contains f z x) :
    y = z :=
  Realization.owner_agrees m s ((bendParents_iff m.toEffectiveCore s).mp parents) hf hx hy hz

-- [proof->req~clafer-inherited-realization~1]
/-- Inherited child-object membership agrees with contextual containment across
all `BendAncestor` super-chains (D4/D6). -/
theorem child_view_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (q : Fin n) (x y : U) (hx : x ∈ s.head q) :
    BendChildObjects m.family s q x y ↔
      ∃ a, Nonempty (BendAncestor m.family q a) ∧
        ∃ f, m.family.parent f = some a ∧ BendContains s f q x y := by
  rw [bendChildObjects_iff, Realization.child_view_iff m s q x y hx]
  exact exists_congr (fun a => and_congr (BendAncestor.nonempty_iff m.family q a).symm Iff.rfl)

/-! ## Section 5: Restricted Span Views (`headView`, `derefView`, `parentView`, `targetView`) -/

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted head span over `BendView`: restricts original containment
links by parent membership in context `q`, retaining original link identities (D4). -/
def headView {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Span (s.head q) (BendView s f q) where
  Link := {l : (s.headMap m.toEffectiveCore f).Link //
    ((s.headMap m.toEffectiveCore f).source l).val ∈ s.head q}
  source l := ⟨l.val.val.1.val, l.property⟩
  target l := ⟨l.val.val.2.val,
    ⟨⟨l.val.val.2.property, l.val.val.1.val, l.val.property, l.property⟩⟩⟩

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted dereference span over `BendView`: restricts original
dereference links by source membership in `BendView s f q` (D4). -/
def derefView {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Span (BendView s f q) (s.head ((m.family.reference f).target.getD f)) where
  Link := {l : (s.derefMap m.toEffectiveCore f).Link //
    ((s.derefMap m.toEffectiveCore f).source l).val ∈ BendView s f q}
  source l := ⟨l.val.val.1.val, l.property⟩
  target l := l.val.val.2

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted parent span obtained by inverting `headView`. -/
def parentView {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Span (BendView s f q) (s.head q) :=
  (headView m s f q).inverse

-- [impl->req~clafer-inherited-realization~1]
/-- Context-restricted target span formed by Q1 pullback composition of
`headView` and `derefView`, retaining parallel occurrence links. -/
def targetView {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Span (s.head q) (s.head ((m.family.reference f).target.getD f)) :=
  (headView m s f q).comp (derefView m s f q)

-- [impl->req~clafer-inherited-realization~1]
/-- Forget only context-restriction proofs on a `targetView` link, retaining the
composable pair of original head and dereference links (Q1). -/
def targetLink {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n)
    (l : (targetView m s f q).Link) :
    (s.targetMap m.toEffectiveCore f).Link :=
  ⟨(l.val.1.val, l.val.2.val),
    Subtype.ext (congrArg (fun x : BendView s f q => x.val) l.property)⟩

-- [proof->req~clafer-inherited-realization~1]
theorem view_inverse {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Inverse (headView m s f q) (parentView m s f q) :=
  ⟨Span.Iso.refl _⟩

-- [proof->req~clafer-inherited-realization~1]
theorem view_commutes {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Commutation (headView m s f q) (derefView m s f q) (targetView m s f q) :=
  ⟨Span.Iso.refl _⟩

-- [proof->req~clafer-inherited-realization~1]
theorem head_links_injective {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Function.Injective (fun l : (headView m s f q).Link => l.val) :=
  Subtype.val_injective

-- [proof->req~clafer-inherited-realization~1]
theorem deref_links_injective {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Function.Injective (fun l : (derefView m s f q).Link => l.val) :=
  Subtype.val_injective

-- [proof->req~clafer-inherited-realization~1]
theorem target_links_injective {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Function.Injective (targetLink m s f q) := by
  intro l k h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z => z.val.1) h
  · apply Subtype.ext
    exact congrArg (fun z => z.val.2) h

-- [proof->req~clafer-inherited-realization~1]
theorem head_view_relation {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (typed : s.Typed m.toEffectiveCore)
    (f q : Fin n) (p : s.head q) (x : BendView s f q) :
    (headView m s f q).red p x ↔ s.contains f p.val x.val := by
  constructor
  · rintro ⟨l, hp, hx⟩
    have hp' := congrArg Subtype.val hp
    have hx' := congrArg Subtype.val hx
    exact hp' ▸ hx' ▸ l.val.property
  · intro h
    obtain ⟨hx, c, hc, hp⟩ := typed.1 f p.val x.val h
    exact ⟨⟨⟨(⟨p.val, by simpa [hc] using hp⟩, ⟨x.val, hx⟩), h⟩, p.property⟩,
      rfl, rfl⟩

-- [proof->req~clafer-inherited-realization~1]
theorem deref_view_relation {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) (x : BendView s f q)
    (t : s.head ((m.family.reference f).target.getD f)) :
    (derefView m s f q).red x t ↔ s.deref f x.val t.val := by
  constructor
  · rintro ⟨l, hx, ht⟩
    have hx' := congrArg Subtype.val hx
    have ht' := congrArg Subtype.val ht
    exact hx' ▸ ht' ▸ l.val.property
  · intro h
    exact ⟨⟨⟨(⟨x.val, (bendView_iff s f q x.val).mp x.property |>.1⟩, t), h⟩, x.property⟩,
      rfl, rfl⟩

private theorem subtype_cast_val {T : Type} {P Q : T → Prop} (h : P = Q)
    (x : {t : T // P t}) :
    ((congrArg (fun R : T → Prop => {t : T // R t}) h ▸ x : {t : T // Q t})).val = x.val := by
  subst h
  rfl

private theorem span_cast_right_eq {U : Type} {A : Type} {B₁ B₂ : Set U} (hB : B₁ = B₂)
    (q₁ : Span A B₁) (q₂ : Span A B₂)
    (hL : q₁.Link = q₂.Link)
    (hs : ∀ l : q₁.Link, q₂.source (hL ▸ l) = q₁.source l)
    (ht : ∀ l : q₁.Link, (q₂.target (hL ▸ l)).val = (q₁.target l).val) :
    (hB ▸ q₁ : Span A B₂) = q₂ := by
  subst hB
  rcases q₁ with ⟨L₁, s₁, t₁⟩
  rcases q₂ with ⟨L₂, s₂, t₂⟩
  dsimp at hL hs ht ⊢
  subst hL
  dsimp at hs ht
  congr 1
  · funext l; exact (hs l).symm
  · funext l; exact Subtype.ext (ht l).symm

private theorem span_cast_left_eq {U : Type} {A₁ A₂ : Set U} {B : Type} (hA : A₁ = A₂)
    (q₁ : Span A₁ B) (q₂ : Span A₂ B)
    (hL : q₁.Link = q₂.Link)
    (hs : ∀ l : q₁.Link, (q₂.source (hL ▸ l)).val = (q₁.source l).val)
    (ht : ∀ l : q₁.Link, q₂.target (hL ▸ l) = q₁.target l) :
    (hA ▸ q₁ : Span A₂ B) = q₂ := by
  subst hA
  rcases q₁ with ⟨L₁, s₁, t₁⟩
  rcases q₂ with ⟨L₂, s₂, t₂⟩
  dsimp at hL hs ht ⊢
  subst hL
  dsimp at hs ht
  congr 1
  · funext l; exact Subtype.ext (hs l).symm
  · funext l; exact (ht l).symm

-- [proof->req~clafer-inherited-realization~1]
/-- Exact equality between Bend's `headView` and canonical `Realization.headView`
along `bendView_eq`. -/
theorem headView_eq {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    (bendView_eq s f q ▸ headView m s f q :
      Span (s.head q) (Realization.View s f q)) = Realization.headView m s f q :=
  span_cast_right_eq (bendView_eq s f q) (headView m s f q) (Realization.headView m s f q)
    rfl (fun _ => rfl) (fun _ => rfl)

-- [proof->req~clafer-inherited-realization~1]
/-- Exact equality between Bend's `derefView` and canonical `Realization.derefView`
along `bendView_eq`. -/
theorem derefView_eq {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    (bendView_eq s f q ▸ derefView m s f q :
      Span (Realization.View s f q) (s.head ((m.family.reference f).target.getD f))) =
      Realization.derefView m s f q := by
  have hP : (fun l : (s.derefMap m.toEffectiveCore f).Link =>
      ((s.derefMap m.toEffectiveCore f).source l).val ∈ BendView s f q) =
      (fun l : (s.derefMap m.toEffectiveCore f).Link =>
      ((s.derefMap m.toEffectiveCore f).source l).val ∈ Realization.View s f q) := by
    funext l
    exact propext (bendView_iff s f q _)
  have hL : (derefView m s f q).Link = (Realization.derefView m s f q).Link :=
    congrArg (fun R : (s.derefMap m.toEffectiveCore f).Link → Prop =>
      {l : (s.derefMap m.toEffectiveCore f).Link // R l}) hP
  refine span_cast_left_eq (bendView_eq s f q) (derefView m s f q)
    (Realization.derefView m s f q) hL ?_ ?_
  · intro l
    exact congrArg (fun z : (s.derefMap m.toEffectiveCore f).Link => z.val.1.val)
      (subtype_cast_val hP l)
  · intro l
    exact congrArg (fun z : (s.derefMap m.toEffectiveCore f).Link => z.val.2)
      (subtype_cast_val hP l)

-- [proof->req~clafer-inherited-realization~1]
/-- Exact equality between Bend's `parentView` and canonical `Realization.parentView`
along `bendView_eq`. -/
theorem parentView_eq {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    (bendView_eq s f q ▸ parentView m s f q :
      Span (Realization.View s f q) (s.head q)) = Realization.parentView m s f q :=
  span_cast_left_eq (bendView_eq s f q) (parentView m s f q) (Realization.parentView m s f q)
    rfl (fun _ => rfl) (fun _ => rfl)

-- [proof->req~clafer-inherited-realization~1]
/-- Cast-free span isomorphism between Bend's `targetView` and canonical
`Realization.targetView` (same endpoints, identical Q1 composable link pairs). -/
def targetView_iso {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n) :
    Span.Iso (targetView m s f q) (Realization.targetView m s f q) where
  equiv :=
    { toFun := fun l =>
        ⟨(l.val.1, ⟨l.val.2.val, (bendView_iff s f q _).mp l.val.2.property⟩),
          Subtype.ext (congrArg (fun x : BendView s f q => x.val) l.property)⟩
      invFun := fun l =>
        ⟨(l.val.1, ⟨l.val.2.val, (bendView_iff s f q _).mpr l.val.2.property⟩),
          Subtype.ext (congrArg (fun x : Realization.View s f q => x.val) l.property)⟩
      left_inv := fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl)) }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~clafer-inherited-realization~1]
/-- Transporting a `targetView` link across `targetView_iso` commutes with
forgetting context restrictions into `s.targetMap` (Q1). -/
theorem targetLink_iso_eq {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (f q : Fin n)
    (l : (targetView m s f q).Link) :
    Realization.targetLink m s f q ((targetView_iso m s f q).equiv l) =
      targetLink m s f q l := rfl

/-! ## Section 6: Grounded Containment Reachability (`reaches`) -/

-- [proof->req~clafer-inherited-realization~1]
/-- Table-driven grounded containment reachability: explicit abstract cover
descends along `rk.sub_lt`, and ordinary parent ownership descends along
`rk.parent_lt`, ruling out recursive orphan islands (SoSyM §5.3.4–5.3.5, D2/D4). -/
theorem reaches_from_tables {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (wf : m.toEffectiveCore.WellFormed)
    (parentless : ∀ d, m.family.parent d = none → m.family.isAbstract d = true →
      m.explicitAbstract d = true)
    (rk : BendRank m) (rooted : s.Rooted m.toEffectiveCore)
    (covTab : ExplicitCoverTable m s) (parTab : ParentStepTable m.toEffectiveCore s)
    (x : U) : s.Reaches x := by
  have go : ∀ k, ∀ d, rk.rank d = k → ∀ y, y ∈ s.head d → s.Reaches y := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hd y hy
      cases hab : m.explicitAbstract d with
      | true =>
        obtain ⟨c, hc, hcy⟩ := covTab d hab y hy
        exact ih (rk.rank c) (hd ▸ rk.sub_lt d c hab hc) c rfl y hcy
      | false =>
        by_cases hr : d = m.family.root
        · subst d
          have he := (rooted.1 y).mp hy
          subst y
          exact .refl
        · cases hp : m.family.parent d with
          | none =>
            have he := parentless d hp (wf.1.parentless_abstract d hp hr)
            simp [hab] at he
          | some p =>
            obtain ⟨z, hz, hzp⟩ := parTab d p hp y hy
            exact (ih (rk.rank p) (hd ▸ rk.parent_lt d p hab hp) p rfl z hzp).tail ⟨d, hz⟩
  rcases rooted.2.2 x with he | ⟨d, _, hx⟩
  · subst x; exact .refl
  · exact go (rk.rank d) d rfl x hx

-- [proof->req~clafer-inherited-realization~1]
/-- Grounded reachability from `BendSelected` and `BendSatisfies`, matching
canonical `Realization.reaches`. -/
theorem reaches {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (wf : m.toEffectiveCore.WellFormed)
    (selected : BendSelected m) (h : BendSatisfies m s) (x : U) : s.Reaches x := by
  obtain ⟨rk⟩ := selected.2.2.2.2
  exact reaches_from_tables m s wf selected.2.1 rk h.2.1 h.2.2.2.1.1
    (parentStepTable_of_typed_parents m.toEffectiveCore s h.1
      ((bendParents_iff m.toEffectiveCore s).mp h.2.2.1.2.1))
    x

/-! ## Section 7: Local-Bank Model Beyond the Guarded Fragment -/

-- [proof->req~clafer-inherited-realization~1]
/-- Forward local-bank model correspondence beyond the guarded leaf-super
fragment (SoSyM §6.2.4–6.2.5, Appendix 5): `BendSelected` and
`BendLocalConditions` suffice even when explicit abstracts carry ordinary
field bodies, matching `Realization.local_model`. -/
theorem local_model {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (selected : BendSelected m)
    (typed : s.Typed m.toEffectiveCore)
    (h : BendLocalConditions m.toEffectiveCore s) :
    (interpretation U).IsModel (localFormulas m.family).diagram
      (s.interpret m.toEffectiveCore) :=
  Realization.local_model m s ((bendSelected_iff m).mp selected) typed
    ((bendLocalConditions_iff m.toEffectiveCore s typed).mp h)

-- [proof->req~clafer-inherited-realization~1]
/-- Full bidirectional local-bank model equivalence beyond the guarded fragment
(SoSyM §6.2.4–6.2.5, Appendix 5), matching `Realization.local_model_iff`. -/
theorem local_model_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (selected : BendSelected m)
    (typed : s.Typed m.toEffectiveCore) :
    (interpretation U).IsModel (localFormulas m.family).diagram
      (s.interpret m.toEffectiveCore) ↔
      BendLocalConditions m.toEffectiveCore s :=
  (Realization.local_model_iff m s ((bendSelected_iff m).mp selected) typed).trans
    (bendLocalConditions_iff m.toEffectiveCore s typed).symm

-- [proof->req~clafer-inherited-realization~1]
/-- Whole-model split of `BendSatisfies` into `Compile.localFormulas` modelhood
plus explicit global obligations under `BendSelected`. -/
theorem satisfies_local_model_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (selected : BendSelected m) :
    BendSatisfies m s ↔
      s.Typed m.toEffectiveCore ∧ s.Rooted m.toEffectiveCore ∧
      (interpretation U).IsModel (localFormulas m.family).diagram
        (s.interpret m.toEffectiveCore) ∧
      BendAbstracts m s ∧ BendGroups m s ∧
      s.DeclarationDisjoint m.toEffectiveCore := by
  unfold BendSatisfies
  constructor
  · rintro ⟨ht, hro, hloc, habs, hgrp, hdd⟩
    exact ⟨ht, hro, (local_model_iff m s selected ht).mpr hloc, habs, hgrp, hdd⟩
  · rintro ⟨ht, hro, hmod, habs, hgrp, hdd⟩
    exact ⟨ht, hro, (local_model_iff m s selected ht).mp hmod, habs, hgrp, hdd⟩

/-! ## Section 8: Compatibility with the Guarded Supported Structural Checker -/

-- [proof->req~clafer-inherited-realization~1]
theorem strict_ancestor_abstract {n : Nat} (m : Realization.Core n)
    (supported : m.toEffectiveCore.Supported)
    {p a : Fin n} (path : BendAncestor m.family p a) (hne : a ≠ p) :
    m.family.isAbstract a = true :=
  Realization.strict_ancestor_abstract m supported path.toAncestor hne

-- [proof->req~clafer-inherited-realization~1]
/-- On the guarded supported fragment (no inherited field bodies), authored
explicit abstractness coincides with effective `isAbstract`, matching
`Realization.guarded_flags`. -/
theorem guarded_flags {n : Nat} (m : Realization.Core n)
    (selected : BendSelected m) (supported : m.toEffectiveCore.Supported) :
    m.explicitAbstract = m.family.isAbstract :=
  Realization.guarded_flags m ((bendSelected_iff m).mp selected) supported

-- [proof->req~clafer-inherited-realization~1]
/-- When authored and effective abstract flags coincide, `BendAbstracts`
coincides with guarded `s.Abstracts`. -/
theorem guarded_abstracts {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U)
    (flags : m.explicitAbstract = m.family.isAbstract) :
    BendAbstracts m s ↔ s.Abstracts m.toEffectiveCore := by
  rw [bendAbstracts_iff]
  simp only [Realization.Abstracts, Configuration.Abstracts, flags]

-- [proof->req~clafer-inherited-realization~1]
/-- On the guarded supported fragment, `BendGroups` reduces to guarded direct-child
`s.Groups`, matching `Realization.guarded_groups`. -/
theorem guarded_groups {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (supported : m.toEffectiveCore.Supported)
    (flags : m.explicitAbstract = m.family.isAbstract)
    (bounds : ∀ d, m.group d = (m.family.group d).effective.range) :
    BendGroups m s ↔ s.Groups m.toEffectiveCore :=
  (bendGroups_iff m s).trans (Realization.guarded_groups m s supported flags bounds)

-- [proof->req~clafer-inherited-realization~1]
/-- Guarded fragment compatibility between Bend's inherited-realization
satisfaction and Bend's guarded structural satisfaction (with #87 declaration
disjointness on both sides), matching `Realization.guarded_compatibility`. -/
theorem guarded_compatibility {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (supported : m.toEffectiveCore.Supported)
    (flags : m.explicitAbstract = m.family.isAbstract)
    (bounds : ∀ d, m.group d = (m.family.group d).effective.range) :
    BendSatisfies m s ↔ BendStructuralSatisfies m.toEffectiveCore s :=
  (bendSatisfies_iff m s).trans
    ((Realization.guarded_compatibility m s supported flags bounds).trans
      (bendStructuralSatisfies_iff m.toEffectiveCore s).symm)

-- [proof->req~clafer-inherited-realization~1]
theorem guarded_compatibility_canonical {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (supported : m.toEffectiveCore.Supported)
    (flags : m.explicitAbstract = m.family.isAbstract)
    (bounds : ∀ d, m.group d = (m.family.group d).effective.range) :
    BendSatisfies m s ↔ StructuralSatisfies m.toEffectiveCore s :=
  (bendSatisfies_iff m s).trans
    (Realization.guarded_compatibility m s supported flags bounds)

-- [proof->req~clafer-inherited-realization~1]
/-- For a selected Bend AST projection whose erased core satisfies the guarded
fragment, no caller-supplied flag equality is needed: `BendSatisfies` on
`BendRealizationCore.ofInput` coincides with `BendStructuralSatisfies` on
`BendStructuralSemantics.erase` (and with canonical `StructuralSatisfies`). -/
theorem supported_input_compatibility {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a)
    (selected : BendSelected ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a)))
    (supported : ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)).Supported)
    {U : Type} (s : Configuration a.decode.Occurrence U) :
    BendSatisfies ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a)) s ↔
      BendStructuralSatisfies ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)) s := by
  rw [BendRealizationCore.ofInput_decodeWith_eq] at selected ⊢
  rw [erase_decodeWith_eq] at supported ⊢
  rw [bendSatisfies_iff, bendStructuralSatisfies_iff]
  exact Realization.supported_input_compatibility (BendCompileStructure.decodeInput inp)
    ((bendSelected_iff _).mp selected) supported s

-- [proof->req~clafer-inherited-realization~1]
theorem supported_input_compatibility_canonical {a : AST} (i : Compile.Input a)
    (selected : BendSelected (Realization.Core.ofInput i))
    (supported : (EffectiveCore.erase i).Supported)
    {U : Type} (s : Configuration a.Occurrence U) :
    BendSatisfies (Realization.Core.ofInput i) s ↔
      StructuralSatisfies (EffectiveCore.erase i) s :=
  (bendSatisfies_iff _ s).trans
    (Realization.supported_input_compatibility i ((bendSelected_iff _).mp selected) supported s)

-- [proof->req~clafer-inherited-realization~1]
/-- Finite structural checker preservation on selected Bend AST inputs whose
erasure lies in the guarded fragment, matching
`Realization.supported_checker_compatibility`. -/
theorem supported_checker_compatibility {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a)
    (selected : BendSelected ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a)))
    (supported : ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)).Supported)
    (c : Verification.Candidate a.decode.entries.length) :
    Verification.check ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)) c = true ↔
      BendSatisfies ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a))
        (Verification.realize c) := by
  rw [BendRealizationCore.ofInput_decodeWith_eq] at selected ⊢
  rw [erase_decodeWith_eq] at supported ⊢
  rw [bendSatisfies_iff]
  exact Realization.supported_checker_compatibility (BendCompileStructure.decodeInput inp)
    ((bendSelected_iff _).mp selected) supported c

-- [proof->req~clafer-inherited-realization~1]
theorem supported_checker_compatibility_canonical {a : AST} (i : Compile.Input a)
    (selected : BendSelected (Realization.Core.ofInput i))
    (supported : (EffectiveCore.erase i).Supported)
    (c : Verification.Candidate a.entries.length) :
    Verification.check (EffectiveCore.erase i) c = true ↔
      BendSatisfies (Realization.Core.ofInput i) (Verification.realize c) :=
  (Realization.supported_checker_compatibility i ((bendSelected_iff _).mp selected) supported c).trans
    (bendSatisfies_iff _ _).symm

end Clafer.BendInheritedRealization
