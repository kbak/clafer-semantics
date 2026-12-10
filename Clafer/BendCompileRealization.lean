module

public import Clafer.Compile.Realization
public import Clafer.BendInheritedRealization
public import DPGraph.BendCoverage

/-!
# Compiled inherited realization declarations, gluing, and whole-model correspondence

SoSyM §5.5, §6.2.3–6.2.5, B.4–B.5, Appendices 5–6, and the accepted D2/D4/D6
clarification in `docs/inherited-realization.md`.

Proves mathematical correspondence between Bend's explicit-enumeration compiled
inherited realization layer and canonical `Clafer.Compile.Realization`:
- explicit finite direct-subtype enumerations (`BendSubtypeEnum`, including empty
  explicit-abstract leaves) and full fan-in bindings (`BendFanBinding`),
- actual built-in cover and common-target disjointness formulas (`coverFormula`,
  `disjointFormula`) bridged to both `DPGraph.BendCoverage` and canonical
  `Compile.Realization.{cover_iff, disjoint_iff}`,
- extra signature and FormalCD vocabulary (`BendRealizedExtra`,
  `BendRealizedVocabulary`) adding only realized effectively-abstract ordinary
  fields (`FieldId`) while embedding built-in cover/disjoint predicates for
  explicit abstracts (`ExplicitId`),
- complete realized formula bank (`BendRealizedBank`, without asserting Figure 23
  total args on the larger raw bank), exact declaration completeness, retained
  effective defaults, exact FormalCD gluing (`glued`), and forgetful recovery of
  augmented Compile (`compileRealized`, `forget`),
- constructed key-head `Bounds` field interpretation (`BendFieldMeaning`,
  `interpretation`), glued carrier descent (`descend`, `descend_reduct`),
  bank/glued model equivalences (`glued_model_iff`, `original_satisfaction`,
  `field_iff`, `abstract_iff`, `bank_model_iff`), retained `AuthoredHolds`,
  structural `correspondence`, and `whole_model` equivalence with explicit
  typedness, rootedness, and declaration-disjointness obligations plus
  inherited view commutation and structural scope transport.
-/

@[expose] public noncomputable section

namespace Clafer.BendCompileRealization
open CategoryTheory MCS DPGraph DPGraph.Predicates DPGraph.BendPredicateSignature
open DPGraph.BendMultiplicityBounds
open Clafer.Semantics Clafer.Semantics.Realization
open Clafer.BendCompileStructure Clafer.BendStructuralSemantics
open Clafer.BendCompileGroups Clafer.BendInheritedRealization

/-! ## Section 1: Explicit Direct-Subtype Enumeration, Fan-In Binding, Cover & Disjointness -/

-- [impl->req~clafer-compile-realization~1]
/-- Explicit finite enumeration of the direct subtypes of declaration `d`
(SoSyM §5.5, §6.2.3–6.2.4, Appendix 5, D2/Q8). Unlike Lean's classical
`Fintype.equivFin`, Bend supplies an explicit count (zero for an explicit
abstract leaf), an injective `Index count → Fin n` listing, super-edge
witnesses, and completeness over all direct subtypes of `d`. -/
structure BendSubtypeEnum {n : Nat} (m : Realization.Core n) (d : Fin n) where
  count : Nat
  member : Index count → Fin n
  super_eq : ∀ j : Index count, m.family.super (member j) = some d
  injective : Function.Injective member
  complete : ∀ c : Fin n, m.family.super c = some d → ∃ j : Index count, member j = c

namespace BendSubtypeEnum

-- [impl->req~clafer-compile-realization~1]
/-- Empty direct-subtype enumeration (`count = 0`) for an explicit abstract leaf
with no direct subtypes (D2). -/
def ofLeaf {n : Nat} (m : Realization.Core n) (d : Fin n)
    (leaf : ∀ c : Fin n, m.family.super c ≠ some d) : BendSubtypeEnum m d where
  count := 0
  member j := nomatch j
  super_eq j := nomatch j
  injective j := nomatch j
  complete c hc := False.elim (leaf c hc)

-- [proof->req~clafer-compile-realization~1]
/-- Equivalence between a Bend direct-subtype enumeration and canonical
`Compile.Realization.Member m d`. -/
def equivMember {n : Nat} {m : Realization.Core n} {d : Fin n}
    (e : BendSubtypeEnum m d) : Index e.count ≃ Compile.Realization.Member m d where
  toFun j := ⟨e.member j, e.super_eq j⟩
  invFun c := Classical.choose (e.complete c.val c.property)
  left_inv j := e.injective (Classical.choose_spec (e.complete (e.member j) (e.super_eq j)))
  right_inv c := Subtype.ext (Classical.choose_spec (e.complete c.val c.property))

-- [proof->req~clafer-compile-realization~1]
/-- Any valid Bend subtype enumeration has count equal to the canonical member
cardinality `Fintype.card (Compile.Realization.Member m d)`. -/
theorem count_eq_card {n : Nat} {m : Realization.Core n} {d : Fin n}
    (e : BendSubtypeEnum m d) :
    e.count = Fintype.card (Compile.Realization.Member m d) :=
  (Fintype.card_fin e.count).symm.trans
    (Fintype.card_congr ((indexEquiv e.count).symm.trans e.equivMember))

-- [impl->req~clafer-compile-realization~1]
/-- Canonical Bend subtype enumeration derived from `Compile.Realization.member`. -/
def canonical {n : Nat} (m : Realization.Core n) (d : Fin n) : BendSubtypeEnum m d where
  count := Fintype.card (Compile.Realization.Member m d)
  member j := (Compile.Realization.member m d (indexEquiv _ j)).val
  super_eq j := (Compile.Realization.member m d (indexEquiv _ j)).property
  injective j₁ j₂ h :=
    (indexEquiv _).injective ((Compile.Realization.member m d).injective (Subtype.ext h))
  complete c hc :=
    ⟨(indexEquiv _).symm ((Compile.Realization.member m d).symm ⟨c, hc⟩), by
      simp only [Equiv.apply_symm_apply]⟩

end BendSubtypeEnum

-- [impl->req~clafer-compile-realization~1]
/-- Full fan-in binding for an explicit direct-subtype enumeration `e`,
mapping the fan center to `d` and each member arrow to the canonical head
inclusion `e.member j ⟶ d` (SoSyM §5.5, §6.2.3–6.2.4, B.4, Q8). Empty families
retain their center vertex with zero arrows. -/
def BendFanBinding {n : Nat} (m : Realization.Core n) (d : Fin n)
    (e : BendSubtypeEnum m d) :
    Arity.fanIn e.count ⥤q m.family.canonicalRoles.graph where
  obj
    | .center => d
    | .member j => e.member ((indexEquiv e.count).symm j)
  map
    | .edge j =>
      ⟨.inclusion ⟨e.member ((indexEquiv e.count).symm j), d, Shape.headInclusion _ _,
        e.super_eq ((indexEquiv e.count).symm j)⟩, rfl, rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- On `BendSubtypeEnum.canonical`, `BendFanBinding` agrees identically with
canonical `Compile.Realization.fanBinding`. -/
theorem BendFanBinding_canonical {n : Nat} (m : Realization.Core n) (d : Fin n) :
    BendFanBinding m d (BendSubtypeEnum.canonical m d) =
      Compile.Realization.fanBinding m d := by
  have hobj : ∀ v, (BendFanBinding m d (BendSubtypeEnum.canonical m d)).obj v =
      (Compile.Realization.fanBinding m d).obj v := by
    intro v
    cases v with
    | center => rfl
    | member j =>
      exact congrArg (fun x => (Compile.Realization.member m d x).val)
        ((indexEquiv (Fintype.card (Compile.Realization.Member m d))).apply_symm_apply j)
  have htr : ∀ {x y x' y' : m.family.canonicalRoles.graph} (hx : x = x') (hy : y = y')
      (e : x ⟶ y), (Eq.recOn hy (Eq.recOn hx e) : x' ⟶ y').val = e.val := by
    intro _ _ _ _ hx hy e; cases hx; cases hy; rfl
  apply Prefunctor.ext hobj
  intro u v f
  cases f with
  | edge j =>
    apply Subtype.ext
    refine Eq.trans ?_
      (htr (hobj (.member j)).symm (hobj .center).symm
        ((Compile.Realization.fanBinding m d).map (Arity.InEdge.edge j))).symm
    exact congrArg (fun k : Fin (Fintype.card (Compile.Realization.Member m d)) =>
        (Family.MapId.inclusion ⟨(Compile.Realization.member m d k).val, d,
          Shape.headInclusion _ _, (Compile.Realization.member m d k).property⟩ :
          m.family.MapId))
      ((indexEquiv (Fintype.card (Compile.Realization.Member m d))).apply_symm_apply j)

/-- Direct-subtype inclusion span family indexed by `Index e.count`, bridging
`BendFanBinding` to `DPGraph.BendCoverage.{Cover, Disjoint}` (Q8). -/
def subtypeFanSpan {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n) (e : BendSubtypeEnum m d)
    (j : Index e.count) : Span (s.head (e.member j)) (s.head d) :=
  Span.ofRelation (fun (x : s.head (e.member j)) (y : s.head d) => x.val = y.val)

-- [impl->req~clafer-compile-realization~1]
/-- Built-in DPGraph cover formula generated from explicit direct-subtype
enumeration `e`, including empty families (`e.count = 0`). -/
def coverFormula {n : Nat} (m : Realization.Core n) (d : Fin n)
    (e : BendSubtypeEnum m d) :
    Formula DPGraph.Predicates.signature m.family.canonicalRoles.graph :=
  ⟨.cover e.count, BendFanBinding m d e⟩

-- [impl->req~clafer-compile-realization~1]
/-- Built-in DPGraph common-target disjointness formula generated from explicit
direct-subtype enumeration `e`, including empty families (`e.count = 0`, Q8). -/
def disjointFormula {n : Nat} (m : Realization.Core n) (d : Fin n)
    (e : BendSubtypeEnum m d) :
    Formula DPGraph.Predicates.signature m.family.canonicalRoles.graph :=
  ⟨.disjoint e.count, BendFanBinding m d e⟩

-- [proof->req~clafer-compile-realization~1]
theorem coverFormula_canonical {n : Nat} (m : Realization.Core n) (d : Fin n) :
    coverFormula m d (BendSubtypeEnum.canonical m d) =
      Compile.Realization.coverFormula m d :=
  congrArg (fun b => (⟨DPGraph.Predicates.Symbol.cover _, b⟩ :
    Formula DPGraph.Predicates.signature m.family.canonicalRoles.graph))
    (BendFanBinding_canonical m d)

-- [proof->req~clafer-compile-realization~1]
theorem disjointFormula_canonical {n : Nat} (m : Realization.Core n) (d : Fin n) :
    disjointFormula m d (BendSubtypeEnum.canonical m d) =
      Compile.Realization.disjointFormula m d :=
  congrArg (fun b => (⟨DPGraph.Predicates.Symbol.disjoint _, b⟩ :
    Formula DPGraph.Predicates.signature m.family.canonicalRoles.graph))
    (BendFanBinding_canonical m d)

-- [proof->req~clafer-compile-realization~1]
/-- Satisfaction of `coverFormula` agrees exactly with constructive
`DPGraph.BendCoverage.Cover` over `subtypeFanSpan`. -/
theorem cover_bendCoverage_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (coverFormula m d e) ↔
      Nonempty (DPGraph.BendCoverage.Cover (subtypeFanSpan m s d e)) := by
  change DPGraph.Predicates.Cover
    (fun j => subtypeFanSpan m s d e ((indexEquiv e.count).symm j)) ↔ _
  exact DPGraph.BendCoverage.cover_meaning.symm.trans
    (DPGraph.BendCoverage.cover_reindex_iff (indexEquiv e.count)).symm

-- [proof->req~clafer-compile-realization~1]
/-- Built-in cover satisfaction for any valid Bend subtype enumeration `e` is
equivalent to direct-subtype head coverage (SoSyM §5.5, D2/Q8). -/
theorem cover_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (coverFormula m d e) ↔
      ∀ x, x ∈ s.head d → ∃ c, m.family.super c = some d ∧ x ∈ s.head c := by
  rw [cover_bendCoverage_iff, DPGraph.BendCoverage.cover_witnesses]
  constructor
  · intro h x hx
    obtain ⟨j, l, he⟩ := h ⟨x, hx⟩
    have hl : l.val.1.val = x := l.property.trans (congrArg Subtype.val he)
    exact ⟨e.member j, e.super_eq j, hl ▸ l.val.1.property⟩
  · intro h x
    obtain ⟨c, hc, hx⟩ := h x.val x.property
    obtain ⟨j, hj⟩ := e.complete c hc
    exact ⟨j, ⟨(⟨x.val, hj.symm ▸ hx⟩, x), rfl⟩, rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- Enumeration independence: `coverFormula` for any valid Bend enumeration `e`
has the exact same satisfaction as canonical `Compile.Realization.coverFormula`. -/
theorem cover_canonical_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (coverFormula m d e) ↔
      (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
        (Compile.Realization.coverFormula m d) :=
  (cover_iff m s d e).trans (Compile.Realization.cover_iff m s d).symm

-- [proof->req~clafer-compile-realization~1]
/-- Satisfaction of `disjointFormula` agrees exactly with constructive
`DPGraph.BendCoverage.Disjoint` over `subtypeFanSpan`. -/
theorem disjoint_bendCoverage_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (disjointFormula m d e) ↔
      DPGraph.BendCoverage.Disjoint (subtypeFanSpan m s d e) := by
  change DPGraph.Predicates.Disjoint
    (fun j => subtypeFanSpan m s d e ((indexEquiv e.count).symm j)) ↔ _
  exact DPGraph.BendCoverage.disjoint_meaning.symm.trans
    (DPGraph.BendCoverage.disjoint_reindex_iff (indexEquiv e.count)).symm

-- [proof->req~clafer-compile-realization~1]
/-- Built-in common-target disjointness satisfaction for any valid Bend subtype
enumeration `e` is equivalent to pairwise direct-subtype head disjointness
(SoSyM §5.5, D2/Q8). -/
theorem disjoint_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (disjointFormula m d e) ↔
      ∀ c c', m.family.super c = some d → m.family.super c' = some d → c ≠ c' →
        ∀ x, ¬ (x ∈ s.head c ∧ x ∈ s.head c') := by
  rw [disjoint_bendCoverage_iff]
  constructor
  · intro h c c' hc hc' hne x hx
    obtain ⟨j, hj⟩ := e.complete c hc
    obtain ⟨k, hk⟩ := e.complete c' hc'
    have hjk : j = k :=
      h j k
        ⟨(⟨x, hj.symm ▸ hx.1⟩, ⟨x, inh c d hc x hx.1⟩), rfl⟩
        ⟨(⟨x, hk.symm ▸ hx.2⟩, ⟨x, inh c' d hc' x hx.2⟩), rfl⟩
        rfl
    exact hne (hj.symm.trans ((congrArg e.member hjk).trans hk))
  · intro h j k l r eq
    by_contra hjk
    have hne : e.member j ≠ e.member k := fun he => hjk (e.injective he)
    have hval : l.val.1.val = r.val.1.val :=
      l.property.trans ((congrArg Subtype.val eq).trans r.property.symm)
    exact h (e.member j) (e.member k) (e.super_eq j) (e.super_eq k) hne l.val.1.val
      ⟨l.val.1.property, hval.symm ▸ r.val.1.property⟩

-- [proof->req~clafer-compile-realization~1]
/-- Enumeration independence: `disjointFormula` for any valid Bend enumeration
`e` has the exact same satisfaction as canonical `Compile.Realization.disjointFormula`. -/
theorem disjoint_canonical_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (inh : s.Inherits m.toEffectiveCore)
    (d : Fin n) (e : BendSubtypeEnum m d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (disjointFormula m d e) ↔
      (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
        (Compile.Realization.disjointFormula m d) :=
  (disjoint_iff m s inh d e).trans (Compile.Realization.disjoint_iff m s inh d).symm

-- [proof->req~clafer-compile-realization~1]
/-- An empty explicit-abstract family (`BendSubtypeEnum.ofLeaf`) satisfies its
built-in cover formula iff its head extent is empty (D2). -/
theorem empty_cover_iff {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n)
    (leaf : ∀ c : Fin n, m.family.super c ≠ some d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (coverFormula m d (BendSubtypeEnum.ofLeaf m d leaf)) ↔ s.head d = ∅ := by
  rw [cover_iff]
  constructor
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨c, hc, _⟩ := h x hx
    exact leaf c hc
  · intro he x hx
    rw [he] at hx
    exact False.elim hx

-- [proof->req~clafer-compile-realization~1]
/-- An empty explicit-abstract family satisfies its built-in disjointness
formula vacuously (Q8). -/
theorem empty_disjoint {n : Nat} {U : Type} (m : Realization.Core n)
    (s : Configuration (Fin n) U) (d : Fin n)
    (leaf : ∀ c : Fin n, m.family.super c ≠ some d) :
    (DPGraph.Predicates.interpretation U).Satisfies (s.interpret m.toEffectiveCore)
      (disjointFormula m d (BendSubtypeEnum.ofLeaf m d leaf)) := by
  rw [disjoint_bendCoverage_iff]
  intro j
  exact nomatch j

/-! ## Section 2: Realized Vocabulary, Formula Bank, Completeness, Defaults & Gluing -/

section RealizedBank
variable {a : AST} (i : Compile.Input a)

-- [impl->req~clafer-compile-realization~1]
/-- Authored explicit abstract declaration identifier (D2). -/
abbrev ExplicitId := Compile.Realization.ExplicitId i

-- [impl->req~clafer-compile-realization~1]
/-- Realized ordinary field declaration made effectively abstract by
containment and therefore omitted by the effective-abstract group guard (D2/D6). -/
abbrev FieldId := Compile.Realization.FieldId i

-- [impl->req~clafer-compile-realization~1]
/-- Explicit direct-subtype enumeration table supplying a finite
`BendSubtypeEnum` for every authored explicit abstract declaration in `i`. -/
abbrev SubtypeEnums :=
  ∀ p : ExplicitId i, BendSubtypeEnum (Realization.Core.ofInput i) p.val

/-- Canonical subtype-enumeration table derived from `BendSubtypeEnum.canonical`. -/
def SubtypeEnums.canonical : SubtypeEnums i :=
  fun p => BendSubtypeEnum.canonical (Realization.Core.ofInput i) p.val

-- [impl->req~clafer-compile-realization~1]
/-- Extra signature extending `Compile.groupExtra i` with one group-cardinality
symbol per realized effectively-abstract ordinary field (`FieldId i`), reusing
`Compile.Groups.arity` (SoSyM §6.2.3–6.2.5, D6). Explicit abstracts use
built-in DPGraph cover and disjointness predicates rather than extra symbols. -/
def BendRealizedExtra : Signature :=
  ⟨(Compile.groupExtra i).Symbol ⊕ FieldId i,
    Sum.elim (Compile.groupExtra i).arity (fun p => Compile.Groups.arity (Compile.family i) p.val)⟩

-- [impl->req~clafer-compile-realization~1]
/-- Compatible FormalCD vocabulary extending built-in DPGraph predicates by
`BendRealizedExtra i`. -/
def BendRealizedVocabulary : FormalCD.Vocabulary :=
  FormalCD.Vocabulary.extend (BendRealizedExtra i)

@[simp] theorem bendRealizedExtra_eq :
    BendRealizedExtra i = Compile.Realization.extra i := rfl

@[simp] theorem bendRealizedVocabulary_eq :
    BendRealizedVocabulary i = Compile.Realization.vocabulary i := rfl

-- [impl->req~clafer-compile-realization~1]
/-- Promote any formula from the augmented group vocabulary into
`BendRealizedVocabulary i`, preserving full graph bindings verbatim. -/
def promote {G : Quiv} :
    Formula (Compile.groupVocabulary i).signature G →
      Formula (BendRealizedVocabulary i).signature G
  | ⟨.inl p, b⟩ => ⟨.inl p, b⟩
  | ⟨.inr p, b⟩ => ⟨.inr (.inl p), b⟩

@[simp] theorem promote_eq {G : Quiv}
    (φ : Formula (Compile.groupVocabulary i).signature G) :
    promote i φ = Compile.Realization.promote i φ := by
  rcases φ with ⟨p | p, b⟩ <;> rfl

theorem promote_embed {G : Quiv} (φ : Formula DPGraph.Predicates.signature G) :
    promote i ((Compile.groupVocabulary i).embed φ) =
      (BendRealizedVocabulary i).embed φ := by
  cases φ; rfl

-- [impl->req~clafer-compile-realization~1]
/-- Built-in cover (`disjoint = false`) or common-target disjointness
(`disjoint = true`) formula for explicit abstract `p`, embedded into
`BendRealizedVocabulary i` via the explicit Bend enumeration `enums p`
(SoSyM §5.5, §6.2.3–6.2.4, Q8). -/
def abstractFormula (enums : SubtypeEnums i) (p : ExplicitId i) (disjoint : Bool) :
    Formula (BendRealizedVocabulary i).signature (Compile.roles i).graph :=
  (BendRealizedVocabulary i).embed (if disjoint then
    disjointFormula (Realization.Core.ofInput i) p.val (enums p) else
    coverFormula (Realization.Core.ofInput i) p.val (enums p))

-- [proof->req~clafer-compile-realization~1]
theorem abstractFormula_canonical (p : ExplicitId i) (disjoint : Bool) :
    abstractFormula i (SubtypeEnums.canonical i) p disjoint =
      Compile.Realization.abstractFormula i p disjoint := by
  cases disjoint
  · exact congrArg (BendRealizedVocabulary i).embed
      (coverFormula_canonical (Realization.Core.ofInput i) p.val)
  · exact congrArg (BendRealizedVocabulary i).embed
      (disjointFormula_canonical (Realization.Core.ofInput i) p.val)

-- [impl->req~clafer-compile-realization~1]
/-- Realized ordinary-field group formula for `p : FieldId i`, reusing the full
group binding `Compile.Groups.binding` (D6). -/
def fieldFormula (p : FieldId i) :
    Formula (BendRealizedVocabulary i).signature (Compile.roles i).graph :=
  ⟨.inr (.inr p), Compile.Groups.binding (Compile.family i) p.val⟩

@[simp] theorem fieldFormula_eq (p : FieldId i) :
    fieldFormula i p = Compile.Realization.fieldFormula i p := rfl

-- [impl->req~clafer-compile-realization~1]
/-- Complete realized formula bank retaining the entire `#65` `completeBank`
(local formulas, authored constraints, concrete groups), built-in cover and
disjointness formulas per `ExplicitId i` (using `enums`), and one group formula
per `FieldId i` (SoSyM §5.5, §6.2.3–6.2.5, B.4–B.5, D2/D4/D6). Deliberately
does not assert Figure 23 total args on the larger raw bank. -/
def BendRealizedBank (enums : SubtypeEnums i) :
    Formulas (Compile.roles i) (BendRealizedVocabulary i).signature where
  Id := (Compile.completeBank i).Id ⊕ (ExplicitId i × Bool) ⊕ FieldId i
  owner
    | .inl q => (Compile.completeBank i).owner q
    | .inr (.inl p) => p.1.val
    | .inr (.inr p) => p.val
  formula
    | .inl q => promote i ((Compile.completeBank i).formula q)
    | .inr (.inl p) => abstractFormula i enums p.1 p.2
    | .inr (.inr p) => fieldFormula i p

-- [proof->req~clafer-compile-realization~1]
/-- On `SubtypeEnums.canonical i`, `BendRealizedBank` equals canonical
`Compile.Realization.bank i`. -/
theorem bendRealizedBank_canonical :
    BendRealizedBank i (SubtypeEnums.canonical i) = Compile.Realization.bank i := by
  unfold BendRealizedBank Compile.Realization.bank
  congr 1
  funext q
  rcases q with q | (⟨p, b⟩ | p)
  · exact promote_eq i _
  · exact abstractFormula_canonical i p b
  · rfl

-- [proof->req~clafer-compile-realization~1]
/-- Exact declaration-image completeness of `BendRealizedBank`: every
declaration is a promoted `#65` formula, a built-in explicit-abstract
cover/disjoint formula, or a realized ordinary-field group formula. -/
theorem declarations_iff (enums : SubtypeEnums i)
    (φ : Formula (BendRealizedVocabulary i).signature (Compile.roles i).graph) :
    φ ∈ (BendRealizedBank i enums).diagram.declarations ↔
      (∃ q, promote i ((Compile.completeBank i).formula q) = φ) ∨
      (∃ p b, abstractFormula i enums p b = φ) ∨
      (∃ p, fieldFormula i p = φ) := by
  constructor
  · rintro ⟨q | (⟨p, b⟩ | p), rfl⟩
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (Or.inl ⟨p, b, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, rfl⟩)
  · rintro (⟨q, rfl⟩ | ⟨p, b, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨.inl q, rfl⟩
    · exact ⟨.inr (.inl ⟨p, b⟩), rfl⟩
    · exact ⟨.inr (.inr p), rfl⟩

-- [proof->req~clafer-compile-realization~1]
theorem cover_declared (enums : SubtypeEnums i) (p : ExplicitId i) :
    abstractFormula i enums p false ∈ (BendRealizedBank i enums).diagram.declarations :=
  ⟨.inr (.inl ⟨p, false⟩), rfl⟩

-- [proof->req~clafer-compile-realization~1]
theorem disjoint_declared (enums : SubtypeEnums i) (p : ExplicitId i) :
    abstractFormula i enums p true ∈ (BendRealizedBank i enums).diagram.declarations :=
  ⟨.inr (.inl ⟨p, true⟩), rfl⟩

-- [proof->req~clafer-compile-realization~1]
theorem field_declared (enums : SubtypeEnums i) (p : FieldId i) :
    fieldFormula i p ∈ (BendRealizedBank i enums).diagram.declarations :=
  ⟨.inr (.inr p), rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- Every authored constraint occurrence and original `Compile` binding is
retained in `BendRealizedBank`. -/
theorem authored_declared (enums : SubtypeEnums i) (q : Compile.ConstraintId a) :
    promote i (Compile.promote i (Compile.formula i (.inr q))) ∈
      (BendRealizedBank i enums).diagram.declarations :=
  ⟨.inl (.inl (.inr q)), rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- Every `#65` concrete generated group declaration is retained in
`BendRealizedBank`. -/
theorem group_declared (enums : SubtypeEnums i)
    (p : Compile.Groups.Id (Compile.family i)) :
    promote i (Compile.generatedGroup i p) ∈
      (BendRealizedBank i enums).diagram.declarations :=
  ⟨.inl (.inr p), rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- Complete effective defaults are retained in `BendRealizedBank` for every
enumeration table, supplying FormalCD gluing validity without altering the
underlying structural MCS (SoSyM §6.2.5, B.4–B.5). -/
theorem defaults (enums : SubtypeEnums i) :
    Gluing.Defaults (Compile.roles i) (BendRealizedBank i enums) where
  inclusion m hm := by
    cases m with
    | inclusion r => exact ⟨.inl (.inl (.inl (.inclusion r))), rfl⟩
    | ordinary c r =>
      simp only [Family.MapId.mode, Clafer.Roles.mode] at hm
      split at hm <;> contradiction
  ordinary m hm := by
    cases m with
    | inclusion r => cases hm
    | ordinary c r => exact ⟨.inl (.inl (.inl (.setValued c r hm))), rfl⟩

-- [impl->req~clafer-compile-realization~1]
/-- Glued FormalCD over `BendRealizedVocabulary i` preserving role/referent/name
separation, incidence/metadata compatibility, and complete effective defaults
(SoSyM §6.2.5, B.4–B.5). -/
def glued (enums : SubtypeEnums i) :
    FormalCD.CDOver (BendRealizedVocabulary i) Gluing.registry :=
  Gluing.cd (Compile.groupCompatible i) (BendRealizedBank i enums)
    (Gluing.naming_of_valid (Compile.compile i).valid) (defaults i enums)

private theorem gluing_cd_congr
    {b₁ b₂ : Formulas (Compile.roles i) (BendRealizedVocabulary i).signature}
    (hb : b₁ = b₂)
    (d₁ : Gluing.Defaults (Compile.roles i) b₁)
    (d₂ : Gluing.Defaults (Compile.roles i) b₂) :
    Gluing.cd (Compile.groupCompatible i) b₁
      (Gluing.naming_of_valid (Compile.compile i).valid) d₁ =
    Gluing.cd (Compile.groupCompatible i) b₂
      (Gluing.naming_of_valid (Compile.compile i).valid) d₂ := by
  subst hb
  rfl

-- [proof->req~clafer-compile-realization~1]
/-- On `SubtypeEnums.canonical i`, `glued` equals canonical
`Compile.Realization.glued i`. -/
theorem glued_canonical :
    glued i (SubtypeEnums.canonical i) = Compile.Realization.glued i :=
  gluing_cd_congr i (bendRealizedBank_canonical i)
    (defaults i (SubtypeEnums.canonical i)) (Compile.Realization.defaults i)

-- [proof->req~clafer-compile-realization~1]
/-- Exact gluing image: every source declaration survives translation along
`Compile.groupLabel i`, and no additional declaration is introduced. -/
theorem glued_declarations_iff (enums : SubtypeEnums i)
    (φ : Formula (BendRealizedVocabulary i).signature (glued i enums).carrier) :
    φ ∈ (glued i enums).declarations ↔
      ∃ q, ((BendRealizedBank i enums).formula q).translate (Compile.groupLabel i) = φ :=
  Iff.rfl

-- [proof->req~clafer-compile-realization~1]
/-- Three-way disjoint decomposition of glued declarations into translated
`#65` formulas, built-in explicit-abstract formulas, and realized field groups. -/
theorem glued_declarations_decomp_iff (enums : SubtypeEnums i)
    (φ : Formula (BendRealizedVocabulary i).signature (glued i enums).carrier) :
    φ ∈ (glued i enums).declarations ↔
      (∃ q, (promote i ((Compile.completeBank i).formula q)).translate (Compile.groupLabel i) = φ) ∨
      (∃ p b, (abstractFormula i enums p b).translate (Compile.groupLabel i) = φ) ∨
      (∃ p, (fieldFormula i p).translate (Compile.groupLabel i) = φ) := by
  rw [glued_declarations_iff]
  constructor
  · rintro ⟨q | (⟨p, b⟩ | p), rfl⟩
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (Or.inl ⟨p, b, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, rfl⟩)
  · rintro (⟨q, rfl⟩ | ⟨p, b, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨.inl q, rfl⟩
    · exact ⟨.inr (.inl ⟨p, b⟩), rfl⟩
    · exact ⟨.inr (.inr p), rfl⟩

-- [impl->req~clafer-compile-realization~1]
/-- Compiled inherited realization output pairing the unchanged `#65`
augmented Compile (and its valid structural MCS) with `BendRealizedBank`. -/
def compileRealized (enums : SubtypeEnums i) :=
  (Compile.compileAugmented i, BendRealizedBank i enums)

-- [proof->req~clafer-compile-realization~1]
/-- Forgetting the realization extension recovers the unchanged `#65`
augmented Compile. -/
@[simp] theorem forget (enums : SubtypeEnums i) :
    (compileRealized i enums).1 = Compile.compileAugmented i := rfl

-- [proof->req~clafer-compile-realization~1]
/-- Forgetting both extensions recovers the original valid structural MCS. -/
@[simp] theorem forget_structural (enums : SubtypeEnums i) :
    (compileRealized i enums).1.structural = Compile.compile i := rfl

-- [proof->req~clafer-compile-realization~1]
theorem compileRealized_canonical :
    compileRealized i (SubtypeEnums.canonical i) = Compile.Realization.compileRealized i :=
  Prod.ext rfl (bendRealizedBank_canonical i)

/-! ## Section 3: Constructed Interpretation, Glued Descent & Whole-Model Correspondence -/

-- [impl->req~clafer-compile-realization~1]
/-- Bend key-head `Bounds` meaning over `ObjectsFiber` for any realized
ordinary-field group diagram (D6), mirroring `BendCompileGroups.BendRawMeaning`
without the effective-abstract guard. -/
def BendFieldMeaning {C U : Type} (f : MCS.Family C) (p : C)
    (d : Compile.Groups.arity f p ⥤q semanticGraph U) : Prop :=
  ∀ x, ContextMember f d x →
    Nonempty (Bounds (f.group p).effective.range
      (ObjectsFiber.obj (f := f) (d := d) (x := x)))

-- [proof->req~clafer-compile-realization~1]
/-- Exact equivalence between Bend's key-head `Bounds` field meaning and
canonical cardinal `InRange` over `Compile.Groups.Objects`. -/
theorem bendFieldMeaning_iff {C U : Type} (f : MCS.Family C) (p : C)
    (d : Compile.Groups.arity f p ⥤q semanticGraph U) :
    BendFieldMeaning f p d ↔
      ∀ x : Set.Elem (d.obj (Compile.Groups.context f p)),
        InRange (f.group p).effective.range
          {y : U // Compile.Groups.Objects f d x.val y} := by
  unfold BendFieldMeaning
  constructor
  · intro h x
    have hb := (bounds_exact _ _).mp (h x.val ⟨_, rfl, x.property⟩)
    exact (inRange_iff _ (objectsHeadEquiv f d x.val)).mp hb
  · intro h x cm
    have hx : x ∈ contextSet f d :=
      (contextMember_nonempty_iff f d x).mp ⟨cm⟩
    apply (bounds_exact _ _).mpr
    exact (inRange_iff _ (objectsHeadEquiv f d x)).mpr (h ⟨x, hx⟩)

-- [impl->req~clafer-compile-realization~1]
/-- Constructed semantic interpretation for `BendRealizedVocabulary i`:
built-in DPGraph predicates (including cover/disjointness), preserved `#65`
authored constraints and concrete groups, and Bend key-head `Bounds` meaning
(`BendFieldMeaning`) for realized ordinary fields (SoSyM §5.5, §6.2.3–6.2.5,
D6). Authored constraint body meaning remains an explicit parameter. -/
def interpretation (U : Type)
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U)) :
    Interpretation (BendRealizedVocabulary i).signature (semanticGraph U) where
  meaning
    | .inl p => (DPGraph.Predicates.interpretation U).meaning p
    | .inr (.inl p) => (Compile.groupInterpretation i U authored).meaning (.inr p)
    | .inr (.inr p) => {d | BendFieldMeaning (Compile.family i) p.val d}

-- [proof->req~clafer-compile-realization~1]
/-- Extensional equality between the Bend-constructed `interpretation` (using
key-head `Bounds` over `ObjectsFiber`) and canonical
`Compile.Realization.interpretation` (using cardinal `InRange`). -/
theorem interpretation_eq (U : Type)
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U)) :
    interpretation i U authored = Compile.Realization.interpretation i U authored := by
  unfold interpretation Compile.Realization.interpretation
  congr 1
  funext s
  rcases s with p | (p | p)
  · rfl
  · rfl
  · exact Set.ext (fun d => bendFieldMeaning_iff (Compile.family i) p.val d)

-- [impl->req~clafer-compile-realization~1]
/-- Descended carrier diagram for configuration `s` on the glued FormalCD. -/
def descend (enums : SubtypeEnums i) {U : Type} (s : Configuration a.Occurrence U) :
    (glued i enums).carrier ⥤q semanticGraph U :=
  (Compile.groupUnlabel i).comp (s.interpret (EffectiveCore.erase i))

@[simp] theorem descend_eq (enums : SubtypeEnums i) {U : Type}
    (s : Configuration a.Occurrence U) :
    descend i enums s = Compile.Realization.descend i s := rfl

-- [proof->req~clafer-compile-realization~1]
/-- Gluing label followed by `descend` recovers the exact interpreted
canonical-role diagram `s.interpret (EffectiveCore.erase i)`. -/
theorem descend_reduct (enums : SubtypeEnums i) {U : Type}
    (s : Configuration a.Occurrence U) :
    (Compile.groupLabel i).comp (descend i enums s) =
      s.interpret (EffectiveCore.erase i) := by
  erw [descend, ← Prefunctor.comp_assoc, Compile.group_label_unlabel, Prefunctor.id_comp]

-- [proof->req~clafer-compile-realization~1]
/-- Modelhood on the glued FormalCD along `descend` is equivalent to modelhood
on the raw `BendRealizedBank` diagram along `s.interpret`. -/
theorem glued_model_iff (enums : SubtypeEnums i) {U : Type}
    (I : Interpretation (BendRealizedVocabulary i).signature (semanticGraph U))
    (s : Configuration a.Occurrence U) :
    I.IsModel (glued i enums).toDPGraph (descend i enums s) ↔
      I.IsModel (BendRealizedBank i enums).diagram (s.interpret (EffectiveCore.erase i)) := by
  have h := I.isModel_range_translate (BendRealizedBank i enums).formula
    (Compile.groupLabel i) (descend i enums s)
  erw [descend_reduct] at h
  exact h

-- [proof->req~clafer-compile-realization~1]
/-- Promoting any `#65` formula into `BendRealizedVocabulary i` preserves
satisfaction verbatim. -/
theorem original_satisfaction {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U)
    (φ : Formula (Compile.groupVocabulary i).signature (Compile.roles i).graph) :
    (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i)) (promote i φ) ↔
      (Compile.groupInterpretation i U authored).Satisfies
        (s.interpret (EffectiveCore.erase i)) φ := by
  rcases φ with ⟨p | q, b⟩ <;> rfl

-- [proof->req~clafer-compile-realization~1]
/-- Batched child-typed satisfaction bridge for a realized ordinary field
`p : FieldId i`, mirroring `BendCompileGroups.raw_satisfies_iff` without the
effective-abstract guard (D6). -/
theorem field_iff_batch {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (p : FieldId i)
    (bct : BatchChildTyped (Compile.family i) s p.val) :
    (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i))
      (fieldFormula i p) ↔
      BendHolds (Compile.family i) s p.val := by
  change BendFieldMeaning (Compile.family i) p.val
      ((Compile.Groups.binding (Compile.family i) p.val).comp
        (s.interpret (EffectiveCore.erase i))) ↔ _
  rw [bendFieldMeaning_iff, bendHolds_iff]
  unfold Semantics.Groups.Holds
  apply forall_congr'
  intro x
  apply inRange_iff
  refine Equiv.subtypeEquivRight fun y => ?_
  rw [← bendObjects_iff, ← bendChildObjects_iff]
  exact objects_interpret_bend_iff (EffectiveCore.erase i) s p.val bct x.val y

-- [proof->req~clafer-compile-realization~1]
/-- Satisfaction of a realized ordinary-field group formula under `s.Typed` is
equivalent to Bend's key-head group condition `BendHolds` (D6). -/
theorem field_iff {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (typed : s.Typed (EffectiveCore.erase i))
    (p : FieldId i) :
    (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i))
      (fieldFormula i p) ↔
      BendHolds (Compile.family i) s p.val :=
  field_iff_batch i authored s p (batchChildTyped_of_typed (EffectiveCore.erase i) s typed p.val)

-- [proof->req~clafer-compile-realization~1]
/-- Direct bridge from `fieldFormula` satisfaction to canonical
`Semantics.Groups.Holds`. -/
theorem field_iff_canonical {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (typed : s.Typed (EffectiveCore.erase i))
    (p : FieldId i) :
    (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i))
      (fieldFormula i p) ↔
      Semantics.Groups.Holds (Compile.family i) s p.val :=
  (field_iff i authored s typed p).trans (bendHolds_iff (Compile.family i) s p.val)

-- [proof->req~clafer-compile-realization~1]
/-- Satisfaction of all generated built-in cover and disjointness formulas for
any valid enumeration table `enums` is equivalent to `BendAbstracts` (SoSyM
§5.5, D2/Q8). -/
theorem abstract_iff (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (inh : s.Inherits (EffectiveCore.erase i)) :
    (∀ p b, (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i))
      (abstractFormula i enums p b)) ↔
      BendAbstracts (Realization.Core.ofInput i) s := by
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · exact (cover_iff (Realization.Core.ofInput i) s d (enums ⟨d, hd⟩)).mp (h ⟨d, hd⟩ false)
    · exact (disjoint_iff (Realization.Core.ofInput i) s inh d (enums ⟨d, hd⟩)).mp (h ⟨d, hd⟩ true)
  · rintro ⟨hcov, hdisj⟩ p b
    cases b
    · exact (cover_iff (Realization.Core.ofInput i) s p.val (enums p)).mpr (hcov p.val p.property)
    · exact (disjoint_iff (Realization.Core.ofInput i) s inh p.val (enums p)).mpr
        (hdisj p.val p.property)

-- [proof->req~clafer-compile-realization~1]
/-- Direct bridge from `abstractFormula` satisfaction to canonical
`Realization.Abstracts`. -/
theorem abstract_iff_canonical (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (inh : s.Inherits (EffectiveCore.erase i)) :
    (∀ p b, (interpretation i U authored).Satisfies (s.interpret (EffectiveCore.erase i))
      (abstractFormula i enums p b)) ↔
      Realization.Abstracts (Realization.Core.ofInput i) s :=
  (abstract_iff i enums authored s inh).trans (bendAbstracts_iff (Realization.Core.ofInput i) s)

-- [proof->req~clafer-compile-realization~1]
/-- Complete model decomposition of `BendRealizedBank` using the constructed
interpretation (not a caller-supplied equivalence assumption). -/
theorem bank_model_iff (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (typed : s.Typed (EffectiveCore.erase i))
    (inh : s.Inherits (EffectiveCore.erase i)) :
    (interpretation i U authored).IsModel (BendRealizedBank i enums).diagram
      (s.interpret (EffectiveCore.erase i)) ↔
      (Compile.groupInterpretation i U authored).IsModel (Compile.completeBank i).diagram
        (s.interpret (EffectiveCore.erase i)) ∧
      BendAbstracts (Realization.Core.ofInput i) s ∧
      (∀ p : FieldId i, BendHolds (Compile.family i) s p.val) := by
  constructor
  · intro h
    refine ⟨?_, (abstract_iff i enums authored s inh).mp ?_, ?_⟩
    · rintro φ ⟨q, rfl⟩
      exact (original_satisfaction i authored s _).mp (h _ ⟨.inl q, rfl⟩)
    · intro p b
      exact h _ ⟨.inr (.inl ⟨p, b⟩), rfl⟩
    · intro p
      exact (field_iff i authored s typed p).mp (h _ ⟨.inr (.inr p), rfl⟩)
  · rintro ⟨ho, ha, hf⟩ φ ⟨q | (⟨p, b⟩ | p), rfl⟩
    · exact (original_satisfaction i authored s _).mpr (ho _ ⟨q, rfl⟩)
    · exact (abstract_iff i enums authored s inh).mpr ha p b
    · exact (field_iff i authored s typed p).mpr (hf p)

-- [proof->req~clafer-compile-realization~1]
/-- Enumeration-independent raw-bank equivalence: modelhood of
`BendRealizedBank i enums` under `interpretation` coincides with canonical
`Compile.Realization.bank i` under `Compile.Realization.interpretation`. -/
theorem bank_model_iff_canonical (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (inh : s.Inherits (EffectiveCore.erase i)) :
    (interpretation i U authored).IsModel (BendRealizedBank i enums).diagram
      (s.interpret (EffectiveCore.erase i)) ↔
      (Compile.Realization.interpretation i U authored).IsModel
        (Compile.Realization.bank i).diagram (s.interpret (EffectiveCore.erase i)) := by
  rw [interpretation_eq]
  constructor
  · rintro h φ ⟨q | (⟨p, b⟩ | p), rfl⟩
    · exact h _ ⟨.inl q, rfl⟩
    · cases b
      · exact (cover_canonical_iff (Realization.Core.ofInput i) s p.val (enums p)).mp
          (h _ ⟨.inr (.inl ⟨p, false⟩), rfl⟩)
      · exact (disjoint_canonical_iff (Realization.Core.ofInput i) s inh p.val (enums p)).mp
          (h _ ⟨.inr (.inl ⟨p, true⟩), rfl⟩)
    · exact h _ ⟨.inr (.inr p), rfl⟩
  · rintro h φ ⟨q | (⟨p, b⟩ | p), rfl⟩
    · exact h _ ⟨.inl q, rfl⟩
    · cases b
      · exact (cover_canonical_iff (Realization.Core.ofInput i) s p.val (enums p)).mpr
          (h _ ⟨.inr (.inl ⟨p, false⟩), rfl⟩)
      · exact (disjoint_canonical_iff (Realization.Core.ofInput i) s inh p.val (enums p)).mpr
          (h _ ⟨.inr (.inl ⟨p, true⟩), rfl⟩)
    · exact h _ ⟨.inr (.inr p), rfl⟩

-- [proof->req~clafer-compile-realization~1]
/-- Enumeration-independent glued-model equivalence with canonical
`Compile.Realization.glued`. -/
theorem glued_model_canonical_iff (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) (inh : s.Inherits (EffectiveCore.erase i)) :
    (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s) ↔
      (Compile.Realization.interpretation i U authored).IsModel
        (Compile.Realization.glued i).toDPGraph (Compile.Realization.descend i s) := by
  rw [glued_model_iff, Compile.Realization.glued_model_iff]
  exact bank_model_iff_canonical i enums authored s inh

-- [impl->req~clafer-compile-realization~1]
/-- Retained authored constraint satisfaction over every original `Compile`
constraint occurrence and binding. Authored body semantics stays an explicit
parameter for constraint denotation and preservation (SoSyM §6.2.3–6.2.5). -/
def AuthoredHolds {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) : Prop :=
  ∀ q : Compile.ConstraintId a, (Compile.groupInterpretation i U authored).Satisfies
    (s.interpret (EffectiveCore.erase i)) (Compile.promote i (Compile.formula i (.inr q)))

-- [proof->req~clafer-compile-realization~1]
@[simp] theorem authoredHolds_iff {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (s : Configuration a.Occurrence U) :
    AuthoredHolds i authored s ↔ Compile.Realization.AuthoredHolds i authored s :=
  Iff.rfl

-- [proof->req~clafer-compile-realization~1]
/-- Structural correspondence connecting glued Bend realized-bank modelhood to
Bend local conditions, retained authored constraints, `BendAbstracts`, and
`BendGroups` (SoSyM §5.5, §6.2.3–6.2.5, B.4–B.5, Appendices 5–6, D2/D4/D6). -/
theorem correspondence (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (selected : BendSelected (Realization.Core.ofInput i))
    (s : Configuration a.Occurrence U) (typed : s.Typed (EffectiveCore.erase i)) :
    (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s) ↔
      BendLocalConditions (EffectiveCore.erase i) s ∧ AuthoredHolds i authored s ∧
      BendAbstracts (Realization.Core.ofInput i) s ∧
      BendGroups (Realization.Core.ofInput i) s := by
  rw [glued_model_iff]
  constructor
  · intro h
    have localModel : (DPGraph.Predicates.interpretation U).IsModel
        (Compile.localFormulas (Compile.family i)).diagram
        (s.interpret (EffectiveCore.erase i)) := by
      rintro φ ⟨l, rfl⟩
      exact h _ ⟨.inl (.inl (.inl l)), rfl⟩
    have hl := (BendInheritedRealization.local_model_iff
      (Realization.Core.ofInput i) s selected typed).mp localModel
    obtain ⟨ho, ha, hf⟩ := (bank_model_iff i enums authored s typed hl.1).mp h
    refine ⟨hl, ?_, ha, ?_⟩
    · intro q
      exact ho _ ⟨.inl (.inr q), rfl⟩
    · intro d hd
      cases he : (Compile.family i).isAbstract d with
      | false =>
        exact (bendHolds_iff (Compile.family i) s d).mpr
          ((Compile.generated_group_iff i authored s typed ⟨d, he⟩).mp (ho _ ⟨.inr ⟨d, he⟩, rfl⟩))
      | true => exact hf ⟨d, he, hd⟩
  · rintro ⟨hl, hc, ha, hg⟩
    apply (bank_model_iff i enums authored s typed hl.1).mpr
    refine ⟨?_, ha, fun p => hg p.val p.property.2⟩
    have localModel := BendInheritedRealization.local_model
      (Realization.Core.ofInput i) s selected typed hl
    rintro φ ⟨(l | q) | p, rfl⟩
    · exact localModel _ ⟨l, rfl⟩
    · exact hc q
    · apply (Compile.generated_group_iff i authored s typed p).mpr
      apply (bendHolds_iff (Compile.family i) s p.val).mp
      apply hg
      cases he : (Realization.Core.ofInput i).explicitAbstract p.val with
      | false => rfl
      | true =>
        have hh := (selected.1 p.val he).1
        change (Compile.family i).isAbstract p.val = true at hh
        rw [p.property] at hh
        contradiction

-- [proof->req~clafer-compile-realization~1]
/-- Direct correspondence bridge to canonical `Compile.Realization.correspondence`
(and canonical `LocalConditions`, `AuthoredHolds`, `Abstracts`, `Groups`). -/
theorem correspondence_canonical (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (selected : BendSelected (Realization.Core.ofInput i))
    (s : Configuration a.Occurrence U) (typed : s.Typed (EffectiveCore.erase i)) :
    (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s) ↔
      s.LocalConditions (EffectiveCore.erase i) ∧ Compile.Realization.AuthoredHolds i authored s ∧
      Realization.Abstracts (Realization.Core.ofInput i) s ∧
      Realization.Groups (Realization.Core.ofInput i) s := by
  rw [correspondence i enums authored selected s typed,
    bendLocalConditions_iff (EffectiveCore.erase i) s typed,
    authoredHolds_iff, bendAbstracts_iff, bendGroups_iff]

-- [proof->req~clafer-compile-realization~1]
/-- Whole-model equivalence: explicit typedness, rootedness, `#87` declaration
disjointness, and glued realized-bank modelhood hold iff `BendSatisfies` and
retained `AuthoredHolds` hold (SoSyM §5.5, §6.2.3–6.2.5, B.4–B.5, Appendices
5–6, D2/D4/D6). -/
theorem whole_model (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (selected : BendSelected (Realization.Core.ofInput i))
    (s : Configuration a.Occurrence U) :
    (s.Typed (EffectiveCore.erase i) ∧ s.Rooted (EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (EffectiveCore.erase i) ∧
      (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s)) ↔
    (BendSatisfies (Realization.Core.ofInput i) s ∧ AuthoredHolds i authored s) := by
  constructor
  · rintro ⟨ht, hr, hd, hm⟩
    obtain ⟨hl, hc, ha, hg⟩ := (correspondence i enums authored selected s ht).mp hm
    exact ⟨⟨ht, hr, hl, ha, hg, hd⟩, hc⟩
  · rintro ⟨⟨ht, hr, hl, ha, hg, hd⟩, hc⟩
    exact ⟨ht, hr, hd, (correspondence i enums authored selected s ht).mpr ⟨hl, hc, ha, hg⟩⟩

-- [proof->req~clafer-compile-realization~1]
/-- Direct bridge from Bend's glued whole-model condition (for any valid
subtype enumeration `enums`) to canonical `Realization.Satisfies` and
`Compile.Realization.AuthoredHolds`, and hence to canonical
`Compile.Realization.whole_model`. -/
theorem whole_model_canonical (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (selected : BendSelected (Realization.Core.ofInput i))
    (s : Configuration a.Occurrence U) :
    (s.Typed (EffectiveCore.erase i) ∧ s.Rooted (EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (EffectiveCore.erase i) ∧
      (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s)) ↔
    (Realization.Satisfies (Realization.Core.ofInput i) s ∧
      Compile.Realization.AuthoredHolds i authored s) :=
  (whole_model i enums authored selected s).trans
    (and_congr (bendSatisfies_iff (Realization.Core.ofInput i) s) (authoredHolds_iff i authored s))

-- [proof->req~clafer-compile-realization~1]
/-- Inherited map restrictions (`headView`, `parentView`, `derefView`,
`targetView`) derived from the same interpreted maps satisfy inverse,
link-preserving Q1 commutation, and forgetful link injection (`targetLink`) on
every configuration (SoSyM §5.5, D4/Q1). -/
theorem whole_model_views_commute {U : Type} (s : Configuration a.Occurrence U)
    (f q : a.Occurrence) :
    Inverse (BendInheritedRealization.headView (Realization.Core.ofInput i) s f q)
      (BendInheritedRealization.parentView (Realization.Core.ofInput i) s f q) ∧
    Commutation (BendInheritedRealization.headView (Realization.Core.ofInput i) s f q)
      (BendInheritedRealization.derefView (Realization.Core.ofInput i) s f q)
      (BendInheritedRealization.targetView (Realization.Core.ofInput i) s f q) ∧
    Function.Injective (BendInheritedRealization.targetLink (Realization.Core.ofInput i) s f q) :=
  ⟨BendInheritedRealization.view_inverse (Realization.Core.ofInput i) s f q,
   BendInheritedRealization.view_commutes (Realization.Core.ofInput i) s f q,
   BendInheritedRealization.target_links_injective (Realization.Core.ofInput i) s f q⟩

-- [proof->req~clafer-compile-realization~1]
/-- Structural scope transport from a glued whole model: any property holding on
a supertype head transports along `BendAncestor` to every subtype head, and any
property holding on a field head transports to every contextual `BendView`
(D4/D6). -/
theorem whole_model_scope_transport (enums : SubtypeEnums i) {U : Type}
    (authored : Interpretation (Constraints.signature i.constraint) (semanticGraph U))
    (selected : BendSelected (Realization.Core.ofInput i))
    (s : Configuration a.Occurrence U)
    (typed : s.Typed (EffectiveCore.erase i))
    (hm : (interpretation i U authored).IsModel (glued i enums).toDPGraph (descend i enums s)) :
    (∀ {q p : a.Occurrence}, BendAncestor (Compile.family i) q p →
      ∀ (body : U → Prop), (∀ x, x ∈ s.head p → body x) → ∀ x, x ∈ s.head q → body x) ∧
    (∀ (f q : a.Occurrence) (body : U → Prop),
      (∀ x, x ∈ s.head f → body x) → ∀ x, x ∈ BendView s f q → body x) := by
  have hl := ((correspondence i enums authored selected s typed).mp hm).1
  exact ⟨fun path body h =>
      constraint_on_subtype (Realization.Core.ofInput i) s hl.1 path body h,
    fun f q body h => constraint_on_view s f q body h⟩

end RealizedBank

-- [proof->req~clafer-compile-realization~1]
/-- End-to-end Bend AST whole-model equivalence connecting
`BendCompileStructure.Input` and `BendRealizationCore.ofInput` to `glued`,
`descend`, `interpretation`, `BendSatisfies`, and `AuthoredHolds`. -/
theorem bendInput_whole_model {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : BendCompileStructure.Input a)
    (enums : SubtypeEnums (BendCompileStructure.decodeInput inp)) {U : Type}
    (authored : Interpretation
      (Constraints.signature (BendCompileStructure.decodeInput inp).constraint)
      (semanticGraph U))
    (selected : BendSelected
      ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a)))
    (s : Configuration a.decode.Occurrence U) :
    (s.Typed ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)) ∧
      s.Rooted ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)) ∧
      s.DeclarationDisjoint
        ((BendStructuralSemantics.erase rootFallback inp).decodeWith (occToDecode a)) ∧
      (interpretation (BendCompileStructure.decodeInput inp) U authored).IsModel
        (glued (BendCompileStructure.decodeInput inp) enums).toDPGraph
        (descend (BendCompileStructure.decodeInput inp) enums s)) ↔
    (BendSatisfies
        ((BendRealizationCore.ofInput rootFallback inp).decodeWith (occToDecode a)) s ∧
      AuthoredHolds (BendCompileStructure.decodeInput inp) authored s) := by
  rw [BendRealizationCore.ofInput_decodeWith_eq] at selected ⊢
  rw [erase_decodeWith_eq]
  exact whole_model (BendCompileStructure.decodeInput inp) enums authored selected s

end Clafer.BendCompileRealization
