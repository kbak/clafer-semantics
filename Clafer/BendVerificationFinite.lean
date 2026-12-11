module

public import Clafer.Verification.Finite
public import Clafer.Verification.Representation
public import Clafer.Semantics.RealizationCompatibility

/-!
# Finite structural checker, diagnostics and representation correspondence for Bend

SoSyM §§5.3–5.5, §6.1–6.2, Table 3/A.1, Appendix 5, B.1–B.5 and Appendix 6
(with `#87` declaration disjointness), mirroring `bend/Clafer/verification_finite/`.

Proves mathematical correspondence between the Bend finite structural checker
layer and canonical `Clafer.Verification.Finite`, `Clafer.Verification.Representation`,
and `Clafer.Semantics.RealizationCompatibility`:
- `BendCandidate n size` ↔ `Verification.Candidate n` via an exact bijection
  (`toCandidate` / `ofCandidate` / `candidateEquiv`),
- `BendPredicateTag` and `bendFailedPredicates` matching the exact 10-predicate
  order of `Clafer.Verification.Import.failedPredicates`,
- `bendCheck` and the two mutation-testing variants `bendCheckCollapsed` and
  `bendCheckUpperBoundMutant`,
- exact equivalence `bendCheck_eq_check`, semantic soundness/completeness
  `bendChecks_iff`, `bendCheck_correct`, `bendMalformed_rejected`, and
  diagnostic completeness `bendFailedPredicates_nil_iff`,
- guarded-fragment preservation `bendSupportedCheckerCompatibility` against
  `Realization.Satisfies`, and
- constructive finite representation `BendDecidableConfig`, `bendEncode`,
  `bendRealize_encode`, `bendRepresentable`, and `bendFiniteModelRepresentable`
  together with canonical `[Fintype U]` inhabitation recovering
  `Verification.representable` and `Verification.finite_model_representable`.
-/

@[expose] public section

namespace Clafer.BendVerificationFinite

open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Verification

/-! ## 1. Size-indexed Bend finite candidate and exact bijection -/

-- [impl->req~clafer-finite-checker~1]
/-- Finite relational candidate indexed explicitly by declaration count `n` and
carrier size `size`, mirroring `bend/Clafer/verification_finite/`.
Occurrence identities are canonical `Fin size` indices; target pairs are never
deduplicated and relations may have missing or multiple endpoints. -/
structure BendCandidate (n size : Nat) where
  root : Fin size
  head : Fin n → Fin size → Bool
  contains : Fin n → Fin size → Fin size → Bool
  deref : Fin n → Fin size → Fin size → Bool

namespace BendCandidate

/-- Forget the explicit `size` index into canonical `Verification.Candidate n`. -/
def toCandidate {n size : Nat} (c : BendCandidate n size) : Candidate n where
  size := size
  root := c.root
  head := c.head
  contains := c.contains
  deref := c.deref

/-- Package a canonical `Verification.Candidate n` with its carrier size index. -/
def ofCandidate {n : Nat} (c : Candidate n) : BendCandidate n c.size where
  root := c.root
  head := c.head
  contains := c.contains
  deref := c.deref

@[simp] theorem toCandidate_size {n size : Nat} (c : BendCandidate n size) :
    c.toCandidate.size = size := rfl

@[simp] theorem toCandidate_ofCandidate {n : Nat} (c : Candidate n) :
    (ofCandidate c).toCandidate = c := by
  cases c
  rfl

@[simp] theorem ofCandidate_toCandidate {n size : Nat} (c : BendCandidate n size) :
    ofCandidate c.toCandidate = c := by
  cases c
  rfl

-- [proof->req~clafer-finite-checker~1]
/-- Exact bijection between size-indexed Bend candidates and canonical
`Verification.Candidate n`. -/
def candidateEquiv (n : Nat) : (Σ size, BendCandidate n size) ≃ Candidate n where
  toFun p := p.2.toCandidate
  invFun c := ⟨c.size, ofCandidate c⟩
  left_inv p := by
    rcases p with ⟨size, c⟩
    rfl
  right_inv c := by
    cases c
    rfl

end BendCandidate

/-! ## 2. Diagnostic tags, finite checker, and mutation-testing variants -/

-- [impl->req~clafer-finite-checker~1]
/-- Diagnostic tags for the ten finite structural checker conjuncts in the exact
order of `Clafer.Verification.Import.failedPredicates`. -/
inductive BendPredicateTag where
  | typed
  | rooted
  | inherits
  | declarationDisjoint
  | abstracts
  | parents
  | references
  | keys
  | multiplicities
  | groups
  deriving DecidableEq, Repr

namespace BendPredicateTag

/-- Canonical diagnostic label matching `Clafer.Verification.Import.failedPredicates`. -/
def label : BendPredicateTag → String
  | .typed => "typed"
  | .rooted => "rooted"
  | .inherits => "inherits"
  | .declarationDisjoint => "declaration_disjoint"
  | .abstracts => "abstracts"
  | .parents => "parents"
  | .references => "references"
  | .keys => "keys"
  | .multiplicities => "multiplicities"
  | .groups => "groups"

end BendPredicateTag

/-- The ten structural checking obligations in `BendPredicateTag` order. -/
def BendChecks {n size : Nat} (m : EffectiveCore n) (c : BendCandidate n size) : Prop :=
  let c' := c.toCandidate
  (realize c').Typed m ∧ (realize c').Rooted m ∧ (realize c').Inherits m ∧
  (realize c').DeclarationDisjoint m ∧ (realize c').Abstracts m ∧
  (realize c').Parents m ∧ (realize c').References m ∧ (realize c').Keys m ∧
  multiplicityChecks m c' ∧ groupChecks m c'

instance {n size : Nat} (m : EffectiveCore n) (c : BendCandidate n size) :
    Decidable (BendChecks m c) := by
  unfold BendChecks
  infer_instance

-- [impl->req~clafer-finite-checker~1]
/-- Per-conjunct failure diagnostics in the exact order of
`Clafer.Verification.Import.failedPredicates`. -/
def bendFailedPredicates {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) : List BendPredicateTag :=
  let c' := c.toCandidate
  ([ (.typed, decide ((realize c').Typed m)),
     (.rooted, decide ((realize c').Rooted m)),
     (.inherits, decide ((realize c').Inherits m)),
     (.declarationDisjoint, decide ((realize c').DeclarationDisjoint m)),
     (.abstracts, decide ((realize c').Abstracts m)),
     (.parents, decide ((realize c').Parents m)),
     (.references, decide ((realize c').References m)),
     (.keys, decide ((realize c').Keys m)),
     (.multiplicities, decide (multiplicityChecks m c')),
     (.groups, decide (groupChecks m c')) ] : List (BendPredicateTag × Bool)).filterMap
       (fun (tag, passed) => if passed then none else some tag)

-- [impl->req~clafer-finite-checker~1]
/-- Terminating finite decision procedure on `BendCandidate`, evaluating the ten
structural conjuncts in `BendPredicateTag` order. -/
def bendCheck {n size : Nat} (m : EffectiveCore n) (c : BendCandidate n size) : Bool :=
  let c' := c.toCandidate
  decide ((realize c').Typed m) &&
  decide ((realize c').Rooted m) &&
  decide ((realize c').Inherits m) &&
  decide ((realize c').DeclarationDisjoint m) &&
  decide ((realize c').Abstracts m) &&
  decide ((realize c').Parents m) &&
  decide ((realize c').References m) &&
  decide ((realize c').Keys m) &&
  decide (multiplicityChecks m c') &&
  decide (groupChecks m c')

/-- Mutant multiplicity predicate counting distinct dereferenced targets in
place of reference occurrences. -/
def bendCollapsedMultiplicity {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) : Prop :=
  ∀ d p, m.family.parent d = some p → ∀ x, c.head p x = true →
    CountInRange (m.family.multiplicity d)
      (if (m.family.reference d).kind = .basic then
        Fintype.card {y : Fin size // c.contains d x y = true}
       else Fintype.card {t : Fin size // ∃ y,
         c.contains d x y = true ∧ c.deref d y t = true})

instance {n size : Nat} (m : EffectiveCore n) (c : BendCandidate n size) :
    Decidable (bendCollapsedMultiplicity m c) := by
  unfold bendCollapsedMultiplicity
  infer_instance

/-- Test-only mutant mirroring `Verification.Examples.collapseMutant`: replaces
reference occurrence counts with distinct dereferenced target counts. -/
def bendCheckCollapsed {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) : Bool :=
  let c' := c.toCandidate
  decide ((realize c').Typed m) &&
  decide ((realize c').Rooted m) &&
  decide ((realize c').Inherits m) &&
  decide ((realize c').DeclarationDisjoint m) &&
  decide ((realize c').Abstracts m) &&
  decide ((realize c').Parents m) &&
  decide ((realize c').References m) &&
  decide ((realize c').Keys m) &&
  decide (bendCollapsedMultiplicity m c) &&
  decide (groupChecks m c')

/-- Test-only mutant mirroring `Verification.Examples.upperBoundMutant`: drops
all local multiplicity upper bounds while retaining lower bounds. -/
def bendCheckUpperBoundMutant {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) : Bool :=
  bendCheck { m with family := { m.family with
    multiplicity := fun d => ⟨(m.family.multiplicity d).lower, .unbounded⟩ } } c

/-! ## 3. Core checker correspondence theorems -/

theorem bendCheck_eq_true_iff {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) :
    bendCheck m c = true ↔ BendChecks m c := by
  unfold bendCheck BendChecks
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem bendChecks_iff_checks {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) :
    BendChecks m c ↔ Checks m c.toCandidate := by
  unfold BendChecks Checks
  tauto

-- [proof->req~clafer-finite-checker~1]
/-- Exact Boolean agreement between `bendCheck` and canonical `Verification.check`. -/
theorem bendCheck_eq_check {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) :
    bendCheck m c = check m c.toCandidate := by
  apply Bool.eq_iff_iff.mpr
  rw [bendCheck_eq_true_iff, bendChecks_iff_checks]
  simp only [check, decide_eq_true_eq]

-- [proof->req~clafer-finite-checker~1]
/-- Propositional equivalence between `BendChecks` and independent
`StructuralSatisfies`. -/
theorem bendChecks_iff {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) :
    BendChecks m c ↔ StructuralSatisfies m (realize c.toCandidate) :=
  (bendChecks_iff_checks m c).trans (checks_iff m c.toCandidate)

-- [proof->req~clafer-finite-checker~1]
/-- Soundness and completeness of `bendCheck` on well-formed, supported cores
and supplied finite candidates. -/
theorem bendCheck_correct {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size)
    (valid : m.WellFormed) (supported : m.Supported) :
    bendCheck m c = true ↔ StructuralSatisfies m (realize c.toCandidate) := by
  rw [bendCheck_eq_check]
  exact check_correct m c.toCandidate valid supported

-- [proof->req~clafer-finite-checker~1]
/-- Ill-typed finite candidates are always rejected by `bendCheck`. -/
theorem bendMalformed_rejected {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size)
    (h : ¬ (realize c.toCandidate).Typed m) :
    bendCheck m c = false := by
  rw [bendCheck_eq_check]
  exact malformed_rejected m c.toCandidate h

private theorem filterMap_failed_nil_iff (l : List (BendPredicateTag × Bool)) :
    l.filterMap (fun (tag, passed) => if passed then none else some tag) = [] ↔
      ∀ p ∈ l, p.2 = true := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨tag, b⟩
    cases b <;> simp [ih]

-- [proof->req~clafer-finite-checker~1]
/-- Diagnostic completeness: `bendFailedPredicates` is empty if and only if
`bendCheck` accepts the candidate. -/
theorem bendFailedPredicates_nil_iff {n size : Nat} (m : EffectiveCore n)
    (c : BendCandidate n size) :
    bendFailedPredicates m c = [] ↔ bendCheck m c = true := by
  unfold bendFailedPredicates bendCheck
  rw [filterMap_failed_nil_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, and_assoc]

/-! ## 4. Guarded-fragment inherited-realization compatibility -/

-- [proof->req~clafer-inherited-realization~1]
/-- Finite checker preservation on selected AST inputs whose effective-core
erasure lies in the guarded fragment, mirroring
`Realization.supported_checker_compatibility`. -/
theorem bendSupportedCheckerCompatibility {a : AST} (i : Compile.Input a)
    (selected : (Realization.Core.ofInput i).Selected)
    (supported : (EffectiveCore.erase i).Supported)
    {size : Nat} (c : BendCandidate a.entries.length size) :
    bendCheck (EffectiveCore.erase i) c = true ↔
      Realization.Satisfies (Realization.Core.ofInput i) (realize c.toCandidate) := by
  rw [bendCheck_eq_check]
  exact Realization.supported_checker_compatibility i selected supported c.toCandidate

/-! ## 5. Constructive finite representation and `[Fintype U]` recovery -/

-- [impl->req~clafer-structural-satisfaction~1]
/-- Constructive finite-representation bundle for a relational configuration
`s : Configuration (Fin n) U`, mirroring Bend's explicit finite enumeration
and decidable membership/relation tables. Any Lean `[Fintype U]` inhabits this
structure noncomputably via `ofFintype`. -/
structure BendDecidableConfig {n : Nat} {U : Type} (s : Configuration (Fin n) U) where
  size : Nat
  equiv : U ≃ Fin size
  headBool : Fin n → U → Bool
  containsBool : Fin n → U → U → Bool
  derefBool : Fin n → U → U → Bool
  head_iff : ∀ d x, headBool d x = true ↔ x ∈ s.head d
  contains_iff : ∀ d p x, containsBool d p x = true ↔ s.contains d p x
  deref_iff : ∀ d x t, derefBool d x t = true ↔ s.deref d x t

namespace BendDecidableConfig

/-- Every `BendCandidate` canonically inhabits `BendDecidableConfig` on its
own realized configuration with the identity carrier bijection. -/
def ofCandidate {n size : Nat} (c : BendCandidate n size) :
    BendDecidableConfig (realize c.toCandidate) where
  size := size
  equiv := Equiv.refl (Fin size)
  headBool := c.head
  containsBool := c.contains
  derefBool := c.deref
  head_iff _ _ := Iff.rfl
  contains_iff _ _ _ := Iff.rfl
  deref_iff _ _ _ := Iff.rfl

/-- Canonical noncomputable inhabitation from any Lean `[Fintype U]`. -/
noncomputable def ofFintype {n : Nat} {U : Type} [Fintype U]
    (s : Configuration (Fin n) U) : BendDecidableConfig s := by
  classical
  exact {
    size := Fintype.card U
    equiv := Fintype.equivFin U
    headBool := fun d x => decide (x ∈ s.head d)
    containsBool := fun d p x => decide (s.contains d p x)
    derefBool := fun d x t => decide (s.deref d x t)
    head_iff := fun _ _ => decide_eq_true_iff
    contains_iff := fun _ _ _ => decide_eq_true_iff
    deref_iff := fun _ _ _ => decide_eq_true_iff }

end BendDecidableConfig

-- [impl->req~clafer-structural-satisfaction~1]
/-- Computable encoding of any `BendDecidableConfig s` into a finite
`BendCandidate n cfg.size`. -/
def bendEncode {n : Nat} {U : Type} {s : Configuration (Fin n) U}
    (cfg : BendDecidableConfig s) : BendCandidate n cfg.size where
  root := cfg.equiv s.root
  head d x := cfg.headBool d (cfg.equiv.symm x)
  contains d p x := cfg.containsBool d (cfg.equiv.symm p) (cfg.equiv.symm x)
  deref d x t := cfg.derefBool d (cfg.equiv.symm x) (cfg.equiv.symm t)

theorem bendEncode_ofCandidate {n size : Nat} (c : BendCandidate n size) :
    bendEncode (BendDecidableConfig.ofCandidate c) = c := by
  cases c
  rfl

theorem bendEncode_ofFintype_toCandidate {n : Nat} {U : Type} [Fintype U]
    (s : Configuration (Fin n) U) :
    (bendEncode (BendDecidableConfig.ofFintype s)).toCandidate = encode s := by
  classical
  rfl

-- [proof->req~clafer-structural-satisfaction~1]
/-- Realizing `bendEncode cfg` yields the exact object-renamed configuration
`s.rename cfg.equiv`. -/
theorem bendRealize_encode {n : Nat} {U : Type} {s : Configuration (Fin n) U}
    (cfg : BendDecidableConfig s) :
    realize (bendEncode cfg).toCandidate = s.rename cfg.equiv := by
  unfold realize bendEncode BendCandidate.toCandidate Configuration.rename
  congr 1
  · funext d
    ext x
    exact cfg.head_iff d (cfg.equiv.symm x)
  · funext d p x
    exact propext (cfg.contains_iff d (cfg.equiv.symm p) (cfg.equiv.symm x))
  · funext d x t
    exact propext (cfg.deref_iff d (cfg.equiv.symm x) (cfg.equiv.symm t))

-- [proof->req~clafer-structural-satisfaction~1]
/-- Constructive representation equivalence: `bendEncode cfg` preserves
`StructuralSatisfies` for every `BendDecidableConfig s`. -/
theorem bendRepresentable {n : Nat} {U : Type} (m : EffectiveCore n)
    {s : Configuration (Fin n) U} (cfg : BendDecidableConfig s) :
    StructuralSatisfies m (realize (bendEncode cfg).toCandidate) ↔
      StructuralSatisfies m s := by
  rw [bendRealize_encode cfg]
  exact structural_rename m s cfg.equiv

/-- Canonical `[Fintype U]` specialization recovering `Verification.representable`. -/
theorem bendRepresentable_ofFintype {n : Nat} {U : Type} [Fintype U]
    (m : EffectiveCore n) (s : Configuration (Fin n) U) :
    StructuralSatisfies m (realize (bendEncode (BendDecidableConfig.ofFintype s)).toCandidate) ↔
      StructuralSatisfies m s :=
  bendRepresentable m (BendDecidableConfig.ofFintype s)

/-- Direct recovery of `Verification.representable` from `bendRepresentable`. -/
theorem representable_from_bend {n : Nat} {U : Type} [Fintype U]
    (m : EffectiveCore n) (s : Configuration (Fin n) U) :
    StructuralSatisfies m (realize (encode s)) ↔ StructuralSatisfies m s := by
  rw [← bendEncode_ofFintype_toCandidate s]
  exact bendRepresentable_ofFintype m s

/-- Normalizing the canonical relational interpretation `s.interpret m` of any
typed configuration `s` recovers `s` identically. -/
theorem normalize_interpret_eq {n : Nat} {U : Type} (m : EffectiveCore n)
    (s : Configuration (Fin n) U) (typed : s.Typed m) :
    SpanModel.normalize m (s.interpret m) s.root = s := by
  cases s with
  | mk root head contains deref =>
    unfold SpanModel.normalize
    congr 1
    · funext d p x
      apply propext
      by_cases hp : (m.family.shape d).hasParent = true
      · rw [SpanModel.head_active m _ d hp]
        change SpanModel.ambient
            (Configuration.headMap m { root, head, contains, deref } d) p x ↔
          contains d p x
        simp only [SpanModel.ambient, Configuration.headMap, Span.red_ofRelation]
        constructor
        · rintro ⟨_, _, h⟩
          exact h
        · intro h
          obtain ⟨hx, c, hc, hpc⟩ := typed.1 d p x h
          have hget : (m.family.parent d).getD d = c := by simp [hc]
          exact ⟨hget ▸ hpc, hx, h⟩
      · rw [SpanModel.head_inactive m _ d hp]
        simp only [SpanModel.ambient, Span.red_ofRelation]
        constructor
        · rintro ⟨_, _, h⟩
          exact h.elim
        · intro h
          obtain ⟨_, c, hc, _⟩ := typed.1 d p x h
          exact (hp (by simp [Family.shape, hc])).elim
    · funext d x t
      apply propext
      by_cases hr : (m.family.shape d).kind ≠ .basic
      · rw [SpanModel.deref_active m _ d hr]
        change SpanModel.ambient
            (Configuration.derefMap m { root, head, contains, deref } d) x t ↔
          deref d x t
        simp only [SpanModel.ambient, Configuration.derefMap, Span.red_ofRelation]
        constructor
        · rintro ⟨_, _, h⟩
          exact h
        · intro h
          obtain ⟨hx, c, hc, htc⟩ := typed.2 d x t h
          have hget : (m.family.reference d).target.getD d = c := by simp [hc]
          exact ⟨hx, hget ▸ htc, h⟩
      · rw [SpanModel.deref_inactive m _ d hr]
        simp only [SpanModel.ambient, Span.red_ofRelation]
        constructor
        · rintro ⟨_, _, h⟩
          exact h.elim
        · intro h
          obtain ⟨_, c, hc, _⟩ := typed.2 d x t h
          cases hhref : m.family.reference d <;>
            simp [Family.shape, ReferenceTo.kind, ReferenceTo.target, hhref] at hc hr

-- [proof->req~clafer-structural-satisfaction~1]
/-- Constructive finite-model representability: any interpreted local-bank model
whose normalized configuration carries a `BendDecidableConfig` encodes to a
`BendCandidate` accepted by `bendCheck`, preserving shared objects and tuple
relations up to the displayed bijection. -/
theorem bendFiniteModelRepresentable {n : Nat} {U : Type} (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q DPGraph.Predicates.semanticGraph.{0,0} U)
    (root : U) (wf : m.WellFormed) (support : m.Supported)
    (model : (DPGraph.Predicates.interpretation U).IsModel
      (Compile.localFormulas m.family).diagram g)
    (global : (SpanModel.normalize m g root).GlobalConditions m)
    (cfg : BendDecidableConfig (SpanModel.normalize m g root)) :
    ∃ c : BendCandidate n cfg.size, ∃ e : U ≃ Fin cfg.size,
      realize c.toCandidate = (SpanModel.normalize m g root).rename e ∧
      bendCheck m c = true := by
  refine ⟨bendEncode cfg, cfg.equiv, bendRealize_encode cfg, ?_⟩
  apply (bendCheck_correct m (bendEncode cfg) wf support).mpr
  apply (bendRepresentable m cfg).mpr
  exact SpanModel.normalize_satisfies m g root model wf support global

-- [proof->req~clafer-structural-satisfaction~1]
/-- Canonical `[Fintype U]` specialization of `bendFiniteModelRepresentable`,
showing that any Lean `Fintype` carrier inhabits `BendDecidableConfig` and
recovers `Verification.finite_model_representable`. -/
theorem bendFiniteModelRepresentable_ofFintype {n : Nat} {U : Type} [Fintype U]
    (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q DPGraph.Predicates.semanticGraph.{0,0} U)
    (root : U) (wf : m.WellFormed) (support : m.Supported)
    (model : (DPGraph.Predicates.interpretation U).IsModel
      (Compile.localFormulas m.family).diagram g)
    (global : (SpanModel.normalize m g root).GlobalConditions m) :
    ∃ size : Nat, ∃ c : BendCandidate n size, ∃ e : U ≃ Fin size,
      realize c.toCandidate = (SpanModel.normalize m g root).rename e ∧
      bendCheck m c = true := by
  let cfg := BendDecidableConfig.ofFintype (SpanModel.normalize m g root)
  obtain ⟨c, e, hreal, hchk⟩ :=
    bendFiniteModelRepresentable m g root wf support model global cfg
  exact ⟨cfg.size, c, e, hreal, hchk⟩

/-- Direct recovery of `Verification.finite_model_representable` from
`bendFiniteModelRepresentable_ofFintype`. -/
theorem finite_model_representable_from_bend {n : Nat} {U : Type} [Fintype U]
    (m : EffectiveCore n)
    (g : m.family.canonicalRoles.graph ⥤q DPGraph.Predicates.semanticGraph.{0,0} U)
    (root : U) (wf : m.WellFormed) (support : m.Supported)
    (model : (DPGraph.Predicates.interpretation U).IsModel
      (Compile.localFormulas m.family).diagram g)
    (global : (SpanModel.normalize m g root).GlobalConditions m) :
    ∃ c : Candidate n, ∃ e : U ≃ Fin c.size,
      realize c = (SpanModel.normalize m g root).rename e ∧
      check m c = true := by
  obtain ⟨_, c, e, hreal, hchk⟩ :=
    bendFiniteModelRepresentable_ofFintype m g root wf support model global
  exact ⟨c.toCandidate, e, hreal, (bendCheck_eq_check m c).symm.trans hchk⟩

end Clafer.BendVerificationFinite
