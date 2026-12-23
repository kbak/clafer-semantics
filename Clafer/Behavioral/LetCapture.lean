module

public import Clafer.Behavioral.PartialObservation
public import Clafer.Behavioral.Transitions

/-!
# Set capture, moving a binding across next, and equality-guarded quantifier rewrites

Behavioral paper §5 Definition 4 and §6.1, with adopted D1/D3. These are
consequences of the existing captured-value meaning, not a named-syntax
substitution theorem. In particular:
1. Lexical capture avoidance alone does not justify moving evaluation of a
   domain across a temporal operator.
2. Rewriting an equality-guarded primitive quantifier
   `all v : integer | (x = v => body(v))` (or guarded/transition forms) to
   value-capturing `let` depends sharply on (a) which equality/extraction mode
   encodes `x = v` (`Atom.equal`, coerced `Atom.integerEqual (.coerce ...)`, or
   strict `Atom.integerEqual (.extract ...)`), (b) whether `x` can be empty or
   multi-valued, and (c) strict D3 `Formula.Defined` obligations on `body(v)`
   across the entire domain versus only at the captured value.
-/

@[expose] public section
namespace Clafer.Behavioral
universe u

namespace Formula
variable {A D : Nat → Type} {C : Type} {U : Type u} {n : Nat}

-- [proof->req~behavioral-environments~1]
/-- The body sees the value at the binding state, including in temporal uses. -/
theorem letSet_capture (τ : Trace C U) (O : Observation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (t : Nat) :
    (letSet d a).denote τ O s ρ t ↔
      a.denote τ O s (ρ.push (O.domain d ρ t)) t := Iff.rfl

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
/-- Moving capture through next is sound when the two domain values agree.
No body restriction or context reattachment is needed; both source signs work. -/
theorem letSet_next_of_stable (τ : Trace C U) (O : Observation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (t : Nat)
    (stable : O.domain d ρ (t + 1) = O.domain d ρ t) :
    (letSet d (.next a)).denote τ O s ρ t ↔
      (next (.letSet d a)).denote τ O s ρ t := by
  simp only [denote, Lifetime.next, Environment.push_this, stable]

-- [proof->req~behavioral-reference-atoms~1]
/-- An unused RHS must still be defined. Erasing it can change the domain even
when no temporal operator or lexical name conflict occurs. -/
theorem letSet_truth_defined (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (ρ : Environment U n) (t : Nat) :
    (letSet d truth).Defined τ O ρ t ↔ ∃ S, O.domain d ρ t = some S := by
  simp [Defined]

theorem letSet_undefined_neither (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat)
    (missing : O.domain d ρ t = none) :
    ¬ (letSet d a).Satisfies τ O true ρ t ∧
      ¬ (letSet d a).Satisfies τ O false ρ t := by
  apply undefined_neither
  simp [Defined, missing]

/-! ## General equality-guarded quantifier vs. let capture (total & partial) -/

-- [proof->req~behavioral-environments~1]
/-- Total signed equivalence (`s = true` and `s = false`): when `eqAtom` matches a
unique witness `w ∈ O.domain dom ρ t` and `O.domain lhs ρ t = {w}`, rewriting
`all v : dom | (eqAtom(v) => body(v))` to `letSet lhs body` preserves signed
denotation in both source signs. -/
theorem quant_all_implies_eq_iff_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {w : U}
    (hw : w ∈ O.domain dom ρ t)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hlhs : O.domain lhs ρ t = {w}) :
    (quant .all dom (.implies (.atom eqAtom) body)).denote τ O s ρ t ↔
      (letSet lhs body).denote τ O s ρ t := by
  cases s with
  | true =>
    simp only [denote, polarity, hlhs]
    constructor
    · intro h
      rcases h w hw with hnot | hbody
      · exact absurd ((hmatch w hw).mpr rfl) hnot
      · exact hbody
    · intro hbody v hv
      by_cases hvw : v = w
      · subst hvw
        exact Or.inr hbody
      · exact Or.inl (fun ha => hvw ((hmatch v hv).mp ha))
  | false =>
    simp only [denote, polarity, hlhs]
    constructor
    · rintro ⟨v, hv, ha, hbody⟩
      have hvw : v = w := (hmatch v hv).mp ha
      subst hvw
      exact hbody
    · intro hbody
      exact ⟨w, hw, (hmatch w hw).mpr rfl, hbody⟩

-- [proof->req~behavioral-environments~1]
/-- Total signed vacuity: when `eqAtom` matches no element of `O.domain dom ρ t`,
`all v : dom | (eqAtom(v) => body(v))` evaluates to `polarity s True` (`True` when
positive, `False` when negative). -/
theorem quant_all_implies_eq_vacuous (τ : Trace C U) (O : Observation A D U)
    (dom : D n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hnomatch : ∀ v ∈ O.domain dom ρ t, ¬ O.atom eqAtom (ρ.push {v}) t) :
    (quant .all dom (.implies (.atom eqAtom) body)).denote τ O s ρ t ↔
      polarity s True := by
  cases s with
  | true =>
    simp only [denote, polarity, ↓reduceIte, Bool.false_eq_true, iff_true]
    intro v hv
    exact Or.inl (hnomatch v hv)
  | false =>
    simp only [denote, polarity, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, iff_false]
    rintro ⟨v, hv, ha, _⟩
    exact hnomatch v hv ha

-- [proof->req~behavioral-environments~1]
/-- Guarded conjunction form (`all v : dom | ((eqAtom(v) && g(v)) => body(v))`):
under a unique match `w` with `O.domain lhs ρ t = {w}`, rewriting to
`letSet lhs (g => body)` preserves signed denotation for any guard `g`
(including guards referencing `v` or temporal subformulas). -/
theorem quant_all_implies_and_eq_iff_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (eqAtom : A (n + 1)) (g body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {w : U}
    (hw : w ∈ O.domain dom ρ t)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hlhs : O.domain lhs ρ t = {w}) :
    (quant .all dom (.implies (.and (.atom eqAtom) g) body)).denote τ O s ρ t ↔
      (letSet lhs (.implies g body)).denote τ O s ρ t := by
  have heq :
      (quant .all dom (.implies (.and (.atom eqAtom) g) body)).denote τ O s ρ t ↔
        (quant .all dom (.implies (.atom eqAtom) (.implies g body))).denote τ O s ρ t := by
    cases s with
    | true =>
      simp only [denote, polarity]
      exact forall₂_congr fun v _ => or_assoc
    | false =>
      simp only [denote, polarity]
      exact exists_congr fun v => and_congr_right fun _ => and_assoc
  exact heq.trans (quant_all_implies_eq_iff_letSet τ O dom lhs eqAtom (.implies g body) s ρ t hw hmatch hlhs)

-- [proof->req~behavioral-environments~1]
/-- Guarded vacuity: when `eqAtom` matches no member of `dom`, the guarded
conjunction form `all v : dom | ((eqAtom(v) && g(v)) => body(v))` is also
vacuously `polarity s True`. -/
theorem quant_all_implies_and_eq_vacuous (τ : Trace C U) (O : Observation A D U)
    (dom : D n) (eqAtom : A (n + 1)) (g body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hnomatch : ∀ v ∈ O.domain dom ρ t, ¬ O.atom eqAtom (ρ.push {v}) t) :
    (quant .all dom (.implies (.and (.atom eqAtom) g) body)).denote τ O s ρ t ↔
      polarity s True := by
  cases s with
  | true =>
    simp only [denote, polarity, ↓reduceIte, Bool.false_eq_true, iff_true]
    intro v hv
    exact Or.inl (Or.inl (hnomatch v hv))
  | false =>
    simp only [denote, polarity, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, iff_false]
    rintro ⟨v, hv, ⟨ha, _⟩, _⟩
    exact hnomatch v hv ha

-- [proof->req~behavioral-environments~1]
/-- Inhabited-guarded rewrite (`some x => let v = x in body(v)`): when `O.domain lhs`
is at most a singleton inside `dom`, `inhab` witnesses nonemptiness, and `eqAtom`
tests singleton membership `lhs = {v}`, `all v : dom | (eqAtom(v) => body(v))`
is equivalent in both signs to `inhab => letSet lhs body`. -/
theorem quant_all_implies_eq_iff_inhabited_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (inhab : A n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hsub : O.domain lhs ρ t = ∅ ∨ ∃ w ∈ O.domain dom ρ t, O.domain lhs ρ t = {w})
    (hinhab : O.atom inhab ρ t ↔ (O.domain lhs ρ t).Nonempty)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ O.domain lhs ρ t = {v}) :
    (quant .all dom (.implies (.atom eqAtom) body)).denote τ O s ρ t ↔
      (implies (.atom inhab) (.letSet lhs body)).denote τ O s ρ t := by
  rcases hsub with hempty | ⟨w, hw, hlhs⟩
  · have hno : ∀ v ∈ O.domain dom ρ t, ¬ O.atom eqAtom (ρ.push {v}) t := by
      intro v hv ha
      have h := (hmatch v hv).mp ha
      rw [hempty] at h
      exact Set.singleton_ne_empty v h.symm
    have hni : ¬ O.atom inhab ρ t := by
      rw [hinhab, hempty]
      exact Set.not_nonempty_empty
    rw [quant_all_implies_eq_vacuous τ O dom eqAtom body s ρ t hno]
    cases s <;> simp [denote, polarity, hni]
  · have hi : O.atom inhab ρ t := hinhab.mpr ⟨w, by rw [hlhs]; exact Set.mem_singleton w⟩
    have hm : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w := by
      intro v hv
      rw [hmatch v hv, hlhs, Set.singleton_eq_singleton_iff]
      exact eq_comm
    rw [quant_all_implies_eq_iff_letSet τ O dom lhs eqAtom body s ρ t hw hm hlhs]
    cases s <;> simp [denote, polarity, hi]

/-! ## Transition sugar (`x = v -[ g ]-> body(v)` and `x = v -[ g ]->> body(v)`) -/

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- Immediate transition sugar under `all v : dom | (x = v -[ guard ]-> body(v))`:
under unique witness `w ∈ dom` with `lhs = {w}`, rewriting eliminates `x = v`
entirely, yielding `letSet lhs (X body)` (unguarded) or
`letSet lhs (g => X body)` (guarded), in both signs. -/
theorem quant_all_transition_immediate_iff_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (ctx : Formula A D (n + 1)) (eqAtom : A (n + 1))
    (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {w : U}
    (hw : w ∈ O.domain dom ρ t)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hlhs : O.domain lhs ρ t = {w}) :
    (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).expand ctx)).denote
          τ O s ρ t ↔
      (letSet lhs (match guard with
        | none => .next body
        | some g => .implies g (.next body))).denote τ O s ρ t := by
  cases guard with
  | none =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_eq_iff_letSet τ O dom lhs eqAtom (.next body) s ρ t hw hmatch hlhs
  | some g =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_and_eq_iff_letSet τ O dom lhs eqAtom g (.next body) s ρ t hw hmatch hlhs

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- Eventual transition sugar under `all v : dom | (x = v -[ guard ]->> body(v))`:
under unique witness `w ∈ dom` with `lhs = {w}`, rewriting eliminates the entry
equality test while **retaining** `eqAtom` inside the `strongUntil` persistence
condition `(ctx && x = v) U body(v)` (comparing future `x` against captured `v`). -/
theorem quant_all_transition_eventual_iff_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (ctx : Formula A D (n + 1)) (eqAtom : A (n + 1))
    (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {w : U}
    (hw : w ∈ O.domain dom ρ t)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hlhs : O.domain lhs ρ t = {w}) :
    (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .eventual (.stop body)).expand ctx)).denote
          τ O s ρ t ↔
      (letSet lhs (match guard with
        | none => .strongUntil (.and ctx (.atom eqAtom)) body
        | some g => .implies g (.strongUntil (.and ctx (.atom eqAtom)) body))).denote
          τ O s ρ t := by
  cases guard with
  | none =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_eq_iff_letSet τ O dom lhs eqAtom
        (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t hw hmatch hlhs
  | some g =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_and_eq_iff_letSet τ O dom lhs eqAtom g
        (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t hw hmatch hlhs

-- [proof->req~behavioral-transition-sugar~1]
/-- Independent `Transitions.Chain.meaning` agrees with the `let`-captured
immediate transition rewrite via `Transitions.expand_agrees`. -/
theorem quant_all_transition_immediate_meaning_iff_letSet (τ : Trace C U) (O : Observation A D U)
    (dom lhs : D n) (ctx : Formula A D (n + 1)) (eqAtom : A (n + 1))
    (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (ρ : Environment U n) (t : Nat) {w : U}
    (hw : w ∈ O.domain dom ρ t)
    (hmatch : ∀ v ∈ O.domain dom ρ t, O.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hlhs : O.domain lhs ρ t = {w}) :
    (∀ v ∈ O.domain dom ρ t,
      (Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).meaning
        τ O ctx (ρ.push {v}) true t) ↔
      (letSet lhs (match guard with
        | none => .next body
        | some g => .implies g (.next body))).denote τ O true ρ t := by
  have hrew : (∀ v ∈ O.domain dom ρ t,
      (Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).meaning
        τ O ctx (ρ.push {v}) true t) ↔
      (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).expand ctx)).denote
          τ O true ρ t := by
    simp only [denote]
    exact forall₂_congr fun v _ =>
      (Transitions.Chain.expand_agrees τ O ctx _ (ρ.push {v}) true t).symm
  exact hrew.trans
    (quant_all_transition_immediate_iff_letSet τ O dom lhs ctx eqAtom guard body true ρ t hw hmatch hlhs)

/-! ## Strict `Defined` boundary between equality-guarded `all` and `letSet` -/

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact strict `Defined` obligation of `all v : dom | (eqAtom(v) => body(v))`:
the domain must be defined and BOTH `eqAtom` and `body` must be defined for
every `v ∈ Dom`, even for values `v` that falsify `eqAtom`. -/
theorem quant_all_implies_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (dom : D n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (ρ : Environment U n) (t : Nat) :
    (quant .all dom (.implies (.atom eqAtom) body)).Defined τ O ρ t ↔
      ∃ Dom, O.domain dom ρ t = some Dom ∧
        ∀ v ∈ Dom, (∃ p, O.atom eqAtom (ρ.push {v}) t = some p) ∧
          body.Defined τ O (ρ.push {v}) t := by
  simp [Defined]

-- [proof->req~behavioral-reference-atoms~1]
/-- One-way strict definedness monotonicity: whenever `lhs` evaluates to `{w}`
for some `w ∈ Dom`, strict definedness of `all v : dom | (eqAtom(v) => body(v))`
implies strict definedness of `letSet lhs body`. The converse fails in general
when `body(v)` is partial on some `v ≠ w`. -/
theorem quant_all_implies_defined_implies_letSet_defined (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (eqAtom : A (n + 1))
    (body : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (hqdef : (quant .all dom (.implies (.atom eqAtom) body)).Defined τ O ρ t) :
    (letSet lhs body).Defined τ O ρ t := by
  rcases hqdef with ⟨Dom', hdom', hall⟩
  rw [hdom] at hdom'
  cases hdom'
  exact ⟨{w}, hlhs, (hall w hw).2⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- One-way strict `Satisfies` preservation for compiler rewrites (both signs):
when `lhs` evaluates to `{w}` for a unique matching witness `w ∈ Dom`,
satisfaction of `all v : dom | (eqAtom(v) => body(v))` implies satisfaction of
`letSet lhs body` without assuming `body` is defined across all of `Dom`.
Rewriting `all` to `let` therefore never changes a defined truth verdict; it can
only turn an undefined quantifier into a defined `let` result. -/
theorem quant_all_implies_satisfies_implies_letSet (τ : Trace C U) (O : PartialObservation A D U)
    (dom lhs : D n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hsat : (quant .all dom (.implies (.atom eqAtom) body)).Satisfies τ O s ρ t) :
    (letSet lhs body).Satisfies τ O s ρ t := by
  have hcdom : O.canonical.domain dom ρ t = Dom := by
    simp [PartialObservation.canonical, PartialObservation.complete, hdom]
  have hclhs : O.canonical.domain lhs ρ t = {w} := by
    simp [PartialObservation.canonical, PartialObservation.complete, hlhs]
  exact ⟨quant_all_implies_defined_implies_letSet_defined τ O dom lhs eqAtom body ρ t hdom hw hlhs hsat.1,
    (quant_all_implies_eq_iff_letSet τ O.canonical dom lhs eqAtom body s ρ t
      (hcdom.symm ▸ hw) (fun v hv => hmatch v (hcdom ▸ hv)) hclhs).mp hsat.2⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- One-way strict `Satisfies` preservation for guarded conjunctions (both signs):
when `lhs` evaluates to `{w}` for a unique matching witness `w ∈ Dom`,
satisfaction of `all v : dom | ((eqAtom(v) && g(v)) => body(v))` implies
satisfaction of `letSet lhs (g => body)` without assuming universal definedness
of `g` or `body` across `Dom`. -/
theorem quant_all_implies_and_satisfies_implies_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (eqAtom : A (n + 1))
    (g body : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (t : Nat)
    {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hsat : (quant .all dom (.implies (.and (.atom eqAtom) g) body)).Satisfies τ O s ρ t) :
    (letSet lhs (.implies g body)).Satisfies τ O s ρ t := by
  have hcdom : O.canonical.domain dom ρ t = Dom := by
    simp [PartialObservation.canonical, PartialObservation.complete, hdom]
  have hclhs : O.canonical.domain lhs ρ t = {w} := by
    simp [PartialObservation.canonical, PartialObservation.complete, hlhs]
  have hldef : (letSet lhs (.implies g body)).Defined τ O ρ t := by
    rcases hsat.1 with ⟨Dom', hdom', hall⟩
    rw [hdom] at hdom'
    cases hdom'
    exact ⟨{w}, hlhs, (hall w hw).1.2, (hall w hw).2⟩
  exact ⟨hldef,
    (quant_all_implies_and_eq_iff_letSet τ O.canonical dom lhs eqAtom g body s ρ t
      (hcdom.symm ▸ hw) (fun v hv => hmatch v (hcdom ▸ hv)) hclhs).mp hsat.2⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Sufficient strict `Satisfies` equivalence (both signs) between
`all v : dom | (eqAtom(v) => body(v))` and `letSet lhs body`: holds when
`eqAtom` uniquely matches `w ∈ Dom` with `lhs = {w}`, `eqAtom` is defined on
`Dom`, and `body` is defined across all `v ∈ Dom`. -/
theorem quant_all_implies_satisfies_iff_letSet (τ : Trace C U) (O : PartialObservation A D U)
    (dom lhs : D n) (eqAtom : A (n + 1)) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (heqdef : ∀ v ∈ Dom, ∃ p, O.atom eqAtom (ρ.push {v}) t = some p)
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hbodydef : ∀ v ∈ Dom, body.Defined τ O (ρ.push {v}) t) :
    (quant .all dom (.implies (.atom eqAtom) body)).Satisfies τ O s ρ t ↔
      (letSet lhs body).Satisfies τ O s ρ t := by
  have hcdom : O.canonical.domain dom ρ t = Dom := by
    simp [PartialObservation.canonical, PartialObservation.complete, hdom]
  have hclhs : O.canonical.domain lhs ρ t = {w} := by
    simp [PartialObservation.canonical, PartialObservation.complete, hlhs]
  have hqdef : (quant .all dom (.implies (.atom eqAtom) body)).Defined τ O ρ t :=
    ⟨Dom, hdom, fun v hv => ⟨heqdef v hv, hbodydef v hv⟩⟩
  have hldef : (letSet lhs body).Defined τ O ρ t :=
    ⟨{w}, hlhs, hbodydef w hw⟩
  simp only [Satisfies, hqdef, hldef, true_and]
  exact quant_all_implies_eq_iff_letSet τ O.canonical dom lhs eqAtom body s ρ t
    (hcdom.symm ▸ hw) (fun v hv => hmatch v (hcdom ▸ hv)) hclhs

-- [proof->req~behavioral-reference-atoms~1]
/-- Sufficient strict `Satisfies` equivalence (both signs) for the guarded
conjunction form `all v : dom | ((eqAtom(v) && g(v)) => body(v))` vs.
`letSet lhs (g => body)`. -/
theorem quant_all_implies_and_satisfies_iff_letSet (τ : Trace C U) (O : PartialObservation A D U)
    (dom lhs : D n) (eqAtom : A (n + 1)) (g body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (heqdef : ∀ v ∈ Dom, ∃ p, O.atom eqAtom (ρ.push {v}) t = some p)
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hgdef : ∀ v ∈ Dom, g.Defined τ O (ρ.push {v}) t)
    (hbodydef : ∀ v ∈ Dom, body.Defined τ O (ρ.push {v}) t) :
    (quant .all dom (.implies (.and (.atom eqAtom) g) body)).Satisfies τ O s ρ t ↔
      (letSet lhs (.implies g body)).Satisfies τ O s ρ t := by
  have hcdom : O.canonical.domain dom ρ t = Dom := by
    simp [PartialObservation.canonical, PartialObservation.complete, hdom]
  have hclhs : O.canonical.domain lhs ρ t = {w} := by
    simp [PartialObservation.canonical, PartialObservation.complete, hlhs]
  have hqdef : (quant .all dom (.implies (.and (.atom eqAtom) g) body)).Defined τ O ρ t :=
    ⟨Dom, hdom, fun v hv => ⟨⟨heqdef v hv, hgdef v hv⟩, hbodydef v hv⟩⟩
  have hldef : (letSet lhs (.implies g body)).Defined τ O ρ t :=
    ⟨{w}, hlhs, ⟨hgdef w hw, hbodydef w hw⟩⟩
  simp only [Satisfies, hqdef, hldef, true_and]
  exact quant_all_implies_and_eq_iff_letSet τ O.canonical dom lhs eqAtom g body s ρ t
    (hcdom.symm ▸ hw) (fun v hv => hmatch v (hcdom ▸ hv)) hclhs

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- One-way strict `Satisfies` preservation for immediate transition sugar
`all v : dom | (x = v -[ guard ]-> body(v))` (both signs), without assuming
universal definedness of `guard` or `next body` across `Dom`. -/
theorem quant_all_transition_immediate_satisfies_implies_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (ctx : Formula A D (n + 1))
    (eqAtom : A (n + 1)) (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hsat : (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).expand ctx)).Satisfies
          τ O s ρ t) :
    (letSet lhs (match guard with
      | none => .next body
      | some g => .implies g (.next body))).Satisfies τ O s ρ t := by
  cases guard with
  | none =>
    exact quant_all_implies_satisfies_implies_letSet τ O dom lhs eqAtom (.next body) s ρ t
      hdom hw hlhs hmatch (by
        simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
          Transitions.Chain.sequence_stop] using hsat)
  | some g =>
    exact quant_all_implies_and_satisfies_implies_letSet τ O dom lhs eqAtom g (.next body) s ρ t
      hdom hw hlhs hmatch (by
        simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
          Transitions.Chain.sequence_stop] using hsat)

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- Sufficient strict `Satisfies` equivalence for immediate transition sugar
`all v : dom | (x = v -[ guard ]-> body(v))` (both signs). -/
theorem quant_all_transition_immediate_satisfies_iff_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (ctx : Formula A D (n + 1))
    (eqAtom : A (n + 1)) (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (heqdef : ∀ v ∈ Dom, ∃ p, O.atom eqAtom (ρ.push {v}) t = some p)
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hgdef : ∀ g, guard = some g → ∀ v ∈ Dom, g.Defined τ O (ρ.push {v}) t)
    (hbodydef : ∀ v ∈ Dom, (Formula.next body).Defined τ O (ρ.push {v}) t) :
    (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .immediate (.stop body)).expand ctx)).Satisfies
          τ O s ρ t ↔
      (letSet lhs (match guard with
        | none => .next body
        | some g => .implies g (.next body))).Satisfies τ O s ρ t := by
  cases guard with
  | none =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_satisfies_iff_letSet τ O dom lhs eqAtom (.next body) s ρ t
        hdom hw hlhs heqdef hmatch hbodydef
  | some g =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_and_satisfies_iff_letSet τ O dom lhs eqAtom g (.next body) s ρ t
        hdom hw hlhs heqdef hmatch (hgdef g rfl) hbodydef

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- One-way strict `Satisfies` preservation for eventual transition sugar
`all v : dom | (x = v -[ guard ]->> body(v))` (both signs), without assuming
universal definedness of `guard` or the `strongUntil` body across `Dom`. -/
theorem quant_all_transition_eventual_satisfies_implies_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (ctx : Formula A D (n + 1))
    (eqAtom : A (n + 1)) (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hsat : (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .eventual (.stop body)).expand ctx)).Satisfies
          τ O s ρ t) :
    (letSet lhs (match guard with
      | none => .strongUntil (.and ctx (.atom eqAtom)) body
      | some g => .implies g (.strongUntil (.and ctx (.atom eqAtom)) body))).Satisfies
        τ O s ρ t := by
  cases guard with
  | none =>
    exact quant_all_implies_satisfies_implies_letSet τ O dom lhs eqAtom
      (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t hdom hw hlhs hmatch (by
        simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
          Transitions.Chain.sequence_stop] using hsat)
  | some g =>
    exact quant_all_implies_and_satisfies_implies_letSet τ O dom lhs eqAtom g
      (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t hdom hw hlhs hmatch (by
        simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
          Transitions.Chain.sequence_stop] using hsat)

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-transition-sugar~1]
/-- Sufficient strict `Satisfies` equivalence for eventual transition sugar
`all v : dom | (x = v -[ guard ]->> body(v))` (both signs). -/
theorem quant_all_transition_eventual_satisfies_iff_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (ctx : Formula A D (n + 1))
    (eqAtom : A (n + 1)) (guard : Option (Formula A D (n + 1))) (body : Formula A D (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (heqdef : ∀ v ∈ Dom, ∃ p, O.atom eqAtom (ρ.push {v}) t = some p)
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hgdef : ∀ g, guard = some g → ∀ v ∈ Dom, g.Defined τ O (ρ.push {v}) t)
    (hbodydef : ∀ v ∈ Dom,
      (Formula.strongUntil (.and ctx (.atom eqAtom)) body).Defined τ O (ρ.push {v}) t) :
    (quant .all dom
        ((Transitions.Chain.link (.atom eqAtom) guard .eventual (.stop body)).expand ctx)).Satisfies
          τ O s ρ t ↔
      (letSet lhs (match guard with
        | none => .strongUntil (.and ctx (.atom eqAtom)) body
        | some g => .implies g (.strongUntil (.and ctx (.atom eqAtom)) body))).Satisfies
          τ O s ρ t := by
  cases guard with
  | none =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_satisfies_iff_letSet τ O dom lhs eqAtom
        (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t
        hdom hw hlhs heqdef hmatch hbodydef
  | some g =>
    simpa [Transitions.Chain.expand, Transitions.precondition, Transitions.step,
      Transitions.Chain.sequence_stop] using
      quant_all_implies_and_satisfies_iff_letSet τ O dom lhs eqAtom g
        (.strongUntil (.and ctx (.atom eqAtom)) body) s ρ t
        hdom hw hlhs heqdef hmatch (hgdef g rfl) hbodydef

-- [proof->req~behavioral-reference-atoms~1]
/-- T2 parent-lifetime cancellation corollary for `next`: when the context's
parent is absent at `t + 1`, `X body(v)` is trivially `Defined` for every
`v ∈ Dom`, so `all v : dom | (eqAtom(v) => X body(v))` and
`letSet lhs (X body)` agree on `Satisfies` without needing `body` defined at
unmatched domain values. When the parent survives at `t + 1`, the definedness
gap remains. -/
theorem quant_all_implies_next_cancelled_satisfies_iff_letSet (τ : Trace C U)
    (O : PartialObservation A D U) (dom lhs : D n) (eqAtom : A (n + 1))
    (body : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (t : Nat)
    {Dom : Set U} {w : U}
    (hdom : O.domain dom ρ t = some Dom) (hw : w ∈ Dom)
    (hlhs : O.domain lhs ρ t = some {w})
    (heqdef : ∀ v ∈ Dom, ∃ p, O.atom eqAtom (ρ.push {v}) t = some p)
    (hmatch : ∀ v ∈ Dom, O.canonical.atom eqAtom (ρ.push {v}) t ↔ v = w)
    (hcancel : ¬ τ.ParentPresent ρ.this (t + 1)) :
    (quant .all dom (.implies (.atom eqAtom) (.next body))).Satisfies τ O s ρ t ↔
      (letSet lhs (.next body)).Satisfies τ O s ρ t :=
  quant_all_implies_satisfies_iff_letSet τ O dom lhs eqAtom (.next body) s ρ t
    hdom hw hlhs heqdef hmatch (fun _ _ hp => absurd hp hcancel)

/-! ## Specialized primitive-expression boundary (`PartialObservation.primitives`)

Contrasts the three distinct resolved encodings of `x = v` over the integer domain
`R.domain`:
1. **Relational set equality** (`Atom.equal x.shift (.set (.var 0))`):
   - empty `x = ∅` and multi-valued `|x| ≥ 2` both make `x = v` defined and `False`
     (vacuous `all`), so bare `let v = x` agrees on singleton `x = {R.encode z}`
     (under universal `body` definedness, or one-way `all ⇒ let` without it),
     while `some x => let v = x` agrees on `x.Subsingleton ∧ x ⊆ R.domain` (when
     `body` is also defined on `∅` if `x = ∅`).
2. **Coerced integer equality** (`Atom.integerEqual (.coerce x.shift) (.coerce (.set (.var 0)))`):
   - `coerce ∅ = some 0` and finite multi-valued sets coerce to their sum, so `all`
     binds `v = R.encode (coerce x)` (NOT vacuous on `no x`!) and matches
     `let v = .integer (.coerce x)` for EVERY finite integer subset `S ⊆ R.domain`
     (while `some x => let ...` disagrees on `S = ∅`!).
3. **Strict singleton extraction** (`Atom.integerEqual (.extract x.shift) (.extract (.set (.var 0)))`):
   - `extract ∅ = none` and `extract S = none` for `|S| ≥ 2`, so empty and
     multi-valued `x` make BOTH `all` and `let v = .integer (.extract x)` undefined
     (`¬ Defined`, failing `Satisfies` in both signs).
-/

section PrimitiveEqualityBoundary
open PrimitiveExpression

variable {k : Nat} (m : Structural.Core k) (τ : Trace (Fin k) U)
  (R : Constraints.IntegerRealization U)

-- Inherit `noncomputable` from `PrimitiveExpression.shiftCollection`.
/-- Relational set equality guard `x = v` (`var 0` is `v`). -/
noncomputable def relEqAtom (x : CollectionExpr (Fin k) n) : PrimitiveExpression.Atom (Fin k) (n + 1) :=
  .equal (shiftCollection x) (.set (.var 0))

/-- Coerced integer equality guard `coerce(x) = coerce(v)` (`var 0` is `v`). -/
noncomputable def coerceEqAtom (x : CollectionExpr (Fin k) n) : PrimitiveExpression.Atom (Fin k) (n + 1) :=
  .integerEqual (.coerce (shiftCollection x)) (.coerce (.set (.var 0)))

/-- Strict extraction equality guard `extract(x) = extract(v)` (`var 0` is `v`). -/
noncomputable def extractEqAtom (x : CollectionExpr (Fin k) n) : PrimitiveExpression.Atom (Fin k) (n + 1) :=
  .integerEqual (.extract (shiftCollection x)) (.extract (.set (.var 0)))

private theorem prim_relEq_eval (ρ : Environment U n) (t : Nat)
    (x : CollectionExpr (Fin k) n) {S : Set U}
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (v : U) :
    (PartialObservation.primitives m τ R).atom (relEqAtom x) (ρ.push {v}) t = some (S = {v}) := by
  simp only [PartialObservation.primitives, relEqAtom, Atom.eval,
    collection_shift, hx, Option.bind_some, collection, SetExpr.eval, Environment.push_zero,
    Option.map_some]

private theorem prim_coerce_var0 (ρ : Environment U n) (t : Nat) {v : U} (hv : v ∈ R.domain) :
    integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
      (.coerce (.set (.var 0))) = some (R.decode v) := by
  rcases hv with ⟨z, rfl⟩
  rw [coerce_eval]
  simp [collection, SetExpr.eval, Environment.push_zero, IntegerObservation.coerce_singleton,
    R.decode_encode]

private theorem prim_extract_var0 (ρ : Environment U n) (t : Nat) {v : U} (hv : v ∈ R.domain) :
    integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
      (.extract (.set (.var 0))) = some (R.decode v) := by
  rcases hv with ⟨z, rfl⟩
  have hex : R.extract {R.encode z} = some z := (R.extract_eq_some_iff _ _).mpr rfl
  simp only [integer, integerValue, collection, SetExpr.eval, Environment.push_zero,
    Option.bind_some, hex, Option.map_some, R.decode_encode]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 1 one-way compiler soundness (relational equality `x = v`, singleton
`x = {R.encode z}`): `all v : int | (x = v => body(v))` implies
`let v = x in body(v)` in both signs without assuming `body` is defined across
all of `R.domain`. -/
theorem prim_relEq_singleton_satisfies_implies_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {z : Int}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some {R.encode z})
    (hsat : (quant .all domInt (.implies (.atom (relEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t) :
    (letSet x body).Satisfies τ (PartialObservation.primitives m τ R) s ρ t := by
  refine quant_all_implies_satisfies_implies_letSet τ (PartialObservation.primitives m τ R)
    domInt x (relEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hx ?_ hsat
  intro v _
  simp only [PartialObservation.canonical, PartialObservation.complete,
    prim_relEq_eval m τ R ρ t x hx v, Option.getD_some, Set.singleton_eq_singleton_iff, eq_comm]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 1 (relational equality `x = v`, singleton `x = {R.encode z}`):
`all v : int | (x = v => body(v))` is strictly `Satisfies`-equivalent to
`let v = x in body(v)` in both signs when `body` is defined across `R.domain`. -/
theorem prim_relEq_singleton_satisfies_iff_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {z : Int}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some {R.encode z})
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t) :
    (quant .all domInt (.implies (.atom (relEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (letSet x body).Satisfies τ (PartialObservation.primitives m τ R) s ρ t := by
  refine quant_all_implies_satisfies_iff_letSet τ (PartialObservation.primitives m τ R)
    domInt x (relEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hx ?_ ?_ hbodydef
  · intro v _
    exact ⟨{R.encode z} = {v}, prim_relEq_eval m τ R ρ t x hx v⟩
  · intro v _
    simp only [PartialObservation.canonical, PartialObservation.complete,
      prim_relEq_eval m τ R ρ t x hx v, Option.getD_some, Set.singleton_eq_singleton_iff, eq_comm]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 1 (relational equality `x = v`, `0..1` scalar `x.Subsingleton ∧ x ⊆ R.domain`):
`all v : int | (x = v => body(v))` is strictly `Satisfies`-equivalent to
`some x => let v = x in body(v)` when `body` is defined on all of `R.domain` AND
(in the empty case) also defined when `v = ∅`. -/
theorem prim_relEq_subsingleton_satisfies_iff_inhabited_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hsub : S.Subsingleton) (htyped : S ⊆ R.domain)
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t)
    (hemptydef : S = ∅ →
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push ∅) t) :
    (quant .all domInt (.implies (.atom (relEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (implies (.atom (.inhabited x)) (.letSet x body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t := by
  have hsub_cases : S = ∅ ∨ ∃ w ∈ R.domain, S = {w} := by
    by_cases hne : S.Nonempty
    · obtain ⟨w, hw⟩ := hne
      exact Or.inr ⟨w, htyped hw, hsub.eq_singleton_of_mem hw⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  have hqdef : (quant .all domInt (.implies (.atom (relEqAtom x)) body)).Defined
      τ (PartialObservation.primitives m τ R) ρ t :=
    ⟨R.domain, hdom, fun v hv => ⟨⟨S = {v}, prim_relEq_eval m τ R ρ t x hx v⟩, hbodydef v hv⟩⟩
  have hldef : (implies (.atom (.inhabited x)) (.letSet x body)).Defined
      τ (PartialObservation.primitives m τ R) ρ t := by
    refine ⟨⟨S.Nonempty, ?_⟩, S, hx, ?_⟩
    · simp [PartialObservation.primitives, Atom.eval, hx]
    · rcases hsub_cases with rfl | ⟨w, hw, rfl⟩
      · exact hemptydef rfl
      · exact hbodydef w hw
  have hcdom : (PartialObservation.primitives m τ R).canonical.domain domInt ρ t = R.domain := by
    simp [PartialObservation.canonical, PartialObservation.complete, PartialObservation.primitives, hdom]
  have hclhs : (PartialObservation.primitives m τ R).canonical.domain x ρ t = S := by
    simp [PartialObservation.canonical, PartialObservation.complete, PartialObservation.primitives, hx]
  simp only [Satisfies, hqdef, hldef, true_and]
  refine quant_all_implies_eq_iff_inhabited_letSet τ (PartialObservation.primitives m τ R).canonical
    domInt x (.inhabited x) (relEqAtom x) body s ρ t ?_ ?_ ?_
  · simpa [hcdom, hclhs] using hsub_cases
  · simp [PartialObservation.canonical, PartialObservation.complete, PartialObservation.primitives,
      Atom.eval, hx]
  · intro v _
    rw [hclhs]
    simp only [PartialObservation.canonical, PartialObservation.complete,
      prim_relEq_eval m τ R ρ t x hx v, Option.getD_some]

-- [proof->req~behavioral-environments~1]
/-- Mode 1 (relational equality `x = v`, absent `x = ∅` OR multi-valued `|x| ≥ 2`):
`x = v` is defined and `False` for every `v ∈ R.domain`, so
`all v : int | (x = v => body(v))` is vacuously `polarity s True` in `denote`. -/
theorem prim_relEq_nonSingleton_vacuous_denote
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hnotSing : ∀ v ∈ R.domain, S ≠ {v}) :
    (quant .all domInt (.implies (.atom (relEqAtom x)) body)).denote
        τ (PartialObservation.primitives m τ R).canonical s ρ t ↔
      polarity s True := by
  refine quant_all_implies_eq_vacuous τ (PartialObservation.primitives m τ R).canonical
    domInt (relEqAtom x) body s ρ t ?_
  intro v hv
  have hv' : v ∈ R.domain := by
    simpa [PartialObservation.canonical, PartialObservation.complete,
      PartialObservation.primitives, hdom] using hv
  simp [PartialObservation.canonical, PartialObservation.complete,
    prim_relEq_eval m τ R ρ t x hx v, hnotSing v hv']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-integer-coercion~1]
/-- Mode 2 one-way compiler soundness (coerced integer equality): for any finite
integer subset `S ⊆ R.domain`, satisfaction of
`all v : int | (coerce(x) = coerce(v) => body(v))` implies satisfaction of
`let v = .integer (.coerce x) in body(v)` in both signs without assuming `body`
is defined across all of `R.domain`. -/
theorem prim_coerceEq_finite_satisfies_implies_letSet_coerce
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hfin : S.Finite) (htyped : S ⊆ R.domain)
    (hsat : (quant .all domInt (.implies (.atom (coerceEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t) :
    (letSet (.integer (.coerce x)) body).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t := by
  obtain ⟨z, hz⟩ := (IntegerObservation.coerce_defined_iff R S).mpr ⟨hfin, htyped⟩
  have hcol : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.coerce x)) = some {R.encode z} := by
    simp only [collection, integerValue, hx, Option.bind_some, hz, Option.map_some]
  have heval : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).atom (coerceEqAtom x) (ρ.push {v}) t =
        some (z = R.decode v) := by
    intro v hv
    simp only [PartialObservation.primitives, coerceEqAtom, Atom.eval]
    have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
        (.coerce (shiftCollection x)) = some z := by
      rw [coerce_eval, collection_shift, hx, Option.bind_some, hz]
    rw [hshift, prim_coerce_var0 m τ R ρ t hv]
    rfl
  refine quant_all_implies_satisfies_implies_letSet τ (PartialObservation.primitives m τ R)
    domInt (.integer (.coerce x)) (coerceEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hcol ?_ hsat
  intro v hv
  simp only [PartialObservation.canonical, PartialObservation.complete, heval v hv, Option.getD_some]
  rcases hv with ⟨j, rfl⟩
  rw [R.decode_encode]
  exact ⟨fun h => congrArg R.encode h.symm, fun h => (R.encode.injective h).symm⟩

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-integer-coercion~1]
/-- Mode 2 (coerced integer equality `coerce(x) = coerce(v)`): for ANY finite
integer subset `S ⊆ R.domain` — including empty `S = ∅` (sum `0`) AND
multi-valued finite sets (sum `∑ S`) — `all v : int | (coerce(x) = coerce(v) => body(v))`
is strictly `Satisfies`-equivalent in both signs to
`let v = .integer (.coerce x) in body(v)` whenever `body` is defined on `R.domain`. -/
theorem prim_coerceEq_finite_satisfies_iff_letSet_coerce
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hfin : S.Finite) (htyped : S ⊆ R.domain)
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t) :
    (quant .all domInt (.implies (.atom (coerceEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (letSet (.integer (.coerce x)) body).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t := by
  obtain ⟨z, hz⟩ := (IntegerObservation.coerce_defined_iff R S).mpr ⟨hfin, htyped⟩
  have hint : integer m.toEffectiveCore (Structural.observed m τ) R ρ t (.coerce x) = some z := by
    rw [coerce_eval, hx, Option.bind_some, hz]
  have hcol : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.coerce x)) = some {R.encode z} := by
    simp only [collection, integerValue, hx, Option.bind_some, hz, Option.map_some]
  have heval : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).atom (coerceEqAtom x) (ρ.push {v}) t =
        some (z = R.decode v) := by
    intro v hv
    simp only [PartialObservation.primitives, coerceEqAtom, Atom.eval]
    have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
        (.coerce (shiftCollection x)) = some z := by
      rw [coerce_eval, collection_shift, hx, Option.bind_some, hz]
    rw [hshift, prim_coerce_var0 m τ R ρ t hv]
    rfl
  refine quant_all_implies_satisfies_iff_letSet τ (PartialObservation.primitives m τ R)
    domInt (.integer (.coerce x)) (coerceEqAtom x) body s ρ t
    hdom ⟨z, rfl⟩ hcol ?_ ?_ hbodydef
  · intro v hv
    exact ⟨z = R.decode v, heval v hv⟩
  · intro v hv
    simp only [PartialObservation.canonical, PartialObservation.complete, heval v hv, Option.getD_some]
    rcases hv with ⟨j, rfl⟩
    rw [R.decode_encode]
    exact ⟨fun h => congrArg R.encode h.symm, fun h => (R.encode.injective h).symm⟩

-- [proof->req~behavioral-integer-coercion~1]
/-- Mode 2 empty-LHS specialization: when `x = ∅`, coerced equality binds `v = 0`
(`{R.encode 0}`), so `all v : int | (coerce(x) = coerce(v) => body(v))` evaluates
`body` at `{R.encode 0}` rather than becoming vacuously true. -/
theorem prim_coerceEq_empty_binds_zero
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some ∅)
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t) :
    (quant .all domInt (.implies (.atom (coerceEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      body.Satisfies τ (PartialObservation.primitives m τ R) s (ρ.push {R.encode 0}) t := by
  rw [prim_coerceEq_finite_satisfies_iff_letSet_coerce m τ R domInt x body s ρ t
    hdom hx Set.finite_empty (Set.empty_subset _) hbodydef]
  have hcol : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.coerce x)) = some {R.encode 0} := by
    simp [collection, integerValue, hx, IntegerObservation.coerce_empty]
  simp only [Satisfies, Defined, denote, PartialObservation.canonical, PartialObservation.complete,
    PartialObservation.primitives, hcol, Option.getD_some, Option.some.injEq, exists_eq_left']

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-integer-coercion~1]
/-- Mode 2 invalid-LHS boundary: when `x` is infinite or contains an off-domain
element (`¬ (S.Finite ∧ S ⊆ R.domain)`), BOTH coerced `all` and
`let v = .integer (.coerce x)` are undefined (`¬ Defined`). -/
theorem prim_coerceEq_invalid_undefined
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hbad : ¬ (S.Finite ∧ S ⊆ R.domain)) :
    ¬ (quant .all domInt (.implies (.atom (coerceEqAtom x)) body)).Defined
        τ (PartialObservation.primitives m τ R) ρ t ∧
      ¬ (letSet (.integer (.coerce x)) body).Defined
        τ (PartialObservation.primitives m τ R) ρ t := by
  have hnone : IntegerObservation.coerce R S = none := by
    cases hc : IntegerObservation.coerce R S with
    | none => rfl
    | some z => exact absurd ((IntegerObservation.coerce_defined_iff R S).mp ⟨z, hc⟩) hbad
  constructor
  · rintro ⟨Dom, hdom', hall⟩
    simp only [PartialObservation.primitives] at hdom'
    rw [hdom] at hdom'
    cases hdom'
    obtain ⟨p, hp⟩ := (hall (R.encode 0) ⟨0, rfl⟩).1
    have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {R.encode 0}) t
        (.coerce (shiftCollection x)) = none := by
      rw [coerce_eval, collection_shift, hx, Option.bind_some, hnone]
    simp only [PartialObservation.primitives, coerceEqAtom, Atom.eval, hshift,
      Constraints.lift₂, Option.bind_none] at hp
    cases hp
  · rintro ⟨S', hs', _⟩
    simp only [PartialObservation.primitives, collection, integerValue, hx, Option.bind_some,
      hnone, Option.map_none] at hs'
    cases hs'

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 3 one-way compiler soundness (strict singleton extraction): on singleton
`x = {R.encode z}`, satisfaction of `all v : int | (extract(x) = extract(v) => body(v))`
implies satisfaction of `let v = x in body(v)`, `let v = .integer (.extract x) in body(v)`,
and `some x => let v = .integer (.extract x) in body(v)` in both signs without
assuming `body` is defined across all of `R.domain`. -/
theorem prim_extractEq_singleton_satisfies_implies_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {z : Int}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some {R.encode z})
    (hsat : (quant .all domInt (.implies (.atom (extractEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t) :
    (letSet x body).Satisfies τ (PartialObservation.primitives m τ R) s ρ t ∧
    (letSet (.integer (.extract x)) body).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ∧
    (implies (.atom (.inhabited x)) (.letSet (.integer (.extract x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t := by
  have hex : R.extract {R.encode z} = some z := (R.extract_eq_some_iff _ _).mpr rfl
  have heval : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).atom (extractEqAtom x) (ρ.push {v}) t =
        some (z = R.decode v) := by
    intro v hv
    simp only [PartialObservation.primitives, extractEqAtom, Atom.eval]
    have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
        (.extract (shiftCollection x)) = some z := by
      simp only [integer, integerValue, collection_shift, hx, Option.bind_some, hex, Option.map_some]
    rw [hshift, prim_extract_var0 m τ R ρ t hv]
    rfl
  have hcol : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.extract x)) = some {R.encode z} := by
    simp only [collection, integerValue, hx, Option.bind_some, hex, Option.map_some]
  have hmatch : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).canonical.atom (extractEqAtom x) (ρ.push {v}) t ↔
        v = R.encode z := by
    intro v hv
    simp only [PartialObservation.canonical, PartialObservation.complete, heval v hv, Option.getD_some]
    rcases hv with ⟨j, rfl⟩
    rw [R.decode_encode]
    exact ⟨fun h => congrArg R.encode h.symm, fun h => (R.encode.injective h).symm⟩
  have hlet_x := quant_all_implies_satisfies_implies_letSet τ (PartialObservation.primitives m τ R)
    domInt x (extractEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hx hmatch hsat
  have hlet_ex := quant_all_implies_satisfies_implies_letSet τ (PartialObservation.primitives m τ R)
    domInt (.integer (.extract x)) (extractEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hcol hmatch hsat
  have hinhab_def : (atom (.inhabited x) : Formula (PrimitiveExpression.Atom (Fin k))
      (CollectionExpr (Fin k)) n).Defined τ (PartialObservation.primitives m τ R) ρ t :=
    ⟨({R.encode z} : Set U).Nonempty, by simp [PartialObservation.primitives, Atom.eval, hx]⟩
  have hinhab_true : (PartialObservation.primitives m τ R).canonical.atom (.inhabited x) ρ t := by
    simp [PartialObservation.canonical, PartialObservation.complete,
      PartialObservation.primitives, Atom.eval, hx]
  refine ⟨hlet_x, hlet_ex, ⟨⟨hinhab_def, hlet_ex.1⟩, ?_⟩⟩
  cases s with
  | true => exact Or.inr hlet_ex.2
  | false => exact ⟨hinhab_true, hlet_ex.2⟩

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 3 (strict singleton extraction `extract(x) = extract(v)`, singleton
`x = {R.encode z}`): `all v : int | (extract(x) = extract(v) => body(v))`,
`let v = x in body(v)`, and `let v = .integer (.extract x) in body(v)` all agree
on strict `Satisfies` in both signs when `body` is defined across `R.domain`. -/
theorem prim_extractEq_singleton_satisfies_iff_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {z : Int}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some {R.encode z})
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t) :
    ((quant .all domInt (.implies (.atom (extractEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (letSet x body).Satisfies τ (PartialObservation.primitives m τ R) s ρ t) ∧
    ((quant .all domInt (.implies (.atom (extractEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (letSet (.integer (.extract x)) body).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t) := by
  have hex : R.extract {R.encode z} = some z := (R.extract_eq_some_iff _ _).mpr rfl
  have heval : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).atom (extractEqAtom x) (ρ.push {v}) t =
        some (z = R.decode v) := by
    intro v hv
    simp only [PartialObservation.primitives, extractEqAtom, Atom.eval]
    have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t
        (.extract (shiftCollection x)) = some z := by
      simp only [integer, integerValue, collection_shift, hx, Option.bind_some, hex, Option.map_some]
    rw [hshift, prim_extract_var0 m τ R ρ t hv]
    rfl
  have hcol : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.extract x)) = some {R.encode z} := by
    simp only [collection, integerValue, hx, Option.bind_some, hex, Option.map_some]
  have hmatch : ∀ v ∈ R.domain,
      (PartialObservation.primitives m τ R).canonical.atom (extractEqAtom x) (ρ.push {v}) t ↔
        v = R.encode z := by
    intro v hv
    simp only [PartialObservation.canonical, PartialObservation.complete, heval v hv, Option.getD_some]
    rcases hv with ⟨j, rfl⟩
    rw [R.decode_encode]
    exact ⟨fun h => congrArg R.encode h.symm, fun h => (R.encode.injective h).symm⟩
  exact ⟨
    quant_all_implies_satisfies_iff_letSet τ (PartialObservation.primitives m τ R)
      domInt x (extractEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hx
      (fun v hv => ⟨z = R.decode v, heval v hv⟩) hmatch hbodydef,
    quant_all_implies_satisfies_iff_letSet τ (PartialObservation.primitives m τ R)
      domInt (.integer (.extract x)) (extractEqAtom x) body s ρ t hdom ⟨z, rfl⟩ hcol
      (fun v hv => ⟨z = R.decode v, heval v hv⟩) hmatch hbodydef⟩

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 3 inhabited-guarded singleton equivalence: on singleton `x = {R.encode z}`,
`some x => let v = .integer (.extract x) in body(v)` also agrees on strict
`Satisfies` in both signs when `body` is defined across `R.domain`. -/
theorem prim_extractEq_singleton_satisfies_iff_inhabited_letSet
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (s : Bool) (ρ : Environment U n) (t : Nat) {z : Int}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some {R.encode z})
    (hbodydef : ∀ v ∈ R.domain,
      body.Defined τ (PartialObservation.primitives m τ R) (ρ.push {v}) t) :
    (quant .all domInt (.implies (.atom (extractEqAtom x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      (implies (.atom (.inhabited x)) (.letSet (.integer (.extract x)) body)).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t := by
  have h2 := (prim_extractEq_singleton_satisfies_iff_letSet m τ R domInt x body s ρ t
    hdom hx hbodydef).2
  have hinhab_def : (atom (.inhabited x) : Formula (PrimitiveExpression.Atom (Fin k))
      (CollectionExpr (Fin k)) n).Defined τ (PartialObservation.primitives m τ R) ρ t :=
    ⟨({R.encode z} : Set U).Nonempty, by simp [PartialObservation.primitives, Atom.eval, hx]⟩
  have hinhab_true : (PartialObservation.primitives m τ R).canonical.atom (.inhabited x) ρ t := by
    simp [PartialObservation.canonical, PartialObservation.complete,
      PartialObservation.primitives, Atom.eval, hx]
  refine h2.trans ?_
  have hdef_iff :
      (letSet (.integer (.extract x)) body).Defined τ (PartialObservation.primitives m τ R) ρ t ↔
        (implies (.atom (.inhabited x)) (.letSet (.integer (.extract x)) body)).Defined
          τ (PartialObservation.primitives m τ R) ρ t :=
    ⟨fun h => ⟨hinhab_def, h⟩, fun h => h.2⟩
  cases s with
  | true =>
    refine and_congr hdef_iff ?_
    simp [denote, polarity, hinhab_true]
  | false =>
    refine and_congr hdef_iff ?_
    simp [denote, polarity, hinhab_true]

-- [proof->req~behavioral-reference-atoms~1]
/-- Mode 3 (strict extraction on empty OR multi-valued `x`, i.e., `∀ z, S ≠ {R.encode z}`):
strict extraction fails (`none`), so `all v : int | (extract(x) = extract(v) => body(v))`,
`let v = .integer (.extract x) in body(v)`, and
`some x => let v = .integer (.extract x) in body(v)` are ALL undefined (`¬ Defined`),
hence fail `Satisfies` in both polarities. -/
theorem prim_extractEq_nonSingleton_undefined
    (domInt x : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domInt = some R.domain)
    (hx : collection m.toEffectiveCore (Structural.observed m τ) R ρ t x = some S)
    (hnotSing : ∀ z : Int, S ≠ {R.encode z}) :
    ¬ (quant .all domInt (.implies (.atom (extractEqAtom x)) body)).Defined
        τ (PartialObservation.primitives m τ R) ρ t ∧
      ¬ (letSet (.integer (.extract x)) body).Defined
        τ (PartialObservation.primitives m τ R) ρ t ∧
      ¬ (implies (.atom (.inhabited x)) (.letSet (.integer (.extract x)) body)).Defined
        τ (PartialObservation.primitives m τ R) ρ t := by
  have hnone : R.extract S = none := by
    cases he : R.extract S with
    | none => rfl
    | some z => exact absurd ((R.extract_eq_some_iff S z).mp he) (hnotSing z)
  have hcolnone : collection m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.integer (.extract x)) = none := by
    simp only [collection, integerValue, hx, Option.bind_some, hnone, Option.map_none]
  have hlet : ¬ (letSet (.integer (.extract x)) body).Defined
      τ (PartialObservation.primitives m τ R) ρ t := by
    rintro ⟨S', hs', _⟩
    simp only [PartialObservation.primitives, hcolnone] at hs'
    cases hs'
  refine ⟨?_, hlet, fun h => hlet h.2⟩
  rintro ⟨Dom, hdom', hall⟩
  simp only [PartialObservation.primitives] at hdom'
  rw [hdom] at hdom'
  cases hdom'
  obtain ⟨p, hp⟩ := (hall (R.encode 0) ⟨0, rfl⟩).1
  have hshift : integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {R.encode 0}) t
      (.extract (shiftCollection x)) = none := by
    simp only [integer, integerValue, collection_shift, hx, Option.bind_some, hnone, Option.map_none]
  simp only [PartialObservation.primitives, extractEqAtom, Atom.eval, hshift,
    Constraints.lift₂, Option.bind_none] at hp
  cases hp

end PrimitiveEqualityBoundary

end Formula
end Clafer.Behavioral
