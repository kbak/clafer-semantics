module

public import Clafer.Behavioral.PartialObservation

/-!
# General `X`-distribution equivalences, `extractCommonNext`, and polarity coverage

Behavioral paper §5 Definitions 4–5 and §6.1, amended by pinned temporal errata
T2 (parent-lifetime cancellation) and D3 (strict partial definedness).

This module formalizes:
1. **Exact `X`-distribution across all seven Boolean connectives and
   conditionals (`not`, `and`, `or`, `implies`, `iff`, `xor`, `ite`)** for
   **arbitrary** temporal subformulas (`G`, `F`, `U`, `W`, nested `X`, past
   operators, `let`, quantifiers, etc.) under `Formula.Defined`, signed
   `Formula.denote` (BOTH `s = true` and `s = false`), and `Formula.Satisfies`.
   Under T2, every Boolean connective in `Formula.denote` is a positive monotone
   combination (`∧`/`∨`, no classical `¬`) of signed subformulas, and both
   `(.next x).denote true` and `(.next x).denote false` cancel to `True` when
   `¬ τ.ParentPresent ρ.this (t + 1)`.
2. **Exact boundaries:**
   - Inside a `one`/`lone` counting barrier (`Formula.raw`), `!X a` ≠ `X !a`
     and `(X a) xor (X b)` ≠ `X (a xor b)` when `¬ τ.ParentPresent ρ.this (t + 1)`.
   - Constant `.truth` does NOT satisfy `.truth ↔ X .truth` under negative
     polarity `s = false` when `¬ τ.ParentPresent ρ.this (t + 1)`.
   - `letSet` and `quant` do NOT distribute across `X` in general (mutable
     domains and strict D3 `Defined` obligations at `t`).
   - Conversely, when a `letSet` domain is **frame-constant and always-defined**
     (`FrameConstantDomain O d S`), `letSet d (X a)` ↔ `X (letSet d a)`,
     `letSet d (X^k a)` ↔ `X^k (letSet d a)`, and `letSet d (G a)` ↔ `G (letSet d a)`
     hold identically in `Defined`, signed `denote` (both signs), and `Satisfies`
     even under T2 parent death.
   - Under occurrence-sensitive multiset aggregates (`SUM_VALUES` / `PRODUCT_VALUES`,
     modeled via `OccBag` and a 2-component binding environment `(valEnv, occEnv)`
     mirroring `ExpressionEncoder` vs. `SafetyAssertionCompiler.compileLet` /
     `compileQuant`), frame-constant `let` lifting is sound iff it binds BOTH the
     set value and the explicit occurrence bag (`occEnv`) while shadowing any outer
     binding: dropping `occurrencesOf` breaks `sum (1 ++ 1) = 2` (yielding `1`),
     and failing to clear outer `occurrencesOf` on shadowing leaks `2` into an
     inner `let s = 5` or `all s : {5}` binding.
3. **Executable `extractCommonNext` and iterated `extractNextDepth` passes**
   mirroring `SafetyAssertionCompiler.extractCommonNext`, proved sound for both
   source signs and maximal (`extractCommonNext core = none`).
4. **Past-disjunct factoring (`p || X a` ↔ `!p => X a`) and signed polarity
   coverage:** `denote_polarity_cover` proves `f⁺ ∨ f⁻` for EVERY `Formula`
   (including all `IsPastOnly` conditions with `initially`), while
   `classicalPast_polarity_iff` proves strict classicality (`f⁻ ↔ ¬ f⁺`, hence
   disjointness `¬ (f⁺ ∧ f⁻)`) for all past-only formulas without `initially`,
   characterizing `initially` as the unique past-only source of `+`/`-` overlap
   for `ite` branch-splitting.
-/

@[expose] public section
namespace Clafer.Behavioral
universe u

namespace Formula
variable {A D : Nat → Type} {C : Type} {U : Type u}

/-! ## 1. Exact `X`-distribution across all Boolean connectives and conditionals -/

section NextDistribution
variable (τ : Trace C U) (O : PartialObservation A D U) (T : Observation A D U)
variable {n : Nat} (a b c : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)

-- [proof->req~behavioral-reference-atoms~1]
theorem not_next_defined_iff :
    (Formula.not (.next a)).Defined τ O ρ t ↔ (Formula.next (.not a)).Defined τ O ρ t :=
  Iff.rfl

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem not_next_denote_iff :
    (Formula.not (.next a)).denote τ T s ρ t ↔ (Formula.next (.not a)).denote τ T s ρ t :=
  Iff.rfl

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem not_next_satisfies_iff :
    (Formula.not (.next a)).Satisfies τ O s ρ t ↔ (Formula.next (.not a)).Satisfies τ O s ρ t :=
  Iff.rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem and_next_defined_iff :
    (Formula.and (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.and a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨ha, hb⟩ hp => ⟨ha hp, hb hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem and_next_denote_iff :
    (Formula.and (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.and a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem and_next_satisfies_iff :
    (Formula.and (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.and a b)).Satisfies τ O s ρ t :=
  and_congr (and_next_defined_iff τ O a b ρ t) (and_next_denote_iff τ O.canonical a b s ρ t)

-- [proof->req~behavioral-reference-atoms~1]
theorem or_next_defined_iff :
    (Formula.or (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.or a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨ha, hb⟩ hp => ⟨ha hp, hb hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem or_next_denote_iff :
    (Formula.or (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.or a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem or_next_satisfies_iff :
    (Formula.or (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.or a b)).Satisfies τ O s ρ t :=
  and_congr (or_next_defined_iff τ O a b ρ t) (or_next_denote_iff τ O.canonical a b s ρ t)

-- [proof->req~behavioral-reference-atoms~1]
theorem implies_next_defined_iff :
    (Formula.implies (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.implies a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨ha, hb⟩ hp => ⟨ha hp, hb hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem implies_next_denote_iff :
    (Formula.implies (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.implies a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem implies_next_satisfies_iff :
    (Formula.implies (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.implies a b)).Satisfies τ O s ρ t :=
  and_congr (implies_next_defined_iff τ O a b ρ t) (implies_next_denote_iff τ O.canonical a b s ρ t)

-- [proof->req~behavioral-reference-atoms~1]
theorem iff_next_defined_iff :
    (Formula.iff (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.iff a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨ha, hb⟩ hp => ⟨ha hp, hb hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem iff_next_denote_iff :
    (Formula.iff (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.iff a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem iff_next_satisfies_iff :
    (Formula.iff (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.iff a b)).Satisfies τ O s ρ t :=
  and_congr (iff_next_defined_iff τ O a b ρ t) (iff_next_denote_iff τ O.canonical a b s ρ t)

-- [proof->req~behavioral-reference-atoms~1]
theorem xor_next_defined_iff :
    (Formula.xor (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.xor a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨ha, hb⟩ hp => ⟨ha hp, hb hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem xor_next_denote_iff :
    (Formula.xor (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.xor a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem xor_next_satisfies_iff :
    (Formula.xor (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.xor a b)).Satisfies τ O s ρ t :=
  and_congr (xor_next_defined_iff τ O a b ρ t) (xor_next_denote_iff τ O.canonical a b s ρ t)

-- [proof->req~behavioral-reference-atoms~1]
theorem ite_next_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (c a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (Formula.ite (.next c) (.next a) (.next b)).Defined τ O ρ t ↔
      (Formula.next (.ite c a b)).Defined τ O ρ t := by
  simp only [Defined]
  exact ⟨fun ⟨hc, ha, hb⟩ hp => ⟨hc hp, ha hp, hb hp⟩,
    fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2.1, fun hp => (h hp).2.2⟩⟩

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem ite_next_denote_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    (Formula.ite (.next c) (.next a) (.next b)).denote τ T s ρ t ↔
      (Formula.next (.ite c a b)).denote τ T s ρ t := by
  classical
  cases s <;> simp only [denote, Lifetime.next, Bool.false_eq_true, ↓reduceIte] <;> tauto

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem ite_next_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (c a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    (Formula.ite (.next c) (.next a) (.next b)).Satisfies τ O s ρ t ↔
      (Formula.next (.ite c a b)).Satisfies τ O s ρ t :=
  and_congr (ite_next_defined_iff τ O c a b ρ t) (ite_next_denote_iff τ O.canonical c a b s ρ t)

/-! ### Classical `Formula.raw` (`one`/`lone` counting-barrier) and `.truth` boundaries -/

-- [proof->req~behavioral-signed-normalization~1]
/-- Inside `Formula.raw` (classical counting barriers `one`/`lone`), `not` does
NOT distribute across `X` when the parent is absent at `t + 1`:
`!(X a)` evaluates to `False` while `X (!a)` evaluates to `True`. -/
theorem not_next_raw_cancel_ne (hdead : ¬ τ.ParentPresent ρ.this (t + 1)) :
    ¬ (Formula.not (.next a)).raw τ T ρ t ∧ (Formula.next (.not a)).raw τ T ρ t := by
  simp [raw, Lifetime.next, hdead]

-- [proof->req~behavioral-signed-normalization~1]
/-- Inside `Formula.raw` (`one`/`lone` counting barriers), `xor` does NOT
distribute across `X` when the parent is absent at `t + 1`:
`(X a) xor (X b)` evaluates to `False` while `X (a xor b)` evaluates to `True`. -/
theorem xor_next_raw_cancel_ne (hdead : ¬ τ.ParentPresent ρ.this (t + 1)) :
    ¬ (Formula.xor (.next a) (.next b)).raw τ T ρ t ∧
      (Formula.next (.xor a b)).raw τ T ρ t := by
  simp [raw, Lifetime.next, hdead]

-- [proof->req~behavioral-signed-normalization~1]
/-- The five non-inverting Boolean connectives (`and`, `or`, `implies`, `iff`,
`ite`) do distribute across `X` even inside `Formula.raw`. -/
theorem and_next_raw_iff :
    (Formula.and (.next a) (.next b)).raw τ T ρ t ↔ (Formula.next (.and a b)).raw τ T ρ t := by
  classical simp only [raw, Lifetime.next]; tauto

theorem or_next_raw_iff :
    (Formula.or (.next a) (.next b)).raw τ T ρ t ↔ (Formula.next (.or a b)).raw τ T ρ t := by
  classical simp only [raw, Lifetime.next]; tauto

theorem implies_next_raw_iff :
    (Formula.implies (.next a) (.next b)).raw τ T ρ t ↔
      (Formula.next (.implies a b)).raw τ T ρ t := by
  classical simp only [raw, Lifetime.next]; tauto

theorem iff_next_raw_iff :
    (Formula.iff (.next a) (.next b)).raw τ T ρ t ↔ (Formula.next (.iff a b)).raw τ T ρ t := by
  classical simp only [raw, Lifetime.next]; tauto

theorem ite_next_raw_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (Formula.ite (.next c) (.next a) (.next b)).raw τ T ρ t ↔
      (Formula.next (.ite c a b)).raw τ T ρ t := by
  classical simp only [raw, Lifetime.next]; tauto

-- [proof->req~behavioral-signed-normalization~1]
/-- Because `one`/`lone` bodies use `Formula.raw`, rewriting `!X a` to `X !a`
inside a `one` counting barrier is UNSOUND under T2 parent death. -/
theorem quant_one_not_next_cancel_ne (d : D n) (body : Formula A D (n + 1)) {w : U}
    (hdom : T.domain d ρ t = {w}) (hdead : ¬ τ.ParentPresent ρ.this (t + 1)) :
    ¬ (Formula.quant .one d (.not (.next body))).denote τ T true ρ t ∧
      (Formula.quant .one d (.next (.not body))).denote τ T true ρ t := by
  have hdead' : ¬ τ.ParentPresent (ρ.push {w}).this (t + 1) := by
    simpa [Environment.push_this] using hdead
  constructor
  · rintro ⟨x, ⟨hx, hnot⟩, _⟩
    rw [hdom, Set.mem_singleton_iff] at hx
    subst x
    exact (not_next_raw_cancel_ne τ T body (ρ.push {w}) t hdead').1 hnot
  · refine ⟨w, ⟨by rw [hdom]; exact Set.mem_singleton_iff.mpr rfl,
        (not_next_raw_cancel_ne τ T body (ρ.push {w}) t hdead').2⟩, ?_⟩
    rintro y ⟨hy, _⟩
    rw [hdom, Set.mem_singleton_iff] at hy
    exact hy

-- [proof->req~behavioral-signed-normalization~1]
/-- Constant `.truth` does NOT satisfy `.truth ↔ X .truth` in negative polarity
when the parent is absent at `t + 1`: `(!true)` is `False` whereas `!(X true)`
is `X (!true)` which cancels to `True`. -/
theorem truth_next_denote_false_cancel_ne (hdead : ¬ τ.ParentPresent ρ.this (t + 1)) :
    ¬ (Formula.truth : Formula A D n).denote τ T false ρ t ∧
      (Formula.next (.truth : Formula A D n)).denote τ T false ρ t := by
  simp [denote, polarity, Lifetime.next, hdead]

end NextDistribution

/-! ## 2. Executable `extractCommonNext` and iterated `extractNextDepth` -/

-- [impl->req~behavioral-formula-denotation~1]
def extractCommonNextStep (go : ∀ {n : Nat}, Formula A D n → Option (Formula A D n))
    {n : Nat} : Formula A D n → Option (Formula A D n)
  | .next a => some a
  | .not a => (go a).map .not
  | .and a b =>
      match go a, go b with
      | some a', some b' => some (.and a' b')
      | _, _ => none
  | .or a b =>
      match go a, go b with
      | some a', some b' => some (.or a' b')
      | _, _ => none
  | .implies a b =>
      match go a, go b with
      | some a', some b' => some (.implies a' b')
      | _, _ => none
  | .iff a b =>
      match go a, go b with
      | some a', some b' => some (.iff a' b')
      | _, _ => none
  | .xor a b =>
      match go a, go b with
      | some a', some b' => some (.xor a' b')
      | _, _ => none
  | .ite c a b =>
      match go c, go a, go b with
      | some c', some a', some b' => some (.ite c' a' b')
      | _, _, _ => none
  | _ => none

-- [impl->req~behavioral-formula-denotation~1]
/-- Executable common-`X` extraction pass mirroring
`SafetyAssertionCompiler.extractCommonNext`: pulls a shared outermost `.next`
out of arbitrary Boolean connectives (`not`, `and`, `or`, `implies`, `iff`,
`xor`, `ite`), and refuses to pull `X` across `truth`, `atom`, `letSet`,
`quant`, anchors, past operators, or non-`X` future temporal operators.
Implemented via `WellFounded.fix` so it is computable with zero `_unsafe_rec`. -/
def extractCommonNext {n : Nat} (f : Formula A D n) : Option (Formula A D n) :=
  (InvImage.wf (fun x : Formula A D n => sizeOf x) Nat.lt_wfRel.wf).fix
    (C := fun _ => Option (Formula A D n))
    (fun f go => match f with
      | .next a => some a
      | .not a => (go a (by change sizeOf _ < sizeOf _; simp +arith)).map .not
      | .and a b =>
          match go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some a', some b' => some (.and a' b')
          | _, _ => none
      | .or a b =>
          match go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some a', some b' => some (.or a' b')
          | _, _ => none
      | .implies a b =>
          match go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some a', some b' => some (.implies a' b')
          | _, _ => none
      | .iff a b =>
          match go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some a', some b' => some (.iff a' b')
          | _, _ => none
      | .xor a b =>
          match go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some a', some b' => some (.xor a' b')
          | _, _ => none
      | .ite c a b =>
          match go c (by change sizeOf _ < sizeOf _; simp +arith),
                go a (by change sizeOf _ < sizeOf _; simp +arith),
                go b (by change sizeOf _ < sizeOf _; simp +arith) with
          | some c', some a', some b' => some (.ite c' a' b')
          | _, _, _ => none
      | .truth | .atom _ | .eventually _ | .always _ | .strongUntil _ _ | .weakUntil _ _
      | .previous _ | .weakPrevious _ | .once _ | .historically _ | .since _ _
      | .triggered _ _ | .initially _ | .finally _ | .quant _ _ _ | .letSet _ _ => none)
    f

theorem extractCommonNext_eq {n : Nat} (f : Formula A D n) :
    extractCommonNext f = extractCommonNextStep extractCommonNext f := by
  unfold extractCommonNext
  rw [WellFounded.fix_eq]
  cases f <;> rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem extractCommonNext_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} {f inner : Formula A D n} (h : extractCommonNext f = some inner)
    (ρ : Environment U n) (t : Nat) :
    f.Defined τ O ρ t ↔ (Formula.next inner).Defined τ O ρ t := by
  induction f with
  | next a =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.some.injEq] at h
    subst h
    exact Iff.rfl
  | not a iha =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    exact (iha ha' ρ).trans (not_next_defined_iff τ O a' ρ t)
  | and a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        exact (and_congr (iha ha ρ) (ihb hb ρ)).trans (and_next_defined_iff τ O a' b' ρ t)
  | or a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        exact (and_congr (iha ha ρ) (ihb hb ρ)).trans (or_next_defined_iff τ O a' b' ρ t)
  | implies a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        exact (and_congr (iha ha ρ) (ihb hb ρ)).trans (implies_next_defined_iff τ O a' b' ρ t)
  | iff a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        exact (and_congr (iha ha ρ) (ihb hb ρ)).trans (iff_next_defined_iff τ O a' b' ρ t)
  | xor a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        exact (and_congr (iha ha ρ) (ihb hb ρ)).trans (xor_next_defined_iff τ O a' b' ρ t)
  | ite c a b ihc iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases hc : extractCommonNext c with
    | none => simp [hc] at h
    | some c' =>
      cases ha : extractCommonNext a with
      | none => simp [hc, ha] at h
      | some a' =>
        cases hb : extractCommonNext b with
        | none => simp [hc, ha, hb] at h
        | some b' =>
          simp only [hc, ha, hb, Option.some.injEq] at h
          subst h
          exact (and_congr (ihc hc ρ) (and_congr (iha ha ρ) (ihb hb ρ))).trans
            (ite_next_defined_iff τ O c' a' b' ρ t)
  | _ => rw [extractCommonNext_eq] at h; simp [extractCommonNextStep] at h

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem extractCommonNext_denote_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} {f inner : Formula A D n} (h : extractCommonNext f = some inner)
    (s : Bool) (ρ : Environment U n) (t : Nat) :
    f.denote τ T s ρ t ↔ (Formula.next inner).denote τ T s ρ t := by
  induction f generalizing s with
  | next a =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.some.injEq] at h
    subst h
    exact Iff.rfl
  | not a iha =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    exact (iha ha' (!s) ρ).trans (not_next_denote_iff τ T a' s ρ t)
  | and a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have hstep : (Formula.and a b).denote τ T s ρ t ↔
            (Formula.and (.next a') (.next b')).denote τ T s ρ t := by
          cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
            iha ha true ρ, iha ha false ρ, ihb hb true ρ, ihb hb false ρ]
        exact hstep.trans (and_next_denote_iff τ T a' b' s ρ t)
  | or a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have hstep : (Formula.or a b).denote τ T s ρ t ↔
            (Formula.or (.next a') (.next b')).denote τ T s ρ t := by
          cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
            iha ha true ρ, iha ha false ρ, ihb hb true ρ, ihb hb false ρ]
        exact hstep.trans (or_next_denote_iff τ T a' b' s ρ t)
  | implies a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have hstep : (Formula.implies a b).denote τ T s ρ t ↔
            (Formula.implies (.next a') (.next b')).denote τ T s ρ t := by
          cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
            iha ha true ρ, iha ha false ρ, ihb hb true ρ, ihb hb false ρ]
        exact hstep.trans (implies_next_denote_iff τ T a' b' s ρ t)
  | iff a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have hstep : (Formula.iff a b).denote τ T s ρ t ↔
            (Formula.iff (.next a') (.next b')).denote τ T s ρ t := by
          cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
            iha ha true ρ, iha ha false ρ, ihb hb true ρ, ihb hb false ρ]
        exact hstep.trans (iff_next_denote_iff τ T a' b' s ρ t)
  | xor a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have hstep : (Formula.xor a b).denote τ T s ρ t ↔
            (Formula.xor (.next a') (.next b')).denote τ T s ρ t := by
          cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
            iha ha true ρ, iha ha false ρ, ihb hb true ρ, ihb hb false ρ]
        exact hstep.trans (xor_next_denote_iff τ T a' b' s ρ t)
  | ite c a b ihc iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases hc : extractCommonNext c with
    | none => simp [hc] at h
    | some c' =>
      cases ha : extractCommonNext a with
      | none => simp [hc, ha] at h
      | some a' =>
        cases hb : extractCommonNext b with
        | none => simp [hc, ha, hb] at h
        | some b' =>
          simp only [hc, ha, hb, Option.some.injEq] at h
          subst h
          have hstep : (Formula.ite c a b).denote τ T s ρ t ↔
              (Formula.ite (.next c') (.next a') (.next b')).denote τ T s ρ t := by
            cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte,
              ihc hc true ρ, ihc hc false ρ, iha ha true ρ, iha ha false ρ,
              ihb hb true ρ, ihb hb false ρ]
          exact hstep.trans (ite_next_denote_iff τ T c' a' b' s ρ t)
  | _ => rw [extractCommonNext_eq] at h; simp [extractCommonNextStep] at h

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Soundness of `extractCommonNext` under strict partial `Satisfies` in BOTH
source signs (`s = true` and `s = false`) for arbitrary temporal subformulas. -/
theorem extractCommonNext_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} {f inner : Formula A D n} (h : extractCommonNext f = some inner)
    (s : Bool) (ρ : Environment U n) (t : Nat) :
    f.Satisfies τ O s ρ t ↔ (Formula.next inner).Satisfies τ O s ρ t :=
  and_congr (extractCommonNext_defined_iff τ O h ρ t)
    (extractCommonNext_denote_iff τ O.canonical h s ρ t)

/-! ### Iterated common-`X` extraction (`extractNextDepth`) -/

-- [impl->req~behavioral-formula-denotation~1]
def formulaSizeStep (go : ∀ {n : Nat}, Formula A D n → Nat) {n : Nat} : Formula A D n → Nat
  | .truth | .atom _ => 1
  | .not a | .next a | .eventually a | .always a
  | .previous a | .weakPrevious a | .once a | .historically a
  | .initially a | .finally a | .quant _ _ a | .letSet _ a => 1 + go a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b
  | .strongUntil a b | .weakUntil a b | .since a b | .triggered a b =>
      1 + go a + go b
  | .ite c a b => 1 + go c + go a + go b

-- [impl->req~behavioral-formula-denotation~1]
def formulaSize {n : Nat} (f : Formula A D n) : Nat :=
  (InvImage.wf (fun p : (n : Nat) × Formula A D n => sizeOf p.2) Nat.lt_wfRel.wf).fix
    (C := fun _ => Nat)
    (fun p go => match p with
      | ⟨_, .truth⟩ | ⟨_, .atom _⟩ => 1
      | ⟨_, .not a⟩ | ⟨_, .next a⟩ | ⟨_, .eventually a⟩ | ⟨_, .always a⟩
      | ⟨_, .previous a⟩ | ⟨_, .weakPrevious a⟩ | ⟨_, .once a⟩ | ⟨_, .historically a⟩
      | ⟨_, .initially a⟩ | ⟨_, .finally a⟩ | ⟨_, .quant _ _ a⟩ | ⟨_, .letSet _ a⟩ =>
          1 + go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ | ⟨_, .or a b⟩ | ⟨_, .implies a b⟩ | ⟨_, .iff a b⟩ | ⟨_, .xor a b⟩
      | ⟨_, .strongUntil a b⟩ | ⟨_, .weakUntil a b⟩ | ⟨_, .since a b⟩ | ⟨_, .triggered a b⟩ =>
          1 + go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) +
            go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .ite c a b⟩ =>
          1 + go ⟨_, c⟩ (by change sizeOf _ < sizeOf _; simp +arith) +
            go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) +
            go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith))
    ⟨n, f⟩

theorem formulaSize_eq {n : Nat} (f : Formula A D n) :
    formulaSize f = formulaSizeStep formulaSize f := by
  unfold formulaSize
  rw [WellFounded.fix_eq]
  cases f <;> rfl

theorem formulaSize_pos {n : Nat} (f : Formula A D n) : 0 < formulaSize f := by
  rw [formulaSize_eq]
  cases f <;> simp [formulaSizeStep]

theorem extractCommonNext_size_lt {n : Nat} {f inner : Formula A D n}
    (h : extractCommonNext f = some inner) :
    formulaSize inner < formulaSize f := by
  induction f with
  | next a =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.some.injEq] at h
    subst h
    rw [formulaSize_eq (.next a)]
    simp [formulaSizeStep]
  | not a iha =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', rfl⟩ := h
    have := iha ha'
    rw [formulaSize_eq (.not a'), formulaSize_eq (.not a)]
    simp only [formulaSizeStep]
    omega
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases ha : extractCommonNext a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : extractCommonNext b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have := iha ha
        have := ihb hb
        rw [formulaSize_eq, formulaSize_eq (f := _)]
        simp only [formulaSizeStep]
        omega
  | ite c a b ihc iha ihb =>
    rw [extractCommonNext_eq] at h
    simp only [extractCommonNextStep] at h
    cases hc : extractCommonNext c with
    | none => simp [hc] at h
    | some c' =>
      cases ha : extractCommonNext a with
      | none => simp [hc, ha] at h
      | some a' =>
        cases hb : extractCommonNext b with
        | none => simp [hc, ha, hb] at h
        | some b' =>
          simp only [hc, ha, hb, Option.some.injEq] at h
          subst h
          have := ihc hc
          have := iha ha
          have := ihb hb
          rw [formulaSize_eq (.ite c' a' b'), formulaSize_eq (.ite c a b)]
          simp only [formulaSizeStep]
          omega
  | _ => rw [extractCommonNext_eq] at h; simp [extractCommonNextStep] at h

-- [impl->req~behavioral-formula-denotation~1]
/-- Iterated `X^d a` (implemented via `WellFounded.fix`, zero `_unsafe_rec`). -/
def iterNext {n : Nat} (d : Nat) (a : Formula A D n) : Formula A D n :=
  Nat.lt_wfRel.wf.fix (C := fun _ => Formula A D n)
    (fun d go => match d with
      | 0 => a
      | k + 1 => .next (go k (Nat.lt_succ_self k)))
    d

@[simp] theorem iterNext_zero {n : Nat} (a : Formula A D n) :
    iterNext 0 a = a := by
  unfold iterNext
  rw [WellFounded.fix_eq]

@[simp] theorem iterNext_succ {n : Nat} (d : Nat) (a : Formula A D n) :
    iterNext (d + 1) a = .next (iterNext d a) := by
  unfold iterNext
  rw [WellFounded.fix_eq]

-- [proof->req~behavioral-reference-atoms~1]
theorem iterNext_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (d : Nat) (a : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (iterNext d a).Defined τ O ρ t ↔
      (∀ k, 1 ≤ k → k ≤ d → τ.ParentPresent ρ.this (t + k)) → a.Defined τ O ρ (t + d) := by
  induction d generalizing t with
  | zero =>
    simp only [iterNext_zero, Nat.add_zero]
    exact ⟨fun h _ => h, fun h => h (fun _ hk1 hk0 => by omega)⟩
  | succ d ih =>
    simp only [iterNext_succ, Defined, ih (t + 1)]
    constructor
    · intro h hall
      have h1 : τ.ParentPresent ρ.this (t + 1) := hall 1 (by omega) (by omega)
      have hrest : ∀ k, 1 ≤ k → k ≤ d → τ.ParentPresent ρ.this (t + 1 + k) := by
        intro k hk1 hkd
        have hk := hall (k + 1) (by omega) (by omega)
        rwa [show t + 1 + k = t + (k + 1) by omega]
      have hd := h h1 hrest
      rwa [show t + 1 + d = t + (d + 1) by omega] at hd
    · intro h h1 hrest
      have hall : ∀ k, 1 ≤ k → k ≤ d + 1 → τ.ParentPresent ρ.this (t + k) := by
        intro k hk1 hkd
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · exact h1
        · have hk := hrest (k - 1) (by omega) (by omega)
          rwa [show t + 1 + (k - 1) = t + k by omega] at hk
      have hd := h hall
      rwa [show t + (d + 1) = t + 1 + d by omega] at hd

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem iterNext_denote_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (d : Nat) (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    (iterNext d a).denote τ T s ρ t ↔
      (∀ k, 1 ≤ k → k ≤ d → τ.ParentPresent ρ.this (t + k)) → a.denote τ T s ρ (t + d) := by
  induction d generalizing t with
  | zero =>
    simp only [iterNext_zero, Nat.add_zero]
    exact ⟨fun h _ => h, fun h => h (fun _ hk1 hk0 => by omega)⟩
  | succ d ih =>
    simp only [iterNext_succ, denote, Lifetime.next, ih (t + 1)]
    constructor
    · intro h hall
      have h1 : τ.ParentPresent ρ.this (t + 1) := hall 1 (by omega) (by omega)
      have hrest : ∀ k, 1 ≤ k → k ≤ d → τ.ParentPresent ρ.this (t + 1 + k) := by
        intro k hk1 hkd
        have hk := hall (k + 1) (by omega) (by omega)
        rwa [show t + 1 + k = t + (k + 1) by omega]
      have hd := h h1 hrest
      rwa [show t + 1 + d = t + (d + 1) by omega] at hd
    · intro h h1 hrest
      have hall : ∀ k, 1 ≤ k → k ≤ d + 1 → τ.ParentPresent ρ.this (t + k) := by
        intro k hk1 hkd
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · exact h1
        · have hk := hrest (k - 1) (by omega) (by omega)
          rwa [show t + 1 + (k - 1) = t + k by omega] at hk
      have hd := h hall
      rwa [show t + (d + 1) = t + 1 + d by omega] at hd

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem iterNext_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (d : Nat) (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    (iterNext d a).Satisfies τ O s ρ t ↔
      (∀ k, 1 ≤ k → k ≤ d → τ.ParentPresent ρ.this (t + k)) → a.Satisfies τ O s ρ (t + d) := by
  simp only [Satisfies, iterNext_defined_iff, iterNext_denote_iff]
  exact ⟨fun ⟨hd, hv⟩ hp => ⟨hd hp, hv hp⟩, fun h => ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩⟩

-- [impl->req~behavioral-formula-denotation~1]
/-- Fuel-bounded helper for iterated `extractCommonNext` (via `WellFounded.fix`,
zero `_unsafe_rec`). -/
def extractNextDepthAux {n : Nat} (fuel : Nat) (f : Formula A D n) : Nat × Formula A D n :=
  Nat.lt_wfRel.wf.fix (C := fun _ => Formula A D n → Nat × Formula A D n)
    (fun fuel go f => match fuel with
      | 0 => (0, f)
      | k + 1 =>
          match extractCommonNext f with
          | none => (0, f)
          | some inner =>
              let res := go k (Nat.lt_succ_self k) inner
              (res.1 + 1, res.2))
    fuel f

@[simp] theorem extractNextDepthAux_zero {n : Nat} (f : Formula A D n) :
    extractNextDepthAux 0 f = (0, f) := by
  unfold extractNextDepthAux
  rw [WellFounded.fix_eq]

theorem extractNextDepthAux_succ {n : Nat} (fuel : Nat) (f : Formula A D n) :
    extractNextDepthAux (fuel + 1) f =
      match extractCommonNext f with
      | none => (0, f)
      | some inner =>
          let res := extractNextDepthAux fuel inner
          (res.1 + 1, res.2) := by
  unfold extractNextDepthAux
  rw [WellFounded.fix_eq]

-- [impl->req~behavioral-formula-denotation~1]
/-- Iteratively peels every common outermost `X` layer across Boolean
connectives and conditionals, returning `(depth, core)` such that
`f` is strictly equivalent to `iterNext depth core` and `core` has no further
extractable common `X`. -/
def extractNextDepth {n : Nat} (f : Formula A D n) : Nat × Formula A D n :=
  extractNextDepthAux (formulaSize f) f

private theorem extractNextDepthAux_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (fuel : Nat) (f : Formula A D n) (ρ : Environment U n) (t : Nat) :
    f.Defined τ O ρ t ↔
      (iterNext (extractNextDepthAux fuel f).1 (extractNextDepthAux fuel f).2).Defined τ O ρ t := by
  induction fuel generalizing f t with
  | zero => simp [extractNextDepthAux_zero]
  | succ fuel ih =>
    rw [extractNextDepthAux_succ]
    cases h : extractCommonNext f with
    | none => simp
    | some inner =>
      simp only [iterNext_succ]
      refine (extractCommonNext_defined_iff τ O h ρ t).trans ?_
      simp only [Defined]
      exact imp_congr_right fun _ => ih inner (t + 1)

private theorem extractNextDepthAux_denote_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (fuel : Nat) (f : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    f.denote τ T s ρ t ↔
      (iterNext (extractNextDepthAux fuel f).1 (extractNextDepthAux fuel f).2).denote τ T s ρ t := by
  induction fuel generalizing f t with
  | zero => simp [extractNextDepthAux_zero]
  | succ fuel ih =>
    rw [extractNextDepthAux_succ]
    cases h : extractCommonNext f with
    | none => simp
    | some inner =>
      simp only [iterNext_succ]
      refine (extractCommonNext_denote_iff τ T h s ρ t).trans ?_
      exact Lifetime.next_congr fun _ => ih inner (t + 1)

private theorem extractNextDepthAux_fixed {n : Nat} (fuel : Nat) (f : Formula A D n)
    (hfuel : formulaSize f ≤ fuel) :
    extractCommonNext (extractNextDepthAux fuel f).2 = none := by
  induction fuel generalizing f with
  | zero =>
    have hpos := formulaSize_pos f
    omega
  | succ fuel ih =>
    rw [extractNextDepthAux_succ]
    cases h : extractCommonNext f with
    | none => exact h
    | some inner =>
      have hlt := extractCommonNext_size_lt h
      exact ih inner (by omega)

private theorem extractNextDepthAux_eq_of_ge {n : Nat} (fuel₁ fuel₂ : Nat) (f : Formula A D n)
    (h1 : formulaSize f ≤ fuel₁) (h2 : formulaSize f ≤ fuel₂) :
    extractNextDepthAux fuel₁ f = extractNextDepthAux fuel₂ f := by
  induction fuel₁ generalizing fuel₂ f with
  | zero =>
    have hpos := formulaSize_pos f
    omega
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero =>
      have hpos := formulaSize_pos f
      omega
    | succ fuel₂ =>
      rw [extractNextDepthAux_succ, extractNextDepthAux_succ]
      cases h : extractCommonNext f with
      | none => rfl
      | some inner =>
        have hlt := extractCommonNext_size_lt h
        dsimp only
        rw [ih fuel₂ inner (by omega) (by omega)]

-- [proof->req~behavioral-reference-atoms~1]
theorem extractNextDepth_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (f : Formula A D n) (ρ : Environment U n) (t : Nat) :
    f.Defined τ O ρ t ↔
      (iterNext (extractNextDepth f).1 (extractNextDepth f).2).Defined τ O ρ t :=
  extractNextDepthAux_defined_iff τ O (formulaSize f) f ρ t

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem extractNextDepth_denote_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (f : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    f.denote τ T s ρ t ↔
      (iterNext (extractNextDepth f).1 (extractNextDepth f).2).denote τ T s ρ t :=
  extractNextDepthAux_denote_iff τ T (formulaSize f) f s ρ t

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Iterated common-`X` extraction soundness under strict `Satisfies` in BOTH
source signs (e.g., `X (X a) => X (X b)` ↔ `X (X (a => b))`). -/
theorem extractNextDepth_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    {n : Nat} (f : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) :
    f.Satisfies τ O s ρ t ↔
      (iterNext (extractNextDepth f).1 (extractNextDepth f).2).Satisfies τ O s ρ t :=
  and_congr (extractNextDepth_defined_iff τ O f ρ t)
    (extractNextDepth_denote_iff τ O.canonical f s ρ t)

-- [proof->req~behavioral-formula-denotation~1]
/-- Maximality: `extractNextDepth` peels every extractable common `X` layer. -/
theorem extractNextDepth_fixed {n : Nat} (f : Formula A D n) :
    extractCommonNext (extractNextDepth f).2 = none :=
  extractNextDepthAux_fixed (formulaSize f) f le_rfl

-- [proof->req~behavioral-formula-denotation~1]
/-- Base equation for `extractNextDepth` when no common `X` can be extracted. -/
theorem extractNextDepth_eq_zero {n : Nat} {f : Formula A D n}
    (h : extractCommonNext f = none) :
    extractNextDepth f = (0, f) := by
  have hpos := formulaSize_pos f
  obtain ⟨m, hm⟩ : ∃ m, formulaSize f = m + 1 := ⟨formulaSize f - 1, by omega⟩
  simp only [extractNextDepth]
  rw [hm, extractNextDepthAux_succ, h]

-- [proof->req~behavioral-formula-denotation~1]
/-- One-step recursion equation for `extractNextDepth`. -/
theorem extractNextDepth_eq_step {n : Nat} {f inner : Formula A D n}
    (h : extractCommonNext f = some inner) :
    extractNextDepth f = ((extractNextDepth inner).1 + 1, (extractNextDepth inner).2) := by
  have hlt := extractCommonNext_size_lt h
  have hpos : 0 < formulaSize f := by omega
  obtain ⟨m, hm⟩ : ∃ m, formulaSize f = m + 1 := ⟨formulaSize f - 1, by omega⟩
  simp only [extractNextDepth]
  rw [hm, extractNextDepthAux_succ, h]
  dsimp only
  have heq := extractNextDepthAux_eq_of_ge m (formulaSize inner) inner (by omega) le_rfl
  rw [heq]

/-! ## 3. Past-disjunct factoring, conditional decomposition, and polarity coverage -/

section DisjunctAndConditional
variable (τ : Trace C U) (O : PartialObservation A D U) (T : Observation A D U)
variable {n : Nat} (p q c a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)

-- [proof->req~behavioral-reference-atoms~1]
theorem or_iff_not_implies_defined :
    (Formula.or p q).Defined τ O ρ t ↔ (Formula.implies (.not p) q).Defined τ O ρ t :=
  Iff.rfl

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem or_iff_not_implies_denote :
    (Formula.or p q).denote τ T s ρ t ↔ (Formula.implies (.not p) q).denote τ T s ρ t := by
  cases s <;> simp [denote]

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem or_iff_not_implies_satisfies :
    (Formula.or p q).Satisfies τ O s ρ t ↔ (Formula.implies (.not p) q).Satisfies τ O s ρ t :=
  and_congr (or_iff_not_implies_defined τ O p q ρ t)
    (or_iff_not_implies_denote τ O.canonical p q s ρ t)

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Past-disjunct factoring: `(p || X a)` is strictly equivalent to `(!p => X a)`
in BOTH `Defined` and signed `denote` (both signs), preserving strict
definedness on both `p` and `X a` without requiring `p` to be classical. -/
theorem or_next_iff_implies_next :
    (Formula.or p (.next a)).Satisfies τ O s ρ t ↔
      (Formula.implies (.not p) (.next a)).Satisfies τ O s ρ t :=
  or_iff_not_implies_satisfies τ O p (.next a) s ρ t

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem implies_iff_not_or_satisfies :
    (Formula.implies p q).Satisfies τ O s ρ t ↔ (Formula.or (.not p) q).Satisfies τ O s ρ t := by
  constructor <;> intro ⟨hd, hv⟩
  · refine ⟨hd, ?_⟩; cases s <;> simpa [denote] using hv
  · refine ⟨hd, ?_⟩; cases s <;> simpa [denote] using hv

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Exact signed conditional decomposition: `if c then a else b` is strictly
equivalent to `(c => a) && (!c => b)` in BOTH `Defined` and signed `denote`
(both signs), even when `c` contains `initially` or future operators. -/
theorem ite_iff_and_implies_satisfies :
    (Formula.ite c a b).Satisfies τ O s ρ t ↔
      (Formula.and (.implies c a) (.implies (.not c) b)).Satisfies τ O s ρ t := by
  constructor <;> rintro ⟨hd, hv⟩
  · refine ⟨⟨⟨hd.1, hd.2.1⟩, ⟨hd.1, hd.2.2⟩⟩, ?_⟩
    cases s <;> simpa [denote] using hv
  · refine ⟨⟨hd.1.1, hd.1.2, hd.2.2⟩, ?_⟩
    cases s <;> simpa [denote] using hv

end DisjunctAndConditional

/-! ### Universal polarity coverage (`f⁺ ∨ f⁻`) and `IsPastOnly` vs `IsClassicalPast` -/

-- [proof->req~behavioral-signed-normalization~1]
/-- Every resolved formula satisfies signed polarity coverage (`f⁺ ∨ f⁻`) under
T2 parent-lifetime semantics: parent cancellation and `initially`/`finally`
vacuity can make both signs hold simultaneously, never neither. (Only strict
undefinedness `¬ Defined` rejects both signs under `Satisfies`.) -/
theorem denote_polarity_cover (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (f : Formula A D n) (ρ : Environment U n) (t : Nat) :
    f.denote τ T true ρ t ∨ f.denote τ T false ρ t := by
  classical
  induction f generalizing t with
  | truth => exact Or.inl trivial
  | atom a =>
    simp only [denote, polarity, Bool.false_eq_true, ↓reduceIte]
    exact em (T.atom a ρ t)
  | not a ih =>
    simpa [denote] using (ih ρ t).symm
  | and a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases iha ρ t with ha | ha <;> rcases ihb ρ t with hb | hb <;> tauto
  | or a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases iha ρ t with ha | ha <;> rcases ihb ρ t with hb | hb <;> tauto
  | implies a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases iha ρ t with ha | ha <;> rcases ihb ρ t with hb | hb <;> tauto
  | iff a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases iha ρ t with ha | ha <;> rcases ihb ρ t with hb | hb <;> tauto
  | xor a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases iha ρ t with ha | ha <;> rcases ihb ρ t with hb | hb <;> tauto
  | ite c a b ihc iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    rcases ihc ρ t with hc | hc <;> rcases iha ρ t with ha | ha <;>
      rcases ihb ρ t with hb | hb <;> tauto
  | next a ih =>
    simp only [denote, Lifetime.next]
    rcases ih ρ (t + 1) with h | h
    · exact Or.inl (fun _ => h)
    · exact Or.inr (fun _ => h)
  | eventually a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases hf : Lifetime.always (τ.ParentPresent ρ.this) (a.denote τ T false ρ) t
    · exact Or.inr hf
    · simp only [Lifetime.always, not_forall] at hf
      obtain ⟨j, hj, hth, hna⟩ := hf
      have ha : a.denote τ T true ρ j := (ih ρ j).resolve_right hna
      exact Or.inl (Or.inr ⟨j, hj, hth, ha⟩)
  | always a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Lifetime.always (τ.ParentPresent ρ.this) (a.denote τ T true ρ) t
    · exact Or.inl ht
    · simp only [Lifetime.always, not_forall] at ht
      obtain ⟨j, hj, hth, hna⟩ := ht
      have ha : a.denote τ T false ρ j := (ih ρ j).resolve_left hna
      exact Or.inr (Or.inr ⟨j, hj, hth, ha⟩)
  | strongUntil a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases hwf : Lifetime.weakUntil (τ.ParentPresent ρ.this) (b.denote τ T false ρ)
        (fun j => a.denote τ T false ρ j ∧ b.denote τ T false ρ j) t
    · exact Or.inr hwf
    · left
      have hnalw : ¬ Lifetime.always (τ.ParentPresent ρ.this) (b.denote τ T false ρ) t :=
        fun h => hwf (Or.inl h)
      have hnunt : ¬ Lifetime.strongUntil (τ.ParentPresent ρ.this) (b.denote τ T false ρ)
          (fun j => a.denote τ T false ρ j ∧ b.denote τ T false ρ j) t :=
        fun h => hwf (Or.inr h)
      have hex : ∃ j, t ≤ j ∧ Lifetime.Through (τ.ParentPresent ρ.this) t j ∧
          ¬ b.denote τ T false ρ j := by
        simpa [Lifetime.always] using hnalw
      let j₀ := Nat.find hex
      have hj₀ : t ≤ j₀ ∧ Lifetime.Through (τ.ParentPresent ρ.this) t j₀ ∧
          ¬ b.denote τ T false ρ j₀ := Nat.find_spec hex
      have hmin : ∀ k, t ≤ k → k < j₀ → b.denote τ T false ρ k := by
        intro k hk hkj
        by_contra hnb
        exact Nat.find_min hex hkj
          ⟨hk, fun l hl hlk => hj₀.2.1 l hl (le_of_lt (lt_of_le_of_lt hlk hkj)), hnb⟩
      refine ⟨j₀, hj₀.1, Or.inr ((ihb ρ j₀).resolve_right hj₀.2.2), ?_⟩
      intro k hk hkj
      have hpk : τ.ParentPresent ρ.this k := hj₀.2.1 k hk (le_of_lt hkj)
      refine ⟨hpk, ?_⟩
      by_contra hna
      have haf : a.denote τ T false ρ k := (iha ρ k).resolve_left hna
      have hbf : b.denote τ T false ρ k := hmin k hk hkj
      exact hnunt ⟨k, hk, Or.inr ⟨haf, hbf⟩, fun m hm hmk =>
        ⟨hj₀.2.1 m hm (le_of_lt (lt_trans hmk hkj)), hmin m hm (lt_trans hmk hkj)⟩⟩
  | weakUntil a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases halw : Lifetime.always (τ.ParentPresent ρ.this) (a.denote τ T true ρ) t
    · exact Or.inl (Or.inl halw)
    · have hex : ∃ j, t ≤ j ∧ Lifetime.Through (τ.ParentPresent ρ.this) t j ∧
          ¬ a.denote τ T true ρ j := by
        simpa [Lifetime.always] using halw
      let j₀ := Nat.find hex
      have hj₀ : t ≤ j₀ ∧ Lifetime.Through (τ.ParentPresent ρ.this) t j₀ ∧
          ¬ a.denote τ T true ρ j₀ := Nat.find_spec hex
      have hminA : ∀ k, t ≤ k → k < j₀ → a.denote τ T true ρ k := by
        intro k hk hkj
        by_contra hna
        exact Nat.find_min hex hkj
          ⟨hk, fun l hl hlk => hj₀.2.1 l hl (le_of_lt (lt_of_le_of_lt hlk hkj)), hna⟩
      by_cases hexB : ∃ k, t ≤ k ∧ k ≤ j₀ ∧ b.denote τ T true ρ k
      · left
        right
        let k₀ := Nat.find hexB
        have hk₀ : t ≤ k₀ ∧ k₀ ≤ j₀ ∧ b.denote τ T true ρ k₀ := Nat.find_spec hexB
        refine ⟨k₀, hk₀.1, Or.inr hk₀.2.2, fun m hm hmk => ?_⟩
        have hmj₀ : m < j₀ := lt_of_lt_of_le hmk hk₀.2.1
        exact ⟨hj₀.2.1 m hm (le_of_lt hmj₀), hminA m hm hmj₀⟩
      · right
        have hnoB : ∀ k, t ≤ k → k ≤ j₀ → b.denote τ T false ρ k := by
          intro k hk hkj
          have hnb : ¬ b.denote τ T true ρ k := fun hb => hexB ⟨k, hk, hkj, hb⟩
          exact (ihb ρ k).resolve_left hnb
        have haf : a.denote τ T false ρ j₀ := (iha ρ j₀).resolve_left hj₀.2.2
        have hbf : b.denote τ T false ρ j₀ := hnoB j₀ hj₀.1 le_rfl
        exact ⟨j₀, hj₀.1, Or.inr ⟨haf, hbf⟩, fun m hm hmj =>
          ⟨hj₀.2.1 m hm (le_of_lt hmj), hnoB m hm (le_of_lt hmj)⟩⟩
  | previous a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    cases t with
    | zero => exact Or.inr trivial
    | succ t =>
      simp only [Lifetime.previous, Lifetime.weakPrevious]
      by_cases hp : τ.ParentPresent ρ.this t
      · rcases ih ρ t with ha | ha
        · exact Or.inl ⟨hp, ha⟩
        · exact Or.inr (fun _ => ha)
      · exact Or.inr (fun h => absurd h hp)
  | weakPrevious a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    cases t with
    | zero => exact Or.inl trivial
    | succ t =>
      simp only [Lifetime.previous, Lifetime.weakPrevious]
      by_cases hp : τ.ParentPresent ρ.this t
      · rcases ih ρ t with ha | ha
        · exact Or.inl (fun _ => ha)
        · exact Or.inr ⟨hp, ha⟩
      · exact Or.inl (fun h => absurd h hp)
  | once a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases hh : Lifetime.historically (τ.ParentPresent ρ.this) (a.denote τ T false ρ) t
    · exact Or.inr hh
    · simp only [Lifetime.historically, not_forall] at hh
      obtain ⟨j, hj, hth, hna⟩ := hh
      exact Or.inl ⟨j, hj, hth, (ih ρ j).resolve_right hna⟩
  | historically a ih =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases hh : Lifetime.historically (τ.ParentPresent ρ.this) (a.denote τ T true ρ) t
    · exact Or.inl hh
    · simp only [Lifetime.historically, not_forall] at hh
      obtain ⟨j, hj, hth, hna⟩ := hh
      exact Or.inr ⟨j, hj, hth, (ih ρ j).resolve_left hna⟩
  | since a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Lifetime.triggered (τ.ParentPresent ρ.this)
        (a.denote τ T false ρ) (b.denote τ T false ρ) t
    · exact Or.inr ht
    · simp only [Lifetime.triggered, not_forall] at ht
      obtain ⟨j, hj, hth, hnoa, hnb⟩ := ht
      exact Or.inl ⟨j, hj, hth, (ihb ρ j).resolve_right hnb,
        fun k hjk hkt => (iha ρ k).resolve_right (hnoa k hjk hkt)⟩
  | triggered a b iha ihb =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Lifetime.triggered (τ.ParentPresent ρ.this)
        (a.denote τ T true ρ) (b.denote τ T true ρ) t
    · exact Or.inl ht
    · simp only [Lifetime.triggered, not_forall] at ht
      obtain ⟨j, hj, hth, hnoa, hnb⟩ := ht
      exact Or.inr ⟨j, hj, hth, (ihb ρ j).resolve_left hnb,
        fun k hjk hkt => (iha ρ k).resolve_left (hnoa k hjk hkt)⟩
  | initially a ih =>
    simp only [denote]
    rcases ih ρ t with ha | ha
    · exact Or.inl (fun _ => ha)
    · exact Or.inr (fun _ => ha)
  | «finally» a ih =>
    simp only [denote]
    rcases ih ρ t with ha | ha
    · exact Or.inl (fun _ => ha)
    · exact Or.inr (fun _ => ha)
  | quant q d a ih =>
    cases q with
    | all =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : ∀ x ∈ T.domain d ρ t, a.denote τ T true (ρ.push {x}) t
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨x, hx, hna⟩ := hall
        exact Or.inr ⟨x, hx, (ih (ρ.push {x}) t).resolve_left hna⟩
    | some =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : ∀ x ∈ T.domain d ρ t, a.denote τ T false (ρ.push {x}) t
      · exact Or.inr hall
      · push Not at hall
        obtain ⟨x, hx, hna⟩ := hall
        exact Or.inl ⟨x, hx, (ih (ρ.push {x}) t).resolve_right hna⟩
    | no =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : ∀ x ∈ T.domain d ρ t, a.denote τ T false (ρ.push {x}) t
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨x, hx, hna⟩ := hall
        exact Or.inr ⟨x, hx, (ih (ρ.push {x}) t).resolve_right hna⟩
    | one | lone =>
      simp only [denote, polarity, Bool.false_eq_true, ↓reduceIte]
      exact em _
  | letSet d a ih =>
    exact ih (ρ.push (T.domain d ρ t)) t

/-! ### Surface `IsPastOnly` (with `initially`) vs `IsClassicalPast` (without `initially`) -/

-- [impl->req~behavioral-past-formulas~1]
def isPastOnlyStep (go : ∀ {n : Nat}, Formula A D n → Bool) {n : Nat} : Formula A D n → Bool
  | .truth | .atom _ => true
  | .not a | .previous a | .weakPrevious a | .once a | .historically a
  | .initially a | .quant _ _ a | .letSet _ a => go a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b
  | .since a b | .triggered a b => go a && go b
  | .ite c a b => go c && go a && go b
  | .next _ | .eventually _ | .always _ | .strongUntil _ _ | .weakUntil _ _ | .finally _ => false

-- [impl->req~behavioral-past-formulas~1]
/-- Surface past-only formulas (no future operators `X`/`F`/`G`/`U`/`W` and no
`finally`; permits `initially` as well as all past operators, Boolean
connectives, quantifiers, and `letSet`). Implemented via `WellFounded.fix` so it
compiles safely with zero `_unsafe_rec`. -/
def isPastOnly {n : Nat} (f : Formula A D n) : Bool :=
  (InvImage.wf (fun p : (n : Nat) × Formula A D n => sizeOf p.2) Nat.lt_wfRel.wf).fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ | ⟨_, .atom _⟩ => true
      | ⟨_, .not a⟩ | ⟨_, .previous a⟩ | ⟨_, .weakPrevious a⟩ | ⟨_, .once a⟩
      | ⟨_, .historically a⟩ | ⟨_, .initially a⟩ | ⟨_, .quant _ _ a⟩ | ⟨_, .letSet _ a⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ | ⟨_, .or a b⟩ | ⟨_, .implies a b⟩ | ⟨_, .iff a b⟩ | ⟨_, .xor a b⟩
      | ⟨_, .since a b⟩ | ⟨_, .triggered a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .ite c a b⟩ =>
          go ⟨_, c⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .next _⟩ | ⟨_, .eventually _⟩ | ⟨_, .always _⟩ | ⟨_, .strongUntil _ _⟩
      | ⟨_, .weakUntil _ _⟩ | ⟨_, .finally _⟩ => false)
    ⟨n, f⟩

theorem isPastOnly_eq {n : Nat} (f : Formula A D n) :
    isPastOnly f = isPastOnlyStep isPastOnly f := by
  unfold isPastOnly
  rw [WellFounded.fix_eq]
  cases f <;> rfl

def IsPastOnly {n : Nat} (f : Formula A D n) : Prop :=
  f.isPastOnly = true

-- [impl->req~behavioral-past-formulas~1]
def isClassicalPastStep (go : ∀ {n : Nat}, Formula A D n → Bool) {n : Nat} : Formula A D n → Bool
  | .truth | .atom _ => true
  | .not a | .previous a | .weakPrevious a | .once a | .historically a
  | .quant _ _ a | .letSet _ a => go a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b
  | .since a b | .triggered a b => go a && go b
  | .ite c a b => go c && go a && go b
  | .initially _ | .next _ | .eventually _ | .always _
  | .strongUntil _ _ | .weakUntil _ _ | .finally _ => false

-- [impl->req~behavioral-past-formulas~1]
/-- Strictly classical past-only formulas: same as `IsPastOnly`, except
excluding `.initially` (whose `+` and `-` signs overlap when `¬ τ.Starts`).
Implemented via `WellFounded.fix` so it compiles safely with zero `_unsafe_rec`. -/
def isClassicalPast {n : Nat} (f : Formula A D n) : Bool :=
  (InvImage.wf (fun p : (n : Nat) × Formula A D n => sizeOf p.2) Nat.lt_wfRel.wf).fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ | ⟨_, .atom _⟩ => true
      | ⟨_, .not a⟩ | ⟨_, .previous a⟩ | ⟨_, .weakPrevious a⟩ | ⟨_, .once a⟩
      | ⟨_, .historically a⟩ | ⟨_, .quant _ _ a⟩ | ⟨_, .letSet _ a⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ | ⟨_, .or a b⟩ | ⟨_, .implies a b⟩ | ⟨_, .iff a b⟩ | ⟨_, .xor a b⟩
      | ⟨_, .since a b⟩ | ⟨_, .triggered a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .ite c a b⟩ =>
          go ⟨_, c⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .initially _⟩ | ⟨_, .next _⟩ | ⟨_, .eventually _⟩ | ⟨_, .always _⟩
      | ⟨_, .strongUntil _ _⟩ | ⟨_, .weakUntil _ _⟩ | ⟨_, .finally _⟩ => false)
    ⟨n, f⟩

theorem isClassicalPast_eq {n : Nat} (f : Formula A D n) :
    isClassicalPast f = isClassicalPastStep isClassicalPast f := by
  unfold isClassicalPast
  rw [WellFounded.fix_eq]
  cases f <;> rfl

def IsClassicalPast {n : Nat} (f : Formula A D n) : Prop :=
  f.isClassicalPast = true

theorem IsClassicalPast.isPastOnly {n : Nat} {f : Formula A D n} (h : f.IsClassicalPast) :
    f.IsPastOnly := by
  induction f with
  | truth | atom _ =>
    rw [IsPastOnly, isPastOnly_eq]; rfl
  | not a ih | previous a ih | weakPrevious a ih | once a ih | historically a ih
  | quant _ _ a ih | letSet _ a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at h
    rw [IsPastOnly, isPastOnly_eq]
    exact ih h
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb | since a b iha ihb | triggered a b iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at h
    simp only [isClassicalPastStep, Bool.and_eq_true] at h
    rw [IsPastOnly, isPastOnly_eq]
    simp only [isPastOnlyStep, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at h
    simp only [isClassicalPastStep, Bool.and_eq_true] at h
    rw [IsPastOnly, isPastOnly_eq]
    simp only [isPastOnlyStep, Bool.and_eq_true]
    exact ⟨⟨ihc h.1.1, iha h.1.2⟩, ihb h.2⟩
  | initially _ | next _ | eventually _ | always _
  | strongUntil _ _ | weakUntil _ _ | «finally» _ =>
    rw [IsClassicalPast, isClassicalPast_eq] at h
    simp [isClassicalPastStep] at h

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- Signed past-condition coverage (`cp ∨ cn == True`) backing
`SafetyAssertionCompiler.compileConditional`: holds for every `IsPastOnly`
condition (including those containing `initially`). -/
theorem past_polarity_cover (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c : Formula A D n) (_hc : c.IsPastOnly)
    (ρ : Environment U n) (t : Nat) :
    c.denote τ T true ρ t ∨ c.denote τ T false ρ t :=
  denote_polarity_cover τ T c ρ t

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- Every `IsClassicalPast` formula (past-only without `initially`) has strictly
classical signed semantics (`denote s ↔ polarity s raw`), generalizing
`temporalFree_polarity` to all parent-bounded past operators. -/
theorem classicalPast_polarity_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c : Formula A D n) (hc : c.IsClassicalPast) (s : Bool)
    (ρ : Environment U n) (t : Nat) :
    c.denote τ T s ρ t ↔ polarity s (c.raw τ T ρ t) := by
  classical
  induction c generalizing s t with
  | truth | atom _ =>
    cases s <;> simp [denote, raw, polarity]
  | not a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    have h := ih hc (!s) ρ t
    cases s <;> simp only [denote, raw, polarity, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, not_not] at h ⊢ <;> exact h
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    simp only [isClassicalPastStep, Bool.and_eq_true] at hc
    cases s <;> simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte,
      iha hc.1 true ρ t, iha hc.1 false ρ t, ihb hc.2 true ρ t, ihb hc.2 false ρ t] <;> tauto
  | ite c a b ihc iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    simp only [isClassicalPastStep, Bool.and_eq_true] at hc
    cases s <;> simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte,
      ihc hc.1.1 true ρ t, ihc hc.1.1 false ρ t,
      iha hc.1.2 true ρ t, iha hc.1.2 false ρ t,
      ihb hc.2 true ρ t, ihb hc.2 false ρ t] <;> tauto
  | previous a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.previous_congr (by cases t with
        | zero => trivial
        | succ t => intro _; exact ih hc true ρ t)
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      refine (Lifetime.weakPrevious_congr (b := fun j => ¬ a.raw τ T ρ j) (by cases t with
        | zero => trivial
        | succ t => intro _; simpa [polarity] using ih hc false ρ t)).trans ?_
      exact (Lifetime.previous_dual (τ.ParentPresent ρ.this) (a.raw τ T ρ) t).symm
  | weakPrevious a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.weakPrevious_congr (by cases t with
        | zero => trivial
        | succ t => intro _; exact ih hc true ρ t)
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      have hneg : Lifetime.weakPrevious (τ.ParentPresent ρ.this) (a.raw τ T ρ) t ↔
          ¬ Lifetime.previous (τ.ParentPresent ρ.this) (fun j => ¬ a.raw τ T ρ j) t := by
        cases t <;> simp [Lifetime.weakPrevious, Lifetime.previous, not_and]
      rw [hneg, not_not]
      exact Lifetime.previous_congr (by cases t with
        | zero => trivial
        | succ t => intro _; simpa [polarity] using ih hc false ρ t)
  | once a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.once_congr fun j _ _ => ih hc true ρ j
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      refine (Lifetime.historically_congr fun j _ _ => by
        simpa [polarity] using ih hc false ρ j).trans ?_
      exact (Lifetime.historically_dual (τ.ParentPresent ρ.this) (fun j => ¬ a.raw τ T ρ j) t).trans
        (not_congr (Lifetime.once_congr fun _ _ _ => not_not))
  | historically a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.historically_congr fun j _ _ => ih hc true ρ j
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      rw [Lifetime.historically_dual, not_not]
      exact Lifetime.once_congr fun j _ _ => by simpa [polarity] using ih hc false ρ j
  | since a b iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    simp only [isClassicalPastStep, Bool.and_eq_true] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.since_congr (fun j _ _ => iha hc.1 true ρ j) (fun j _ _ => ihb hc.2 true ρ j)
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      refine (Lifetime.triggered_congr
        (fun j _ _ => by simpa [polarity] using iha hc.1 false ρ j)
        (fun j _ _ => by simpa [polarity] using ihb hc.2 false ρ j)).trans ?_
      exact (Lifetime.triggered_dual (τ.ParentPresent ρ.this)
          (fun j => ¬ a.raw τ T ρ j) (fun j => ¬ b.raw τ T ρ j) t).trans
        (not_congr (Lifetime.since_congr (fun _ _ _ => not_not) (fun _ _ _ => not_not)))
  | triggered a b iha ihb =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    simp only [isClassicalPastStep, Bool.and_eq_true] at hc
    cases s with
    | true =>
      simp only [denote, raw, polarity, ↓reduceIte]
      exact Lifetime.triggered_congr (fun j _ _ => iha hc.1 true ρ j)
        (fun j _ _ => ihb hc.2 true ρ j)
    | false =>
      simp only [denote, raw, polarity, Bool.false_eq_true, ↓reduceIte]
      rw [Lifetime.triggered_dual, not_not]
      exact Lifetime.since_congr
        (fun j _ _ => by simpa [polarity] using iha hc.1 false ρ j)
        (fun j _ _ => by simpa [polarity] using ihb hc.2 false ρ j)
  | quant q d a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    cases q <;> cases s <;>
      simp [denote, raw, polarity, Quantifier.eval, ih hc true, ih hc false]
  | letSet d a ih =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    exact ih hc s (ρ.push (T.domain d ρ t)) t
  | initially _ | next _ | eventually _ | always _
  | strongUntil _ _ | weakUntil _ _ | «finally» _ =>
    rw [IsClassicalPast, isClassicalPast_eq] at hc
    simp [isClassicalPastStep] at hc

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- For `IsClassicalPast` conditions (past-only without `initially`), the `+`
and `-` signs are mutually exclusive (`¬ (c⁺ ∧ c⁻)`). -/
theorem classicalPast_polarity_disjoint (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c : Formula A D n) (hc : c.IsClassicalPast)
    (ρ : Environment U n) (t : Nat) :
    ¬ (c.denote τ T true ρ t ∧ c.denote τ T false ρ t) := by
  rintro ⟨ht, hf⟩
  have ht' : c.raw τ T ρ t := (classicalPast_polarity_iff τ T c hc true ρ t).mp ht
  have hf' : ¬ c.raw τ T ρ t := (classicalPast_polarity_iff τ T c hc false ρ t).mp hf
  exact hf' ht'

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- `initially` is the source of past-only `+`/`-` polarity overlap: whenever
`¬ τ.Starts t ρ.this`, BOTH positive and negative signs of `initially a` hold. -/
theorem initially_polarity_overlap (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (a : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hns : ¬ τ.Starts t ρ.this) :
    (Formula.initially a).denote τ T true ρ t ∧ (Formula.initially a).denote τ T false ρ t :=
  ⟨fun hs => absurd hs hns, fun hs => absurd hs hns⟩

-- [proof->req~behavioral-signed-normalization~1]
/-- Exact positive conditional guards: `ite c a b` holds positively iff
`¬ c⁻ → a⁺` and `¬ c⁺ → b⁺`. -/
theorem ite_denote_true_iff_neg_guards (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (Formula.ite c a b).denote τ T true ρ t ↔
      (¬ c.denote τ T false ρ t → a.denote τ T true ρ t) ∧
      (¬ c.denote τ T true ρ t → b.denote τ T true ρ t) := by
  classical
  simp only [denote, ↓reduceIte, imp_iff_not_or, not_not]

-- [proof->req~behavioral-signed-normalization~1]
/-- Disjunctive branch selection `(c⁺ ∧ a⁺) ∨ (c⁻ ∧ b⁺)` always implies
positive `ite c a b` (and is equivalent whenever `c` is `IsClassicalPast`). -/
theorem ite_denote_true_of_cases (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    ((c.denote τ T true ρ t ∧ a.denote τ T true ρ t) ∨
      (c.denote τ T false ρ t ∧ b.denote τ T true ρ t)) →
    (Formula.ite c a b).denote τ T true ρ t := by
  rintro (⟨hct, hat⟩ | ⟨hcf, hbt⟩)
  · exact ⟨Or.inr hat, Or.inl hct⟩
  · exact ⟨Or.inl hcf, Or.inr hbt⟩

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- For `IsClassicalPast` conditions (no `initially`), positive `ite c a b` is
equivalent to the disjunctive branch form `(c⁺ ∧ a⁺) ∨ (c⁻ ∧ b⁺)` (the
conjunctive form `(c⁺ → a⁺) ∧ (c⁻ → b⁺)` follows directly via
`ite_denote_true_iff_neg_guards` and `classicalPast_polarity_iff`). -/
theorem ite_classicalPast_denote_true_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (c a b : Formula A D n) (hc : c.IsClassicalPast)
    (ρ : Environment U n) (t : Nat) :
    (Formula.ite c a b).denote τ T true ρ t ↔
      ((c.denote τ T true ρ t ∧ a.denote τ T true ρ t) ∨
       (c.denote τ T false ρ t ∧ b.denote τ T true ρ t)) := by
  have hcov := past_polarity_cover τ T c hc.isPastOnly ρ t
  have hdisj := classicalPast_polarity_disjoint τ T c hc ρ t
  constructor
  · rintro ⟨ha, hb⟩
    rcases hcov with hct | hcf
    · have hncf : ¬ c.denote τ T false ρ t := fun hcf => hdisj ⟨hct, hcf⟩
      exact Or.inl ⟨hct, ha.resolve_left hncf⟩
    · have hnct : ¬ c.denote τ T true ρ t := fun hct => hdisj ⟨hct, hcf⟩
      exact Or.inr ⟨hcf, hb.resolve_left hnct⟩
  · exact ite_denote_true_of_cases τ T c a b ρ t

-- [proof->req~behavioral-past-formulas~1]
-- [proof->req~behavioral-signed-normalization~1]
/-- Overlap boundary for `initially` inside `ite`: whenever `¬ τ.Starts t ρ.this`,
`ite (initially p) a b` holds positively even if BOTH `a` and `b` are false!
A compiler splitting `ite c a b` into `(c⁺ ∧ a⁺) ∨ (c⁻ ∧ b⁺)` would therefore
be strictly stronger than `Formula.denote` on `initially` conditions. -/
theorem ite_initially_overlap_true (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (p a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hns : ¬ τ.Starts t ρ.this) :
    (Formula.ite (.initially p) a b).denote τ T true ρ t := by
  have ⟨hpt, hpf⟩ := initially_polarity_overlap τ T p ρ t hns
  exact ⟨Or.inl hpf, Or.inl hpt⟩

-- [proof->req~behavioral-signed-normalization~1]
/-- Exact positive guards for `p => X a` and `p || X a`: the semantic guard
for `p => X a` is `¬ p⁻`, and for `p || X a` is `¬ p⁺`. Under `IsClassicalPast p`,
these coincide with `p⁺` and `p⁻` respectively. -/
theorem implies_next_guard_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (p a : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (Formula.implies p (.next a)).denote τ T true ρ t ↔
      (¬ p.denote τ T false ρ t → (Formula.next a).denote τ T true ρ t) := by
  classical
  simp only [denote, ↓reduceIte, imp_iff_not_or, not_not]

theorem or_next_guard_iff (τ : Trace C U) (T : Observation A D U)
    {n : Nat} (p a : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (Formula.or p (.next a)).denote τ T true ρ t ↔
      (¬ p.denote τ T true ρ t → (Formula.next a).denote τ T true ρ t) := by
  classical
  simp only [denote, ↓reduceIte, imp_iff_not_or, not_not]

/-! ## 4. Frame-constant always-defined `letSet` lifting over `X`, `X^k`, `G`, and `F` -/

section FrameConstantLet
variable {n : Nat}

-- [impl->req~behavioral-environments~1]
-- [impl->req~behavioral-reference-atoms~1]
/-- A domain expression `d` is frame-constant and always-defined at environment
`ρ` with value `S` when `O.domain d ρ t = some S` at every time `t`. -/
def FrameConstantDomainAt (O : PartialObservation A D U) (d : D n)
    (ρ : Environment U n) (S : Set U) : Prop :=
  ∀ t, O.domain d ρ t = some S

-- [impl->req~behavioral-environments~1]
-- [impl->req~behavioral-reference-atoms~1]
/-- A domain expression `d` is globally frame-constant and always-defined with
value `S` when `O.domain d ρ t = some S` for every environment `ρ` and time `t`
(e.g., constant literals and constant unions such as `1 ++ 1`). -/
def FrameConstantDomain (O : PartialObservation A D U) (d : D n) (S : Set U) : Prop :=
  ∀ ρ t, O.domain d ρ t = some S

theorem FrameConstantDomain.at {O : PartialObservation A D U} {d : D n} {S : Set U}
    (h : FrameConstantDomain O d S) (ρ : Environment U n) :
    FrameConstantDomainAt O d ρ S :=
  h ρ

theorem FrameConstantDomainAt.extends_eq {O : PartialObservation A D U} {T : Observation A D U}
    (hext : O.Extends T) {d : D n} {ρ : Environment U n} {S : Set U}
    (h : FrameConstantDomainAt O d ρ S) (t : Nat) :
    T.domain d ρ t = S :=
  hext.2 n d ρ t S (h t)

theorem FrameConstantDomainAt.canonical_eq {O : PartialObservation A D U}
    {d : D n} {ρ : Environment U n} {S : Set U}
    (h : FrameConstantDomainAt O d ρ S) (t : Nat) :
    O.canonical.domain d ρ t = S :=
  h.extends_eq (PartialObservation.complete_extends O _) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Lifting a frame-constant, always-defined `letSet` across `X` preserves
strict D3 `Defined`, including under T2 parent death at `t + 1`: because `d` is
defined at every time `t`, the outer `letSet` definedness obligation at `t`
always succeeds and both sides reduce to `ParentPresent (t + 1) → a.Defined`. -/
theorem frameConstantAt_letSet_next_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.next a)).Defined τ O ρ t ↔
      (Formula.next (.letSet d a)).Defined τ O ρ t := by
  simp only [Defined, hconst t, hconst (t + 1), Environment.push_this, Option.some.injEq,
    exists_eq_left']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstantAt_letSet_next_denote_of_extends (τ : Trace C U)
    (O : PartialObservation A D U) (T : Observation A D U) (hext : O.Extends T)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.next a)).denote τ T s ρ t ↔
      (Formula.next (.letSet d a)).denote τ T s ρ t := by
  simp only [denote, Lifetime.next, Environment.push_this, hconst.extends_eq hext t,
    hconst.extends_eq hext (t + 1)]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstantAt_letSet_next_denote_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.next a)).denote τ O.canonical s ρ t ↔
      (Formula.next (.letSet d a)).denote τ O.canonical s ρ t :=
  frameConstantAt_letSet_next_denote_of_extends τ O O.canonical
    (PartialObservation.complete_extends O _) d a s ρ S hconst t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstantAt_letSet_next_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.next a)).Satisfies τ O s ρ t ↔
      (Formula.next (.letSet d a)).Satisfies τ O s ρ t :=
  and_congr (frameConstantAt_letSet_next_defined_iff τ O d a ρ S hconst t)
    (frameConstantAt_letSet_next_denote_iff τ O d a s ρ S hconst t)

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_next_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.next a)).Defined τ O ρ t ↔
      (Formula.next (.letSet d a)).Defined τ O ρ t :=
  frameConstantAt_letSet_next_defined_iff τ O d a ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstant_letSet_next_denote_of_extends (τ : Trace C U)
    (O : PartialObservation A D U) (T : Observation A D U) (hext : O.Extends T)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.next a)).denote τ T s ρ t ↔
      (Formula.next (.letSet d a)).denote τ T s ρ t :=
  frameConstantAt_letSet_next_denote_of_extends τ O T hext d a s ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstant_letSet_next_denote_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.next a)).denote τ O.canonical s ρ t ↔
      (Formula.next (.letSet d a)).denote τ O.canonical s ρ t :=
  frameConstantAt_letSet_next_denote_iff τ O d a s ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_next_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.next a)).Satisfies τ O s ρ t ↔
      (Formula.next (.letSet d a)).Satisfies τ O s ρ t :=
  frameConstantAt_letSet_next_satisfies_iff τ O d a s ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstantAt_letSet_iterNext_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (k : Nat) (d : D n) (a : Formula A D (n + 1)) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (iterNext k a)).Defined τ O ρ t ↔
      (iterNext k (.letSet d a)).Defined τ O ρ t := by
  have hdom : ∀ j, O.domain d ρ j = some S := hconst
  simp only [Defined, iterNext_defined_iff, hdom, Environment.push_this, Option.some.injEq,
    exists_eq_left']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstantAt_letSet_iterNext_denote_iff (τ : Trace C U) (O : PartialObservation A D U)
    (k : Nat) (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (iterNext k a)).denote τ O.canonical s ρ t ↔
      (iterNext k (.letSet d a)).denote τ O.canonical s ρ t := by
  simp only [denote, iterNext_denote_iff, Environment.push_this, hconst.canonical_eq]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_iterNext_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (k : Nat) (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (iterNext k a)).Satisfies τ O s ρ t ↔
      (iterNext k (.letSet d a)).Satisfies τ O s ρ t :=
  and_congr (frameConstantAt_letSet_iterNext_defined_iff τ O k d a ρ S (hconst.at ρ) t)
    (frameConstantAt_letSet_iterNext_denote_iff τ O k d a s ρ S (hconst.at ρ) t)

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Lifting a frame-constant, always-defined `letSet` across `G` (`always`)
preserves strict D3 `Defined`, even if the parent is absent at `t` (where `G`
is vacuously defined while `letSet` still discharges `O.domain d ρ t = some S`). -/
theorem frameConstantAt_letSet_always_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.always a)).Defined τ O ρ t ↔
      (Formula.always (.letSet d a)).Defined τ O ρ t := by
  have hdom : ∀ j, O.domain d ρ j = some S := hconst
  simp only [Defined, hdom, Environment.push_this, Option.some.injEq, exists_eq_left']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstantAt_letSet_always_denote_of_extends (τ : Trace C U)
    (O : PartialObservation A D U) (T : Observation A D U) (hext : O.Extends T)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.always a)).denote τ T s ρ t ↔
      (Formula.always (.letSet d a)).denote τ T s ρ t := by
  cases s <;>
    simp only [denote, Bool.false_eq_true, ↓reduceIte, Environment.push_this,
      hconst.extends_eq hext]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstantAt_letSet_always_denote_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.always a)).denote τ O.canonical s ρ t ↔
      (Formula.always (.letSet d a)).denote τ O.canonical s ρ t :=
  frameConstantAt_letSet_always_denote_of_extends τ O O.canonical
    (PartialObservation.complete_extends O _) d a s ρ S hconst t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstantAt_letSet_always_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (ρ : Environment U n) (S : Set U)
    (hconst : FrameConstantDomainAt O d ρ S) (t : Nat) :
    (Formula.letSet d (.always a)).Satisfies τ O s ρ t ↔
      (Formula.always (.letSet d a)).Satisfies τ O s ρ t :=
  and_congr (frameConstantAt_letSet_always_defined_iff τ O d a ρ S hconst t)
    (frameConstantAt_letSet_always_denote_iff τ O d a s ρ S hconst t)

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_always_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.always a)).Defined τ O ρ t ↔
      (Formula.always (.letSet d a)).Defined τ O ρ t :=
  frameConstantAt_letSet_always_defined_iff τ O d a ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstant_letSet_always_denote_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.always a)).denote τ O.canonical s ρ t ↔
      (Formula.always (.letSet d a)).denote τ O.canonical s ρ t :=
  frameConstantAt_letSet_always_denote_iff τ O d a s ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_always_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.always a)).Satisfies τ O s ρ t ↔
      (Formula.always (.letSet d a)).Satisfies τ O s ρ t :=
  frameConstantAt_letSet_always_satisfies_iff τ O d a s ρ S (hconst.at ρ) t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letSet_eventually_satisfies_iff (τ : Trace C U) (O : PartialObservation A D U)
    (d : D n) (a : Formula A D (n + 1)) (s : Bool) (S : Set U)
    (hconst : FrameConstantDomain O d S) (ρ : Environment U n) (t : Nat) :
    (Formula.letSet d (.eventually a)).Satisfies τ O s ρ t ↔
      (Formula.eventually (.letSet d a)).Satisfies τ O s ρ t := by
  have hρ := hconst.at ρ
  have hdom : ∀ j, O.domain d ρ j = some S := hρ
  constructor <;> rintro ⟨hd, hv⟩
  · refine ⟨?_, ?_⟩
    · simp only [Defined, hdom, Environment.push_this, Option.some.injEq, exists_eq_left'] at hd ⊢
      exact hd
    · cases s <;>
        simpa only [denote, Bool.false_eq_true, ↓reduceIte, Environment.push_this,
          hρ.canonical_eq] using hv
  · refine ⟨?_, ?_⟩
    · simp only [Defined, hdom, Environment.push_this, Option.some.injEq, exists_eq_left'] at hd ⊢
      exact hd
    · cases s <;>
        simpa only [denote, Bool.false_eq_true, ↓reduceIte, Environment.push_this,
          hρ.canonical_eq] using hv

end FrameConstantLet

end Formula

/-! ## 5. Occurrence-bag (`occurrencesOf`) preservation & shadowing hygiene boundaries

Models explicit union occurrence bags (`OccBag := List Int`) and a 2-component
named binding environment `(valEnv, occEnv)` mirroring `ExpressionEncoder.let`
vs. `SafetyAssertionCompiler.compileLet` / `compileQuant`:
- `valEnv` stores the set value (deduplicated membership / fallback coercion).
- `occEnv` (`occurrencesOf`) stores the optional explicit occurrence bag used by
  occurrence-sensitive multiset aggregates (`SUM_VALUES` / `PRODUCT_VALUES`).

Proves:
1. `bagSum` / `bagProduct` match canonical `Aggregate.Fold.eval` over
   occurrence indices `Fin bag.length`, while `dedupSum` / `dedupProduct` match
   `Finset.sum` / `Finset.prod` over `bag.toFinset`.
2. `frameConstant_letOcc_sound`: a frame-constant, always-defined `let` lifting
   across `X` and `G` preserves BOTH set queries AND multiset aggregates
   (`SUM_VALUES`/`PRODUCT_VALUES`) in both source signs and strict D3
   definedness when it binds BOTH `valEnv` and `occEnv` while hygienically
   shadowing any outer binding of the same name.
3. `let_dropped_occurrences_sum_boundary` & `let_dropped_occurrences_product_boundary`:
   dropping `occurrencesOf` on `let s = (1 ++ 1)` (resp. `2 ++ 2`) changes
   `sum s` from `2` to `1` (resp. `product s` from `4` to `2`).
4. `let_shadow_leaked_occurrences_boundary`: under outer `let s = (1 ++ 1)`
   shadowed by inner `let s = 5` (or `all s : {5}`), failing to clear outer
   `occurrencesOf("s")` leaks `sum s = 2` instead of `5`, whereas hygienic
   binding clears `occEnv("s")` and yields `5`. -/

open scoped BigOperators

abbrev OccBag := List Int

-- [impl->req~behavioral-integer-aggregates~1]
/-- Occurrence-preserving sum (`SUM_VALUES`) over an explicit occurrence bag:
duplicate entries contribute separately (e.g., `bagSum [1, 1] = 2`). -/
def bagSum (xs : OccBag) : Int :=
  xs.foldr (· + ·) 0

@[simp] theorem bagSum_nil : bagSum [] = 0 := rfl
@[simp] theorem bagSum_cons (x : Int) (xs : OccBag) : bagSum (x :: xs) = x + bagSum xs := rfl

-- [impl->req~behavioral-integer-aggregates~1]
/-- Occurrence-preserving product (`PRODUCT_VALUES`) over an explicit occurrence
bag: duplicate entries contribute separately (e.g., `bagProduct [2, 2] = 4`). -/
def bagProduct (xs : OccBag) : Int :=
  xs.foldr (· * ·) 1

@[simp] theorem bagProduct_nil : bagProduct [] = 1 := rfl
@[simp] theorem bagProduct_cons (x : Int) (xs : OccBag) :
    bagProduct (x :: xs) = x * bagProduct xs := rfl

-- [impl->req~behavioral-integer-coercion~1]
/-- Deduplicated list preserving distinct integer values (set-value fallback
when explicit occurrence metadata `occurrencesOf` is absent). -/
def dedupBag (xs : OccBag) : OccBag :=
  xs.foldr (fun x rest => if x ∈ rest then rest else x :: rest) []

@[simp] theorem dedupBag_nil : dedupBag [] = [] := rfl
@[simp] theorem dedupBag_cons (x : Int) (xs : OccBag) :
    dedupBag (x :: xs) = if x ∈ dedupBag xs then dedupBag xs else x :: dedupBag xs := rfl

-- [impl->req~behavioral-integer-coercion~1]
/-- Deduplicated set-fallback sum (agrees with `Finset.sum` over `xs.toFinset`). -/
def dedupSum (xs : OccBag) : Int := bagSum (dedupBag xs)

-- [impl->req~behavioral-integer-coercion~1]
/-- Deduplicated set-fallback product (agrees with `Finset.prod` over `xs.toFinset`). -/
def dedupProduct (xs : OccBag) : Int := bagProduct (dedupBag xs)

theorem mem_dedupBag (x : Int) (xs : OccBag) : x ∈ dedupBag xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupBag_nil]
  | cons y ys ih =>
    simp only [dedupBag_cons, List.mem_cons]
    by_cases hy : y ∈ dedupBag ys
    · simp only [hy, ↓reduceIte, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.mp hy
        · exact h
    · simp [hy, ih]

theorem dedupBag_nodup (xs : OccBag) : (dedupBag xs).Nodup := by
  induction xs with
  | nil => simp [dedupBag_nil]
  | cons y ys ih =>
    simp only [dedupBag_cons]
    by_cases hy : y ∈ dedupBag ys
    · simp [hy, ih]
    · simp [hy, ih]

-- [proof->req~behavioral-integer-coercion~1]
theorem dedupSum_eq_finset_sum (xs : OccBag) :
    dedupSum xs = ∑ x ∈ xs.toFinset, x := by
  induction xs with
  | nil => simp [dedupSum, dedupBag_nil, bagSum_nil]
  | cons y ys ih =>
    simp only [dedupSum, dedupBag_cons, List.toFinset_cons]
    by_cases hy : y ∈ dedupBag ys
    · have hys : y ∈ ys.toFinset := List.mem_toFinset.mpr ((mem_dedupBag y ys).mp hy)
      simp only [hy, ↓reduceIte, Finset.insert_eq_of_mem hys]
      exact ih
    · have hnys : y ∉ ys.toFinset := fun h => hy ((mem_dedupBag y ys).mpr (List.mem_toFinset.mp h))
      simp only [hy, ↓reduceIte, bagSum_cons, Finset.sum_insert hnys]
      rw [← ih]; rfl

-- [proof->req~behavioral-integer-coercion~1]
theorem dedupProduct_eq_finset_prod (xs : OccBag) :
    dedupProduct xs = ∏ x ∈ xs.toFinset, x := by
  induction xs with
  | nil => simp [dedupProduct, dedupBag_nil, bagProduct_nil]
  | cons y ys ih =>
    simp only [dedupProduct, dedupBag_cons, List.toFinset_cons]
    by_cases hy : y ∈ dedupBag ys
    · have hys : y ∈ ys.toFinset := List.mem_toFinset.mpr ((mem_dedupBag y ys).mp hy)
      simp only [hy, ↓reduceIte, Finset.insert_eq_of_mem hys]
      exact ih
    · have hnys : y ∉ ys.toFinset := fun h => hy ((mem_dedupBag y ys).mpr (List.mem_toFinset.mp h))
      simp only [hy, ↓reduceIte, bagProduct_cons, Finset.prod_insert hnys]
      rw [← ih]; rfl

private theorem fin_univ_succ_eq (n : Nat) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
    true_and, true_iff]
  exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

private theorem fin_zero_not_mem_succ_map (n : Nat) :
    (0 : Fin (n + 1)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
  simp [Fin.succ_ne_zero]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Explicit occurrence-bag sum agrees with canonical occurrence-indexed
`Aggregate.Fold.sum.eval` over `Fin xs.length`. -/
theorem bagSum_eq_aggregate_fold (xs : OccBag) :
    Aggregate.Fold.sum.eval (Set.univ : Set (Fin xs.length))
      (fun i => some (xs.get i)) = some (bagSum xs) := by
  classical
  have hfin : (Set.univ : Set (Fin xs.length)).Finite := Set.finite_univ
  rw [Aggregate.fold_finite .sum hfin _ (fun _ _ => rfl)]
  congr 1
  have hset : hfin.toFinset = (Finset.univ : Finset (Fin xs.length)) := by
    ext i; simp
  rw [hset]
  induction xs with
  | nil => simp [bagSum_nil]
  | cons x xs ih =>
    simp only [bagSum_cons, List.length_cons, Option.getD_some]
    rw [fin_univ_succ_eq, Finset.sum_insert (fin_zero_not_mem_succ_map _), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    exact congrArg (x + ·) (by simpa [Option.getD_some] using ih)

-- [proof->req~behavioral-integer-aggregates~1]
/-- Explicit occurrence-bag product agrees with canonical occurrence-indexed
`Aggregate.Fold.product.eval` over `Fin xs.length`. -/
theorem bagProduct_eq_aggregate_fold (xs : OccBag) :
    Aggregate.Fold.product.eval (Set.univ : Set (Fin xs.length))
      (fun i => some (xs.get i)) = some (bagProduct xs) := by
  classical
  have hfin : (Set.univ : Set (Fin xs.length)).Finite := Set.finite_univ
  rw [Aggregate.fold_finite .product hfin _ (fun _ _ => rfl)]
  congr 1
  have hset : hfin.toFinset = (Finset.univ : Finset (Fin xs.length)) := by
    ext i; simp
  rw [hset]
  induction xs with
  | nil => simp [bagProduct_nil]
  | cons x xs ih =>
    simp only [bagProduct_cons, List.length_cons, Option.getD_some]
    rw [fin_univ_succ_eq, Finset.prod_insert (fin_zero_not_mem_succ_map _), Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk]
    exact congrArg (x * ·) (by simpa [Option.getD_some] using ih)

-- [impl->req~behavioral-environments~1]
-- [impl->req~behavioral-integer-aggregates~1]
/-- Resolved binding entry combining its set value (`val`) with its optional
explicit occurrence bag (`occ`, mirroring `occurrencesOf` for `SUM_VALUES` /
`PRODUCT_VALUES`). -/
structure OccBinding where
  val : OccBag
  occ : Option OccBag
  deriving DecidableEq, Repr

-- [impl->req~behavioral-environments~1]
-- [impl->req~behavioral-integer-aggregates~1]
/-- Two-component named binding environment mirroring `ExpressionEncoder` vs.
`SafetyAssertionCompiler`: maps each variable name `V` to its set value
(`valEnv`) and its separate optional occurrence bag (`occEnv`, `occurrencesOf`). -/
structure OccEnv (V : Type) where
  valEnv : V → Option OccBag
  occEnv : V → Option OccBag

namespace OccEnv
variable {V : Type}

@[ext]
theorem ext {e₁ e₂ : OccEnv V}
    (hv : ∀ y, e₁.valEnv y = e₂.valEnv y) (ho : ∀ y, e₁.occEnv y = e₂.occEnv y) :
    e₁ = e₂ := by
  cases e₁; cases e₂; congr 1 <;> funext y <;> [exact hv y; exact ho y]

def empty : OccEnv V where
  valEnv _ := none
  occEnv _ := none

section Decidable
variable [DecidableEq V]

-- [impl->req~behavioral-environments~1]
/-- Hygienic binding (`ExpressionEncoder.let` / fixed `compileLet` / `compileQuant`):
binds `x` to `b.val` in `valEnv` AND replaces `occEnv x` with `b.occ`
(preserving explicit occurrences when present and clearing any outer
`occurrencesOf(x)` when `b.occ = none`). -/
def bind (env : OccEnv V) (x : V) (b : OccBinding) : OccEnv V where
  valEnv y := if y = x then some b.val else env.valEnv y
  occEnv y := if y = x then b.occ else env.occEnv y

/-- Buggy `compileLet` pattern (dropped occurrences): binds `x` in `valEnv`
while dropping `occurrencesOf(x)` to `none`. -/
def bindDropOcc (env : OccEnv V) (x : V) (b : OccBinding) : OccEnv V where
  valEnv y := if y = x then some b.val else env.valEnv y
  occEnv y := if y = x then none else env.occEnv y

/-- Buggy `compileLet` / `compileQuant` pattern (leaked shadowing): updates
`valEnv` for `x` without clearing or updating an outer `occEnv(x)`. -/
def bindLeakOcc (env : OccEnv V) (x : V) (val : OccBag) : OccEnv V where
  valEnv y := if y = x then some val else env.valEnv y
  occEnv := env.occEnv

/-- Set membership query (`z ∈ x`): reads only `valEnv`. -/
def queryMem (env : OccEnv V) (x : V) (z : Int) : Option Bool :=
  (env.valEnv x).map (fun vs => decide (z ∈ vs))

/-- Effective set elements of variable `x`: reads only `valEnv`. -/
def querySet (env : OccEnv V) (x : V) : Option (Set Int) :=
  (env.valEnv x).map (fun vs => {z | z ∈ vs})

-- [impl->req~behavioral-integer-aggregates~1]
/-- Occurrence-sensitive `SUM_VALUES` lookup mirroring `ExpressionEncoder`:
uses `occEnv x` (`occurrencesOf`) if present, otherwise falls back to
deduplicated `dedupSum` over `valEnv x`. -/
def querySum (env : OccEnv V) (x : V) : Option Int :=
  match env.occEnv x with
  | some bag => some (bagSum bag)
  | none => (env.valEnv x).map dedupSum

-- [impl->req~behavioral-integer-aggregates~1]
/-- Occurrence-sensitive `PRODUCT_VALUES` lookup mirroring `ExpressionEncoder`:
uses `occEnv x` (`occurrencesOf`) if present, otherwise falls back to
deduplicated `dedupProduct` over `valEnv x`. -/
def queryProduct (env : OccEnv V) (x : V) : Option Int :=
  match env.occEnv x with
  | some bag => some (bagProduct bag)
  | none => (env.valEnv x).map dedupProduct

-- [proof->req~behavioral-environments~1]
/-- Hygienic shadowing completely overwrites both components for `x`, leaving
zero trace of any outer `valEnv x` or `occEnv x`. -/
theorem bind_shadow_eq (env : OccEnv V) (x : V) (bOuter bInner : OccBinding) :
    (env.bind x bOuter).bind x bInner = env.bind x bInner := by
  ext y <;> by_cases h : y = x <;> simp [bind, h]

theorem bind_queryMem_self (env : OccEnv V) (x : V) (b : OccBinding) (z : Int) :
    (env.bind x b).queryMem x z = some (decide (z ∈ b.val)) := by
  simp [queryMem, bind]

theorem bind_querySet_self (env : OccEnv V) (x : V) (b : OccBinding) :
    (env.bind x b).querySet x = some {z | z ∈ b.val} := by
  simp [querySet, bind]

theorem bind_querySum_self (env : OccEnv V) (x : V) (b : OccBinding) :
    (env.bind x b).querySum x =
      some (match b.occ with | some bag => bagSum bag | none => dedupSum b.val) := by
  cases ho : b.occ <;> simp [querySum, bind, ho]

theorem bind_queryProduct_self (env : OccEnv V) (x : V) (b : OccBinding) :
    (env.bind x b).queryProduct x =
      some (match b.occ with | some bag => bagProduct bag | none => dedupProduct b.val) := by
  cases ho : b.occ <;> simp [queryProduct, bind, ho]

theorem bind_queryMem_other (env : OccEnv V) {x y : V} (hne : y ≠ x) (b : OccBinding) (z : Int) :
    (env.bind x b).queryMem y z = env.queryMem y z := by
  simp [queryMem, bind, hne]

theorem bind_querySet_other (env : OccEnv V) {x y : V} (hne : y ≠ x) (b : OccBinding) :
    (env.bind x b).querySet y = env.querySet y := by
  simp [querySet, bind, hne]

theorem bind_querySum_other (env : OccEnv V) {x y : V} (hne : y ≠ x) (b : OccBinding) :
    (env.bind x b).querySum y = env.querySum y := by
  simp [querySum, bind, hne]

theorem bind_queryProduct_other (env : OccEnv V) {x y : V} (hne : y ≠ x) (b : OccBinding) :
    (env.bind x b).queryProduct y = env.queryProduct y := by
  simp [queryProduct, bind, hne]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-integer-aggregates~1]
/-- Shadowing an outer occurrence-bearing binding with a scalar or quantifier
binding (`occ = none`) clears `occEnv x` and evaluates `SUM_VALUES` /
`PRODUCT_VALUES` on the inner binding alone. -/
theorem bind_shadow_clears_occ (env : OccEnv V) (x : V) (bOuter : OccBinding) (innerVal : OccBag) :
    ((env.bind x bOuter).bind x ⟨innerVal, none⟩).occEnv x = none ∧
    ((env.bind x bOuter).bind x ⟨innerVal, none⟩).querySum x = some (dedupSum innerVal) ∧
    ((env.bind x bOuter).bind x ⟨innerVal, none⟩).queryProduct x = some (dedupProduct innerVal) := by
  rw [bind_shadow_eq]
  simp [bind, querySum, queryProduct]

end Decidable
end OccEnv

-- [impl->req~behavioral-integer-aggregates~1]
/-- Set and multiset-aggregate queries evaluated over an `OccEnv`. -/
inductive OccQuery (V : Type) where
  | mem (y : V) (z : Int)
  | sumEq (y : V) (k : Int)
  | prodEq (y : V) (k : Int)
  deriving DecidableEq, Repr

def OccQuery.eval {V : Type} [DecidableEq V] (env : OccEnv V) : OccQuery V → Option Prop
  | .mem y z => (env.valEnv y).map (fun vs => z ∈ vs)
  | .sumEq y k => (env.querySum y).map (fun total => total = k)
  | .prodEq y k => (env.queryProduct y).map (fun total => total = k)

-- [impl->req~behavioral-environments~1]
/-- Partial time-indexed observation of `let` / quantifier binding RHSs yielding
both set value and optional occurrence bag. -/
structure OccObservation (D V : Type) where
  rhs : D → OccEnv V → Nat → Option OccBinding

/-- Globally frame-constant, always-defined binding RHS: evaluates to `some b`
(both set value AND occurrence bag) in every environment and at every time `t`. -/
def FrameConstantOcc {D V : Type} (O : OccObservation D V) (d : D) (b : OccBinding) : Prop :=
  ∀ env t, O.rhs d env t = some b

-- [impl->req~behavioral-environments~1]
-- [impl->req~behavioral-integer-aggregates~1]
/-- Temporal formula fragment over `OccEnv` supporting set queries, `SUM_VALUES`,
`PRODUCT_VALUES`, Boolean connectives, `X`/`G`, hygienic `letOcc`, and hygienic
universal quantification `quantAll` (binding singleton `[v]` with `occ = none`). -/
inductive OccFormula (D V : Type) where
  | truth
  | query (q : OccQuery V)
  | not (a : OccFormula D V)
  | and (a b : OccFormula D V)
  | or (a b : OccFormula D V)
  | implies (a b : OccFormula D V)
  | next (a : OccFormula D V)
  | always (a : OccFormula D V)
  | letOcc (x : V) (d : D) (body : OccFormula D V)
  | quantAll (x : V) (d : D) (body : OccFormula D V)

namespace OccFormula
variable {D V : Type} [DecidableEq V]

-- [impl->req~behavioral-reference-atoms~1]
noncomputable def Defined (P : Signal) (O : OccObservation D V) : OccFormula D V → OccEnv V → Nat → Prop
  | .truth, _, _ => True
  | .query q, env, _ => ∃ p, q.eval env = some p
  | .not a, env, t => a.Defined P O env t
  | .and a b, env, t | .or a b, env, t | .implies a b, env, t =>
      a.Defined P O env t ∧ b.Defined P O env t
  | .next a, env, t => P (t + 1) → a.Defined P O env (t + 1)
  | .always a, env, t => ∀ j, t ≤ j → Lifetime.Through P t j → a.Defined P O env j
  | .letOcc x d body, env, t =>
      ∃ b, O.rhs d env t = some b ∧ body.Defined P O (env.bind x b) t
  | .quantAll x d body, env, t =>
      ∃ b, O.rhs d env t = some b ∧ ∀ v ∈ b.val, body.Defined P O (env.bind x ⟨[v], none⟩) t

-- [impl->req~behavioral-formula-denotation~1]
-- [impl->req~behavioral-signed-normalization~1]
noncomputable def denote (P : Signal) (O : OccObservation D V) :
    OccFormula D V → Bool → OccEnv V → Nat → Prop
  | .truth, s, _, _ => polarity s True
  | .query q, s, env, _ => polarity s ((q.eval env).getD False)
  | .not a, s, env, t => a.denote P O (!s) env t
  | .and a b, s, env, t =>
      if s then a.denote P O true env t ∧ b.denote P O true env t
      else a.denote P O false env t ∨ b.denote P O false env t
  | .or a b, s, env, t =>
      if s then a.denote P O true env t ∨ b.denote P O true env t
      else a.denote P O false env t ∧ b.denote P O false env t
  | .implies a b, s, env, t =>
      if s then a.denote P O false env t ∨ b.denote P O true env t
      else a.denote P O true env t ∧ b.denote P O false env t
  | .next a, s, env, t => Lifetime.next P (a.denote P O s env) t
  | .always a, s, env, t =>
      if s then Lifetime.always P (a.denote P O true env) t
      else Lifetime.eventually P (a.denote P O false env) t
  | .letOcc x d body, s, env, t =>
      match O.rhs d env t with
      | some b => body.denote P O s (env.bind x b) t
      | none => polarity s False
  | .quantAll x d body, s, env, t =>
      match O.rhs d env t with
      | some b =>
          if s then ∀ v ∈ b.val, body.denote P O true (env.bind x ⟨[v], none⟩) t
          else ∃ v ∈ b.val, body.denote P O false (env.bind x ⟨[v], none⟩) t
      | none => polarity s False

def Satisfies (P : Signal) (O : OccObservation D V)
    (f : OccFormula D V) (s : Bool) (env : OccEnv V) (t : Nat) : Prop :=
  f.Defined P O env t ∧ f.denote P O s env t

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letOcc_next_defined_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.next body)).Defined P O env t ↔
      (OccFormula.next (.letOcc x d body)).Defined P O env t := by
  simp only [Defined, hconst env t, hconst env (t + 1), Option.some.injEq, exists_eq_left']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstant_letOcc_next_denote_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (s : Bool) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.next body)).denote P O s env t ↔
      (OccFormula.next (.letOcc x d body)).denote P O s env t := by
  simp only [denote, Lifetime.next, hconst env t, hconst env (t + 1)]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letOcc_next_satisfies_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (s : Bool) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.next body)).Satisfies P O s env t ↔
      (OccFormula.next (.letOcc x d body)).Satisfies P O s env t :=
  and_congr (frameConstant_letOcc_next_defined_iff P O x d b hconst body env t)
    (frameConstant_letOcc_next_denote_iff P O x d b hconst body s env t)

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letOcc_always_defined_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.always body)).Defined P O env t ↔
      (OccFormula.always (.letOcc x d body)).Defined P O env t := by
  have hrhs : ∀ j, O.rhs d env j = some b := hconst env
  simp only [Defined, hrhs, Option.some.injEq, exists_eq_left']

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
theorem frameConstant_letOcc_always_denote_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (s : Bool) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.always body)).denote P O s env t ↔
      (OccFormula.always (.letOcc x d body)).denote P O s env t := by
  have hrhs : ∀ j, O.rhs d env j = some b := hconst env
  cases s <;> simp only [denote, Bool.false_eq_true, ↓reduceIte, hrhs]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-signed-normalization~1]
-- [proof->req~behavioral-reference-atoms~1]
theorem frameConstant_letOcc_always_satisfies_iff (P : Signal) (O : OccObservation D V)
    (x : V) (d : D) (b : OccBinding) (hconst : FrameConstantOcc O d b)
    (body : OccFormula D V) (s : Bool) (env : OccEnv V) (t : Nat) :
    (OccFormula.letOcc x d (.always body)).Satisfies P O s env t ↔
      (OccFormula.always (.letOcc x d body)).Satisfies P O s env t :=
  and_congr (frameConstant_letOcc_always_defined_iff P O x d b hconst body env t)
    (frameConstant_letOcc_always_denote_iff P O x d b hconst body s env t)

end OccFormula

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-integer-aggregates~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Preservation law for frame-constant `let` lifting with explicit occurrence
bags (`occurrencesOf`): binding BOTH `valEnv` and `occEnv` while hygienically
shadowing any outer binding preserves:
1. Set queries (`querySet`) and multiset aggregates (`SUM_VALUES` / `PRODUCT_VALUES`)
   at `x` (and leaves every outer variable `y ≠ x` untouched),
2. Complete outer shadowing hygiene (`(env.bind x bOuter).bind x b = env.bind x b`),
3. Exact strict-D3 signed `Satisfies` equivalence for lifting across `X`
   (`letOcc x d (X body) ↔ X (letOcc x d body)`), and
4. Exact strict-D3 signed `Satisfies` equivalence for lifting across `G`
   (`letOcc x d (G body) ↔ G (letOcc x d body)`). -/
theorem frameConstant_letOcc_sound {D V : Type} [DecidableEq V]
    (P : Signal) (O : OccObservation D V) (x : V) (d : D) (b : OccBinding)
    (hconst : FrameConstantOcc O d b) (body : OccFormula D V)
    (s : Bool) (env : OccEnv V) (t : Nat) :
    ((env.bind x b).querySet x = some {z | z ∈ b.val} ∧
     (env.bind x b).querySum x =
       some (match b.occ with | some bag => bagSum bag | none => dedupSum b.val) ∧
     (env.bind x b).queryProduct x =
       some (match b.occ with | some bag => bagProduct bag | none => dedupProduct b.val)) ∧
    (∀ bOuter : OccBinding, (env.bind x bOuter).bind x b = env.bind x b) ∧
    ((OccFormula.letOcc x d (.next body)).Satisfies P O s env t ↔
      (OccFormula.next (.letOcc x d body)).Satisfies P O s env t) ∧
    ((OccFormula.letOcc x d (.always body)).Satisfies P O s env t ↔
      (OccFormula.always (.letOcc x d body)).Satisfies P O s env t) :=
  ⟨⟨env.bind_querySet_self x b, env.bind_querySum_self x b, env.bind_queryProduct_self x b⟩,
   fun bOuter => env.bind_shadow_eq x bOuter b,
   OccFormula.frameConstant_letOcc_next_satisfies_iff P O x d b hconst body s env t,
   OccFormula.frameConstant_letOcc_always_satisfies_iff P O x d b hconst body s env t⟩

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-integer-aggregates~1]
/-- Dropped-occurrences counterexample (`let s = (1 ++ 1)`):
preserving `occurrencesOf` gives `bagSum [1, 1] = 2`, whereas dropping
`occurrencesOf` falls back to deduplicated `dedupBag [1, 1] = [1]` and yields
`1 ≠ 2`, even though both bindings agree on set membership (`1 ∈ s`). -/
theorem let_dropped_occurrences_sum_boundary {V : Type} [DecidableEq V]
    (env : OccEnv V) (x : V) :
    let b : OccBinding := ⟨dedupBag [1, 1], some [1, 1]⟩
    bagSum [1, 1] = 2 ∧
    dedupBag [1, 1] = [1] ∧
    dedupSum [1, 1] = 1 ∧
    (env.bind x b).queryMem x 1 = some true ∧
    (env.bindDropOcc x b).queryMem x 1 = some true ∧
    (env.bind x b).querySum x = some 2 ∧
    (env.bindDropOcc x b).querySum x = some 1 ∧
    (env.bind x b).querySum x ≠ (env.bindDropOcc x b).querySum x := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OccEnv.queryMem, OccEnv.bind, dedupBag]
  · simp [OccEnv.queryMem, OccEnv.bindDropOcc, dedupBag]
  · simp [OccEnv.querySum, OccEnv.bind, bagSum]
  · simp [OccEnv.querySum, OccEnv.bindDropOcc, dedupSum, dedupBag, bagSum]
  · simp [OccEnv.querySum, OccEnv.bind, OccEnv.bindDropOcc, dedupSum, dedupBag, bagSum]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-integer-aggregates~1]
/-- Dropped-occurrences counterexample for `PRODUCT_VALUES` (`let s = (2 ++ 2)`):
preserving `occurrencesOf` gives `bagProduct [2, 2] = 4`, whereas dropping
`occurrencesOf` falls back to deduplicated `[2]` and yields `2 ≠ 4`. -/
theorem let_dropped_occurrences_product_boundary {V : Type} [DecidableEq V]
    (env : OccEnv V) (x : V) :
    let b : OccBinding := ⟨dedupBag [2, 2], some [2, 2]⟩
    bagProduct [2, 2] = 4 ∧
    dedupProduct [2, 2] = 2 ∧
    (env.bind x b).queryProduct x = some 4 ∧
    (env.bindDropOcc x b).queryProduct x = some 2 ∧
    (env.bind x b).queryProduct x ≠ (env.bindDropOcc x b).queryProduct x := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · simp [OccEnv.queryProduct, OccEnv.bind, bagProduct]
  · simp [OccEnv.queryProduct, OccEnv.bindDropOcc, dedupProduct, dedupBag, bagProduct]
  · simp [OccEnv.queryProduct, OccEnv.bind, OccEnv.bindDropOcc, dedupProduct, dedupBag, bagProduct]

-- [proof->req~behavioral-environments~1]
-- [proof->req~behavioral-integer-aggregates~1]
/-- Leaked-shadowing counterexample: under outer `let s = (1 ++ 1)`
(`occ = some [1, 1]`) shadowed by inner `let s = 5` or `all s : {5}`
(`val = [5], occ = none`), failing to clear outer `occurrencesOf("s")` leaves
`occEnv x = some [1, 1]` and evaluates `sum s` to `2 ≠ 5` even while set
membership sees `{5}`, whereas hygienic shadowing clears `occEnv x` and yields
`sum s = 5`. -/
theorem let_shadow_leaked_occurrences_boundary {V : Type} [DecidableEq V]
    (env : OccEnv V) (x : V) :
    let bOuter : OccBinding := ⟨dedupBag [1, 1], some [1, 1]⟩
    let bInner : OccBinding := ⟨[5], none⟩
    let envGood := (env.bind x bOuter).bind x bInner
    let envLeak := (env.bind x bOuter).bindLeakOcc x [5]
    envGood.occEnv x = none ∧
    envGood.queryMem x 5 = some true ∧
    envGood.querySum x = some 5 ∧
    envGood.queryProduct x = some 5 ∧
    envLeak.valEnv x = some [5] ∧
    envLeak.occEnv x = some [1, 1] ∧
    envLeak.queryMem x 5 = some true ∧
    envLeak.querySum x = some 2 ∧
    envLeak.querySum x ≠ some 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OccEnv.bind]
  · simp [OccEnv.queryMem, OccEnv.bind]
  · simp [OccEnv.querySum, OccEnv.bind, dedupSum, dedupBag, bagSum]
  · simp [OccEnv.queryProduct, OccEnv.bind, dedupProduct, dedupBag, bagProduct]
  · simp [OccEnv.bindLeakOcc]
  · simp [OccEnv.bindLeakOcc, OccEnv.bind]
  · simp [OccEnv.queryMem, OccEnv.bindLeakOcc]
  · simp [OccEnv.querySum, OccEnv.bindLeakOcc, OccEnv.bind, bagSum]
  · simp [OccEnv.querySum, OccEnv.bindLeakOcc, OccEnv.bind, bagSum]

end Clafer.Behavioral
