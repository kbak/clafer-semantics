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
/-- For `IsClassicalPast` conditions (no `initially`), positive `ite c a b`
equals `(c⁺ ∧ a⁺) ∨ (c⁻ ∧ b⁺)` AND equals `(c⁺ → a⁺) ∧ (c⁻ → b⁺)`. -/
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

end Formula
end Clafer.Behavioral
