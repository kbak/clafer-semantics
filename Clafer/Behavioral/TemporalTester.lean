module

public import Clafer.Behavioral.TransitionSystem
public import Clafer.Behavioral.TraceSystem
public import Clafer.Behavioral.Composition
public import Clafer.Behavioral.Past

/-!
# Compositional temporal testers, safety duality, and k-induction soundness

Formalizes the SMV / Pnueli–Zaks (TR2006-881) compositional temporal-tester
construction over Clafer's infinite-trace `Core` semantics:

1. **Signal-level 1-step temporal testers** (`Tester`) for every `Core` temporal
   operator (`previous`, `since`, `next`, `always`, `weakUntil`, `eventually`,
   `strongUntil`), with exactness proofs under Büchi fairness (`InfOften`) and
   greatest-fixpoint soundness for safety operators without fairness.
2. **Exact past-future safety duality** (`SafetyDuality`), including T2
   parent-lifetime bounds (`Lifetime.next`, `Lifetime.always`,
   `Lifetime.weakUntil`) and strict definedness (`Formula.Defined`).
3. **Compositional `CoreTester` compiler** (`compileCore`, `compileModelSystem`):
   compiles every `Core` constructor (including `not`, `quant` (`all`/`some`/
   `no`/`one`/`lone`) and `letSet`) into a 1-step transition system with Büchi
   fairness. Proves:
   - Universal canonical lifting (`compileCore_canonical`): keeping all 1-step
     tester equations while dropping Büchi fairness is **always** a sound
     over-approximation for arbitrary `Core` formulas (including through `one`,
     `lone` and `not`), directly deriving `SoundAbstraction`.
   - Exactness with fairness (`compileCore_exact_fair`) for all `Core` formulas.
   - Exactness without fairness for `IsFairnessFree` formulas (`fair = ∅`) and
     soundness without fairness for `IsPositiveSafety` formulas, directly
     deriving `ExactAbstraction` for positive-safety models.
   - Positive-monotone boundary for syntactic liveness relaxation
     (`F ↦ truth`, `U ↦ W`), which is sound only under `IsPositiveMonotone`
     (unlike dropping fairness on 1-step testers).
4. **Deterministic past & safety assertion compiler** (`compilePastDet`,
   `SafetySpec`, `compileSafetySpec`) deriving `SoundAssertionMonitor` and
   refutation soundness automatically via `SafetyDuality` and `extendDet`.
5. **End-to-end Clafer verification theorems**: compiled assertion proofs,
   split `Defined`/`Truth` checks, certified counterexamples, and bounded-prefix
   scenario impossibility (`NoInitPath`).
-/

@[expose] public section
namespace Clafer.Behavioral.TemporalTester

open Clafer.Behavioral
open Clafer.Behavioral.TransitionSystem
open Clafer.Behavioral.TraceSystem

universe u v w

/-! ## 1. Signal-level 1-step temporal testers -/

namespace Tester

-- [impl->req~behavioral-k-induction~1]
def Previous (a v : Signal) : Prop :=
  ¬ v 0 ∧ ∀ t, v (t + 1) ↔ a t

def Since (a b v : Signal) : Prop :=
  (v 0 ↔ b 0) ∧ ∀ t, v (t + 1) ↔ b (t + 1) ∨ (a (t + 1) ∧ v t)

def Next (a v : Signal) : Prop :=
  ∀ t, v t ↔ a (t + 1)

def Always (a v : Signal) : Prop :=
  ∀ t, v t ↔ a t ∧ v (t + 1)

def WeakUntil (a b v : Signal) : Prop :=
  ∀ t, v t ↔ b t ∨ (a t ∧ v (t + 1))

def Eventually (a v : Signal) : Prop :=
  ∀ t, v t ↔ a t ∨ v (t + 1)

def StrongUntil (a b v : Signal) : Prop :=
  ∀ t, v t ↔ b t ∨ (a t ∧ v (t + 1))

/-- Büchi fairness condition `GF p`: `p` holds infinitely often. -/
def InfOften (p : Signal) : Prop :=
  ∀ t, ∃ j, t ≤ j ∧ p j

-- [proof->req~behavioral-k-induction~1]
theorem previous_iff {a v : Signal} (h : Previous a v) (t : Nat) :
    v t ↔ Temporal.previous a t := by
  cases t with
  | zero => exact ⟨fun hv => (h.1 hv).elim, False.elim⟩
  | succ t => exact h.2 t

theorem previous_canonical (a : Signal) : Previous a (Temporal.previous a) :=
  ⟨id, fun _ => Iff.rfl⟩

theorem since_iff {a b v : Signal} (h : Since a b v) (t : Nat) :
    v t ↔ Temporal.since a b t := by
  induction t with
  | zero => exact h.1.trans (Temporal.since_zero a b).symm
  | succ t ih =>
    rw [h.2 t, Temporal.since_succ, ih]

theorem since_canonical (a b : Signal) : Since a b (Temporal.since a b) :=
  ⟨Temporal.since_zero a b, Temporal.since_succ a b⟩

theorem next_iff {a v : Signal} (h : Next a v) (t : Nat) :
    v t ↔ Temporal.next a t := h t

theorem next_canonical (a : Signal) : Next a (Temporal.next a) :=
  fun _ => Iff.rfl

theorem always_sound {a v : Signal} (h : Always a v) (t : Nat) (hv : v t) :
    Temporal.always a t := by
  intro j hj
  have hshift : ∀ d, v (t + d) ∧ a (t + d) := by
    intro d
    induction d with
    | zero =>
      have h0 := (h t).mp hv
      exact ⟨hv, h0.1⟩
    | succ d ih =>
      have hnext : v (t + d + 1) := ((h (t + d)).mp ih.1).2
      exact ⟨hnext, ((h (t + d + 1)).mp hnext).1⟩
  have heq : t + (j - t) = j := by omega
  simpa [heq] using (hshift (j - t)).2

theorem always_canonical (a : Signal) : Always a (Temporal.always a) := by
  intro t
  constructor
  · intro h
    exact ⟨h t le_rfl, fun j hj => h j (Nat.le_of_succ_le hj)⟩
  · rintro ⟨ht, hnext⟩ j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact ht
    · exact hnext j hlt

theorem always_canonical_fair (a : Signal) :
    InfOften (fun j => Temporal.always a j ∨ ¬ a j) := by
  classical
  intro t
  by_cases h : Temporal.always a t
  · exact ⟨t, le_rfl, Or.inl h⟩
  · simp only [Temporal.always, not_forall] at h
    obtain ⟨j, hj, hna⟩ := h
    exact ⟨j, hj, Or.inr hna⟩

/-- With Büchi fairness `GF (v ∨ ¬ a)`, an `Always` tester is exact (`↔`). -/
theorem always_iff_fair {a v : Signal} (h : Always a v)
    (hfair : InfOften (fun j => v j ∨ ¬ a j)) (t : Nat) :
    v t ↔ Temporal.always a t := by
  classical
  constructor
  · exact always_sound h t
  · intro halw
    by_contra hnv
    have hnv_all : ∀ d, ¬ v (t + d) := by
      intro d
      induction d with
      | zero => simpa using hnv
      | succ d ih =>
        intro hvnext
        exact ih ((h (t + d)).mpr ⟨halw (t + d) (by omega), hvnext⟩)
    obtain ⟨j, hj, hfj⟩ := hfair t
    rcases hfj with hvj | hnaj
    · have heq : t + (j - t) = j := by omega
      have hjt := hnv_all (j - t)
      rw [heq] at hjt
      exact hjt hvj
    · exact hnaj (halw j hj)

theorem weakUntil_sound {a b v : Signal} (h : WeakUntil a b v) (t : Nat) (hv : v t) :
    Temporal.weakUntil a b t := by
  classical
  by_cases hb : ∃ j, t ≤ j ∧ b j
  · let j := Nat.find hb
    have hj : t ≤ j ∧ b j := Nat.find_spec hb
    have hnb : ∀ k, t ≤ k → k < j → ¬ b k := fun k hk hkj hbk =>
      Nat.find_min hb hkj ⟨hk, hbk⟩
    have hstep : ∀ d, t + d < j → v (t + d) ∧ a (t + d) := by
      intro d
      induction d with
      | zero =>
        intro hlt
        have h0 := (h t).mp hv
        have ha : a t ∧ v (t + 1) := h0.resolve_left (hnb t le_rfl hlt)
        exact ⟨hv, ha.1⟩
      | succ d ih =>
        intro hlt
        have hprev := ih (by omega)
        have hvd := (h (t + d)).mp hprev.1
        have hnext : v (t + d + 1) := (hvd.resolve_left (hnb (t + d) (by omega) (by omega))).2
        have hcur := ((h (t + d + 1)).mp hnext).resolve_left (hnb (t + d + 1) (by omega) hlt)
        exact ⟨hnext, hcur.1⟩
    refine Or.inr ⟨j, hj.1, hj.2, fun k hk hkj => ?_⟩
    have heq : t + (k - t) = k := by omega
    simpa [heq] using (hstep (k - t) (by omega)).2
  · have hnb : ∀ j, t ≤ j → ¬ b j := fun j hj hbj => hb ⟨j, hj, hbj⟩
    have hstep : ∀ d, v (t + d) ∧ a (t + d) := by
      intro d
      induction d with
      | zero =>
        have ha := ((h t).mp hv).resolve_left (hnb t le_rfl)
        exact ⟨hv, ha.1⟩
      | succ d ih =>
        have hnext : v (t + d + 1) := (((h (t + d)).mp ih.1).resolve_left (hnb (t + d) (by omega))).2
        have hcur := ((h (t + d + 1)).mp hnext).resolve_left (hnb (t + d + 1) (by omega))
        exact ⟨hnext, hcur.1⟩
    refine Or.inl (fun j hj => ?_)
    have heq : t + (j - t) = j := by omega
    simpa [heq] using (hstep (j - t)).2

theorem weakUntil_canonical (a b : Signal) : WeakUntil a b (Temporal.weakUntil a b) := by
  intro t
  constructor
  · rintro (halw | ⟨j, hj, hbj, hprev⟩)
    · exact Or.inr ⟨halw t le_rfl, Or.inl (fun j hj => halw j (Nat.le_of_succ_le hj))⟩
    · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl hbj
      · exact Or.inr ⟨hprev t le_rfl hlt,
          Or.inr ⟨j, hlt, hbj, fun k hk hkj => hprev k (Nat.le_of_succ_le hk) hkj⟩⟩
  · rintro (hbt | ⟨hat, halw | ⟨j, hj, hbj, hprev⟩⟩)
    · exact Or.inr ⟨t, le_rfl, hbt, by intros; omega⟩
    · refine Or.inl (fun j hj => ?_)
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hat
      · exact halw j hlt
    · refine Or.inr ⟨j, Nat.le_of_succ_le hj, hbj, fun k hk hkj => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hat
      · exact hprev k hlt hkj

theorem weakUntil_canonical_fair (a b : Signal) :
    InfOften (fun j => Temporal.weakUntil a b j ∨ ¬ a j) := by
  classical
  intro t
  by_cases h : Temporal.always a t
  · exact ⟨t, le_rfl, Or.inl (Or.inl h)⟩
  · simp only [Temporal.always, not_forall] at h
    obtain ⟨j, hj, hna⟩ := h
    exact ⟨j, hj, Or.inr hna⟩

/-- With Büchi fairness `GF (v ∨ ¬ a)`, a `WeakUntil` tester is exact (`↔`). -/
theorem weakUntil_iff_fair {a b v : Signal} (h : WeakUntil a b v)
    (hfair : InfOften (fun j => v j ∨ ¬ a j)) (t : Nat) :
    v t ↔ Temporal.weakUntil a b t := by
  classical
  constructor
  · exact weakUntil_sound h t
  · rintro (halw | ⟨j, hj, hbj, hprev⟩)
    · by_contra hnv
      have hnv_all : ∀ d, ¬ v (t + d) := by
        intro d
        induction d with
        | zero => simpa using hnv
        | succ d ih =>
          intro hvnext
          exact ih ((h (t + d)).mpr (Or.inr ⟨halw (t + d) (by omega), hvnext⟩))
      obtain ⟨j, hj, hfj⟩ := hfair t
      rcases hfj with hvj | hnaj
      · have heq : t + (j - t) = j := by omega
        have hjt := hnv_all (j - t)
        rw [heq] at hjt
        exact hjt hvj
      · exact hnaj (halw j hj)
    · have hback : ∀ d, d ≤ j - t → v (j - d) := by
        intro d
        induction d with
        | zero =>
          intro _
          simpa using (h j).mpr (Or.inl hbj)
        | succ d ih =>
          intro hd
          have hlt : j - (d + 1) < j := by omega
          have hle : t ≤ j - (d + 1) := by omega
          have hsucc : j - (d + 1) + 1 = j - d := by omega
          have ha : a (j - (d + 1)) := hprev (j - (d + 1)) hle hlt
          have hvnext : v (j - (d + 1) + 1) := hsucc ▸ ih (by omega)
          exact (h (j - (d + 1))).mpr (Or.inr ⟨ha, hvnext⟩)
      have heq : j - (j - t) = t := by omega
      simpa [heq] using hback (j - t) le_rfl

theorem eventually_canonical (a : Signal) : Eventually a (Temporal.eventually a) := by
  intro t
  constructor
  · rintro ⟨j, hj, haj⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inl haj
    · exact Or.inr ⟨j, hlt, haj⟩
  · rintro (hat | ⟨j, hj, haj⟩)
    · exact ⟨t, le_rfl, hat⟩
    · exact ⟨j, Nat.le_of_succ_le hj, haj⟩

theorem eventually_canonical_fair (a : Signal) :
    InfOften (fun j => ¬ Temporal.eventually a j ∨ a j) := by
  classical
  intro t
  by_cases h : Temporal.eventually a t
  · obtain ⟨j, hj, haj⟩ := h
    exact ⟨j, hj, Or.inr haj⟩
  · exact ⟨t, le_rfl, Or.inl h⟩

theorem strongUntil_canonical (a b : Signal) : StrongUntil a b (Temporal.strongUntil a b) := by
  intro t
  constructor
  · rintro ⟨j, hj, hbj, hprev⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inl hbj
    · exact Or.inr ⟨hprev t le_rfl hlt, j, hlt, hbj,
        fun k hk hkj => hprev k (Nat.le_of_succ_le hk) hkj⟩
  · rintro (hbt | ⟨hat, j, hj, hbj, hprev⟩)
    · exact ⟨t, le_rfl, hbt, by intros; omega⟩
    · refine ⟨j, Nat.le_of_succ_le hj, hbj, fun k hk hkj => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hat
      · exact hprev k hlt hkj

theorem strongUntil_canonical_fair (a b : Signal) :
    InfOften (fun j => ¬ Temporal.strongUntil a b j ∨ b j) := by
  classical
  intro t
  by_cases h : Temporal.strongUntil a b t
  · obtain ⟨j, hj, hbj, _⟩ := h
    exact ⟨j, hj, Or.inr hbj⟩
  · exact ⟨t, le_rfl, Or.inl h⟩

/-- Dropping Büchi fairness on a `StrongUntil` tester implies `WeakUntil` when
its tester variable is asserted positively. -/
theorem strongUntil_relax_sound {a b v : Signal} (h : StrongUntil a b v)
    (t : Nat) (hv : v t) : Temporal.weakUntil a b t :=
  weakUntil_sound h t hv

/-- With Büchi fairness `GF (¬ v ∨ b)`, a `StrongUntil` tester is exact (`↔`). -/
theorem strongUntil_iff_fair {a b v : Signal} (h : StrongUntil a b v)
    (hfair : InfOften (fun j => ¬ v j ∨ b j)) (t : Nat) :
    v t ↔ Temporal.strongUntil a b t := by
  classical
  constructor
  · intro hv
    have hw := weakUntil_sound h t hv
    rcases hw with halw | hsu
    · obtain ⟨j, hj, hfairj⟩ := hfair t
      by_cases hex : ∃ m, t ≤ m ∧ b m
      · let m := Nat.find hex
        have hm := Nat.find_spec hex
        exact ⟨m, hm.1, hm.2, fun k hk _ => halw k hk⟩
      · exfalso
        have hnb : ∀ m, t ≤ m → ¬ b m := fun m hm hbm => hex ⟨m, hm, hbm⟩
        have hvall : ∀ d, v (t + d) := by
          intro d
          induction d with
          | zero => exact hv
          | succ d ih =>
            exact (((h (t + d)).mp ih).resolve_left (hnb (t + d) (by omega))).2
        have hvj : v j := by
          have heq : t + (j - t) = j := by omega
          simpa [heq] using hvall (j - t)
        rcases hfairj with hnv | hbj
        · exact hnv hvj
        · exact hnb j hj hbj
    · exact hsu
  · rintro ⟨j, hj, hbj, hprev⟩
    have hback : ∀ d, d ≤ j - t → v (j - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using (h j).mpr (Or.inl hbj)
      | succ d ih =>
        intro hd
        have hlt : j - (d + 1) < j := by omega
        have hle : t ≤ j - (d + 1) := by omega
        have hsucc : j - (d + 1) + 1 = j - d := by omega
        have ha : a (j - (d + 1)) := hprev (j - (d + 1)) hle hlt
        have hvnext : v (j - (d + 1) + 1) := hsucc ▸ ih (by omega)
        exact (h (j - (d + 1))).mpr (Or.inr ⟨ha, hvnext⟩)
    have heq : j - (j - t) = t := by omega
    simpa [heq] using hback (j - t) le_rfl

/-- With Büchi fairness `GF (¬ v ∨ a)`, an `Eventually` tester is exact (`↔`). -/
theorem eventually_iff_fair {a v : Signal} (h : Eventually a v)
    (hfair : InfOften (fun j => ¬ v j ∨ a j)) (t : Nat) :
    v t ↔ Temporal.eventually a t := by
  have hsu : StrongUntil (fun _ => True) a v := fun k => by
    simp [h k]
  have heq := strongUntil_iff_fair hsu hfair t
  simpa [Temporal.strongUntil, Temporal.eventually] using heq

/-- Birth and end atoms reduce directly to 1-step `Previous` and `Next`. -/
theorem starts_iff_previous {C : Type} {U : Type u} (τ : Trace C U) (x : U) (t : Nat) :
    τ.Starts t x ↔ x ∈ τ.live t ∧ ¬ Temporal.previous (fun j => x ∈ τ.live j) t := by
  cases t <;> simp [Trace.Starts, Temporal.previous]

theorem ends_iff_next {C : Type} {U : Type u} (τ : Trace C U) (x : U) (t : Nat) :
    τ.Ends t x ↔ x ∈ τ.live t ∧ ¬ Temporal.next (fun j => x ∈ τ.live j) t := Iff.rfl

end Tester

/-! ## 2. Exact past-future safety duality for assertions -/

namespace SafetyDuality

-- [proof->req~behavioral-k-induction~1]
theorem forall_next_iff_previous (g a : Signal) :
    (∀ t, g t → Temporal.next a t) ↔ (∀ t, Temporal.previous g t → a t) := by
  constructor
  · intro h t hg
    cases t with
    | zero => exact hg.elim
    | succ t => exact h t hg
  · intro h t hg
    exact h (t + 1) hg

theorem forall_lifetime_next_iff (g P a : Signal) :
    (∀ t, g t → Lifetime.next P a t) ↔ (∀ t, Temporal.previous g t ∧ P t → a t) := by
  constructor
  · rintro h t ⟨hg, hp⟩
    cases t with
    | zero => exact hg.elim
    | succ t => exact h t hg hp
  · intro h t hg hp
    exact h (t + 1) ⟨hg, hp⟩

theorem forall_always_iff_once (g a : Signal) :
    (∀ t, g t → Temporal.always a t) ↔ (∀ t, Temporal.once g t → a t) := by
  constructor
  · rintro h t ⟨j, hj, hgj⟩
    exact h j hgj t hj
  · intro h t hgt j hj
    exact h j ⟨t, hj, hgt⟩

/-- Exact T2 duality: parent-bounded `always` under guard `g` is equivalent to
parent-bounded `once` (computable by a single deterministic `since` latch). -/
theorem forall_lifetime_always_iff (g P a : Signal) :
    (∀ t, g t → Lifetime.always P a t) ↔ (∀ t, Lifetime.once P g t → a t) := by
  constructor
  · rintro h t ⟨j, hj, hth, hgj⟩
    exact h j hgj t hj hth
  · intro h t hgt j hj hth
    exact h j ⟨t, hj, hth, hgt⟩

theorem forall_weakUntil_iff_since (g a b : Signal) :
    (∀ t, g t → Temporal.weakUntil a b t) ↔
      (∀ t, Temporal.since (fun j => ¬ b j) (fun j => g j ∧ ¬ b j) t → a t) := by
  classical
  constructor
  · rintro h t ⟨s, hst, ⟨hgs, hnbs⟩, hnb⟩
    have hnb_all : ∀ k, s ≤ k → k ≤ t → ¬ b k := fun k hsk hkt => by
      rcases Nat.eq_or_lt_of_le hsk with rfl | hlt
      · exact hnbs
      · exact hnb k hlt hkt
    rcases h s hgs with halw | ⟨j, hsj, hbj, hprev⟩
    · exact halw t hst
    · have htj : t < j := by
        by_contra hle
        exact hnb_all j hsj (Nat.le_of_not_gt hle) hbj
      exact hprev t hst htj
  · intro h t hgt
    by_cases hex : ∃ j, t ≤ j ∧ b j
    · let j := Nat.find hex
      have hj := Nat.find_spec hex
      have hnb : ∀ k, t ≤ k → k < j → ¬ b k := fun k hk hkj hbk =>
        Nat.find_min hex hkj ⟨hk, hbk⟩
      refine Or.inr ⟨j, hj.1, hj.2, fun k hk hkj => h k ?_⟩
      exact ⟨t, hk, ⟨hgt, hnb t le_rfl (lt_of_le_of_lt hk hkj)⟩,
        fun m htm hmk => hnb m (Nat.le_of_lt htm) (lt_of_le_of_lt hmk hkj)⟩
    · have hnb : ∀ j, t ≤ j → ¬ b j := fun j hj hbj => hex ⟨j, hj, hbj⟩
      refine Or.inl (fun j hj => h j ?_)
      exact ⟨t, hj, ⟨hgt, hnb t le_rfl⟩, fun m htm _ => hnb m (Nat.le_of_lt htm)⟩

/-- Exact T2 duality for parent-bounded `weakUntil`: compiles to one deterministic
`Temporal.since` latch that resets on either `b` or parent absence `¬ P`. -/
theorem forall_lifetime_weakUntil_iff (g P a b : Signal) :
    (∀ t, g t → Lifetime.weakUntil P a b t) ↔
      (∀ t, Temporal.since (fun j => P j ∧ ¬ b j) (fun j => g j ∧ P j ∧ ¬ b j) t → a t) := by
  classical
  constructor
  · rintro h t ⟨s, hst, ⟨hgs, hPs, hnbs⟩, hmid⟩
    have hall : ∀ k, s ≤ k → k ≤ t → P k ∧ ¬ b k := fun k hsk hkt => by
      rcases Nat.eq_or_lt_of_le hsk with rfl | hlt
      · exact ⟨hPs, hnbs⟩
      · exact hmid k hlt hkt
    rcases h s hgs with halw | ⟨j, hsj, hstop, hprev⟩
    · exact halw t hst (fun k hsk hkt => (hall k hsk hkt).1)
    · have htj : t < j := by
        by_contra hle
        have hj := hall j hsj (Nat.le_of_not_gt hle)
        rcases hstop with hnp | hbj
        · exact hnp hj.1
        · exact hj.2 hbj
      exact (hprev t hst htj).2
  · intro h t hgt
    by_cases hex : ∃ j, t ≤ j ∧ ¬ (P j ∧ ¬ b j)
    · let j := Nat.find hex
      have hj := Nat.find_spec hex
      have hmid : ∀ k, t ≤ k → k < j → P k ∧ ¬ b k := fun k hk hkj => by
        by_contra hbad
        exact Nat.find_min hex hkj ⟨hk, hbad⟩
      have hstop : ¬ P j ∨ b j := by
        by_cases hp : P j
        · exact Or.inr (by by_contra hnb; exact hj.2 ⟨hp, hnb⟩)
        · exact Or.inl hp
      refine Or.inr ⟨j, hj.1, hstop, fun k hk hkj => ?_⟩
      refine ⟨(hmid k hk hkj).1, h k ?_⟩
      exact ⟨t, hk, ⟨hgt, hmid t le_rfl (lt_of_le_of_lt hk hkj)⟩,
        fun m htm hmk => hmid m (Nat.le_of_lt htm) (lt_of_le_of_lt hmk hkj)⟩
    · have hall : ∀ j, t ≤ j → P j ∧ ¬ b j := fun j hj => by
        by_contra hbad
        exact hex ⟨j, hj, hbad⟩
      refine Or.inl (fun j hj _ => h j ?_)
      exact ⟨t, hj, ⟨hgt, hall t le_rfl⟩, fun m htm _ => hall m (Nat.le_of_lt htm)⟩

theorem forall_finally_iff (alive g a : Signal) :
    (∀ t, g t → (alive t ∧ ¬ alive (t + 1) → a t)) ↔
      (∀ t, Temporal.previous (fun j => g j ∧ alive j) t ∧ ¬ alive t → Temporal.previous a t) := by
  constructor
  · rintro h t ⟨hprev, hna⟩
    cases t with
    | zero => exact hprev.elim
    | succ t => exact h t hprev.1 ⟨hprev.2, hna⟩
  · intro h t hgt ⟨hal, hna⟩
    exact h (t + 1) ⟨⟨hgt, hal⟩, hna⟩

/-- Strict definedness of `F a` or `G a` under guard `g` reduces by exact T2
duality to a deterministic past invariant (even when `F a` itself is liveness). -/
theorem forall_defined_eventually_iff {A D : Nat → Type} {C : Type} {U : Type u}
    (τ : Trace C U) (O : PartialObservation A D U) (g : Signal) {n : Nat}
    (a : Formula A D n) (ρ : Environment U n) :
    (∀ t, g t → (Formula.eventually a).Defined τ O ρ t) ↔
      (∀ t, Lifetime.once (τ.ParentPresent ρ.this) g t → a.Defined τ O ρ t) :=
  forall_lifetime_always_iff g (τ.ParentPresent ρ.this) (a.Defined τ O ρ)

theorem forall_defined_strongUntil_iff {A D : Nat → Type} {C : Type} {U : Type u}
    (τ : Trace C U) (O : PartialObservation A D U) (g : Signal) {n : Nat}
    (a b : Formula A D n) (ρ : Environment U n) :
    (∀ t, g t → (Formula.strongUntil a b).Defined τ O ρ t) ↔
      (∀ t, Lifetime.once (τ.ParentPresent ρ.this) g t →
        a.Defined τ O ρ t ∧ b.Defined τ O ρ t) :=
  forall_lifetime_always_iff g (τ.ParentPresent ρ.this)
    (fun j => a.Defined τ O ρ j ∧ b.Defined τ O ρ j)

end SafetyDuality

/-! ## 3. Compositional Pnueli–Zaks temporal tester for `Core` -/

-- [impl->req~behavioral-k-induction~1]
/-- Universe-polymorphic boxed proposition for auxiliary Boolean tester latches. -/
abbrev PropBox := ULift.{u, 0} Prop

def PropBox.mk (p : Prop) : PropBox.{u} := ULift.up p
def PropBox.val (b : PropBox.{u}) : Prop := b.down

/-- A compositional 1-step temporal tester observing states in `S` with auxiliary
tester state `Aux`, 1-step initial/transition constraints, instantaneous output
predicate `out`, and Büchi fairness conditions `fair`. -/
structure CoreTester (S : Type u) where
  Aux : Type u
  init : S → Aux → Prop
  trans : S → Aux → S → Aux → Prop
  out : S → Aux → Prop
  fair : Set (S → Aux → Prop)

namespace CoreTester
variable {S : Type u}

/-- Unfair 1-step execution of a tester over a state sequence `σ` (fairness dropped). -/
def IsRun (T : CoreTester S) (σ : Nat → S) (q : Nat → T.Aux) : Prop :=
  T.init (σ 0) (q 0) ∧ ∀ t, T.trans (σ t) (q t) (σ (t + 1)) (q (t + 1))

/-- Fair execution of a tester over `σ` (all Büchi fairness obligations met). -/
def IsFairRun (T : CoreTester S) (σ : Nat → S) (q : Nat → T.Aux) : Prop :=
  T.IsRun σ q ∧ ∀ f ∈ T.fair, Tester.InfOften (fun t => f (σ t) (q t))

def ofPred (p : S → Prop) : CoreTester S where
  Aux := PUnit
  init _ _ := True
  trans _ _ _ _ := True
  out s _ := p s
  fair := ∅

def not (T : CoreTester S) : CoreTester S where
  Aux := T.Aux
  init := T.init
  trans := T.trans
  out s q := ¬ T.out s q
  fair := T.fair

def and (T₁ T₂ : CoreTester S) : CoreTester S where
  Aux := T₁.Aux × T₂.Aux
  init s q := T₁.init s q.1 ∧ T₂.init s q.2
  trans s q s' q' := T₁.trans s q.1 s' q'.1 ∧ T₂.trans s q.2 s' q'.2
  out s q := T₁.out s q.1 ∧ T₂.out s q.2
  fair := (fun f => fun s q => f s q.1) '' T₁.fair ∪
    (fun f => fun s q => f s q.2) '' T₂.fair

def or (T₁ T₂ : CoreTester S) : CoreTester S where
  Aux := T₁.Aux × T₂.Aux
  init s q := T₁.init s q.1 ∧ T₂.init s q.2
  trans s q s' q' := T₁.trans s q.1 s' q'.1 ∧ T₂.trans s q.2 s' q'.2
  out s q := T₁.out s q.1 ∨ T₂.out s q.2
  fair := (fun f => fun s q => f s q.1) '' T₁.fair ∪
    (fun f => fun s q => f s q.2) '' T₂.fair

def previous (T : CoreTester S) : CoreTester S where
  Aux := T.Aux × PropBox.{u}
  init s q := T.init s q.1 ∧ ¬ q.2.val
  trans s q s' q' := T.trans s q.1 s' q'.1 ∧ (q'.2.val ↔ T.out s q.1)
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1) '' T.fair

def since (T₁ T₂ : CoreTester S) : CoreTester S where
  Aux := (T₁.Aux × T₂.Aux) × PropBox.{u}
  init s q := T₁.init s q.1.1 ∧ T₂.init s q.1.2 ∧ (q.2.val ↔ T₂.out s q.1.2)
  trans s q s' q' := T₁.trans s q.1.1 s' q'.1.1 ∧ T₂.trans s q.1.2 s' q'.1.2 ∧
    (q'.2.val ↔ T₂.out s' q'.1.2 ∨ (T₁.out s' q'.1.1 ∧ q.2.val))
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1.1) '' T₁.fair ∪
    (fun f => fun s q => f s q.1.2) '' T₂.fair

def next (T : CoreTester S) : CoreTester S where
  Aux := T.Aux × PropBox.{u}
  init s q := T.init s q.1
  trans s q s' q' := T.trans s q.1 s' q'.1 ∧ (q.2.val ↔ T.out s' q'.1)
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1) '' T.fair

def always (T : CoreTester S) : CoreTester S where
  Aux := T.Aux × PropBox.{u}
  init s q := T.init s q.1
  trans s q s' q' := T.trans s q.1 s' q'.1 ∧ (q.2.val ↔ T.out s q.1 ∧ q'.2.val)
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1) '' T.fair ∪
    {fun s q => q.2.val ∨ ¬ T.out s q.1}

def weakUntil (T₁ T₂ : CoreTester S) : CoreTester S where
  Aux := (T₁.Aux × T₂.Aux) × PropBox.{u}
  init s q := T₁.init s q.1.1 ∧ T₂.init s q.1.2
  trans s q s' q' := T₁.trans s q.1.1 s' q'.1.1 ∧ T₂.trans s q.1.2 s' q'.1.2 ∧
    (q.2.val ↔ T₂.out s q.1.2 ∨ (T₁.out s q.1.1 ∧ q'.2.val))
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1.1) '' T₁.fair ∪
    (fun f => fun s q => f s q.1.2) '' T₂.fair ∪
    {fun s q => q.2.val ∨ ¬ T₁.out s q.1.1}

def eventually (T : CoreTester S) : CoreTester S where
  Aux := T.Aux × PropBox.{u}
  init s q := T.init s q.1
  trans s q s' q' := T.trans s q.1 s' q'.1 ∧ (q.2.val ↔ T.out s q.1 ∨ q'.2.val)
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1) '' T.fair ∪
    {fun s q => ¬ q.2.val ∨ T.out s q.1}

def strongUntil (T₁ T₂ : CoreTester S) : CoreTester S where
  Aux := (T₁.Aux × T₂.Aux) × PropBox.{u}
  init s q := T₁.init s q.1.1 ∧ T₂.init s q.1.2
  trans s q s' q' := T₁.trans s q.1.1 s' q'.1.1 ∧ T₂.trans s q.1.2 s' q'.1.2 ∧
    (q.2.val ↔ T₂.out s q.1.2 ∨ (T₁.out s q.1.1 ∧ q'.2.val))
  out _ q := q.2.val
  fair := (fun f => fun s q => f s q.1.1) '' T₁.fair ∪
    (fun f => fun s q => f s q.1.2) '' T₂.fair ∪
    {fun s q => ¬ q.2.val ∨ T₂.out s q.1.2}

def quant {U : Type u} (q : Quantifier) (dom : S → Set U) (T : U → CoreTester S) : CoreTester S where
  Aux := (x : U) → (T x).Aux
  init s f := ∀ x, (T x).init s (f x)
  trans s f s' f' := ∀ x, (T x).trans s (f x) s' (f' x)
  out s f := q.eval (dom s) (fun x => (T x).out s (f x))
  fair := {p | ∃ x, ∃ f ∈ (T x).fair, p = fun s g => f s (g x)}

def letSet {U : Type u} (dom : S → Set U) (T : Set U → CoreTester S) : CoreTester S where
  Aux := (X : Set U) → (T X).Aux
  init s f := ∀ X, (T X).init s (f X)
  trans s f s' f' := ∀ X, (T X).trans s (f X) s' (f' X)
  out s f := (T (dom s)).out s (f (dom s))
  fair := {p | ∃ X, ∃ f ∈ (T X).fair, p = fun s g => f s (g X)}

def forallFamily {I : Type u} (guard : I → S → Prop) (T : I → CoreTester S) : CoreTester S where
  Aux := (i : I) → (T i).Aux
  init s f := ∀ i, (T i).init s (f i)
  trans s f s' f' := ∀ i, (T i).trans s (f i) s' (f' i)
  out s f := ∀ i, guard i s → (T i).out s (f i)
  fair := {p | ∃ i, ∃ f ∈ (T i).fair, p = fun s g => f s (g i)}

end CoreTester

/-- A total observation whose atoms and domains depend only on the current
`TraceState` (satisfied by Clafer's set, structural and primitive observations). -/
structure StateLocalObs (A D : Nat → Type) (C : Type) (U : Type u) where
  atom : ∀ {n}, A n → Environment U n → TraceState C U → Prop
  domain : ∀ {n}, D n → Environment U n → TraceState C U → Set U

def StateLocalObs.toObservation {A D : Nat → Type} {C : Type} {U : Type u}
    (O : StateLocalObs A D C U) (τ : Trace C U) : Observation A D U where
  atom a ρ t := O.atom a ρ (ofTrace τ t)
  domain d ρ t := O.domain d ρ (ofTrace τ t)

/-- A partial observation whose atom/domain values and definedness depend only
on the current `TraceState`. -/
structure StateLocalPartialObs (A D : Nat → Type) (C : Type) (U : Type u) where
  atom : ∀ {n}, A n → Environment U n → TraceState C U → Option Prop
  domain : ∀ {n}, D n → Environment U n → TraceState C U → Option (Set U)

def StateLocalPartialObs.toPartial {A D : Nat → Type} {C : Type} {U : Type u}
    (O : StateLocalPartialObs A D C U) (τ : Trace C U) : PartialObservation A D U where
  atom a ρ t := O.atom a ρ (ofTrace τ t)
  domain d ρ t := O.domain d ρ (ofTrace τ t)

def StateLocalPartialObs.checked {A D : Nat → Type} {C : Type} {U : Type u}
    (O : StateLocalPartialObs A D C U) : StateLocalObs (CheckedAtom A D) D C U where
  atom
    | .value a, ρ, s => (O.atom a ρ s).getD False
    | .atomDefined a, ρ, s => ∃ p, O.atom a ρ s = some p
    | .domainDefined d, ρ, s => ∃ S, O.domain d ρ s = some S
  domain d ρ s := (O.domain d ρ s).getD ∅

theorem StateLocalPartialObs.checked_toObservation {A D : Nat → Type} {C : Type} {U : Type u}
    (O : StateLocalPartialObs A D C U) (τ : Trace C U) :
    O.checked.toObservation τ = (O.toPartial τ).checked := by
  cases O
  simp only [checked, StateLocalObs.toObservation, toPartial, PartialObservation.checked,
    PartialObservation.canonical, PartialObservation.complete]
  congr 1
  funext n a ρ t
  cases a <;> rfl

/-- State-local parent presence predicate matching `Trace.ParentPresent`. -/
def stateParentPresent {C : Type} {U : Type u} (ids : Identities C U)
    (c : U) (s : TraceState C U) : Prop :=
  c = ids.root ∨ ∃ p, ids.parent c = some p ∧ p ∈ s.live

/-- Compositional Pnueli–Zaks temporal-tester compiler for ALL `Core` formulas. -/
noncomputable def compileCore {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U) {n : Nat} :
    Core A D n → Environment U n → CoreTester (TraceState C U)
  | .truth, _ => .ofPred (fun _ => True)
  | .atom (.source a), ρ => .ofPred (fun s => O.atom a ρ s)
  | .atom .parentPresent, ρ => .ofPred (stateParentPresent ids ρ.this)
  | .atom .contextPresent, ρ => .ofPred (fun s => ρ.this ∈ s.live)
  | .atom .starts, ρ =>
      .and (.ofPred (fun s => ρ.this ∈ s.live))
        (.not (.previous (.ofPred (fun s => ρ.this ∈ s.live))))
  | .atom .ends, ρ =>
      .and (.ofPred (fun s => ρ.this ∈ s.live))
        (.not (.next (.ofPred (fun s => ρ.this ∈ s.live))))
  | .not a, ρ => (compileCore ids O a ρ).not
  | .and a b, ρ => (compileCore ids O a ρ).and (compileCore ids O b ρ)
  | .or a b, ρ => (compileCore ids O a ρ).or (compileCore ids O b ρ)
  | .next a, ρ => (compileCore ids O a ρ).next
  | .always a, ρ => (compileCore ids O a ρ).always
  | .weakUntil a b, ρ => (compileCore ids O a ρ).weakUntil (compileCore ids O b ρ)
  | .eventually a, ρ => (compileCore ids O a ρ).eventually
  | .strongUntil a b, ρ => (compileCore ids O a ρ).strongUntil (compileCore ids O b ρ)
  | .previous a, ρ => (compileCore ids O a ρ).previous
  | .since a b, ρ => (compileCore ids O a ρ).since (compileCore ids O b ρ)
  | .quant q d a, ρ => .quant q (O.domain d ρ) (fun x => compileCore ids O a (ρ.push {x}))
  | .letSet d a, ρ => .letSet (O.domain d ρ) (fun X => compileCore ids O a (ρ.push X))

/-! ### Core fragments for fairness-free exactness, safety, and syntactic relaxation -/

namespace CoreFragments
variable {A D : Nat → Type}

/-- Pure past + current-state `Core` formulas (deterministic, zero prophecy). -/
noncomputable def IsPastOnly : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom (.source _) => True
  | _, .atom .parentPresent => True
  | _, .atom .contextPresent => True
  | _, .atom .starts => True
  | _, .atom .ends => False
  | _, .not a => IsPastOnly a
  | _, .and a b | _, .or a b => IsPastOnly a ∧ IsPastOnly b
  | _, .previous a => IsPastOnly a
  | _, .since a b => IsPastOnly a ∧ IsPastOnly b
  | _, .quant _ _ a => IsPastOnly a
  | _, .letSet _ a => IsPastOnly a
  | _, .next _ | _, .always _ | _, .weakUntil _ _ | _, .eventually _ | _, .strongUntil _ _ => False

/-- `Core` formulas whose compiled temporal tester requires ZERO Büchi fairness
(`fair = ∅`): past, bounded `next`/`ends`, Boolean connectives, and all quantifiers
including `one`/`lone`. -/
noncomputable def IsFairnessFree : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsFairnessFree a
  | _, .and a b | _, .or a b => IsFairnessFree a ∧ IsFairnessFree b
  | _, .next a => IsFairnessFree a
  | _, .previous a => IsFairnessFree a
  | _, .since a b => IsFairnessFree a ∧ IsFairnessFree b
  | _, .quant _ _ a => IsFairnessFree a
  | _, .letSet _ a => IsFairnessFree a
  | _, .always _ | _, .weakUntil _ _ | _, .eventually _ | _, .strongUntil _ _ => False

/-- Positive safety `Core` formulas whose unfair 1-step tester is sound (`out → eval`)
with ZERO Büchi fairness: `always` and `weakUntil` may appear positively above any
`IsPositiveSafety` body, while `not` and `no`/`one`/`lone` are restricted to
`IsFairnessFree` bodies. -/
noncomputable def IsPositiveSafety : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsFairnessFree a
  | _, .and a b | _, .or a b => IsPositiveSafety a ∧ IsPositiveSafety b
  | _, .next a => IsPositiveSafety a
  | _, .always a => IsPositiveSafety a
  | _, .weakUntil a b => IsPositiveSafety a ∧ IsPositiveSafety b
  | _, .previous a => IsPositiveSafety a
  | _, .since a b => IsPositiveSafety a ∧ IsPositiveSafety b
  | _, .quant q _ a =>
      match q with
      | .all | .some => IsPositiveSafety a
      | .no | .one | .lone => IsFairnessFree a
  | _, .letSet _ a => IsPositiveSafety a
  | _, .eventually _ | _, .strongUntil _ _ => False

/-- Positive-monotone `Core` formulas where syntactic liveness relaxation
(`F a ↦ truth`, `a U b ↦ a W b`) is sound. Non-monotone constructors (`not`,
`no`, `one`, `lone`) are permitted only over liveness-free subformulas. -/
noncomputable def IsLivenessFree : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsLivenessFree a
  | _, .and a b | _, .or a b => IsLivenessFree a ∧ IsLivenessFree b
  | _, .next a | _, .always a | _, .previous a => IsLivenessFree a
  | _, .weakUntil a b | _, .since a b => IsLivenessFree a ∧ IsLivenessFree b
  | _, .quant _ _ a | _, .letSet _ a => IsLivenessFree a
  | _, .eventually _ | _, .strongUntil _ _ => False

noncomputable def IsPositiveMonotone : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsLivenessFree a
  | _, .and a b | _, .or a b => IsPositiveMonotone a ∧ IsPositiveMonotone b
  | _, .next a | _, .always a | _, .eventually a | _, .previous a => IsPositiveMonotone a
  | _, .weakUntil a b | _, .strongUntil a b | _, .since a b =>
      IsPositiveMonotone a ∧ IsPositiveMonotone b
  | _, .quant q _ a =>
      match q with
      | .all | .some => IsPositiveMonotone a
      | .no | .one | .lone => IsLivenessFree a
  | _, .letSet _ a => IsPositiveMonotone a

/-- Syntactic liveness relaxation (`F a ↦ truth`, `a U b ↦ a W b`). Sound ONLY
on `IsPositiveMonotone` formulas (unsound under `one`/`lone`/`not`; see
`KInductionExamples.one_eventually_syntactic_relax_unsound`). -/
noncomputable def relaxLiveness {n : Nat} : Core A D n → Core A D n
  | .truth => .truth
  | .atom a => .atom a
  | .not a => .not (relaxLiveness a)
  | .and a b => .and (relaxLiveness a) (relaxLiveness b)
  | .or a b => .or (relaxLiveness a) (relaxLiveness b)
  | .next a => .next (relaxLiveness a)
  | .always a => .always (relaxLiveness a)
  | .weakUntil a b => .weakUntil (relaxLiveness a) (relaxLiveness b)
  | .eventually _ => .truth
  | .strongUntil a b => .weakUntil (relaxLiveness a) (relaxLiveness b)
  | .previous a => .previous (relaxLiveness a)
  | .since a b => .since (relaxLiveness a) (relaxLiveness b)
  | .quant q d a => .quant q d (relaxLiveness a)
  | .letSet d a => .letSet d (relaxLiveness a)

-- [proof->req~behavioral-k-induction~1]
theorem relaxLiveness_eq_of_livenessFree {n : Nat} (a : Core A D n)
    (hf : IsLivenessFree a) : relaxLiveness a = a := by
  induction a with
  | truth | atom _ => rfl
  | not a ih | next a ih | always a ih | previous a ih | quant _ _ a ih | letSet _ a ih =>
    simp [relaxLiveness, ih hf]
  | and a b iha ihb | or a b iha ihb | weakUntil a b iha ihb | since a b iha ihb =>
    simp [relaxLiveness, iha hf.1, ihb hf.2]
  | eventually _ | strongUntil _ _ => exact hf.elim

theorem relaxLiveness_sound_monotone {C : Type} {U : Type u} (τ : Trace C U)
    (O : Observation A D U) {n : Nat} (a : Core A D n) (hm : IsPositiveMonotone a)
    (ρ : Environment U n) (t : Nat) :
    a.eval τ O ρ t → (relaxLiveness a).eval τ O ρ t := by
  induction a generalizing t with
  | truth | atom _ => exact id
  | not a _ =>
    rw [relaxLiveness, relaxLiveness_eq_of_livenessFree a hm]
    exact id
  | and a b iha ihb =>
    rintro ⟨ha, hb⟩
    exact ⟨iha hm.1 ρ t ha, ihb hm.2 ρ t hb⟩
  | or a b iha ihb =>
    rintro (ha | hb)
    · exact Or.inl (iha hm.1 ρ t ha)
    · exact Or.inr (ihb hm.2 ρ t hb)
  | next a ih => exact ih hm ρ (t + 1)
  | always a ih => exact fun h j hj => ih hm ρ j (h j hj)
  | weakUntil a b iha ihb =>
    rintro (halw | ⟨j, hj, hb, hprev⟩)
    · exact Or.inl (fun j hj => iha hm.1 ρ j (halw j hj))
    · exact Or.inr ⟨j, hj, ihb hm.2 ρ j hb, fun k hk hkj => iha hm.1 ρ k (hprev k hk hkj)⟩
  | eventually _ _ => exact fun _ => trivial
  | strongUntil a b iha ihb =>
    rintro ⟨j, hj, hb, hprev⟩
    exact Or.inr ⟨j, hj, ihb hm.2 ρ j hb, fun k hk hkj => iha hm.1 ρ k (hprev k hk hkj)⟩
  | previous a ih =>
    cases t with
    | zero => exact False.elim
    | succ t => exact ih hm ρ t
  | since a b iha ihb =>
    rintro ⟨j, hj, hb, hprev⟩
    exact ⟨j, hj, ihb hm.2 ρ j hb, fun k hjk hkt => iha hm.1 ρ k (hprev k hjk hkt)⟩
  | quant q d a ih =>
    cases q with
    | all =>
      intro h x hx
      exact ih hm (ρ.push {x}) t (h x hx)
    | some =>
      rintro ⟨x, hx, ha⟩
      exact ⟨x, hx, ih hm (ρ.push {x}) t ha⟩
    | no | one | lone =>
      rw [relaxLiveness, relaxLiveness_eq_of_livenessFree a hm]
      exact id
  | letSet d a ih => exact ih hm (ρ.push (O.domain d ρ t)) t

end CoreFragments

/-! ### Compositional proofs of `compileCore` -/

-- [proof->req~behavioral-k-induction~1]
/-- Universal canonical lifting (Pnueli–Zaks soundness): for EVERY `Core` formula
(including `not`, `one`, `lone`, `F`, `U`, `letSet`), every trace admits a fair
run of `compileCore` whose output agrees with `Core.eval` at every time `t`.
In particular, dropping fairness while retaining all 1-step tester equations
NEVER eliminates any valid trace. -/
theorem compileCore_canonical {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n) (ρ : Environment U n) :
    ∃ q : Nat → (compileCore ids O a ρ).Aux,
      (compileCore ids O a ρ).IsFairRun σ q ∧
      ∀ t, (compileCore ids O a ρ).out (σ t) (q t) ↔
        a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  classical
  let τ := toTrace ids σ
  let obs := O.toObservation τ
  induction a with
  | truth =>
    exact ⟨fun _ => PUnit.unit, ⟨⟨trivial, fun _ => trivial⟩, fun _ hf => hf.elim⟩, fun _ => Iff.rfl⟩
  | atom atAtom =>
    cases atAtom with
    | source s =>
      exact ⟨fun _ => PUnit.unit, ⟨⟨trivial, fun _ => trivial⟩, fun _ hf => hf.elim⟩, fun _ => Iff.rfl⟩
    | parentPresent =>
      exact ⟨fun _ => PUnit.unit, ⟨⟨trivial, fun _ => trivial⟩, fun _ hf => hf.elim⟩, fun _ => Iff.rfl⟩
    | contextPresent =>
      exact ⟨fun _ => PUnit.unit, ⟨⟨trivial, fun _ => trivial⟩, fun _ hf => hf.elim⟩, fun _ => Iff.rfl⟩
    | starts =>
      let q : Nat → (compileCore ids O (.atom .starts) ρ).Aux :=
        fun t => (PUnit.unit, (PUnit.unit, PropBox.mk (Temporal.previous (fun j => ρ.this ∈ (σ j).live) t)))
      refine ⟨q, ⟨⟨⟨trivial, trivial, fun h => h⟩, fun t => ⟨trivial, trivial, Iff.rfl⟩⟩, ?_⟩, fun t => ?_⟩
      · rintro f (⟨_, hf, _⟩ | ⟨_, ⟨_, hf, _⟩, _⟩) <;> exact hf.elim
      · exact (Tester.starts_iff_previous τ ρ.this t).symm
    | ends =>
      let q : Nat → (compileCore ids O (.atom .ends) ρ).Aux :=
        fun t => (PUnit.unit, (PUnit.unit, PropBox.mk (Temporal.next (fun j => ρ.this ∈ (σ j).live) t)))
      refine ⟨q, ⟨⟨⟨trivial, trivial⟩, fun t => ⟨trivial, trivial, Iff.rfl⟩⟩, ?_⟩, fun t => ?_⟩
      · rintro f (⟨_, hf, _⟩ | ⟨_, ⟨_, hf, _⟩, _⟩) <;> exact hf.elim
      · exact (Tester.ends_iff_next τ ρ.this t).symm
  | not a ih =>
    obtain ⟨q, hfair, hout⟩ := ih ρ
    exact ⟨q, hfair, fun t => not_congr (hout t)⟩
  | and a b iha ihb =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := iha ρ
    obtain ⟨q₂, hfair₂, hout₂⟩ := ihb ρ
    refine ⟨fun t => (q₁ t, q₂ t), ⟨⟨⟨hfair₁.1.1, hfair₂.1.1⟩, fun t => ⟨hfair₁.1.2 t, hfair₂.1.2 t⟩⟩, ?_⟩,
      fun t => and_congr (hout₁ t) (hout₂ t)⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact hfair₁.2 f hf
    · exact hfair₂.2 f hf
  | or a b iha ihb =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := iha ρ
    obtain ⟨q₂, hfair₂, hout₂⟩ := ihb ρ
    refine ⟨fun t => (q₁ t, q₂ t), ⟨⟨⟨hfair₁.1.1, hfair₂.1.1⟩, fun t => ⟨hfair₁.1.2 t, hfair₂.1.2 t⟩⟩, ?_⟩,
      fun t => or_congr (hout₁ t) (hout₂ t)⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact hfair₁.2 f hf
    · exact hfair₂.2 f hf
  | previous a ih =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := ih ρ
    let v : Signal := Temporal.previous (fun t => a.eval τ obs ρ t)
    refine ⟨fun t => (q₁ t, PropBox.mk (v t)), ⟨⟨⟨hfair₁.1.1, id⟩, fun t => ⟨hfair₁.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (hout₁ t).symm
    · rintro _ ⟨f, hf, rfl⟩
      exact hfair₁.2 f hf
  | since a b iha ihb =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := iha ρ
    obtain ⟨q₂, hfair₂, hout₂⟩ := ihb ρ
    let v : Signal := Temporal.since (fun t => a.eval τ obs ρ t) (fun t => b.eval τ obs ρ t)
    refine ⟨fun t => ((q₁ t, q₂ t), PropBox.mk (v t)),
      ⟨⟨⟨hfair₁.1.1, hfair₂.1.1, ?_⟩, fun t => ⟨hfair₁.1.2 t, hfair₂.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (Temporal.since_zero _ _).trans (hout₂ 0).symm
    · exact (Temporal.since_succ _ _ t).trans (or_congr (hout₂ (t + 1)).symm (and_congr (hout₁ (t + 1)).symm Iff.rfl))
    · rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact hfair₁.2 f hf
      · exact hfair₂.2 f hf
  | next a ih =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := ih ρ
    let v : Signal := Temporal.next (fun t => a.eval τ obs ρ t)
    refine ⟨fun t => (q₁ t, PropBox.mk (v t)), ⟨⟨hfair₁.1.1, fun t => ⟨hfair₁.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (hout₁ (t + 1)).symm
    · rintro _ ⟨f, hf, rfl⟩
      exact hfair₁.2 f hf
  | always a ih =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := ih ρ
    let v : Signal := Temporal.always (fun t => a.eval τ obs ρ t)
    refine ⟨fun t => (q₁ t, PropBox.mk (v t)), ⟨⟨hfair₁.1.1, fun t => ⟨hfair₁.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (Tester.always_canonical _ t).trans (and_congr (hout₁ t).symm Iff.rfl)
    · rintro _ (⟨f, hf, rfl⟩ | rfl)
      · exact hfair₁.2 f hf
      · intro t
        obtain ⟨j, hj, hfj⟩ := Tester.always_canonical_fair (fun k => a.eval τ obs ρ k) t
        exact ⟨j, hj, hfj.imp id (mt (hout₁ j).mp)⟩
  | weakUntil a b iha ihb =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := iha ρ
    obtain ⟨q₂, hfair₂, hout₂⟩ := ihb ρ
    let v : Signal := Temporal.weakUntil (fun t => a.eval τ obs ρ t) (fun t => b.eval τ obs ρ t)
    refine ⟨fun t => ((q₁ t, q₂ t), PropBox.mk (v t)),
      ⟨⟨⟨hfair₁.1.1, hfair₂.1.1⟩, fun t => ⟨hfair₁.1.2 t, hfair₂.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (Tester.weakUntil_canonical _ _ t).trans
        (or_congr (hout₂ t).symm (and_congr (hout₁ t).symm Iff.rfl))
    · rintro _ ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | rfl)
      · exact hfair₁.2 f hf
      · exact hfair₂.2 f hf
      · intro t
        obtain ⟨j, hj, hfj⟩ := Tester.weakUntil_canonical_fair
          (fun k => a.eval τ obs ρ k) (fun k => b.eval τ obs ρ k) t
        exact ⟨j, hj, hfj.imp id (mt (hout₁ j).mp)⟩
  | eventually a ih =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := ih ρ
    let v : Signal := Temporal.eventually (fun t => a.eval τ obs ρ t)
    refine ⟨fun t => (q₁ t, PropBox.mk (v t)), ⟨⟨hfair₁.1.1, fun t => ⟨hfair₁.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (Tester.eventually_canonical _ t).trans (or_congr (hout₁ t).symm Iff.rfl)
    · rintro _ (⟨f, hf, rfl⟩ | rfl)
      · exact hfair₁.2 f hf
      · intro t
        obtain ⟨j, hj, hfj⟩ := Tester.eventually_canonical_fair (fun k => a.eval τ obs ρ k) t
        exact ⟨j, hj, hfj.imp id (hout₁ j).mpr⟩
  | strongUntil a b iha ihb =>
    obtain ⟨q₁, hfair₁, hout₁⟩ := iha ρ
    obtain ⟨q₂, hfair₂, hout₂⟩ := ihb ρ
    let v : Signal := Temporal.strongUntil (fun t => a.eval τ obs ρ t) (fun t => b.eval τ obs ρ t)
    refine ⟨fun t => ((q₁ t, q₂ t), PropBox.mk (v t)),
      ⟨⟨⟨hfair₁.1.1, hfair₂.1.1⟩, fun t => ⟨hfair₁.1.2 t, hfair₂.1.2 t, ?_⟩⟩, ?_⟩, fun _ => Iff.rfl⟩
    · exact (Tester.strongUntil_canonical _ _ t).trans
        (or_congr (hout₂ t).symm (and_congr (hout₁ t).symm Iff.rfl))
    · rintro _ ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | rfl)
      · exact hfair₁.2 f hf
      · exact hfair₂.2 f hf
      · intro t
        obtain ⟨j, hj, hfj⟩ := Tester.strongUntil_canonical_fair
          (fun k => a.eval τ obs ρ k) (fun k => b.eval τ obs ρ k) t
        exact ⟨j, hj, hfj.imp id (hout₂ j).mpr⟩
  | quant q d a ih =>
    let chosen (x : U) := Classical.choose (ih (ρ.push {x}))
    have hspec (x : U) := Classical.choose_spec (ih (ρ.push {x}))
    refine ⟨fun t x => chosen x t, ⟨⟨fun x => (hspec x).1.1.1, fun t x => (hspec x).1.1.2 t⟩, ?_⟩, fun t => ?_⟩
    · rintro _ ⟨x, f, hf, rfl⟩
      exact (hspec x).1.2 f hf
    · exact Quantifier.congr q (O.domain d ρ (σ t)) (fun x _ => (hspec x).2 t)
  | letSet d a ih =>
    let chosen (X : Set U) := Classical.choose (ih (ρ.push X))
    have hspec (X : Set U) := Classical.choose_spec (ih (ρ.push X))
    refine ⟨fun t X => chosen X t, ⟨⟨fun X => (hspec X).1.1.1, fun t X => (hspec X).1.1.2 t⟩, ?_⟩, fun t => ?_⟩
    · rintro _ ⟨X, f, hf, rfl⟩
      exact (hspec X).1.2 f hf
    · exact (hspec (O.domain d ρ (σ t))).2 t

/-- Exactness of `compileCore` under Büchi fairness for EVERY `Core` formula. -/
theorem compileCore_exact_fair {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n) (ρ : Environment U n)
    {q : Nat → (compileCore ids O a ρ).Aux}
    (hfair : (compileCore ids O a ρ).IsFairRun σ q) :
    ∀ t, (compileCore ids O a ρ).out (σ t) (q t) ↔
      a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  let τ := toTrace ids σ
  let obs := O.toObservation τ
  induction a with
  | truth => exact fun _ => Iff.rfl
  | atom atAtom =>
    cases atAtom with
    | source _ | parentPresent | contextPresent => exact fun _ => Iff.rfl
    | starts =>
      intro t
      have hprev : Tester.Previous (fun j => ρ.this ∈ (σ j).live) (fun j => (q j).2.2.val) :=
        ⟨hfair.1.1.2.2, fun j => (hfair.1.2 j).2.2⟩
      exact (and_congr Iff.rfl (not_congr (Tester.previous_iff hprev t))).trans
        (Tester.starts_iff_previous τ ρ.this t).symm
    | ends =>
      intro t
      have hnext : Tester.Next (fun j => ρ.this ∈ (σ j).live) (fun j => (q j).2.2.val) :=
        fun j => (hfair.1.2 j).2.2
      exact (and_congr Iff.rfl (not_congr (Tester.next_iff hnext t))).trans
        (Tester.ends_iff_next τ ρ.this t).symm
  | not a ih =>
    intro t
    exact not_congr (ih ρ hfair t)
  | and a b iha ihb =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl ⟨f, hf, rfl⟩)⟩
    have hf₂ : (compileCore ids O b ρ).IsFairRun σ (fun t => (q t).2) :=
      ⟨⟨hfair.1.1.2, fun t => (hfair.1.2 t).2⟩, fun f hf => hfair.2 _ (Or.inr ⟨f, hf, rfl⟩)⟩
    exact fun t => and_congr (iha ρ hf₁ t) (ihb ρ hf₂ t)
  | or a b iha ihb =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl ⟨f, hf, rfl⟩)⟩
    have hf₂ : (compileCore ids O b ρ).IsFairRun σ (fun t => (q t).2) :=
      ⟨⟨hfair.1.1.2, fun t => (hfair.1.2 t).2⟩, fun f hf => hfair.2 _ (Or.inr ⟨f, hf, rfl⟩)⟩
    exact fun t => or_congr (iha ρ hf₁ t) (ihb ρ hf₂ t)
  | previous a ih =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ ⟨f, hf, rfl⟩⟩
    have heq₁ := ih ρ hf₁
    have hprev : Tester.Previous (fun j => a.eval τ obs ρ j) (fun j => (q j).2.val) :=
      ⟨hfair.1.1.2, fun j => (hfair.1.2 j).2.trans (heq₁ j)⟩
    exact Tester.previous_iff hprev
  | since a b iha ihb =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1.1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl ⟨f, hf, rfl⟩)⟩
    have hf₂ : (compileCore ids O b ρ).IsFairRun σ (fun t => (q t).1.2) :=
      ⟨⟨hfair.1.1.2.1, fun t => (hfair.1.2 t).2.1⟩, fun f hf => hfair.2 _ (Or.inr ⟨f, hf, rfl⟩)⟩
    have heq₁ := iha ρ hf₁
    have heq₂ := ihb ρ hf₂
    have hsince : Tester.Since (fun j => a.eval τ obs ρ j) (fun j => b.eval τ obs ρ j) (fun j => (q j).2.val) :=
      ⟨hfair.1.1.2.2.trans (heq₂ 0),
        fun j => (hfair.1.2 j).2.2.trans (or_congr (heq₂ (j + 1)) (and_congr (heq₁ (j + 1)) Iff.rfl))⟩
    exact Tester.since_iff hsince
  | next a ih =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ ⟨f, hf, rfl⟩⟩
    have heq₁ := ih ρ hf₁
    have hnext : Tester.Next (fun j => a.eval τ obs ρ j) (fun j => (q j).2.val) :=
      fun j => (hfair.1.2 j).2.trans (heq₁ (j + 1))
    exact Tester.next_iff hnext
  | always a ih =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl ⟨f, hf, rfl⟩)⟩
    have heq₁ := ih ρ hf₁
    have halw : Tester.Always (fun j => a.eval τ obs ρ j) (fun j => (q j).2.val) :=
      fun j => (hfair.1.2 j).2.trans (and_congr (heq₁ j) Iff.rfl)
    have hfa : Tester.InfOften (fun j => (q j).2.val ∨ ¬ a.eval τ obs ρ j) := by
      intro t
      obtain ⟨j, hj, hfj⟩ := hfair.2 _ (Or.inr rfl) t
      exact ⟨j, hj, hfj.imp id (mt (heq₁ j).mpr)⟩
    exact Tester.always_iff_fair halw hfa
  | weakUntil a b iha ihb =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1.1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl (Or.inl ⟨f, hf, rfl⟩))⟩
    have hf₂ : (compileCore ids O b ρ).IsFairRun σ (fun t => (q t).1.2) :=
      ⟨⟨hfair.1.1.2, fun t => (hfair.1.2 t).2.1⟩, fun f hf => hfair.2 _ (Or.inl (Or.inr ⟨f, hf, rfl⟩))⟩
    have heq₁ := iha ρ hf₁
    have heq₂ := ihb ρ hf₂
    have hwu : Tester.WeakUntil (fun j => a.eval τ obs ρ j) (fun j => b.eval τ obs ρ j) (fun j => (q j).2.val) :=
      fun j => (hfair.1.2 j).2.2.trans (or_congr (heq₂ j) (and_congr (heq₁ j) Iff.rfl))
    have hfw : Tester.InfOften (fun j => (q j).2.val ∨ ¬ a.eval τ obs ρ j) := by
      intro t
      obtain ⟨j, hj, hfj⟩ := hfair.2 _ (Or.inr rfl) t
      exact ⟨j, hj, hfj.imp id (mt (heq₁ j).mpr)⟩
    exact Tester.weakUntil_iff_fair hwu hfw
  | eventually a ih =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1) :=
      ⟨⟨hfair.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl ⟨f, hf, rfl⟩)⟩
    have heq₁ := ih ρ hf₁
    have hev : Tester.Eventually (fun j => a.eval τ obs ρ j) (fun j => (q j).2.val) :=
      fun j => (hfair.1.2 j).2.trans (or_congr (heq₁ j) Iff.rfl)
    have hfe : Tester.InfOften (fun j => ¬ (q j).2.val ∨ a.eval τ obs ρ j) := by
      intro t
      obtain ⟨j, hj, hfj⟩ := hfair.2 _ (Or.inr rfl) t
      exact ⟨j, hj, hfj.imp id (heq₁ j).mp⟩
    exact Tester.eventually_iff_fair hev hfe
  | strongUntil a b iha ihb =>
    have hf₁ : (compileCore ids O a ρ).IsFairRun σ (fun t => (q t).1.1) :=
      ⟨⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩, fun f hf => hfair.2 _ (Or.inl (Or.inl ⟨f, hf, rfl⟩))⟩
    have hf₂ : (compileCore ids O b ρ).IsFairRun σ (fun t => (q t).1.2) :=
      ⟨⟨hfair.1.1.2, fun t => (hfair.1.2 t).2.1⟩, fun f hf => hfair.2 _ (Or.inl (Or.inr ⟨f, hf, rfl⟩))⟩
    have heq₁ := iha ρ hf₁
    have heq₂ := ihb ρ hf₂
    have hsu : Tester.StrongUntil (fun j => a.eval τ obs ρ j) (fun j => b.eval τ obs ρ j) (fun j => (q j).2.val) :=
      fun j => (hfair.1.2 j).2.2.trans (or_congr (heq₂ j) (and_congr (heq₁ j) Iff.rfl))
    have hfs : Tester.InfOften (fun j => ¬ (q j).2.val ∨ b.eval τ obs ρ j) := by
      intro t
      obtain ⟨j, hj, hfj⟩ := hfair.2 _ (Or.inr rfl) t
      exact ⟨j, hj, hfj.imp id (heq₂ j).mp⟩
    exact Tester.strongUntil_iff_fair hsu hfs
  | quant q0 d a ih =>
    intro t
    refine Quantifier.congr q0 (O.domain d ρ (σ t)) (fun x _ => ?_)
    have hfx : (compileCore ids O a (ρ.push {x})).IsFairRun σ (fun j => q j x) :=
      ⟨⟨hfair.1.1 x, fun j => hfair.1.2 j x⟩, fun f hf => hfair.2 _ ⟨x, f, hf, rfl⟩⟩
    exact ih (ρ.push {x}) hfx t
  | letSet d a ih =>
    intro t
    have hfx : (compileCore ids O a (ρ.push (O.domain d ρ (σ t)))).IsFairRun σ
        (fun j => q j (O.domain d ρ (σ t))) :=
      ⟨⟨hfair.1.1 _, fun j => hfair.1.2 j _⟩, fun f hf => hfair.2 _ ⟨_, f, hf, rfl⟩⟩
    exact ih (ρ.push (O.domain d ρ (σ t))) hfx t

/-- Fairness-free formulas emit ZERO Büchi fairness conditions (`fair = ∅`). -/
theorem compileCore_fairnessFree_empty {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    {n : Nat} (a : Core A D n) (hf : CoreFragments.IsFairnessFree a) (ρ : Environment U n) :
    (compileCore ids O a ρ).fair = ∅ := by
  induction a with
  | truth => rfl
  | atom atAtom =>
    cases atAtom with
    | source _ | parentPresent | contextPresent => rfl
    | starts | ends =>
      simp only [compileCore, CoreTester.ofPred, CoreTester.and, CoreTester.not,
        CoreTester.previous, CoreTester.next, Set.image_empty]
      exact Set.union_empty ∅
  | not a ih => exact ih hf ρ
  | and a b iha ihb | or a b iha ihb | since a b iha ihb =>
    ext p
    simp [compileCore, CoreTester.and, CoreTester.or, CoreTester.since, iha hf.1 ρ, ihb hf.2 ρ]
    exact Iff.rfl
  | previous a ih | next a ih =>
    ext p
    simp [compileCore, CoreTester.previous, CoreTester.next, ih hf ρ]
    exact Iff.rfl
  | quant _ _ a ih =>
    ext p
    simp [compileCore, CoreTester.quant, ih hf]
    exact Iff.rfl
  | letSet _ a ih =>
    ext p
    simp [compileCore, CoreTester.letSet, ih hf]
    exact Iff.rfl
  | always _ | weakUntil _ _ | eventually _ | strongUntil _ _ => exact hf.elim

/-- For any `IsFairnessFree` formula, EVERY unfair 1-step tester run is exact (`↔`). -/
theorem compileCore_fairnessFree_exact {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n)
    (hf : CoreFragments.IsFairnessFree a) (ρ : Environment U n)
    {q : Nat → (compileCore ids O a ρ).Aux}
    (hrun : (compileCore ids O a ρ).IsRun σ q) :
    ∀ t, (compileCore ids O a ρ).out (σ t) (q t) ↔
      a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  apply compileCore_exact_fair ids O σ a ρ
  refine ⟨hrun, fun f hmem => ?_⟩
  rw [compileCore_fairnessFree_empty ids O a hf ρ] at hmem
  exact hmem.elim

/-- For any `IsPositiveSafety` formula, EVERY unfair 1-step tester run satisfies
`out t → Core.eval t` with ZERO Büchi fairness. -/
theorem compileCore_positiveSafety_sound {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n)
    (hs : CoreFragments.IsPositiveSafety a) (ρ : Environment U n)
    {q : Nat → (compileCore ids O a ρ).Aux}
    (hrun : (compileCore ids O a ρ).IsRun σ q) :
    ∀ t, (compileCore ids O a ρ).out (σ t) (q t) →
      a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  let τ := toTrace ids σ
  let obs := O.toObservation τ
  induction a with
  | truth => exact fun _ _ => trivial
  | atom atAtom =>
    exact fun t => (compileCore_fairnessFree_exact ids O σ (.atom atAtom) trivial ρ hrun t).mp
  | not a _ =>
    exact fun t => (compileCore_fairnessFree_exact ids O σ (.not a) hs ρ hrun t).mp
  | and a b iha ihb =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
    have hr₂ : (compileCore ids O b ρ).IsRun σ (fun t => (q t).2) := ⟨hrun.1.2, fun t => (hrun.2 t).2⟩
    exact fun t ⟨h1, h2⟩ => ⟨iha hs.1 ρ hr₁ t h1, ihb hs.2 ρ hr₂ t h2⟩
  | or a b iha ihb =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
    have hr₂ : (compileCore ids O b ρ).IsRun σ (fun t => (q t).2) := ⟨hrun.1.2, fun t => (hrun.2 t).2⟩
    exact fun t h => h.elim (fun h1 => Or.inl (iha hs.1 ρ hr₁ t h1)) (fun h2 => Or.inr (ihb hs.2 ρ hr₂ t h2))
  | next a ih =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1) := ⟨hrun.1, fun t => (hrun.2 t).1⟩
    intro t hout
    exact ih hs ρ hr₁ (t + 1) ((hrun.2 t).2.mp hout)
  | always a ih =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1) := ⟨hrun.1, fun t => (hrun.2 t).1⟩
    have halw : Tester.Always (fun j => (compileCore ids O a ρ).out (σ j) (q j).1) (fun j => (q j).2.val) :=
      fun j => (hrun.2 j).2
    intro t hout j hj
    exact ih hs ρ hr₁ j (Tester.always_sound halw t hout j hj)
  | weakUntil a b iha ihb =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1.1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
    have hr₂ : (compileCore ids O b ρ).IsRun σ (fun t => (q t).1.2) := ⟨hrun.1.2, fun t => (hrun.2 t).2.1⟩
    have hwu : Tester.WeakUntil
        (fun j => (compileCore ids O a ρ).out (σ j) (q j).1.1)
        (fun j => (compileCore ids O b ρ).out (σ j) (q j).1.2)
        (fun j => (q j).2.val) := fun j => (hrun.2 j).2.2
    intro t hout
    rcases Tester.weakUntil_sound hwu t hout with halw | ⟨j, hj, hb, hprev⟩
    · exact Or.inl (fun j hj => iha hs.1 ρ hr₁ j (halw j hj))
    · exact Or.inr ⟨j, hj, ihb hs.2 ρ hr₂ j hb, fun k hk hkj => iha hs.1 ρ hr₁ k (hprev k hk hkj)⟩
  | previous a ih =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
    have hprev : Tester.Previous (fun j => (compileCore ids O a ρ).out (σ j) (q j).1) (fun j => (q j).2.val) :=
      ⟨hrun.1.2, fun j => (hrun.2 j).2⟩
    intro t hout
    have hp := (Tester.previous_iff hprev t).mp hout
    cases t with
    | zero => exact hp.elim
    | succ t => exact ih hs ρ hr₁ t hp
  | since a b iha ihb =>
    have hr₁ : (compileCore ids O a ρ).IsRun σ (fun t => (q t).1.1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
    have hr₂ : (compileCore ids O b ρ).IsRun σ (fun t => (q t).1.2) := ⟨hrun.1.2.1, fun t => (hrun.2 t).2.1⟩
    have hsince : Tester.Since
        (fun j => (compileCore ids O a ρ).out (σ j) (q j).1.1)
        (fun j => (compileCore ids O b ρ).out (σ j) (q j).1.2)
        (fun j => (q j).2.val) := ⟨hrun.1.2.2, fun j => (hrun.2 j).2.2⟩
    intro t hout
    obtain ⟨j, hj, hb, hprev⟩ := (Tester.since_iff hsince t).mp hout
    exact ⟨j, hj, ihb hs.2 ρ hr₂ j hb, fun k hjk hkt => iha hs.1 ρ hr₁ k (hprev k hjk hkt)⟩
  | quant q0 d a ih =>
    cases q0 with
    | all =>
      intro t hout x hx
      have hrx : (compileCore ids O a (ρ.push {x})).IsRun σ (fun j => q j x) :=
        ⟨hrun.1 x, fun j => hrun.2 j x⟩
      exact ih hs (ρ.push {x}) hrx t (hout x hx)
    | some =>
      rintro t ⟨x, hx, hox⟩
      have hrx : (compileCore ids O a (ρ.push {x})).IsRun σ (fun j => q j x) :=
        ⟨hrun.1 x, fun j => hrun.2 j x⟩
      exact ⟨x, hx, ih hs (ρ.push {x}) hrx t hox⟩
    | no =>
      exact fun t => (compileCore_fairnessFree_exact ids O σ (.quant .no d a) hs ρ hrun t).mp
    | one =>
      exact fun t => (compileCore_fairnessFree_exact ids O σ (.quant .one d a) hs ρ hrun t).mp
    | lone =>
      exact fun t => (compileCore_fairnessFree_exact ids O σ (.quant .lone d a) hs ρ hrun t).mp
  | letSet d a ih =>
    intro t hout
    have hrx : (compileCore ids O a (ρ.push (O.domain d ρ (σ t)))).IsRun σ
        (fun j => q j (O.domain d ρ (σ t))) :=
      ⟨hrun.1 _, fun j => hrun.2 j _⟩
    exact ih hs (ρ.push (O.domain d ρ (σ t))) hrx t hout
  | eventually _ | strongUntil _ _ => exact hs.elim

/-! ## 4. Deterministic past and safety assertion compiler -/

-- [impl->req~behavioral-k-induction~1]
/-- A deterministic 1-step monitor over base states `S`, directly attachable via
`System.extendDet`. -/
structure DetMonitor (S : Type u) where
  Aux : Type u
  m0 : S → Aux
  mStep : S → Aux → S → Aux
  out : S → Aux → Prop

namespace DetMonitor
variable {S : Type u}

def eval (M : DetMonitor S) (σ : Nat → S) (t : Nat) : Prop :=
  M.out (σ t) (System.detSeq M.m0 M.mStep σ t)

def ofPred (p : S → Prop) : DetMonitor S where
  Aux := PUnit
  m0 _ := PUnit.unit
  mStep _ _ _ := PUnit.unit
  out s _ := p s

def not (M : DetMonitor S) : DetMonitor S where
  Aux := M.Aux
  m0 := M.m0
  mStep := M.mStep
  out s q := ¬ M.out s q

def and (M₁ M₂ : DetMonitor S) : DetMonitor S where
  Aux := M₁.Aux × M₂.Aux
  m0 s := (M₁.m0 s, M₂.m0 s)
  mStep s q s' := (M₁.mStep s q.1 s', M₂.mStep s q.2 s')
  out s q := M₁.out s q.1 ∧ M₂.out s q.2

def or (M₁ M₂ : DetMonitor S) : DetMonitor S where
  Aux := M₁.Aux × M₂.Aux
  m0 s := (M₁.m0 s, M₂.m0 s)
  mStep s q s' := (M₁.mStep s q.1 s', M₂.mStep s q.2 s')
  out s q := M₁.out s q.1 ∨ M₂.out s q.2

def previous (M : DetMonitor S) : DetMonitor S where
  Aux := M.Aux × PropBox.{u}
  m0 s := (M.m0 s, PropBox.mk False)
  mStep s q s' := (M.mStep s q.1 s', PropBox.mk (M.out s q.1))
  out _ q := q.2.val

def since (M₁ M₂ : DetMonitor S) : DetMonitor S where
  Aux := (M₁.Aux × M₂.Aux) × PropBox.{u}
  m0 s := ((M₁.m0 s, M₂.m0 s), PropBox.mk (M₂.out s (M₂.m0 s)))
  mStep s q s' :=
    let q₁' := M₁.mStep s q.1.1 s'
    let q₂' := M₂.mStep s q.1.2 s'
    ((q₁', q₂'), PropBox.mk (M₂.out s' q₂' ∨ (M₁.out s' q₁' ∧ q.2.val)))
  out _ q := q.2.val

def quant {U : Type u} (q : Quantifier) (dom : S → Set U) (M : U → DetMonitor S) : DetMonitor S where
  Aux := (x : U) → (M x).Aux
  m0 s x := (M x).m0 s
  mStep s f s' x := (M x).mStep s (f x) s'
  out s f := q.eval (dom s) (fun x => (M x).out s (f x))

def letSet {U : Type u} (dom : S → Set U) (M : Set U → DetMonitor S) : DetMonitor S where
  Aux := (X : Set U) → (M X).Aux
  m0 s X := (M X).m0 s
  mStep s f s' X := (M X).mStep s (f X) s'
  out s f := (M (dom s)).out s (f (dom s))

def forallFamily {I : Type u} (M : I → DetMonitor S) : DetMonitor S where
  Aux := (i : I) → (M i).Aux
  m0 s i := (M i).m0 s
  mStep s f s' i := (M i).mStep s (f i) s'
  out s f := ∀ i, (M i).out s (f i)

-- [proof->req~behavioral-k-induction~1]
private theorem detSeq_and_fst (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.and M₂).m0 (M₁.and M₂).mStep σ t).1 = System.detSeq M₁.m0 M₁.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₁.mStep (σ t) x (σ (t + 1))) ih

private theorem detSeq_and_snd (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.and M₂).m0 (M₁.and M₂).mStep σ t).2 = System.detSeq M₂.m0 M₂.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₂.mStep (σ t) x (σ (t + 1))) ih

private theorem detSeq_or_fst (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.or M₂).m0 (M₁.or M₂).mStep σ t).1 = System.detSeq M₁.m0 M₁.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₁.mStep (σ t) x (σ (t + 1))) ih

private theorem detSeq_or_snd (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.or M₂).m0 (M₁.or M₂).mStep σ t).2 = System.detSeq M₂.m0 M₂.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₂.mStep (σ t) x (σ (t + 1))) ih

private theorem detSeq_previous_fst (M : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq M.previous.m0 M.previous.mStep σ t).1 = System.detSeq M.m0 M.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M.mStep (σ t) x (σ (t + 1))) ih

theorem eval_previous (M : DetMonitor S) (σ : Nat → S) (t : Nat) :
    M.previous.eval σ t ↔ Temporal.previous (M.eval σ) t := by
  cases t with
  | zero => rfl
  | succ t =>
    change M.out (σ t) (System.detSeq M.previous.m0 M.previous.mStep σ t).1 ↔ M.eval σ t
    rw [detSeq_previous_fst]
    rfl

private theorem detSeq_since_fst (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.since M₂).m0 (M₁.since M₂).mStep σ t).1.1 = System.detSeq M₁.m0 M₁.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₁.mStep (σ t) x (σ (t + 1))) ih

private theorem detSeq_since_snd (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (System.detSeq (M₁.since M₂).m0 (M₁.since M₂).mStep σ t).1.2 = System.detSeq M₂.m0 M₂.mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => M₂.mStep (σ t) x (σ (t + 1))) ih

theorem eval_since (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (M₁.since M₂).eval σ t ↔ Temporal.since (M₁.eval σ) (M₂.eval σ) t := by
  induction t with
  | zero =>
    simp [eval, DetMonitor.since, PropBox.mk, PropBox.val]
  | succ t ih =>
    rw [Temporal.since_succ]
    change M₂.out (σ (t + 1)) (M₂.mStep (σ t) (System.detSeq (M₁.since M₂).m0 (M₁.since M₂).mStep σ t).1.2 (σ (t + 1))) ∨
      (M₁.out (σ (t + 1)) (M₁.mStep (σ t) (System.detSeq (M₁.since M₂).m0 (M₁.since M₂).mStep σ t).1.1 (σ (t + 1))) ∧
        (M₁.since M₂).eval σ t) ↔ _
    rw [detSeq_since_fst, detSeq_since_snd, ih]
    rfl

private theorem detSeq_quant {U : Type u} (q : Quantifier) (dom : S → Set U)
    (M : U → DetMonitor S) (σ : Nat → S) (t : Nat) (x : U) :
    System.detSeq (quant q dom M).m0 (quant q dom M).mStep σ t x =
      System.detSeq (M x).m0 (M x).mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun y => (M x).mStep (σ t) y (σ (t + 1))) ih

private theorem detSeq_letSet {U : Type u} (dom : S → Set U)
    (M : Set U → DetMonitor S) (σ : Nat → S) (t : Nat) (X : Set U) :
    System.detSeq (letSet dom M).m0 (letSet dom M).mStep σ t X =
      System.detSeq (M X).m0 (M X).mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun y => (M X).mStep (σ t) y (σ (t + 1))) ih

private theorem detSeq_forallFamily {I : Type u} (M : I → DetMonitor S)
    (σ : Nat → S) (t : Nat) (i : I) :
    System.detSeq (forallFamily M).m0 (forallFamily M).mStep σ t i =
      System.detSeq (M i).m0 (M i).mStep σ t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun y => (M i).mStep (σ t) y (σ (t + 1))) ih

theorem eval_and (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (M₁.and M₂).eval σ t ↔ M₁.eval σ t ∧ M₂.eval σ t := by
  change M₁.out (σ t) (System.detSeq (M₁.and M₂).m0 (M₁.and M₂).mStep σ t).1 ∧
    M₂.out (σ t) (System.detSeq (M₁.and M₂).m0 (M₁.and M₂).mStep σ t).2 ↔ _
  rw [detSeq_and_fst, detSeq_and_snd]
  rfl

theorem eval_or (M₁ M₂ : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (M₁.or M₂).eval σ t ↔ M₁.eval σ t ∨ M₂.eval σ t := by
  change M₁.out (σ t) (System.detSeq (M₁.or M₂).m0 (M₁.or M₂).mStep σ t).1 ∨
    M₂.out (σ t) (System.detSeq (M₁.or M₂).m0 (M₁.or M₂).mStep σ t).2 ↔ _
  rw [detSeq_or_fst, detSeq_or_snd]
  rfl

theorem eval_not (M : DetMonitor S) (σ : Nat → S) (t : Nat) :
    M.not.eval σ t ↔ ¬ M.eval σ t := Iff.rfl

theorem eval_quant {U : Type u} (q : Quantifier) (dom : S → Set U)
    (M : U → DetMonitor S) (σ : Nat → S) (t : Nat) :
    (quant q dom M).eval σ t ↔ q.eval (dom (σ t)) (fun x => (M x).eval σ t) := by
  change q.eval (dom (σ t)) (fun x => (M x).out (σ t) (System.detSeq (quant q dom M).m0 (quant q dom M).mStep σ t x)) ↔ _
  refine Quantifier.congr q (dom (σ t)) (fun x _ => ?_)
  rw [detSeq_quant]
  rfl

theorem eval_letSet {U : Type u} (dom : S → Set U)
    (M : Set U → DetMonitor S) (σ : Nat → S) (t : Nat) :
    (letSet dom M).eval σ t ↔ (M (dom (σ t))).eval σ t := by
  change (M (dom (σ t))).out (σ t) (System.detSeq (letSet dom M).m0 (letSet dom M).mStep σ t (dom (σ t))) ↔ _
  rw [detSeq_letSet]
  rfl

theorem eval_forallFamily {I : Type u} (M : I → DetMonitor S)
    (σ : Nat → S) (t : Nat) :
    (forallFamily M).eval σ t ↔ ∀ i, (M i).eval σ t := by
  change (∀ i, (M i).out (σ t) (System.detSeq (forallFamily M).m0 (forallFamily M).mStep σ t i)) ↔ _
  refine forall_congr' (fun i => ?_)
  rw [detSeq_forallFamily]
  rfl

end DetMonitor

-- [impl->req~behavioral-k-induction~1]
/-- Deterministic 1-step monitor compiler for every `IsPastOnly` `Core` formula. -/
noncomputable def compilePastDet {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U) :
    ∀ {n : Nat} (a : Core A D n), CoreFragments.IsPastOnly a →
      Environment U n → DetMonitor (TraceState C U)
  | _, .truth, _, _ => .ofPred (fun _ => True)
  | _, .atom (.source a), _, ρ => .ofPred (fun s => O.atom a ρ s)
  | _, .atom .parentPresent, _, ρ => .ofPred (stateParentPresent ids ρ.this)
  | _, .atom .contextPresent, _, ρ => .ofPred (fun s => ρ.this ∈ s.live)
  | _, .atom .starts, _, ρ =>
      .and (.ofPred (fun s => ρ.this ∈ s.live))
        (.not (.previous (.ofPred (fun s => ρ.this ∈ s.live))))
  | _, .atom .ends, h, _ => h.elim
  | _, .not a, h, ρ => (compilePastDet ids O a h ρ).not
  | _, .and a b, h, ρ => (compilePastDet ids O a h.1 ρ).and (compilePastDet ids O b h.2 ρ)
  | _, .or a b, h, ρ => (compilePastDet ids O a h.1 ρ).or (compilePastDet ids O b h.2 ρ)
  | _, .previous a, h, ρ => (compilePastDet ids O a h ρ).previous
  | _, .since a b, h, ρ => (compilePastDet ids O a h.1 ρ).since (compilePastDet ids O b h.2 ρ)
  | _, .quant q d a, h, ρ => .quant q (O.domain d ρ) (fun x => compilePastDet ids O a h (ρ.push {x}))
  | _, .letSet d a, h, ρ => .letSet (O.domain d ρ) (fun X => compilePastDet ids O a h (ρ.push X))
  | _, .next _, h, _ => h.elim
  | _, .always _, h, _ => h.elim
  | _, .weakUntil _ _, h, _ => h.elim
  | _, .eventually _, h, _ => h.elim
  | _, .strongUntil _ _, h, _ => h.elim

-- [proof->req~behavioral-k-induction~1]
/-- Exact deterministic agreement for every `IsPastOnly` `Core` formula. -/
theorem compilePastDet_exact {A D : Nat → Type} {C : Type} {U : Type u}
    (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n)
    (hp : CoreFragments.IsPastOnly a) (ρ : Environment U n) (t : Nat) :
    (compilePastDet ids O a hp ρ).eval σ t ↔
      a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  let τ := toTrace ids σ
  let obs := O.toObservation τ
  induction a generalizing t with
  | truth => rfl
  | atom atAtom =>
    cases atAtom with
    | source _ | parentPresent | contextPresent => rfl
    | starts =>
      have h1 : (DetMonitor.ofPred (fun s : TraceState C U => ρ.this ∈ s.live)).previous.eval σ t ↔
          Temporal.previous (fun j => ρ.this ∈ (σ j).live) t :=
        DetMonitor.eval_previous _ σ t
      have h2 : (compilePastDet ids O (.atom .starts) hp ρ).eval σ t ↔
          ρ.this ∈ (σ t).live ∧ ¬ (DetMonitor.ofPred (fun s : TraceState C U => ρ.this ∈ s.live)).previous.eval σ t := by
        rw [compilePastDet, DetMonitor.eval_and, DetMonitor.eval_not]
        rfl
      exact h2.trans ((and_congr Iff.rfl (not_congr h1)).trans (Tester.starts_iff_previous τ ρ.this t).symm)
    | ends => exact hp.elim
  | not a ih =>
    exact not_congr (ih hp ρ t)
  | and a b iha ihb =>
    rw [compilePastDet, DetMonitor.eval_and]
    exact and_congr (iha hp.1 ρ t) (ihb hp.2 ρ t)
  | or a b iha ihb =>
    rw [compilePastDet, DetMonitor.eval_or]
    exact or_congr (iha hp.1 ρ t) (ihb hp.2 ρ t)
  | previous a ih =>
    rw [compilePastDet, DetMonitor.eval_previous]
    cases t with
    | zero => rfl
    | succ t => exact ih hp ρ t
  | since a b iha ihb =>
    rw [compilePastDet, DetMonitor.eval_since]
    constructor
    · rintro ⟨j, hj, hb, hprev⟩
      exact ⟨j, hj, (ihb hp.2 ρ j).mp hb, fun k hjk hkt => (iha hp.1 ρ k).mp (hprev k hjk hkt)⟩
    · rintro ⟨j, hj, hb, hprev⟩
      exact ⟨j, hj, (ihb hp.2 ρ j).mpr hb, fun k hjk hkt => (iha hp.1 ρ k).mpr (hprev k hjk hkt)⟩
  | quant q d a ih =>
    rw [compilePastDet, DetMonitor.eval_quant]
    exact Quantifier.congr q (O.domain d ρ (σ t)) (fun x _ => ih hp (ρ.push {x}) t)
  | letSet d a ih =>
    rw [compilePastDet, DetMonitor.eval_letSet]
    exact ih hp (ρ.push (O.domain d ρ (σ t))) t
  | next _ | always _ | weakUntil _ _ | eventually _ | strongUntil _ _ => exact hp.elim

-- [impl->req~behavioral-k-induction~1]
/-- Compositional grammar of attached safety assertions compiled deterministically
via `SafetyDuality` and `compilePastDet` (zero nondeterministic prophecy). -/
inductive SafetySpec (A D : Nat → Type) (C : Type) (U : Type u) where
  | past (contexts : TraceState C U → Set U) (body : Core A D 0) (hp : CoreFragments.IsPastOnly body)
  | lifetimeNext (contexts : TraceState C U → Set U) (body : Core A D 0) (hp : CoreFragments.IsPastOnly body)
  | lifetimeAlways (contexts : TraceState C U → Set U) (body : Core A D 0) (hp : CoreFragments.IsPastOnly body)
  | lifetimeWeakUntil (contexts : TraceState C U → Set U) (a b : Core A D 0)
      (ha : CoreFragments.IsPastOnly a) (hb : CoreFragments.IsPastOnly b)
  | finallySpec (contexts : TraceState C U → Set U) (body : Core A D 0) (hp : CoreFragments.IsPastOnly body)
  | conj (s₁ s₂ : SafetySpec A D C U)

namespace SafetySpec
variable {A D : Nat → Type} {C : Type} {U : Type u}

noncomputable def Holds (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) : SafetySpec A D C U → Prop
  | .past ctx body _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t
  | .lifetimeNext ctx body _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        Lifetime.next ((toTrace ids σ).ParentPresent x)
          (fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j) t
  | .lifetimeAlways ctx body _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        Lifetime.always ((toTrace ids σ).ParentPresent x)
          (fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j) t
  | .lifetimeWeakUntil ctx a b _ _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        Lifetime.weakUntil ((toTrace ids σ).ParentPresent x)
          (fun j => a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)
          (fun j => b.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j) t
  | .finallySpec ctx body _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        (toTrace ids σ).Ends t x →
          body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t
  | .conj s₁ s₂ => s₁.Holds ids O σ ∧ s₂.Holds ids O σ

/-- Compile any `SafetySpec` into a 100% deterministic `DetMonitor` whose
state invariant `∀ t, out (σ t) (detSeq ... σ t)` is EXACTLY equivalent (`↔`)
to `spec.Holds ids O σ`. -/
noncomputable def compile (ids : Identities C U) (O : StateLocalObs A D C U) :
    SafetySpec A D C U → DetMonitor (TraceState C U)
  | .past ctx body hp =>
      DetMonitor.forallFamily (fun x : U =>
        let g : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ ctx s ∧ x ∈ s.live)
        let m := compilePastDet ids O body hp (.closed x)
        .or (.not g) m)
  | .lifetimeNext ctx body hp =>
      DetMonitor.forallFamily (fun x : U =>
        let g : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ ctx s ∧ x ∈ s.live)
        let P : DetMonitor (TraceState C U) := .ofPred (stateParentPresent ids x)
        let m := compilePastDet ids O body hp (.closed x)
        .or (.not (.and g.previous P)) m)
  | .lifetimeAlways ctx body hp =>
      DetMonitor.forallFamily (fun x : U =>
        let g : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ ctx s ∧ x ∈ s.live)
        let P : DetMonitor (TraceState C U) := .ofPred (stateParentPresent ids x)
        let onceP := P.since (.and P g)
        let m := compilePastDet ids O body hp (.closed x)
        .or (.not onceP) m)
  | .lifetimeWeakUntil ctx a b ha hb =>
      DetMonitor.forallFamily (fun x : U =>
        let g : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ ctx s ∧ x ∈ s.live)
        let P : DetMonitor (TraceState C U) := .ofPred (stateParentPresent ids x)
        let ma := compilePastDet ids O a ha (.closed x)
        let mb := compilePastDet ids O b hb (.closed x)
        let pending := (P.and (.not mb)).since (.and g (P.and (.not mb)))
        .or (.not pending) ma)
  | .finallySpec ctx body hp =>
      DetMonitor.forallFamily (fun x : U =>
        let g : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ ctx s ∧ x ∈ s.live)
        let alive : DetMonitor (TraceState C U) := .ofPred (fun s => x ∈ s.live)
        let m := compilePastDet ids O body hp (.closed x)
        .or (.not (.and g.previous (.not alive))) m.previous)
  | .conj s₁ s₂ => (s₁.compile ids O).and (s₂.compile ids O)

-- [proof->req~behavioral-k-induction~1]
private theorem eval_or_not_imp {S : Type u} (A B : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (A.not.or B).eval σ t ↔ (A.eval σ t → B.eval σ t) := by
  classical
  rw [DetMonitor.eval_or, DetMonitor.eval_not, imp_iff_not_or]

private theorem eval_and_iff {S : Type u} (A B : DetMonitor S) (σ : Nat → S) (t : Nat) :
    (A.and B).eval σ t ↔ A.eval σ t ∧ B.eval σ t :=
  DetMonitor.eval_and A B σ t

private theorem eval_not_iff {S : Type u} (A : DetMonitor S) (σ : Nat → S) (t : Nat) :
    A.not.eval σ t ↔ ¬ A.eval σ t := Iff.rfl

private theorem eval_forallFamily_iff {S : Type u} {I : Type u} (M : I → DetMonitor S)
    (σ : Nat → S) (t : Nat) :
    (DetMonitor.forallFamily M).eval σ t ↔ ∀ i, (M i).eval σ t :=
  DetMonitor.eval_forallFamily M σ t

/-- Exact deterministic compilation theorem for `SafetySpec`:
holding invariantly across all `t` is equivalent (`↔`) to `spec.Holds`. -/
theorem compile_exact (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) (spec : SafetySpec A D C U) :
    (∀ t, (spec.compile ids O).eval σ t) ↔ spec.Holds ids O σ := by
  induction spec with
  | past ctx body hp =>
    simp only [compile, Holds, eval_forallFamily_iff, eval_or_not_imp, compilePastDet_exact]
    constructor
    · intro h t x hctx hlive
      exact h t x ⟨hctx, hlive⟩
    · rintro h t x ⟨hctx, hlive⟩
      exact h t x hctx hlive
  | lifetimeNext ctx body hp =>
    simp only [compile, Holds, eval_forallFamily_iff, eval_or_not_imp, eval_and_iff,
      DetMonitor.eval_previous]
    rw [forall_comm]
    conv_rhs => rw [forall_comm]
    refine forall_congr' (fun x => ?_)
    have hprev_fn : (DetMonitor.ofPred (fun s : TraceState C U => x ∈ ctx s ∧ x ∈ s.live)).eval σ =
        fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live := rfl
    have hP_fn : ∀ t, (DetMonitor.ofPred (stateParentPresent ids x)).eval σ t =
        (toTrace ids σ).ParentPresent x t := fun _ => rfl
    have hbody : ∀ t, (compilePastDet ids O body hp (.closed x)).eval σ t ↔
        body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t :=
      fun t => compilePastDet_exact ids O σ body hp (.closed x) t
    simp only [hprev_fn, hP_fn, hbody]
    exact (SafetyDuality.forall_lifetime_next_iff
        (fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live)
        ((toTrace ids σ).ParentPresent x)
        (fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)).symm.trans
      ⟨fun h t hctx hlive => h t ⟨hctx, hlive⟩, fun h t ⟨hctx, hlive⟩ => h t hctx hlive⟩
  | lifetimeAlways ctx body hp =>
    simp only [compile, Holds, eval_forallFamily_iff, eval_or_not_imp, DetMonitor.eval_since]
    rw [forall_comm]
    conv_rhs => rw [forall_comm]
    refine forall_congr' (fun x => ?_)
    have hP_fn : (DetMonitor.ofPred (stateParentPresent ids x)).eval σ =
        (toTrace ids σ).ParentPresent x := rfl
    have hPg_fn : ((DetMonitor.ofPred (stateParentPresent ids x)).and
        (.ofPred (fun s : TraceState C U => x ∈ ctx s ∧ x ∈ s.live))).eval σ =
        fun j => (toTrace ids σ).ParentPresent x j ∧ (x ∈ ctx (σ j) ∧ x ∈ (σ j).live) := by
      funext j
      exact propext (eval_and_iff _ _ σ j)
    have hbody : ∀ t, (compilePastDet ids O body hp (.closed x)).eval σ t ↔
        body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t :=
      fun t => compilePastDet_exact ids O σ body hp (.closed x) t
    have honce : ∀ t, Temporal.since ((toTrace ids σ).ParentPresent x)
        (fun j => (toTrace ids σ).ParentPresent x j ∧ (x ∈ ctx (σ j) ∧ x ∈ (σ j).live)) t ↔
        Lifetime.once ((toTrace ids σ).ParentPresent x) (fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live) t :=
      fun t => (Lifetime.once_lower _ _ t).symm
    simp only [hP_fn, hPg_fn, hbody, honce]
    exact (SafetyDuality.forall_lifetime_always_iff
        (fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live)
        ((toTrace ids σ).ParentPresent x)
        (fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)).symm.trans
      ⟨fun h t hctx hlive => h t ⟨hctx, hlive⟩, fun h t ⟨hctx, hlive⟩ => h t hctx hlive⟩
  | lifetimeWeakUntil ctx a b ha hb =>
    simp only [compile, Holds, eval_forallFamily_iff, eval_or_not_imp, DetMonitor.eval_since]
    rw [forall_comm]
    conv_rhs => rw [forall_comm]
    refine forall_congr' (fun x => ?_)
    have ha' : ∀ t, (compilePastDet ids O a ha (.closed x)).eval σ t ↔
        a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t :=
      fun t => compilePastDet_exact ids O σ a ha (.closed x) t
    have h1_fn : ((DetMonitor.ofPred (stateParentPresent ids x)).and
        (compilePastDet ids O b hb (.closed x)).not).eval σ =
        fun j => (toTrace ids σ).ParentPresent x j ∧
          ¬ b.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j := by
      funext j
      exact propext ((eval_and_iff _ _ σ j).trans (and_congr Iff.rfl (not_congr (compilePastDet_exact ids O σ b hb (.closed x) j))))
    have h2_fn : ((DetMonitor.ofPred (fun s : TraceState C U => x ∈ ctx s ∧ x ∈ s.live)).and
        ((DetMonitor.ofPred (stateParentPresent ids x)).and
          (compilePastDet ids O b hb (.closed x)).not)).eval σ =
        fun j => (x ∈ ctx (σ j) ∧ x ∈ (σ j).live) ∧ (toTrace ids σ).ParentPresent x j ∧
          ¬ b.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j := by
      funext j
      exact propext ((eval_and_iff _ _ σ j).trans (and_congr Iff.rfl (by rw [congrFun h1_fn j])))
    simp only [h1_fn, h2_fn, ha']
    exact (SafetyDuality.forall_lifetime_weakUntil_iff
        (fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live)
        ((toTrace ids σ).ParentPresent x)
        (fun j => a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)
        (fun j => b.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)).symm.trans
      ⟨fun h t hctx hlive => h t ⟨hctx, hlive⟩, fun h t ⟨hctx, hlive⟩ => h t hctx hlive⟩
  | finallySpec ctx body hp =>
    simp only [compile, Holds, eval_forallFamily_iff, eval_or_not_imp, eval_and_iff,
      eval_not_iff, DetMonitor.eval_previous]
    rw [forall_comm]
    conv_rhs => rw [forall_comm]
    refine forall_congr' (fun x => ?_)
    have hg_fn : (DetMonitor.ofPred (fun s : TraceState C U => x ∈ ctx s ∧ x ∈ s.live)).eval σ =
        fun j => (x ∈ ctx (σ j) ∧ x ∈ (σ j).live) ∧ x ∈ (σ j).live := by
      funext j
      exact propext ⟨fun h => ⟨h, h.2⟩, fun h => h.1⟩
    have hal_fn : ∀ t, (DetMonitor.ofPred (fun s : TraceState C U => x ∈ s.live)).eval σ t =
        (x ∈ (σ t).live) := fun _ => rfl
    have hbody_fn : (compilePastDet ids O body hp (.closed x)).eval σ =
        fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j := by
      funext j
      exact propext (compilePastDet_exact ids O σ body hp (.closed x) j)
    simp only [hg_fn, hal_fn, hbody_fn]
    exact (SafetyDuality.forall_finally_iff
      (fun j => x ∈ (σ j).live)
      (fun j => x ∈ ctx (σ j) ∧ x ∈ (σ j).live)
      (fun j => body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) j)).symm.trans
      ⟨fun h t hctx hlive hends => h t ⟨hctx, hlive⟩ hends,
        fun h t ⟨hctx, hlive⟩ hends => h t hctx hlive hends⟩
  | conj s₁ s₂ ih₁ ih₂ =>
    simp only [compile, Holds, eval_and_iff, forall_and, ih₁, ih₂]

private theorem toTrace_ofTrace_eq (ids : Identities C U) (τ : Trace C U)
    (hids : τ.identities = ids) : toTrace ids (ofTrace τ) = τ := by
  cases τ with
  | mk tids tlive tderef =>
    have h : tids = ids := hids
    subst h
    rfl

/-- Exact bridge from any `IsPastOnly` surface `Formula` constraint (strict
`Defined` + signed truth via `checkedCore`) to `SafetySpec.past`. -/
theorem ofPast_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (body : Formula A D 0)
    (hp : CoreFragments.IsPastOnly (body.checkedCore true))
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.past ctx (body.checkedCore true) hp).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), body⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  rw [← Properties.Constraint.core_iff, Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  rfl

/-- Exact bridge from a surface `Formula.next` assertion (both strict `Defined`
and signed truth, including T2 parent-lifetime cancellation) to
`SafetySpec.lifetimeNext`. -/
theorem ofNext_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (inner : Formula A D 0)
    (hp : CoreFragments.IsPastOnly (inner.checkedCore true))
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.lifetimeNext ctx (inner.checkedCore true) hp).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), .next inner⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  rw [Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  constructor
  · intro h t x hctx hlive
    have hx := h t x hctx hlive
    refine ⟨fun hpar => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) (t + 1)).mp (hx hpar)).1,
      fun hpar => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) (t + 1)).mp (hx hpar)).2⟩
  · intro h t x hctx hlive hpar
    have ⟨hdef, htr⟩ := h t x hctx hlive
    exact (Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) (t + 1)).mpr
      ⟨hdef hpar, htr hpar⟩

/-- Exact bridge from a surface `Formula.always` assertion (both strict `Defined`
and signed truth, including T2 parent-lifetime cancellation) to
`SafetySpec.lifetimeAlways`. -/
theorem ofAlways_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (inner : Formula A D 0)
    (hp : CoreFragments.IsPastOnly (inner.checkedCore true))
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.lifetimeAlways ctx (inner.checkedCore true) hp).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), .always inner⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  rw [Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  constructor
  · intro h t x hctx hlive
    have hx := h t x hctx hlive
    refine ⟨fun j hj hth => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) j).mp (hx j hj hth)).1,
      fun j hj hth => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) j).mp (hx j hj hth)).2⟩
  · intro h t x hctx hlive j hj hth
    have ⟨hdef, htr⟩ := h t x hctx hlive
    exact (Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) j).mpr
      ⟨hdef j hj hth, htr j hj hth⟩

/-- Exact bridge from a surface `Formula.weakUntil` assertion (conjunction of
strict `Defined` via `lifetimeAlways` and T2 truth via `lifetimeWeakUntil`). -/
theorem ofWeakUntil_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (a b : Formula A D 0)
    (hd : CoreFragments.IsPastOnly (.and a.domainFormula.lower b.domainFormula.lower))
    (ha : CoreFragments.IsPastOnly ((a.normalize true).lower.mapAtoms CheckedAtom.value))
    (hb : CoreFragments.IsPastOnly ((b.normalize true).lower.mapAtoms CheckedAtom.value))
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.conj
        (SafetySpec.lifetimeAlways ctx (.and a.domainFormula.lower b.domainFormula.lower) hd)
        (SafetySpec.lifetimeWeakUntil ctx
          ((a.normalize true).lower.mapAtoms CheckedAtom.value)
          ((b.normalize true).lower.mapAtoms CheckedAtom.value) ha hb)).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), .weakUntil a b⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  have hdef_eq (x : U) (j : Nat) :
      (Core.and a.domainFormula.lower b.domainFormula.lower).eval τ (obs.toPartial τ).checked (.closed x) j ↔
        a.Defined τ (obs.toPartial τ) (.closed x) j ∧ b.Defined τ (obs.toPartial τ) (.closed x) j := by
    simp only [Core.eval, Formula.lower_agrees, Formula.domainFormula_agrees]
  have ha_eq (x : U) (j : Nat) :
      ((a.normalize true).lower.mapAtoms CheckedAtom.value).eval τ (obs.toPartial τ).checked (.closed x) j ↔
        a.denote τ (obs.toPartial τ).canonical true (.closed x) j := by
    rw [Core.mapAtoms_agrees τ (obs.toPartial τ).canonical (obs.toPartial τ).checked CheckedAtom.value
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl), Formula.normalize_lower_agrees]
  have hb_eq (x : U) (j : Nat) :
      ((b.normalize true).lower.mapAtoms CheckedAtom.value).eval τ (obs.toPartial τ).checked (.closed x) j ↔
        b.denote τ (obs.toPartial τ).canonical true (.closed x) j := by
    rw [Core.mapAtoms_agrees τ (obs.toPartial τ).canonical (obs.toPartial τ).checked CheckedAtom.value
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl), Formula.normalize_lower_agrees]
  simp only [Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  constructor
  · rintro ⟨hdef, htr⟩ t x hctx hlive
    refine ⟨fun j hj hth => (hdef_eq x j).mp (hdef t x hctx hlive j hj hth), ?_⟩
    rcases htr t x hctx hlive with halw | ⟨j, hj, hstop, hprev⟩
    · exact Or.inl (fun j hj hth => (ha_eq x j).mp (halw j hj hth))
    · exact Or.inr ⟨j, hj, hstop.imp id (hb_eq x j).mp,
        fun k hk hkj => ⟨(hprev k hk hkj).1, (ha_eq x k).mp (hprev k hk hkj).2⟩⟩
  · intro h
    refine ⟨fun t x hctx hlive j hj hth => (hdef_eq x j).mpr ((h t x hctx hlive).1 j hj hth),
      fun t x hctx hlive => ?_⟩
    rcases (h t x hctx hlive).2 with halw | ⟨j, hj, hstop, hprev⟩
    · exact Or.inl (fun j hj hth => (ha_eq x j).mpr (halw j hj hth))
    · exact Or.inr ⟨j, hj, hstop.imp id (hb_eq x j).mpr,
        fun k hk hkj => ⟨(hprev k hk hkj).1, (ha_eq x k).mpr (hprev k hk hkj).2⟩⟩

/-- Exact bridge from a surface `Formula.finally` assertion (strict `Defined`
and signed truth) to `SafetySpec.finallySpec`. -/
theorem ofFinally_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (inner : Formula A D 0)
    (hp : CoreFragments.IsPastOnly (inner.checkedCore true))
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.finallySpec ctx (inner.checkedCore true) hp).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), .finally inner⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  rw [Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  constructor
  · intro h t x hctx hlive
    have hx := h t x hctx hlive
    refine ⟨fun hends => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) t).mp (hx hends)).1,
      fun hends => ((Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) t).mp (hx hends)).2⟩
  · intro h t x hctx hlive hends
    have ⟨hdef, htr⟩ := h t x hctx hlive
    exact (Formula.checkedCore_agrees τ (obs.toPartial τ) inner true (.closed x) t).mpr
      ⟨hdef hends, htr hends⟩

end SafetySpec

/-! ## 5. Composed model compilation and end-to-end verification theorems -/

section ModelVerification
variable {A D : Nat → Type} {C : Type} {U : Type u} {B : Type u} {O : Type w}

-- [impl->req~behavioral-k-induction~1]
/-- A Clafer constraint whose context selector is state-local (covers both
`Constraint.root` and `Constraint.nested`). -/
structure StateLocalConstraint (C : Type) (A D : Nat → Type) (U : Type u) where
  contexts : TraceState C U → Set U
  body : Formula A D 0

def StateLocalConstraint.toConstraint (c : StateLocalConstraint C A D U) :
    Properties.Constraint C A D U where
  contexts τ t := c.contexts (ofTrace τ t)
  body := c.body

/-- Compose a base transition system `base` with a `CoreTester`, enforcing
`T.init`, `T.trans`, and `T.out` at every step (fairness omitted). -/
def composeTester (base : System B) (proj : B → TraceState C U)
    (T : CoreTester (TraceState C U)) : System (B × T.Aux) where
  init p := base.init p.1 ∧ T.init (proj p.1) p.2 ∧ T.out (proj p.1) p.2
  trans p q := base.trans p.1 q.1 ∧ T.trans (proj p.1) p.2 (proj q.1) q.2 ∧ T.out (proj q.1) q.2

/-- Compile an indexed family of Clafer constraints (strict `Defined` + signed
truth via `Formula.checkedCore`) into one composite `CoreTester`. -/
noncomputable def compileConstraints {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (cs : I → StateLocalConstraint C A D U) : CoreTester (TraceState C U) :=
  CoreTester.forallFamily (I := I × U)
    (fun ix s => ix.2 ∈ (cs ix.1).contexts s ∧ ix.2 ∈ s.live)
    (fun ix => compileCore ids obs.checked ((cs ix.1).body.checkedCore true) (.closed ix.2))

/-- Composed model transition system: `base` (structural + optional T1 scopes)
plus all compiled constraint testers (1-step equations enforced, fairness dropped). -/
noncomputable def compileModelSystem {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (base : System B) (proj : B → TraceState C U)
    (cs : I → StateLocalConstraint C A D U) :
    System (B × (compileConstraints ids obs cs).Aux) :=
  composeTester base proj (compileConstraints ids obs cs)

/-- A symbolic transition system `ts` soundly abstracts a Clafer model `m` on a
chosen trace domain `Domain` if every satisfying trace in `Domain` lifts to an
infinite run of `ts`. -/
structure SoundAbstraction {S : Type v} (m : Properties.Model C A D U)
    (Domain : Set (Trace C U)) (ts : System S) (proj : S → TraceState C U) : Prop where
  lift : ∀ τ, τ ∈ Domain → m.Satisfies τ →
    ∃ σ, ts.IsRun σ ∧ ∀ t, proj (σ t) = ofTrace τ t

/-- An exact abstraction additionally ensures every infinite run of `ts`
projects back to a trace in `Domain` satisfying `m`. -/
structure ExactAbstraction {S : Type v} (m : Properties.Model C A D U)
    (ids : Identities C U) (Domain : Set (Trace C U))
    (ts : System S) (proj : S → TraceState C U) : Prop
    extends SoundAbstraction m Domain ts proj where
  sound : ∀ σ, ts.IsRun σ →
    let τ := toTrace ids (fun t => proj (σ t))
    τ ∈ Domain ∧ m.Satisfies τ

/-- Base admissibility lifting (supplied by `traceSystem`, `structuralSystem`, or
`scopedSystem` in `TraceSystem.lean`). -/
structure SoundBase (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (base : System B) (proj : B → TraceState C U) : Prop where
  lift : ∀ τ, τ ∈ Domain → τ ∈ admissible →
    ∃ β, base.IsRun β ∧ ∀ t, proj (β t) = ofTrace τ t

structure ExactBase (ids : Identities C U) (admissible : Set (Trace C U))
    (Domain : Set (Trace C U)) (base : System B) (proj : B → TraceState C U) : Prop
    extends SoundBase admissible Domain base proj where
  sound : ∀ β, base.IsRun β →
    let τ := toTrace ids (fun t => proj (β t))
    τ ∈ Domain ∧ τ ∈ admissible

-- [proof->req~behavioral-k-induction~1]
/-- Compositional soundness of `compileModelSystem`: for ANY Clafer model
constraints (including `F`, `U`, `not`, `one`, `lone`, `letSet`), dropping Büchi
fairness while keeping all 1-step tester equations AUTOMATICALLY yields a
`SoundAbstraction`. -/
theorem compileModel_soundAbstraction {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U) :
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    SoundAbstraction m Domain (compileModelSystem ids obs base proj cs) (fun p => proj p.1) := by
  classical
  intro m
  constructor
  intro τ hdom ⟨hadm, hcs⟩
  have hids : τ.identities = ids := hids_dom τ hdom
  obtain ⟨β, hβ, hproj⟩ := hbase.lift τ hdom hadm
  have htrace_eq : toTrace ids (fun t => proj (β t)) = τ := by
    cases τ with
    | mk tids tlive tderef =>
      have hids' : tids = ids := hids
      subst hids'
      have hσ : (fun t => proj (β t)) = ofTrace ⟨tids, tlive, tderef⟩ := funext hproj
      rw [hσ]
      rfl
  let chosen (ix : I × U) :=
    Classical.choose (compileCore_canonical ids obs.checked (fun t => proj (β t))
      ((cs ix.1).body.checkedCore true) (.closed ix.2))
  have hspec (ix : I × U) :=
    Classical.choose_spec (compileCore_canonical ids obs.checked (fun t => proj (β t))
      ((cs ix.1).body.checkedCore true) (.closed ix.2))
  have hout : ∀ t, (compileConstraints ids obs cs).out (proj (β t)) (fun ix => chosen ix t) := by
    intro t ix ⟨hctx, hlive⟩
    have hc := hcs (cs ix.1).toConstraint ⟨ix.1, rfl⟩
    rw [← Properties.Constraint.core_iff] at hc
    have hctx' : ix.2 ∈ (cs ix.1).toConstraint.contexts τ t := by
      simpa [StateLocalConstraint.toConstraint, hproj t] using hctx
    have hlive' : ix.2 ∈ τ.live t := by
      simpa [hproj t, ofTrace] using hlive
    have heval := hc t ix.2 hctx' hlive'
    rw [← htrace_eq, ← obs.checked_toObservation] at heval
    exact ((hspec ix).2 t).mpr heval
  refine ⟨fun t => (β t, fun ix => chosen ix t),
    ⟨⟨hβ.1, fun ix => (hspec ix).1.1.1, hout 0⟩,
      fun t => ⟨hβ.2 t, fun ix => (hspec ix).1.1.2 t, hout (t + 1)⟩⟩, hproj⟩

/-- Compositional exactness of `compileModelSystem` for `IsPositiveSafety`
models: every unfair 1-step run projects back to a genuine satisfying infinite
trace of `m`, with ZERO Büchi fairness required. -/
theorem compileModel_exactAbstraction {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : ExactBase ids admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (hsafe : ∀ i, CoreFragments.IsPositiveSafety ((cs i).body.checkedCore true)) :
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ExactAbstraction m ids Domain (compileModelSystem ids obs base proj cs) (fun p => proj p.1) := by
  intro m
  refine ⟨compileModel_soundAbstraction ids obs admissible Domain hids_dom base proj hbase.toSoundBase cs, ?_⟩
  intro σ hrun
  have hβ : base.IsRun (fun t => (σ t).1) := ⟨hrun.1.1, fun t => (hrun.2 t).1⟩
  obtain ⟨hdom, hadm⟩ := hbase.sound (fun t => (σ t).1) hβ
  refine ⟨hdom, hadm, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [← Properties.Constraint.core_iff]
  intro t x hctx hlive
  have hr_ix : (compileCore ids obs.checked ((cs i).body.checkedCore true) (.closed x)).IsRun
      (fun j => proj (σ j).1) (fun j => (σ j).2 (i, x)) :=
    ⟨hrun.1.2.1 (i, x), fun j => (hrun.2 j).2.1 (i, x)⟩
  have hout_t : (compileConstraints ids obs cs).out (proj (σ t).1) (σ t).2 := by
    cases t with
    | zero => exact hrun.1.2.2
    | succ t => exact (hrun.2 t).2.2
  have hctx' : x ∈ (cs i).contexts (proj (σ t).1) := hctx
  have hlive' : x ∈ (proj (σ t).1).live := hlive
  have heval := compileCore_positiveSafety_sound ids obs.checked
    (fun j => proj (σ j).1) ((cs i).body.checkedCore true) (hsafe i) (.closed x) hr_ix t
    (hout_t (i, x) ⟨hctx', hlive'⟩)
  simpa [m, StateLocalConstraint.toConstraint, obs.checked_toObservation] using heval

/-- End-to-end compiled k-induction soundness theorem: compiles `m` via
`compileModelSystem` and attaches the deterministic `SafetySpec` monitor via
`extendDet`, deriving BOTH `SoundAbstraction` and assertion monitoring
automatically (zero manual abstraction or monitor assumptions required). -/
theorem compiled_kInduction_proves_safety {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (a : Properties.Constraint C A D U)
    (spec : SafetySpec (CheckedAtom A D) D C U)
    (hspec_imp : ∀ τ, τ ∈ Domain → spec.Holds ids obs.checked (ofTrace τ) →
      a.Holds τ (obs.toPartial τ))
    {obsProj : _ → O} {k : Nat} :
    let tsModel := compileModelSystem ids obs base proj cs
    let mon := spec.compile ids obs.checked
    let ts := tsModel.extendDet (fun p => mon.m0 (proj p.1)) (fun p q p' => mon.mStep (proj p.1) q (proj p'.1))
    let P := fun r => mon.out (proj r.1.1) r.2
    ts.ObsCongruence P obsProj →
    ts.BaseHolds P k →
    ts.SimpleStepObs obsProj P k →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.Holds τ (m.observations τ) := by
  intro tsModel mon ts P hcong hbase_k hstep_k m τ hdom hsat
  have habs := compileModel_soundAbstraction ids obs admissible Domain hids_dom base proj hbase cs
  obtain ⟨σ, hrun, hproj⟩ := habs.lift τ hdom hsat
  have hinv := ts.kInduction_obs_invariant hcong hbase_k hstep_k
  let ρ := fun t => (σ t, System.detSeq (fun p => mon.m0 (proj p.1))
    (fun p q p' => mon.mStep (proj p.1) q (proj p'.1)) σ t)
  have hρ : ts.IsRun ρ := tsModel.extendDet_lift hrun
  have hdet_eq : ∀ t, (ρ t).2 = System.detSeq mon.m0 mon.mStep (ofTrace τ) t := by
    intro t
    induction t with
    | zero => simp [ρ, hproj 0]
    | succ t ih =>
      change mon.mStep (proj (σ t).1) (ρ t).2 (proj (σ (t + 1)).1) =
        mon.mStep (ofTrace τ t) (System.detSeq mon.m0 mon.mStep (ofTrace τ) t) (ofTrace τ (t + 1))
      rw [ih, hproj t, hproj (t + 1)]
  have hmon_holds : ∀ t, mon.eval (ofTrace τ) t := by
    intro t
    have ht := hinv ρ hρ t
    have hpt : proj (ρ t).1.1 = ofTrace τ t := hproj t
    simpa [P, hpt, hdet_eq t, DetMonitor.eval] using ht
  exact hspec_imp τ hdom ((spec.compile_exact ids obs.checked (ofTrace τ)).mp hmon_holds)

/-- End-to-end compiled BMC counterexample certification for `IsPositiveSafety`
models and `SafetySpec` assertions: a finite BMC prefix on the compiled system
plus any infinite suffix certifies a genuine infinite-trace `Counterexample`. -/
theorem compiled_bmc_certifies_counterexample {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : ExactBase ids admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (hsafe : ∀ i, CoreFragments.IsPositiveSafety ((cs i).body.checkedCore true))
    (a : Properties.Constraint C A D U)
    (spec : SafetySpec (CheckedAtom A D) D C U)
    (hspec_only : ∀ τ, τ ∈ Domain → a.Holds τ (obs.toPartial τ) →
      spec.Holds ids obs.checked (ofTrace τ))
    {k : Nat} :
    let tsModel := compileModelSystem ids obs base proj cs
    let mon := spec.compile ids obs.checked
    let ts := tsModel.extendDet (fun p => mon.m0 (proj p.1)) (fun p q p' => mon.mStep (proj p.1) q (proj p'.1))
    let P := fun r => mon.out (proj r.1.1) r.2
    ∀ p, ts.IsInitPath k p → ¬ P (p k) → ts.HasSuffix (p k) →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∃ τ, τ ∈ Domain ∧ m.Counterexample a τ := by
  intro tsModel mon ts P p hp hbad hsuf m
  have hexact := compileModel_exactAbstraction ids obs admissible Domain hids_dom base proj hbase cs hsafe
  obtain ⟨ρ, hρ, hnp⟩ := ts.bmc_counterexample_of_suffix hp hbad hsuf
  have hrun : tsModel.IsRun (fun t => (ρ t).1) := tsModel.extendDet_isRun_fst hρ
  obtain ⟨hdom, hsat⟩ := hexact.sound (fun t => (ρ t).1) hrun
  let τ := toTrace ids (fun t => proj (ρ t).1.1)
  have hdet_eq : ∀ t, (ρ t).2 = System.detSeq mon.m0 mon.mStep (ofTrace τ) t := by
    intro t
    rw [tsModel.extendDet_isRun_snd hρ t]
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [System.detSeq_succ]
      rw [ih]
      rfl
  refine ⟨τ, hdom, hsat, fun hholds => ?_⟩
  have hspec := (spec.compile_exact ids obs.checked (ofTrace τ)).mpr (hspec_only τ hdom hholds)
  have hpk : P (ρ k) := by
    have hk := hspec k
    have hstate : ofTrace τ k = proj (ρ k).1.1 := rfl
    change mon.out (proj (ρ k).1.1) (ρ k).2
    rw [hdet_eq k, ← hstate]
    exact hk
  exact hnp hpk

/-- Bounded-prefix scenario impossibility on ANY `SoundAbstraction`: if no
initial path of length `k` exists (`NoInitPath k`), no infinite trace satisfies
the model plus scenario — even when `init` and shorter prefixes `< k` are
satisfiable (contradictions arising after transitions). -/
theorem noInitPath_proves_scenario_impossible {S : Type v}
    {m : Properties.Model C A D U} {Domain : Set (Trace C U)}
    {scenario : Set (Properties.Constraint C A D U)}
    {ts : System S} {proj : S → TraceState C U} {k : Nat}
    (habs : SoundAbstraction (m.withScenario scenario) Domain ts proj)
    (hno : ts.NoInitPath k) :
    ¬ ∃ τ, τ ∈ Domain ∧ m.Satisfies τ ∧ ∀ c ∈ scenario, c.Holds τ (m.observations τ) := by
  rintro ⟨τ, hdom, hsat, hsc⟩
  have hwith : (m.withScenario scenario).Satisfies τ :=
    ⟨hsat.1, fun c hc => hc.elim (hsat.2 c) (hsc c)⟩
  obtain ⟨σ, hrun, _⟩ := habs.lift τ hdom hwith
  exact ts.noRun_of_noInitPath hno σ hrun

/-- Composed scenario impossibility: compiles model + scenario via
`compileModelSystem` and uses `NoInitPath k` with zero manual abstraction. -/
theorem compiled_scenario_impossible {I J : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (sc : J → StateLocalConstraint C A D U) {k : Nat}
    (hno : (compileModelSystem ids obs base proj (Sum.elim cs sc)).NoInitPath k) :
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    let scenario : Set (Properties.Constraint C A D U) := Set.range (fun j => (sc j).toConstraint)
    ¬ ∃ τ, τ ∈ Domain ∧ m.Satisfies τ ∧ ∀ c ∈ scenario, c.Holds τ (m.observations τ) := by
  intro m scenario
  have habs_raw := compileModel_soundAbstraction ids obs admissible Domain hids_dom base proj hbase (Sum.elim cs sc)
  have hrange : Set.range (fun s : I ⊕ J => (Sum.elim cs sc s).toConstraint) =
      Set.range (fun i => (cs i).toConstraint) ∪ Set.range (fun j => (sc j).toConstraint) := by
    ext c
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  have habs : SoundAbstraction (m.withScenario scenario) Domain
      (compileModelSystem ids obs base proj (Sum.elim cs sc)) (fun p => proj p.1) := by
    simpa [Properties.Model.withScenario, m, scenario, hrange] using habs_raw
  exact noInitPath_proves_scenario_impossible habs hno

/-- Generic k-induction soundness over any user-supplied abstraction/monitor
(kept for downstream modular proofs alongside `compiled_kInduction_proves_safety`). -/
def SoundAssertionMonitor {S : Type v} (m : Properties.Model C A D U)
    (a : Properties.Constraint C A D U)
    (ts : System S) (proj : S → TraceState C U) (P : S → Prop) : Prop :=
  ∀ τ σ, m.Satisfies τ → ts.IsRun σ → (∀ t, proj (σ t) = ofTrace τ t) →
    (∀ t, P (σ t)) → a.Holds τ (m.observations τ)

def SoundDefinedMonitor {S : Type v} (m : Properties.Model C A D U)
    (a : Properties.Constraint C A D U)
    (ts : System S) (proj : S → TraceState C U) (Pdef : S → Prop) : Prop :=
  ∀ τ σ, m.Satisfies τ → ts.IsRun σ → (∀ t, proj (σ t) = ofTrace τ t) →
    (∀ t, Pdef (σ t)) →
    ∀ t x, x ∈ a.contexts τ t → x ∈ τ.live t →
      a.body.Defined τ (m.observations τ) (.closed x) t

def SoundTruthMonitor {S : Type v} (m : Properties.Model C A D U)
    (a : Properties.Constraint C A D U)
    (ts : System S) (proj : S → TraceState C U) (Ptruth : S → Prop) : Prop :=
  ∀ τ σ, m.Satisfies τ → ts.IsRun σ → (∀ t, proj (σ t) = ofTrace τ t) →
    (∀ t, Ptruth (σ t)) →
    ∀ t x, x ∈ a.contexts τ t → x ∈ τ.live t →
      (a.body.normalize true).lower.eval τ (m.observations τ).canonical (.closed x) t

theorem kInduction_proves_assertion {S : Type v}
    {m : Properties.Model C A D U} {Domain : Set (Trace C U)}
    {a : Properties.Constraint C A D U}
    {ts : System S} {proj : S → TraceState C U}
    {P : S → Prop} {obs : S → O} {k : Nat}
    (habs : SoundAbstraction m Domain ts proj)
    (hmon : SoundAssertionMonitor m a ts proj P)
    (hcong : ts.ObsCongruence P obs)
    (hbase : ts.BaseHolds P k)
    (hstep : ts.SimpleStepObs obs P k) :
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.Holds τ (m.observations τ) := by
  intro τ hdom hsat
  obtain ⟨σ, hrun, hproj⟩ := habs.lift τ hdom hsat
  have hinv : ts.Invariant P := ts.kInduction_obs_invariant hcong hbase hstep
  exact hmon τ σ hsat hrun hproj (hinv σ hrun)

theorem kInduction_proves_assertion_split {S : Type v}
    {m : Properties.Model C A D U} {Domain : Set (Trace C U)}
    {a : Properties.Constraint C A D U}
    {ts : System S} {proj : S → TraceState C U}
    {Pdef Ptruth : S → Prop} {obs₁ obs₂ : S → O} {k₁ k₂ : Nat}
    (habs : SoundAbstraction m Domain ts proj)
    (hdef : SoundDefinedMonitor m a ts proj Pdef)
    (htruth : SoundTruthMonitor m a ts proj Ptruth)
    (hcong₁ : ts.ObsCongruence Pdef obs₁)
    (hbase₁ : ts.BaseHolds Pdef k₁)
    (hstep₁ : ts.SimpleStepObs obs₁ Pdef k₁)
    (hcong₂ : ts.ObsCongruence Ptruth obs₂)
    (hbase₂ : ts.BaseHolds Ptruth k₂)
    (hstep₂ : ts.SimpleStepObs obs₂ Ptruth k₂) :
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.Holds τ (m.observations τ) := by
  intro τ hdom hsat
  obtain ⟨σ, hrun, hproj⟩ := habs.lift τ hdom hsat
  have hinv₁ : ts.Invariant Pdef := ts.kInduction_obs_invariant hcong₁ hbase₁ hstep₁
  have hinv₂ : ts.Invariant Ptruth := ts.kInduction_obs_invariant hcong₂ hbase₂ hstep₂
  rw [Properties.Constraint.lowered]
  intro t x hx hlive
  exact ⟨hdef τ σ hsat hrun hproj (hinv₁ σ hrun) t x hx hlive,
    htruth τ σ hsat hrun hproj (hinv₂ σ hrun) t x hx hlive⟩

theorem bmc_certifies_counterexample {S : Type v}
    {m : Properties.Model C A D U} {ids : Identities C U} {Domain : Set (Trace C U)}
    {a : Properties.Constraint C A D U}
    {ts : System S} {proj : S → TraceState C U}
    {P : S → Prop} {k : Nat} {p : Nat → S}
    (hexact : ExactAbstraction m ids Domain ts proj)
    (hrefute : ∀ σ, ts.IsRun σ → (∃ t, ¬ P (σ t)) →
      ¬ a.Holds (toTrace ids (fun t => proj (σ t)))
        (m.observations (toTrace ids (fun t => proj (σ t)))))
    (hp : ts.IsInitPath k p)
    (hbad : ¬ P (p k))
    (hsuf : ts.HasSuffix (p k)) :
    ∃ τ, τ ∈ Domain ∧ m.Counterexample a τ := by
  obtain ⟨σ, hrun, hnp⟩ := ts.bmc_counterexample_of_suffix hp hbad hsuf
  have hproj := hexact.sound σ hrun
  exact ⟨toTrace ids (fun t => proj (σ t)), hproj.1, hproj.2, hrefute σ hrun ⟨k, hnp⟩⟩

/-! ## 6. Composed generalized Büchi `l2s` verification for full LTL assertions -/

-- [impl->req~behavioral-k-induction~1]
/-- Compile a single Clafer assertion (strict `Defined` + signed truth via
`Formula.checkedCore`) into a `CoreTester` over all context instances `x : U`. -/
noncomputable def compileAssertionTester (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (a : StateLocalConstraint C A D U) : CoreTester (TraceState C U) :=
  CoreTester.forallFamily (I := U)
    (fun x s => x ∈ a.contexts s ∧ x ∈ s.live)
    (fun x => compileCore ids obs.checked (a.body.checkedCore true) (.closed x))

/-- Combined model + assertion temporal-tester transition system for generalized Büchi `l2s`:
enforces `compileModelSystem` (`T_model.init`, `T_model.trans`, `T_model.out`) together with
the 1-step equations (`T_assert.init`, `T_assert.trans`) of the assertion tester without
constraining `T_assert.out` to hold. -/
noncomputable def compileFairProduct {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (base : System B) (proj : B → TraceState C U)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U) :
    System ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) where
  init r :=
    (compileModelSystem ids obs base proj cs).init r.1 ∧
    (compileAssertionTester ids obs a).init (proj r.1.1) r.2
  trans r r' :=
    (compileModelSystem ids obs base proj cs).trans r.1 r'.1 ∧
    (compileAssertionTester ids obs a).trans (proj r.1.1) r.2 (proj r'.1.1) r'.2

/-- Violation predicate of `compileFairProduct`: the assertion tester's output is false
at the current state (meaning either strict `Defined` or signed truth fails for some live
context instance). -/
def compileFairProduct_viol {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (proj : B → TraceState C U)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U)
    (r : (B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) :
    Prop :=
  ¬ (compileAssertionTester ids obs a).out (proj r.1.1) r.2

-- [proof->req~behavioral-k-induction~1]
/-- End-to-end finite-state generalized Büchi `l2s` proof soundness for arbitrary Clafer
LTL assertions (including liveness `F`, `U`, `GF`, `FG`, safety under fair models, and
strict `Defined`): if `¬ l2sBad` is reach-invariant on `l2sSystem` over a finite observable
quotient `O` with any finite subset of model/assertion Büchi fairness signals `fair`, then
every satisfying trace in `Domain` satisfies assertion `a`. -/
theorem compiled_l2s_proves_assertion {I : Type u} [Fintype O] (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1.1) r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f (proj r.1.1) r.2 → fair idx r)) :
    let ts := compileFairProduct ids obs base proj cs a
    let viol := compileFairProduct_viol ids obs proj cs a
    (ts.l2sSystem obsProj fair viol).ReachInvariant (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.toConstraint.Holds τ (m.observations τ) := by
  classical
  intro ts viol hinv m τ hdom ⟨hadm, hcs⟩
  have hids : τ.identities = ids := hids_dom τ hdom
  obtain ⟨β, hβ, hproj⟩ := hbase.lift τ hdom hadm
  have htrace_eq : toTrace ids (fun t => proj (β t)) = τ := by
    cases τ with
    | mk tids tlive tderef =>
      have hids' : tids = ids := hids
      subst hids'
      have hσ : (fun t => proj (β t)) = ofTrace ⟨tids, tlive, tderef⟩ := funext hproj
      rw [hσ]
      rfl
  let chosenM (ix : I × U) :=
    Classical.choose (compileCore_canonical ids obs.checked (fun t => proj (β t))
      ((cs ix.1).body.checkedCore true) (.closed ix.2))
  have hspecM (ix : I × U) :=
    Classical.choose_spec (compileCore_canonical ids obs.checked (fun t => proj (β t))
      ((cs ix.1).body.checkedCore true) (.closed ix.2))
  let chosenA (x : U) :=
    Classical.choose (compileCore_canonical ids obs.checked (fun t => proj (β t))
      (a.body.checkedCore true) (.closed x))
  have hspecA (x : U) :=
    Classical.choose_spec (compileCore_canonical ids obs.checked (fun t => proj (β t))
      (a.body.checkedCore true) (.closed x))
  have houtM : ∀ t, (compileConstraints ids obs cs).out (proj (β t)) (fun ix => chosenM ix t) := by
    intro t ix ⟨hctx, hlive⟩
    have hc := hcs (cs ix.1).toConstraint ⟨ix.1, rfl⟩
    rw [← Properties.Constraint.core_iff] at hc
    have hctx' : ix.2 ∈ (cs ix.1).toConstraint.contexts τ t := by
      simpa [StateLocalConstraint.toConstraint, hproj t] using hctx
    have hlive' : ix.2 ∈ τ.live t := by
      simpa [hproj t, ofTrace] using hlive
    have heval := hc t ix.2 hctx' hlive'
    rw [← htrace_eq, ← obs.checked_toObservation] at heval
    exact ((hspecM ix).2 t).mpr heval
  let ρ : Nat → (B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux :=
    fun t => ((β t, fun ix => chosenM ix t), fun x => chosenA x t)
  have hrun : ts.IsRun ρ :=
    ⟨⟨⟨hβ.1, fun ix => (hspecM ix).1.1.1, houtM 0⟩, fun x => (hspecA x).1.1.1⟩,
     fun t => ⟨⟨hβ.2 t, fun ix => (hspecM ix).1.1.2 t, houtM (t + 1)⟩, fun x => (hspecA x).1.1.2 t⟩⟩
  have hfair : ts.IsFairRun fair ρ := by
    refine ⟨hrun, fun idx t => ?_⟩
    rcases hfair_sub idx with ⟨f, ⟨ix, g, hg, rfl⟩, himp⟩ | ⟨f, ⟨x, g, hg, rfl⟩, himp⟩
    · obtain ⟨j, hj, hgj⟩ := (hspecM ix).1.2 g hg t
      exact ⟨j, hj, himp (ρ j) hgj⟩
    · obtain ⟨j, hj, hgj⟩ := (hspecA x).1.2 g hg t
      exact ⟨j, hj, himp (ρ j) hgj⟩
  have hno_viol := ts.finite_l2sSystem_proves_fair_safety hinv ρ hfair
  rw [← Properties.Constraint.core_iff]
  intro t x hctx hlive
  have houtA : (compileAssertionTester ids obs a).out (proj (ρ t).1.1) (ρ t).2 := by
    by_contra hnot
    exact hno_viol t hnot
  have hctx' : x ∈ a.contexts (proj (β t)) := by
    simpa [StateLocalConstraint.toConstraint, hproj t] using hctx
  have hlive' : x ∈ (proj (β t)).live := by
    simpa [hproj t, ofTrace] using hlive
  have heval := ((hspecA x).2 t).mp (houtA x ⟨hctx', hlive'⟩)
  rw [← htrace_eq, ← obs.checked_toObservation]
  exact heval

/-- End-to-end generalized Büchi `l2s` counterexample certification (valid on arbitrary,
possibly infinite state spaces): reaching `l2sBad` in `l2sSystem` under `ExactBase`,
`FairObsCongruence`, and a finite fairness family covering all model and assertion Büchi
obligations certifies a genuine infinite-trace `Properties.Model.Counterexample`. -/
theorem compiled_l2s_certifies_counterexample {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (base : System B) (proj : B → TraceState C U)
    (hbase : ExactBase ids admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_covM : ∀ f ∈ (compileConstraints ids obs cs).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f (proj r.1.1) r.1.2)
    (hfair_covA : ∀ f ∈ (compileAssertionTester ids obs a).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f (proj r.1.1) r.2) :
    let ts := compileFairProduct ids obs base proj cs a
    let viol := compileFairProduct_viol ids obs proj cs a
    ts.FairObsCongruence obsProj fair viol →
    ∀ st, (ts.l2sSystem obsProj fair viol).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∃ τ, τ ∈ Domain ∧ m.Counterexample a.toConstraint τ := by
  intro ts viol hcong st hreach hbad m
  obtain ⟨ρ, hfair, ⟨tv, hviol⟩⟩ :=
    ts.l2sSystem_bad_certifies_fair_counterexample hcong hreach hbad
  have hβ : base.IsRun (fun t => (ρ t).1.1) :=
    ⟨hfair.1.1.1.1, fun t => (hfair.1.2 t).1.1⟩
  obtain ⟨hdom, hadm⟩ := hbase.sound (fun t => (ρ t).1.1) hβ
  let τ := toTrace ids (fun t => proj (ρ t).1.1)
  have hsat : m.Satisfies τ := by
    refine ⟨hadm, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← Properties.Constraint.core_iff]
    intro t x hctx hlive
    have hfair_ix : (compileCore ids obs.checked ((cs i).body.checkedCore true) (.closed x)).IsFairRun
        (fun j => proj (ρ j).1.1) (fun j => (ρ j).1.2 (i, x)) := by
      refine ⟨⟨hfair.1.1.1.2.1 (i, x), fun j => (hfair.1.2 j).1.2.1 (i, x)⟩, fun g hg t0 => ?_⟩
      obtain ⟨idx, hidx⟩ := hfair_covM (fun s f => g s (f (i, x))) ⟨(i, x), g, hg, rfl⟩
      obtain ⟨j, hj, hfj⟩ := hfair.2 idx t0
      exact ⟨j, hj, hidx (ρ j) hfj⟩
    have hout_t : (compileConstraints ids obs cs).out (proj (ρ t).1.1) (ρ t).1.2 := by
      cases t with
      | zero => exact hfair.1.1.1.2.2
      | succ t => exact (hfair.1.2 t).1.2.2
    have hctx' : x ∈ (cs i).contexts (proj (ρ t).1.1) := hctx
    have hlive' : x ∈ (proj (ρ t).1.1).live := hlive
    have heval := (compileCore_exact_fair ids obs.checked (fun j => proj (ρ j).1.1)
      ((cs i).body.checkedCore true) (.closed x) hfair_ix t).mp (hout_t (i, x) ⟨hctx', hlive'⟩)
    simpa [m, τ, StateLocalConstraint.toConstraint, obs.checked_toObservation] using heval
  refine ⟨τ, hdom, hsat, fun hholds => ?_⟩
  rw [← Properties.Constraint.core_iff] at hholds
  apply hviol
  intro x ⟨hctx, hlive⟩
  have hfair_x : (compileCore ids obs.checked (a.body.checkedCore true) (.closed x)).IsFairRun
      (fun j => proj (ρ j).1.1) (fun j => (ρ j).2 x) := by
    refine ⟨⟨hfair.1.1.2 x, fun j => (hfair.1.2 j).2 x⟩, fun g hg t0 => ?_⟩
    obtain ⟨idx, hidx⟩ := hfair_covA (fun s f => g s (f x)) ⟨x, g, hg, rfl⟩
    obtain ⟨j, hj, hfj⟩ := hfair.2 idx t0
    exact ⟨j, hj, hidx (ρ j) hfj⟩
  have heval := hholds tv x hctx hlive
  have heval' : (a.body.checkedCore true).eval τ (obs.checked.toObservation τ) (.closed x) tv := by
    simpa [m, τ, StateLocalConstraint.toConstraint, obs.checked_toObservation] using heval
  exact (compileCore_exact_fair ids obs.checked (fun j => proj (ρ j).1.1)
    (a.body.checkedCore true) (.closed x) hfair_x tv).mpr heval'

end ModelVerification
end Clafer.Behavioral.TemporalTester
