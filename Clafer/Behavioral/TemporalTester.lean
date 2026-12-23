module

public import Clafer.Behavioral.TransitionSystem
public import Clafer.Behavioral.TraceSystem
public import Clafer.Behavioral.Composition
public import Clafer.Behavioral.Past

/-!
# Compositional temporal testers and past-future safety duality

Formalizes the Pnueli–Zaks (TR2006-881) compositional temporal-tester
construction over Clafer's infinite-trace `Core` semantics:

1. **Signal-level 1-step temporal testers** (`Tester`) for every `Core` temporal
   operator (`previous`, `since`, `next`, `always`, `weakUntil`, `eventually`,
   `strongUntil`), with exactness proofs under Büchi fairness (`InfOften`) and
   greatest-fixpoint soundness for safety operators without fairness.
2. **Exact past-future safety duality** (`SafetyDuality`), including T2
   parent-lifetime bounds (`Lifetime.next`, `Lifetime.always`,
   `Lifetime.weakUntil`) and strict definedness (`Formula.Defined`).
3. **Compositional `CoreTester` compiler** (`compileCore`):
   compiles `Core` constructors into a 1-step transition system with Büchi
   fairness (`letSet` is indexed semantically over `Set U`, so it is
   finite-variable only when `U` is finite). Proves:
   - Universal canonical lifting (`compileCore_canonical`): keeping all 1-step
     tester equations while dropping Büchi fairness yields a sound
     over-approximation for arbitrary `Core` formulas (including through `one`,
     `lone`, and `not`).
   - Exactness with fairness (`compileCore_exact_fair`) for all `Core` formulas.
   - Exactness without fairness for `IsFairnessFree` `Core` formulas
     (`fair = ∅`) and soundness without fairness for `IsPositiveSafety` `Core`
     formulas.
   - Positive-monotone boundary for syntactic liveness relaxation
     (`F ↦ truth`, `U ↦ W`), which is sound only under `IsPositiveMonotone`.

Deterministic safety monitors and end-to-end model verification theorems live
in `Clafer.Behavioral.ModelVerification`.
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

-- [impl->req~behavioral-k-induction~1]
/-- State-local partial observation for resolved Clafer primitive expressions
(`PrimitiveExpression.Atom` and `CollectionExpr`) over a fixed identity pool `ids`. -/
noncomputable def StateLocalPartialObs.primitives {k : Nat} {U : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (R : Constraints.IntegerRealization U) :
    StateLocalPartialObs (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (Fin k) U where
  atom a ρ s :=
    a.eval m.toEffectiveCore (Structural.observed m (toTrace ids (fun _ => s))) R ρ 0
  domain d ρ s :=
    PrimitiveExpression.collection m.toEffectiveCore
      (Structural.observed m (toTrace ids (fun _ => s))) R ρ 0 d

private theorem setExpr_eval_pointwise {k n : Nat} {U : Type u}
    (m : Semantics.EffectiveCore k) (τ₁ τ₂ : Trace (Fin k) U) (t₁ t₂ : Nat)
    (hids : τ₁.identities = τ₂.identities)
    (hlive : τ₁.live t₁ = τ₂.live t₂)
    (hderef : τ₁.deref t₁ = τ₂.deref t₂)
    (ρ : Environment U n) (e : SetExpr (Fin k) n) :
    e.eval m τ₁ ρ t₁ = e.eval m τ₂ ρ t₂ := by
  have hraw : τ₁.raw m t₁ = τ₂.raw m t₂ := by
    cases τ₁; cases τ₂
    simp only at hids hlive hderef
    subst hids
    simp [Trace.raw, Trace.ParentAt, hlive, hderef]
  have hstep : ∀ s : Step (Fin k), s.relation m τ₁ t₁ = s.relation m τ₂ t₂ := by
    intro s
    cases s with
    | parent => funext x p; simp [Step.relation, hids, hlive]
    | child d => funext p x; simp [Step.relation, hraw]
    | deref d => funext x y; simp [Step.relation, hlive, hderef]
  induction e with
  | empty => rfl
  | this => simp [SetExpr.eval, hlive]
  | root => simp [SetExpr.eval, hids]
  | var _ => rfl
  | extent d => simp [SetExpr.eval, hraw]
  | union _ _ iha ihb => simp [SetExpr.eval, iha, ihb]
  | inter _ _ iha ihb => simp [SetExpr.eval, iha, ihb]
  | diff _ _ iha ihb => simp [SetExpr.eval, iha, ihb]
  | step s _ ih => simp [SetExpr.eval, Step.image, hstep s, ih]
  | thisStep s => simp [SetExpr.eval, Step.image, hstep s]

mutual
private theorem primitiveCollection_pointwise {k n : Nat} {U : Type u}
    (m : Semantics.EffectiveCore k) (τ₁ τ₂ : Trace (Fin k) U) (t₁ t₂ : Nat)
    (hids : τ₁.identities = τ₂.identities)
    (hlive : τ₁.live t₁ = τ₂.live t₂)
    (hderef : τ₁.deref t₁ = τ₂.deref t₂)
    (R : Constraints.IntegerRealization U) (ρ : Environment U n) :
    ∀ e : CollectionExpr (Fin k) n,
      PrimitiveExpression.collection m τ₁ R ρ t₁ e =
        PrimitiveExpression.collection m τ₂ R ρ t₂ e
  | .set a => congrArg some (setExpr_eval_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef ρ a)
  | .literal _ => rfl
  | .integer a => by
      simp only [PrimitiveExpression.collection,
        primitiveIntegerValue_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .extreme op a => by
      simp only [PrimitiveExpression.collection,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .union a b => by
      simp only [PrimitiveExpression.collection,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ b]
  | .inter a b => by
      simp only [PrimitiveExpression.collection,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ b]
  | .diff a b => by
      simp only [PrimitiveExpression.collection,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ b]

private theorem primitiveIntegerValue_pointwise {k n : Nat} {U : Type u}
    (m : Semantics.EffectiveCore k) (τ₁ τ₂ : Trace (Fin k) U) (t₁ t₂ : Nat)
    (hids : τ₁.identities = τ₂.identities)
    (hlive : τ₁.live t₁ = τ₂.live t₂)
    (hderef : τ₁.deref t₁ = τ₂.deref t₂)
    (R : Constraints.IntegerRealization U) (ρ : Environment U n) :
    ∀ e : IntegerExpr (Fin k) n,
      PrimitiveExpression.integerValue m τ₁ R ρ t₁ e =
        PrimitiveExpression.integerValue m τ₂ R ρ t₂ e
  | .literal _ => rfl
  | .coerce a => by
      simp only [PrimitiveExpression.integerValue,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .extract a => by
      simp only [PrimitiveExpression.integerValue,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .cardinality a => by
      simp only [PrimitiveExpression.integerValue,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .binary op a b => by
      simp only [PrimitiveExpression.integerValue,
        primitiveIntegerValue_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a,
        primitiveIntegerValue_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ b]
  | .negate a => by
      simp only [PrimitiveExpression.integerValue,
        primitiveIntegerValue_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a]
  | .fold op domains body => by
      simp only [PrimitiveExpression.integerValue,
        primitiveCollections_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ domains]
      congr 1
      funext sets
      congr 1
      congr 1
      funext ix
      rw [primitiveIntegerValue_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R (ρ.push {ix.2}) body]

private theorem primitiveCollections_pointwise {k n : Nat} {U : Type u}
    (m : Semantics.EffectiveCore k) (τ₁ τ₂ : Trace (Fin k) U) (t₁ t₂ : Nat)
    (hids : τ₁.identities = τ₂.identities)
    (hlive : τ₁.live t₁ = τ₂.live t₂)
    (hderef : τ₁.deref t₁ = τ₂.deref t₂)
    (R : Constraints.IntegerRealization U) (ρ : Environment U n) :
    ∀ es : CollectionList (Fin k) n,
      PrimitiveExpression.collections m τ₁ R ρ t₁ es =
        PrimitiveExpression.collections m τ₂ R ρ t₂ es
  | .nil => rfl
  | .cons a rest => by
      simp only [PrimitiveExpression.collections,
        primitiveCollection_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ a,
        primitiveCollections_pointwise m τ₁ τ₂ t₁ t₂ hids hlive hderef R ρ rest]
end

-- [proof->req~behavioral-k-induction~1]
/-- Exact bridge showing `StateLocalPartialObs.primitives` agrees identically
with `PartialObservation.primitives` on every trace with identity pool `ids`. -/
theorem StateLocalPartialObs.primitives_toPartial {k : Nat} {U : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (R : Constraints.IntegerRealization U)
    (τ : Trace (Fin k) U) (hids : τ.identities = ids) :
    (StateLocalPartialObs.primitives m ids R).toPartial τ =
      PartialObservation.primitives m τ R := by
  subst hids
  simp only [toPartial, primitives, PartialObservation.primitives]
  congr 1
  · funext n a ρ t
    have hids' : (Structural.observed m (toTrace τ.identities (fun _ => ofTrace τ t))).identities =
        (Structural.observed m τ).identities := rfl
    have hlive' : (Structural.observed m (toTrace τ.identities (fun _ => ofTrace τ t))).live 0 =
        (Structural.observed m τ).live t := rfl
    have hderef' : (Structural.observed m (toTrace τ.identities (fun _ => ofTrace τ t))).deref 0 =
        (Structural.observed m τ).deref t := rfl
    cases a with
    | inhabited e =>
      simp only [PrimitiveExpression.Atom.eval,
        primitiveCollection_pointwise m.toEffectiveCore _ _ 0 t hids' hlive' hderef' R ρ e]
    | equal e₁ e₂ | subset e₁ e₂ =>
      simp only [PrimitiveExpression.Atom.eval,
        primitiveCollection_pointwise m.toEffectiveCore _ _ 0 t hids' hlive' hderef' R ρ e₁,
        primitiveCollection_pointwise m.toEffectiveCore _ _ 0 t hids' hlive' hderef' R ρ e₂]
    | integerEqual e₁ e₂ | less e₁ e₂ =>
      simp only [PrimitiveExpression.Atom.eval, PrimitiveExpression.integer,
        primitiveIntegerValue_pointwise m.toEffectiveCore _ _ 0 t hids' hlive' hderef' R ρ e₁,
        primitiveIntegerValue_pointwise m.toEffectiveCore _ _ 0 t hids' hlive' hderef' R ρ e₂]
  · funext n d ρ t
    exact primitiveCollection_pointwise m.toEffectiveCore
      (Structural.observed m (toTrace τ.identities (fun _ => ofTrace τ t)))
      (Structural.observed m τ) 0 t rfl rfl rfl R ρ d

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

/-- Pure current-state `Core` formulas (no past/future temporal operators or
`starts`/`ends` anchors). -/
noncomputable def IsStateLocal : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom (.source _) => True
  | _, .atom .parentPresent => True
  | _, .atom .contextPresent => True
  | _, .not a => IsStateLocal a
  | _, .and a b | _, .or a b => IsStateLocal a ∧ IsStateLocal b
  | _, .quant _ _ a => IsStateLocal a
  | _, .letSet _ a => IsStateLocal a
  | _, .atom .starts | _, .atom .ends | _, .next _ | _, .always _
  | _, .weakUntil _ _ | _, .eventually _ | _, .strongUntil _ _
  | _, .previous _ | _, .since _ _ => False

def isStateLocalStep (go : ∀ {n}, Core A D n → Bool) {n : Nat} : Core A D n → Bool
  | .truth => true
  | .atom (.source _) => true
  | .atom .parentPresent => true
  | .atom .contextPresent => true
  | .not a => go a
  | .and a b | .or a b => go a && go b
  | .quant _ _ a => go a
  | .letSet _ a => go a
  | .atom .starts | .atom .ends | .next _ | .always _
  | .weakUntil _ _ | .eventually _ | .strongUntil _ _
  | .previous _ | .since _ _ => false

/-- Computable `Bool` decision procedure for `CoreFragments.IsStateLocal`
(implemented via `WellFounded.fix` so it compiles safely with zero `_unsafe_rec`). -/
def isStateLocal {n : Nat} (a : Core A D n) : Bool :=
  (measure (fun p : (n : Nat) × Core A D n => sizeOf p.2)).wf.fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ => true
      | ⟨_, .atom (.source _)⟩ => true
      | ⟨_, .atom .parentPresent⟩ => true
      | ⟨_, .atom .contextPresent⟩ => true
      | ⟨_, .not a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .or a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .quant _ _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .letSet _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .atom .starts⟩ | ⟨_, .atom .ends⟩ | ⟨_, .next _⟩ | ⟨_, .always _⟩
      | ⟨_, .weakUntil _ _⟩ | ⟨_, .eventually _⟩ | ⟨_, .strongUntil _ _⟩
      | ⟨_, .previous _⟩ | ⟨_, .since _ _⟩ => false)
    ⟨n, a⟩

theorem isStateLocal_eq {n : Nat} (a : Core A D n) :
    isStateLocal a = isStateLocalStep isStateLocal a := by
  unfold isStateLocal
  rw [WellFounded.fix_eq]
  cases a with
  | atom atAtom => cases atAtom <;> rfl
  | _ => rfl

theorem isStateLocal_iff {n : Nat} (a : Core A D n) :
    isStateLocal a = true ↔ IsStateLocal a := by
  induction a with
  | truth => rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal]
  | atom atAtom => rw [isStateLocal_eq]; cases atAtom <;> simp [isStateLocalStep, IsStateLocal]
  | not _ ih | quant _ _ _ ih | letSet _ _ ih =>
    rw [isStateLocal_eq]; exact ih
  | and _ _ iha ihb | or _ _ iha ihb =>
    rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal, iha, ihb]
  | next _ | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ =>
    rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal]

instance instDecidableIsStateLocal {n : Nat} (a : Core A D n) : Decidable (IsStateLocal a) :=
  decidable_of_iff (isStateLocal a = true) (isStateLocal_iff a)

/-- 1-step `Core` formulas: arbitrary Boolean, quantifier, and `letSet` closure
over current-state `IsStateLocal` formulas, `ends` (`live(t) ∧ ¬ live(t + 1)`),
and `next` of `IsStateLocal` formulas. -/
noncomputable def IsOneStep : ∀ {n}, Core A D n → Prop
  | _, .truth => True
  | _, .atom (.source _) => True
  | _, .atom .parentPresent => True
  | _, .atom .contextPresent => True
  | _, .atom .ends => True
  | _, .not a => IsOneStep a
  | _, .and a b | _, .or a b => IsOneStep a ∧ IsOneStep b
  | _, .next a => IsStateLocal a
  | _, .quant _ _ a => IsOneStep a
  | _, .letSet _ a => IsOneStep a
  | _, .atom .starts | _, .always _ | _, .weakUntil _ _ | _, .eventually _
  | _, .strongUntil _ _ | _, .previous _ | _, .since _ _ => False

def isOneStepStep (go : ∀ {n}, Core A D n → Bool) {n : Nat} : Core A D n → Bool
  | .truth => true
  | .atom (.source _) => true
  | .atom .parentPresent => true
  | .atom .contextPresent => true
  | .atom .ends => true
  | .not a => go a
  | .and a b | .or a b => go a && go b
  | .next a => isStateLocal a
  | .quant _ _ a => go a
  | .letSet _ a => go a
  | .atom .starts | .always _ | .weakUntil _ _ | .eventually _
  | .strongUntil _ _ | .previous _ | .since _ _ => false

/-- Computable `Bool` decision procedure for `CoreFragments.IsOneStep`
(implemented via `WellFounded.fix` so it compiles safely with zero `_unsafe_rec`). -/
def isOneStep {n : Nat} (a : Core A D n) : Bool :=
  (measure (fun p : (n : Nat) × Core A D n => sizeOf p.2)).wf.fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ => true
      | ⟨_, .atom (.source _)⟩ => true
      | ⟨_, .atom .parentPresent⟩ => true
      | ⟨_, .atom .contextPresent⟩ => true
      | ⟨_, .atom .ends⟩ => true
      | ⟨_, .not a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .or a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .next a⟩ => isStateLocal a
      | ⟨_, .quant _ _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .letSet _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .atom .starts⟩ | ⟨_, .always _⟩ | ⟨_, .weakUntil _ _⟩ | ⟨_, .eventually _⟩
      | ⟨_, .strongUntil _ _⟩ | ⟨_, .previous _⟩ | ⟨_, .since _ _⟩ => false)
    ⟨n, a⟩

theorem isOneStep_eq {n : Nat} (a : Core A D n) :
    isOneStep a = isOneStepStep isOneStep a := by
  unfold isOneStep
  rw [WellFounded.fix_eq]
  cases a with
  | atom atAtom => cases atAtom <;> rfl
  | _ => rfl

theorem isOneStep_iff {n : Nat} (a : Core A D n) :
    isOneStep a = true ↔ IsOneStep a := by
  induction a with
  | truth => rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep]
  | atom atAtom => rw [isOneStep_eq]; cases atAtom <;> simp [isOneStepStep, IsOneStep]
  | not _ ih | quant _ _ _ ih | letSet _ _ ih =>
    rw [isOneStep_eq]; exact ih
  | and _ _ iha ihb | or _ _ iha ihb =>
    rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep, iha, ihb]
  | next a => rw [isOneStep_eq]; exact isStateLocal_iff a
  | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ =>
    rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep]

instance instDecidableIsOneStep {n : Nat} (a : Core A D n) : Decidable (IsOneStep a) :=
  decidable_of_iff (isOneStep a = true) (isOneStep_iff a)

theorem isOneStep_of_isStateLocal {n : Nat} {a : Core A D n} (h : IsStateLocal a) :
    IsOneStep a := by
  induction a with
  | truth => trivial
  | atom atAtom => cases atAtom <;> first | exact h | trivial
  | not _ ih | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | next _ | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ => exact h.elim

theorem isStateLocal_mapAtoms {B : Nat → Type} (f : ∀ {n}, A n → B n)
    {n : Nat} (a : Core A D n) (h : IsStateLocal a) :
    IsStateLocal (a.mapAtoms f) := by
  induction a with
  | truth => trivial
  | atom atAtom => cases atAtom <;> exact h
  | not _ ih | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | next _ | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ => exact h.elim

theorem isOneStep_mapAtoms {B : Nat → Type} (f : ∀ {n}, A n → B n)
    {n : Nat} (a : Core A D n) (h : IsOneStep a) :
    IsOneStep (a.mapAtoms f) := by
  induction a with
  | truth => trivial
  | atom atAtom => cases atAtom <;> exact h
  | not _ ih | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | next a => exact isStateLocal_mapAtoms f a h
  | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ => exact h.elim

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

/-- `Core` formulas whose compiled temporal tester emits no Büchi fairness
conditions (`fair = ∅`): past, bounded `next`/`ends`, Boolean connectives, and
all quantifiers including `one`/`lone`. -/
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
without Büchi fairness: `always` and `weakUntil` may appear positively above any
`IsPositiveSafety` body, while `not` and `no`/`one`/`lone` are restricted to
`IsFairnessFree` bodies. (Surface `Formula.weakUntil` lowers to a disjunction
containing `Core.strongUntil`, and `not`/`no`/`one`/`lone` over `always` also
fall outside this fragment.) -/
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
does not eliminate any valid trace. -/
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

/-- Fairness-free `Core` formulas emit no Büchi fairness conditions (`fair = ∅`). -/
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
`out t → Core.eval t` without Büchi fairness. -/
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

/-! ## 4. 1-step relational safety duality under `let`, quantifiers, and Boolean connectives -/

namespace SafetyDuality
variable {A D : Nat → Type} {C : Type} {U : Type u}

-- [impl->req~behavioral-k-induction~1]
/-- Surface `Formula` fragment containing only state-local observations
(Boolean connectives, quantifiers, and `letSet` over atoms, with no temporal
operators or birth/death anchors). -/
noncomputable def IsStateLocal : ∀ {n : Nat}, Formula A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsStateLocal a
  | _, .and a b => IsStateLocal a ∧ IsStateLocal b
  | _, .or a b => IsStateLocal a ∧ IsStateLocal b
  | _, .implies a b => IsStateLocal a ∧ IsStateLocal b
  | _, .iff a b => IsStateLocal a ∧ IsStateLocal b
  | _, .xor a b => IsStateLocal a ∧ IsStateLocal b
  | _, .ite c a b => IsStateLocal c ∧ IsStateLocal a ∧ IsStateLocal b
  | _, .quant _ _ a => IsStateLocal a
  | _, .letSet _ a => IsStateLocal a
  | _, .next _ | _, .eventually _ | _, .always _ | _, .strongUntil _ _
  | _, .weakUntil _ _ | _, .previous _ | _, .weakPrevious _ | _, .once _
  | _, .historically _ | _, .since _ _ | _, .triggered _ _
  | _, .initially _ | _, .finally _ => False

def isStateLocalStep (go : ∀ {n : Nat}, Formula A D n → Bool) {n : Nat} : Formula A D n → Bool
  | .truth => true
  | .atom _ => true
  | .not a => go a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b => go a && go b
  | .ite c a b => go c && go a && go b
  | .quant _ _ a => go a
  | .letSet _ a => go a
  | .next _ | .eventually _ | .always _ | .strongUntil _ _
  | .weakUntil _ _ | .previous _ | .weakPrevious _ | .once _
  | .historically _ | .since _ _ | .triggered _ _
  | .initially _ | .finally _ => false

/-- Computable `Bool` decision procedure for `SafetyDuality.IsStateLocal`
(implemented via `WellFounded.fix` so it compiles safely with zero `_unsafe_rec`). -/
def isStateLocal {n : Nat} (a : Formula A D n) : Bool :=
  (measure (fun p : (n : Nat) × Formula A D n => sizeOf p.2)).wf.fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ => true
      | ⟨_, .atom _⟩ => true
      | ⟨_, .not a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ | ⟨_, .or a b⟩ | ⟨_, .implies a b⟩ | ⟨_, .iff a b⟩ | ⟨_, .xor a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .ite c a b⟩ =>
          go ⟨_, c⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .quant _ _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .letSet _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .next _⟩ | ⟨_, .eventually _⟩ | ⟨_, .always _⟩ | ⟨_, .strongUntil _ _⟩
      | ⟨_, .weakUntil _ _⟩ | ⟨_, .previous _⟩ | ⟨_, .weakPrevious _⟩ | ⟨_, .once _⟩
      | ⟨_, .historically _⟩ | ⟨_, .since _ _⟩ | ⟨_, .triggered _ _⟩
      | ⟨_, .initially _⟩ | ⟨_, .finally _⟩ => false)
    ⟨n, a⟩

theorem isStateLocal_eq {n : Nat} (a : Formula A D n) :
    isStateLocal a = isStateLocalStep isStateLocal a := by
  unfold isStateLocal
  rw [WellFounded.fix_eq]
  cases a <;> rfl

-- [proof->req~behavioral-k-induction~1]
theorem isStateLocal_iff {n : Nat} (a : Formula A D n) :
    isStateLocal a = true ↔ IsStateLocal a := by
  induction a with
  | truth | atom _ => rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal]
  | not _ ih | quant _ _ _ ih | letSet _ _ ih =>
    rw [isStateLocal_eq]; exact ih
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal, iha, ihb]
  | ite _ _ _ ihc iha ihb =>
    rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal, ihc, iha, ihb, and_assoc]
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ =>
    rw [isStateLocal_eq]; simp [isStateLocalStep, IsStateLocal]

instance instDecidableIsStateLocal {n : Nat} (a : Formula A D n) : Decidable (IsStateLocal a) :=
  decidable_of_iff (isStateLocal a = true) (isStateLocal_iff a)

-- [impl->req~behavioral-k-induction~1]
/-- Surface 1-step relational safety fragment: arbitrary Boolean connectives
(`!`, `&&`, `||`, `=>`, `iff`, `xor`, `ite`), nested `letSet` bindings, and
quantifiers (`all`, `some`, `no`, `one`, `lone`) over state-local subformulas
at frame `t` and `next (stateLocal)` subformulas across `(t, t + 1)` under the
same captured environment and T2 `parentPresent(t + 1)` guard. -/
noncomputable def IsOneStep : ∀ {n : Nat}, Formula A D n → Prop
  | _, .truth => True
  | _, .atom _ => True
  | _, .not a => IsOneStep a
  | _, .and a b => IsOneStep a ∧ IsOneStep b
  | _, .or a b => IsOneStep a ∧ IsOneStep b
  | _, .implies a b => IsOneStep a ∧ IsOneStep b
  | _, .iff a b => IsOneStep a ∧ IsOneStep b
  | _, .xor a b => IsOneStep a ∧ IsOneStep b
  | _, .ite c a b => IsOneStep c ∧ IsOneStep a ∧ IsOneStep b
  | _, .next a => IsStateLocal a
  | _, .quant _ _ a => IsOneStep a
  | _, .letSet _ a => IsOneStep a
  | _, .eventually _ | _, .always _ | _, .strongUntil _ _
  | _, .weakUntil _ _ | _, .previous _ | _, .weakPrevious _ | _, .once _
  | _, .historically _ | _, .since _ _ | _, .triggered _ _
  | _, .initially _ | _, .finally _ => False

def isOneStepStep (go : ∀ {n : Nat}, Formula A D n → Bool) {n : Nat} : Formula A D n → Bool
  | .truth => true
  | .atom _ => true
  | .not a => go a
  | .and a b | .or a b | .implies a b | .iff a b | .xor a b => go a && go b
  | .ite c a b => go c && go a && go b
  | .next a => isStateLocal a
  | .quant _ _ a => go a
  | .letSet _ a => go a
  | .eventually _ | .always _ | .strongUntil _ _
  | .weakUntil _ _ | .previous _ | .weakPrevious _ | .once _
  | .historically _ | .since _ _ | .triggered _ _
  | .initially _ | .finally _ => false

/-- Computable `Bool` decision procedure for `SafetyDuality.IsOneStep`
(sound and complete via `isOneStep_iff`, directly usable by compiler adapters,
and implemented via `WellFounded.fix` with zero `_unsafe_rec`). -/
def isOneStep {n : Nat} (a : Formula A D n) : Bool :=
  (measure (fun p : (n : Nat) × Formula A D n => sizeOf p.2)).wf.fix
    (C := fun _ => Bool)
    (fun p go => match p with
      | ⟨_, .truth⟩ => true
      | ⟨_, .atom _⟩ => true
      | ⟨_, .not a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .and a b⟩ | ⟨_, .or a b⟩ | ⟨_, .implies a b⟩ | ⟨_, .iff a b⟩ | ⟨_, .xor a b⟩ =>
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .ite c a b⟩ =>
          go ⟨_, c⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith) &&
          go ⟨_, b⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .next a⟩ => isStateLocal a
      | ⟨_, .quant _ _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .letSet _ a⟩ => go ⟨_, a⟩ (by change sizeOf _ < sizeOf _; simp +arith)
      | ⟨_, .eventually _⟩ | ⟨_, .always _⟩ | ⟨_, .strongUntil _ _⟩
      | ⟨_, .weakUntil _ _⟩ | ⟨_, .previous _⟩ | ⟨_, .weakPrevious _⟩ | ⟨_, .once _⟩
      | ⟨_, .historically _⟩ | ⟨_, .since _ _⟩ | ⟨_, .triggered _ _⟩
      | ⟨_, .initially _⟩ | ⟨_, .finally _⟩ => false)
    ⟨n, a⟩

theorem isOneStep_eq {n : Nat} (a : Formula A D n) :
    isOneStep a = isOneStepStep isOneStep a := by
  unfold isOneStep
  rw [WellFounded.fix_eq]
  cases a <;> rfl

-- [proof->req~behavioral-k-induction~1]
theorem isOneStep_iff {n : Nat} (a : Formula A D n) :
    isOneStep a = true ↔ IsOneStep a := by
  induction a with
  | truth | atom _ => rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep]
  | not _ ih | quant _ _ _ ih | letSet _ _ ih =>
    rw [isOneStep_eq]; exact ih
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep, iha, ihb]
  | ite _ _ _ ihc iha ihb =>
    rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep, ihc, iha, ihb, and_assoc]
  | next a => rw [isOneStep_eq]; exact isStateLocal_iff a
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ =>
    rw [isOneStep_eq]; simp [isOneStepStep, IsOneStep]

instance instDecidableIsOneStep {n : Nat} (a : Formula A D n) : Decidable (IsOneStep a) :=
  decidable_of_iff (isOneStep a = true) (isOneStep_iff a)

-- [proof->req~behavioral-k-induction~1]
theorem isOneStep_of_isStateLocal {n : Nat} {a : Formula A D n} (h : IsStateLocal a) :
    IsOneStep a := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

/-! #### Syntactic lowering preservation into `CoreFragments.IsOneStep` -/

theorem domainFormula_isStateLocal {n : Nat} (a : Formula A D n) (h : IsStateLocal a) :
    IsStateLocal a.domainFormula := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | quant _ _ _ ih | letSet _ _ ih => exact ⟨trivial, ih h⟩
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

theorem domainFormula_isOneStep {n : Nat} (a : Formula A D n) (h : IsOneStep a) :
    IsOneStep a.domainFormula := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | next inner => exact domainFormula_isStateLocal inner h
  | quant _ _ _ ih | letSet _ _ ih => exact ⟨trivial, ih h⟩
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

theorem normalize_isStateLocal {n : Nat} (a : Formula A D n) (pos : Bool) (h : IsStateLocal a) :
    IsStateLocal (a.normalize pos) := by
  induction a generalizing pos with
  | truth | atom _ => cases pos <;> trivial
  | not _ ih => exact ih (!pos) h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb =>
    cases pos <;> exact ⟨iha _ h.1, ihb _ h.2⟩
  | iff _ _ iha ihb =>
    cases pos <;> exact ⟨⟨iha _ h.1, ihb _ h.2⟩, ⟨ihb _ h.2, iha _ h.1⟩⟩
  | xor _ _ iha ihb =>
    cases pos <;> exact ⟨⟨iha _ h.1, ihb _ h.2⟩, ⟨iha _ h.1, ihb _ h.2⟩⟩
  | ite _ _ _ ihc iha ihb =>
    cases pos <;> exact ⟨⟨ihc _ h.1, iha _ h.2.1⟩, ⟨ihc _ h.1, ihb _ h.2.2⟩⟩
  | quant q _ _ ih =>
    cases q <;> cases pos <;> first | exact ih _ h | exact h
  | letSet _ _ ih => exact ih pos h
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

theorem normalize_isOneStep {n : Nat} (a : Formula A D n) (pos : Bool) (h : IsOneStep a) :
    IsOneStep (a.normalize pos) := by
  induction a generalizing pos with
  | truth | atom _ => cases pos <;> trivial
  | not _ ih => exact ih (!pos) h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb =>
    cases pos <;> exact ⟨iha _ h.1, ihb _ h.2⟩
  | iff _ _ iha ihb =>
    cases pos <;> exact ⟨⟨iha _ h.1, ihb _ h.2⟩, ⟨ihb _ h.2, iha _ h.1⟩⟩
  | xor _ _ iha ihb =>
    cases pos <;> exact ⟨⟨iha _ h.1, ihb _ h.2⟩, ⟨iha _ h.1, ihb _ h.2⟩⟩
  | ite _ _ _ ihc iha ihb =>
    cases pos <;> exact ⟨⟨ihc _ h.1, iha _ h.2.1⟩, ⟨ihc _ h.1, ihb _ h.2.2⟩⟩
  | next inner => exact normalize_isStateLocal inner pos h
  | quant q _ _ ih =>
    cases q <;> cases pos <;> first | exact ih _ h | exact h
  | letSet _ _ ih => exact ih pos h
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

theorem lower_isStateLocal {n : Nat} (a : Formula A D n) (h : IsStateLocal a) :
    CoreFragments.IsStateLocal a.lower := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | iff _ _ iha ihb | xor _ _ iha ihb => exact ⟨⟨iha h.1, ihb h.2⟩, ⟨ihb h.2, iha h.1⟩⟩
  | ite _ _ _ ihc iha ihb => exact ⟨⟨ihc h.1, iha h.2.1⟩, ⟨ihc h.1, ihb h.2.2⟩⟩
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

theorem lower_isOneStep {n : Nat} (a : Formula A D n) (h : IsOneStep a) :
    CoreFragments.IsOneStep a.lower := by
  induction a with
  | truth | atom _ => trivial
  | not _ ih | quant _ _ _ ih | letSet _ _ ih => exact ih h
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | iff _ _ iha ihb | xor _ _ iha ihb => exact ⟨⟨iha h.1, ihb h.2⟩, ⟨ihb h.2, iha h.1⟩⟩
  | ite _ _ _ ihc iha ihb => exact ⟨⟨ihc h.1, iha h.2.1⟩, ⟨ihc h.1, ihb h.2.2⟩⟩
  | next inner => exact ⟨trivial, lower_isStateLocal inner h⟩
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact h.elim

-- [proof->req~behavioral-k-induction~1]
/-- Every `IsOneStep` surface formula lowers via `Formula.checkedCore` into the
syntactic `CoreFragments.IsOneStep` fragment. -/
theorem checkedCore_isOneStep {n : Nat} (a : Formula A D n) (pos : Bool) (h : IsOneStep a) :
    CoreFragments.IsOneStep (a.checkedCore pos) :=
  ⟨lower_isOneStep a.domainFormula (domainFormula_isOneStep a h),
   CoreFragments.isOneStep_mapAtoms CheckedAtom.value (a.normalize pos).lower
     (lower_isOneStep (a.normalize pos) (normalize_isOneStep a pos h))⟩

/-! #### Exact 2-state evaluator for `CoreFragments.IsOneStep` -/

-- [impl->req~behavioral-k-induction~1]
/-- Exact 2-state relational evaluator for syntactic `CoreFragments.IsOneStep`
formulas across adjacent trace states `(s, s')`. -/
noncomputable def evalCoreOneStep (ids : Identities C U) (O : StateLocalObs A D C U) :
    ∀ {n : Nat} (a : Core A D n), CoreFragments.IsOneStep a →
      Environment U n → TraceState C U → TraceState C U → Prop
  | _, .truth, _, _, _, _ => True
  | _, .atom (.source a), _, ρ, s, _ => O.atom a ρ s
  | _, .atom .parentPresent, _, ρ, s, _ => stateParentPresent ids ρ.this s
  | _, .atom .contextPresent, _, ρ, s, _ => ρ.this ∈ s.live
  | _, .atom .ends, _, ρ, s, s' => ρ.this ∈ s.live ∧ ρ.this ∉ s'.live
  | _, .not a, h, ρ, s, s' => ¬ evalCoreOneStep ids O a h ρ s s'
  | _, .and a b, h, ρ, s, s' =>
      evalCoreOneStep ids O a h.1 ρ s s' ∧ evalCoreOneStep ids O b h.2 ρ s s'
  | _, .or a b, h, ρ, s, s' =>
      evalCoreOneStep ids O a h.1 ρ s s' ∨ evalCoreOneStep ids O b h.2 ρ s s'
  | _, .next a, h, ρ, _, s' =>
      evalCoreOneStep ids O a (CoreFragments.isOneStep_of_isStateLocal h) ρ s' s'
  | _, .quant q d a, h, ρ, s, s' =>
      q.eval (O.domain d ρ s) (fun x => evalCoreOneStep ids O a h (ρ.push {x}) s s')
  | _, .letSet d a, h, ρ, s, s' =>
      evalCoreOneStep ids O a h (ρ.push (O.domain d ρ s)) s s'
  | _, .atom .starts, h, _, _, _ | _, .always _, h, _, _, _
  | _, .weakUntil _ _, h, _, _, _ | _, .eventually _, h, _, _, _
  | _, .strongUntil _ _, h, _, _, _ | _, .previous _, h, _, _, _
  | _, .since _ _, h, _, _, _ => h.elim

private theorem evalCoreOneStep_stateLocal_irrel (ids : Identities C U) (O : StateLocalObs A D C U)
    {n : Nat} (a : Core A D n) (ha : CoreFragments.IsStateLocal a)
    (ρ : Environment U n) (s s₁ s₂ : TraceState C U) :
    evalCoreOneStep ids O a (CoreFragments.isOneStep_of_isStateLocal ha) ρ s s₁ ↔
      evalCoreOneStep ids O a (CoreFragments.isOneStep_of_isStateLocal ha) ρ s s₂ := by
  induction a with
  | truth => rfl
  | atom atAtom => cases atAtom <;> first | rfl | exact ha.elim
  | not _ ih => exact not_congr (ih ha ρ)
  | and _ _ iha ihb => exact and_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | or _ _ iha ihb => exact or_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | quant q d _ ih => exact Quantifier.congr q (O.domain d ρ s) (fun x _ => ih ha (ρ.push {x}))
  | letSet d _ ih => exact ih ha (ρ.push (O.domain d ρ s))
  | next _ | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ => exact ha.elim

-- [proof->req~behavioral-k-induction~1]
/-- Exact equivalence between 2-state `evalCoreOneStep` and `Core.eval` on any trace. -/
theorem evalCoreOneStep_iff (ids : Identities C U) (O : StateLocalObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Core A D n) (ha : CoreFragments.IsOneStep a)
    (ρ : Environment U n) (t : Nat) :
    evalCoreOneStep ids O a ha ρ (σ t) (σ (t + 1)) ↔
      a.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) ρ t := by
  induction a generalizing t with
  | truth => rfl
  | atom atAtom =>
    cases atAtom with
    | source _ | parentPresent | contextPresent | ends => rfl
    | starts => exact ha.elim
  | not _ ih => exact not_congr (ih ha ρ t)
  | and _ _ iha ihb => exact and_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | or _ _ iha ihb => exact or_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | next inner ih =>
    exact (evalCoreOneStep_stateLocal_irrel ids O inner ha ρ (σ (t + 1)) (σ (t + 1)) (σ (t + 2))).trans
      (ih (CoreFragments.isOneStep_of_isStateLocal ha) ρ (t + 1))
  | quant q d _ ih =>
    exact Quantifier.congr q (O.domain d ρ (σ t)) (fun x _ => ih ha (ρ.push {x}) t)
  | letSet d _ ih => exact ih ha (ρ.push (O.domain d ρ (σ t))) t
  | always _ | weakUntil _ _ | eventually _ | strongUntil _ _
  | previous _ | since _ _ => exact ha.elim

/-! #### Direct 2-state surface evaluators for `SafetyDuality.IsOneStep` -/

-- [impl->req~behavioral-k-induction~1]
/-- 2-state strict definedness evaluator for `IsOneStep` formulas across `(s, s')`,
preserving T2 `parentPresent(s')` cancellation on `next` subformulas. -/
noncomputable def evalOneStepDefined (ids : Identities C U) (obs : StateLocalPartialObs A D C U) :
    ∀ {n : Nat} (a : Formula A D n), IsOneStep a → Environment U n →
      TraceState C U → TraceState C U → Prop
  | _, .truth, _, _, _, _ => True
  | _, .atom a, _, ρ, s, _ => ∃ p, obs.atom a ρ s = some p
  | _, .not a, h, ρ, s, s' => evalOneStepDefined ids obs a h ρ s s'
  | _, .and a b, h, ρ, s, s' | _, .or a b, h, ρ, s, s' | _, .implies a b, h, ρ, s, s'
  | _, .iff a b, h, ρ, s, s' | _, .xor a b, h, ρ, s, s' =>
      evalOneStepDefined ids obs a h.1 ρ s s' ∧ evalOneStepDefined ids obs b h.2 ρ s s'
  | _, .ite c a b, h, ρ, s, s' =>
      evalOneStepDefined ids obs c h.1 ρ s s' ∧
      evalOneStepDefined ids obs a h.2.1 ρ s s' ∧
      evalOneStepDefined ids obs b h.2.2 ρ s s'
  | _, .next a, h, ρ, _, s' =>
      stateParentPresent ids ρ.this s' →
        evalOneStepDefined ids obs a (isOneStep_of_isStateLocal h) ρ s' s'
  | _, .quant _ d a, h, ρ, s, s' =>
      ∃ S, obs.domain d ρ s = some S ∧ ∀ x ∈ S, evalOneStepDefined ids obs a h (ρ.push {x}) s s'
  | _, .letSet d a, h, ρ, s, s' =>
      ∃ S, obs.domain d ρ s = some S ∧ evalOneStepDefined ids obs a h (ρ.push S) s s'
  | _, .eventually _, h, _, _, _ | _, .always _, h, _, _, _
  | _, .strongUntil _ _, h, _, _, _ | _, .weakUntil _ _, h, _, _, _ | _, .previous _, h, _, _, _
  | _, .weakPrevious _, h, _, _, _ | _, .once _, h, _, _, _ | _, .historically _, h, _, _, _
  | _, .since _ _, h, _, _, _ | _, .triggered _ _, h, _, _, _
  | _, .initially _, h, _, _, _ | _, .finally _, h, _, _, _ => h.elim

/-- 2-state classical `raw` evaluator for `IsOneStep` formulas across `(s, s')`
(used inside `one`/`lone` counting barriers). -/
noncomputable def evalOneStepRaw (ids : Identities C U) (obs : StateLocalPartialObs A D C U) :
    ∀ {n : Nat} (a : Formula A D n), IsOneStep a → Environment U n →
      TraceState C U → TraceState C U → Prop
  | _, .truth, _, _, _, _ => True
  | _, .atom a, _, ρ, s, _ => (obs.atom a ρ s).getD False
  | _, .not a, h, ρ, s, s' => ¬ evalOneStepRaw ids obs a h ρ s s'
  | _, .and a b, h, ρ, s, s' =>
      evalOneStepRaw ids obs a h.1 ρ s s' ∧ evalOneStepRaw ids obs b h.2 ρ s s'
  | _, .or a b, h, ρ, s, s' =>
      evalOneStepRaw ids obs a h.1 ρ s s' ∨ evalOneStepRaw ids obs b h.2 ρ s s'
  | _, .implies a b, h, ρ, s, s' =>
      evalOneStepRaw ids obs a h.1 ρ s s' → evalOneStepRaw ids obs b h.2 ρ s s'
  | _, .iff a b, h, ρ, s, s' =>
      evalOneStepRaw ids obs a h.1 ρ s s' ↔ evalOneStepRaw ids obs b h.2 ρ s s'
  | _, .xor a b, h, ρ, s, s' =>
      ¬ (evalOneStepRaw ids obs a h.1 ρ s s' ↔ evalOneStepRaw ids obs b h.2 ρ s s')
  | _, .ite c a b, h, ρ, s, s' =>
      (evalOneStepRaw ids obs c h.1 ρ s s' → evalOneStepRaw ids obs a h.2.1 ρ s s') ∧
      (¬ evalOneStepRaw ids obs c h.1 ρ s s' → evalOneStepRaw ids obs b h.2.2 ρ s s')
  | _, .next a, h, ρ, _, s' =>
      stateParentPresent ids ρ.this s' →
        evalOneStepRaw ids obs a (isOneStep_of_isStateLocal h) ρ s' s'
  | _, .quant q d a, h, ρ, s, s' =>
      q.eval ((obs.domain d ρ s).getD ∅) (fun x => evalOneStepRaw ids obs a h (ρ.push {x}) s s')
  | _, .letSet d a, h, ρ, s, s' =>
      evalOneStepRaw ids obs a h (ρ.push ((obs.domain d ρ s).getD ∅)) s s'
  | _, .eventually _, h, _, _, _ | _, .always _, h, _, _, _
  | _, .strongUntil _ _, h, _, _, _ | _, .weakUntil _ _, h, _, _, _ | _, .previous _, h, _, _, _
  | _, .weakPrevious _, h, _, _, _ | _, .once _, h, _, _, _ | _, .historically _, h, _, _, _
  | _, .since _ _, h, _, _, _ | _, .triggered _ _, h, _, _, _
  | _, .initially _, h, _, _, _ | _, .finally _, h, _, _, _ => h.elim

-- [impl->req~behavioral-k-induction~1]
/-- 2-state signed `denote` evaluator for `IsOneStep` formulas across `(s, s')`,
preserving T2 `parentPresent(s')` cancellation in BOTH positive and negative signs. -/
noncomputable def evalOneStepDenote (ids : Identities C U) (obs : StateLocalPartialObs A D C U) :
    ∀ {n : Nat} (a : Formula A D n), IsOneStep a → Bool → Environment U n →
      TraceState C U → TraceState C U → Prop
  | _, .truth, _, pos, _, _, _ => polarity pos True
  | _, .atom a, _, pos, ρ, s, _ => polarity pos ((obs.atom a ρ s).getD False)
  | _, .not a, h, pos, ρ, s, s' => evalOneStepDenote ids obs a h (!pos) ρ s s'
  | _, .and a b, h, pos, ρ, s, s' => if pos then
      evalOneStepDenote ids obs a h.1 true ρ s s' ∧ evalOneStepDenote ids obs b h.2 true ρ s s' else
      evalOneStepDenote ids obs a h.1 false ρ s s' ∨ evalOneStepDenote ids obs b h.2 false ρ s s'
  | _, .or a b, h, pos, ρ, s, s' => if pos then
      evalOneStepDenote ids obs a h.1 true ρ s s' ∨ evalOneStepDenote ids obs b h.2 true ρ s s' else
      evalOneStepDenote ids obs a h.1 false ρ s s' ∧ evalOneStepDenote ids obs b h.2 false ρ s s'
  | _, .implies a b, h, pos, ρ, s, s' => if pos then
      evalOneStepDenote ids obs a h.1 false ρ s s' ∨ evalOneStepDenote ids obs b h.2 true ρ s s' else
      evalOneStepDenote ids obs a h.1 true ρ s s' ∧ evalOneStepDenote ids obs b h.2 false ρ s s'
  | _, .iff a b, h, pos, ρ, s, s' => if pos then
      (evalOneStepDenote ids obs a h.1 false ρ s s' ∨ evalOneStepDenote ids obs b h.2 true ρ s s') ∧
      (evalOneStepDenote ids obs b h.2 false ρ s s' ∨ evalOneStepDenote ids obs a h.1 true ρ s s') else
      (evalOneStepDenote ids obs a h.1 true ρ s s' ∧ evalOneStepDenote ids obs b h.2 false ρ s s') ∨
      (evalOneStepDenote ids obs b h.2 true ρ s s' ∧ evalOneStepDenote ids obs a h.1 false ρ s s')
  | _, .xor a b, h, pos, ρ, s, s' => if pos then
      (evalOneStepDenote ids obs a h.1 true ρ s s' ∧ evalOneStepDenote ids obs b h.2 false ρ s s') ∨
      (evalOneStepDenote ids obs a h.1 false ρ s s' ∧ evalOneStepDenote ids obs b h.2 true ρ s s') else
      (evalOneStepDenote ids obs a h.1 false ρ s s' ∨ evalOneStepDenote ids obs b h.2 true ρ s s') ∧
      (evalOneStepDenote ids obs a h.1 true ρ s s' ∨ evalOneStepDenote ids obs b h.2 false ρ s s')
  | _, .ite c a b, h, pos, ρ, s, s' => if pos then
      (evalOneStepDenote ids obs c h.1 false ρ s s' ∨ evalOneStepDenote ids obs a h.2.1 true ρ s s') ∧
      (evalOneStepDenote ids obs c h.1 true ρ s s' ∨ evalOneStepDenote ids obs b h.2.2 true ρ s s') else
      (evalOneStepDenote ids obs c h.1 true ρ s s' ∧ evalOneStepDenote ids obs a h.2.1 false ρ s s') ∨
      (evalOneStepDenote ids obs c h.1 false ρ s s' ∧ evalOneStepDenote ids obs b h.2.2 false ρ s s')
  | _, .next a, h, pos, ρ, _, s' =>
      stateParentPresent ids ρ.this s' →
        evalOneStepDenote ids obs a (isOneStep_of_isStateLocal h) pos ρ s' s'
  | _, .quant .all d a, h, pos, ρ, s, s' => if pos then
      ∀ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h true (ρ.push {x}) s s' else
      ∃ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h false (ρ.push {x}) s s'
  | _, .quant .some d a, h, pos, ρ, s, s' => if pos then
      ∃ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h true (ρ.push {x}) s s' else
      ∀ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h false (ρ.push {x}) s s'
  | _, .quant .no d a, h, pos, ρ, s, s' => if pos then
      ∀ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h false (ρ.push {x}) s s' else
      ∃ x ∈ (obs.domain d ρ s).getD ∅, evalOneStepDenote ids obs a h true (ρ.push {x}) s s'
  | _, .quant .one d a, h, pos, ρ, s, s' =>
      polarity pos (Quantifier.one.eval ((obs.domain d ρ s).getD ∅)
        (fun x => evalOneStepRaw ids obs a h (ρ.push {x}) s s'))
  | _, .quant .lone d a, h, pos, ρ, s, s' =>
      polarity pos (Quantifier.lone.eval ((obs.domain d ρ s).getD ∅)
        (fun x => evalOneStepRaw ids obs a h (ρ.push {x}) s s'))
  | _, .letSet d a, h, pos, ρ, s, s' =>
      evalOneStepDenote ids obs a h pos (ρ.push ((obs.domain d ρ s).getD ∅)) s s'
  | _, .eventually _, h, _, _, _, _ | _, .always _, h, _, _, _, _
  | _, .strongUntil _ _, h, _, _, _, _ | _, .weakUntil _ _, h, _, _, _, _ | _, .previous _, h, _, _, _, _
  | _, .weakPrevious _, h, _, _, _, _ | _, .once _, h, _, _, _, _ | _, .historically _, h, _, _, _, _
  | _, .since _ _, h, _, _, _, _ | _, .triggered _ _, h, _, _, _, _
  | _, .initially _, h, _, _, _, _ | _, .finally _, h, _, _, _, _ => h.elim

/-- Single-state strict definedness evaluator (specialized from `evalOneStepDefined` with `s' := s`). -/
noncomputable def evalStateLocalDefined (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    {n : Nat} (a : Formula A D n) (ha : IsStateLocal a) (ρ : Environment U n)
    (s : TraceState C U) : Prop :=
  evalOneStepDefined ids obs a (isOneStep_of_isStateLocal ha) ρ s s

/-- Single-state classical `raw` evaluator (specialized from `evalOneStepRaw` with `s' := s`). -/
noncomputable def evalStateLocalRaw (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    {n : Nat} (a : Formula A D n) (ha : IsStateLocal a) (ρ : Environment U n)
    (s : TraceState C U) : Prop :=
  evalOneStepRaw ids obs a (isOneStep_of_isStateLocal ha) ρ s s

/-- Single-state signed `denote` evaluator (specialized from `evalOneStepDenote` with `s' := s`). -/
noncomputable def evalStateLocalDenote (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    {n : Nat} (a : Formula A D n) (ha : IsStateLocal a) (pos : Bool) (ρ : Environment U n)
    (s : TraceState C U) : Prop :=
  evalOneStepDenote ids obs a (isOneStep_of_isStateLocal ha) pos ρ s s

/-- Combined 2-state strict satisfaction (`Defined ∧ denote`) for `IsOneStep` formulas. -/
noncomputable def evalOneStepSatisfies (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    {n : Nat} (a : Formula A D n) (ha : IsOneStep a) (pos : Bool) (ρ : Environment U n)
    (s s' : TraceState C U) : Prop :=
  evalOneStepDefined ids obs a ha ρ s s' ∧ evalOneStepDenote ids obs a ha pos ρ s s'

private theorem evalOneStepDefined_stateLocal_irrel (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (ρ : Environment U n) (s s₁ s₂ : TraceState C U) :
    evalOneStepDefined ids obs a (isOneStep_of_isStateLocal ha) ρ s s₁ ↔
      evalOneStepDefined ids obs a (isOneStep_of_isStateLocal ha) ρ s s₂ := by
  induction a with
  | truth | atom _ => rfl
  | not _ ih => exact ih ha ρ
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    exact and_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | ite _ _ _ ihc iha ihb =>
    exact and_congr (ihc ha.1 ρ) (and_congr (iha ha.2.1 ρ) (ihb ha.2.2 ρ))
  | quant _ _ _ ih =>
    exact exists_congr fun S => and_congr_right fun _ => forall₂_congr fun x _ => ih ha (ρ.push {x})
  | letSet _ _ ih =>
    exact exists_congr fun S => and_congr_right fun _ => ih ha (ρ.push S)
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

private theorem evalOneStepRaw_stateLocal_irrel (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (ρ : Environment U n) (s s₁ s₂ : TraceState C U) :
    evalOneStepRaw ids obs a (isOneStep_of_isStateLocal ha) ρ s s₁ ↔
      evalOneStepRaw ids obs a (isOneStep_of_isStateLocal ha) ρ s s₂ := by
  induction a with
  | truth | atom _ => rfl
  | not _ ih => exact not_congr (ih ha ρ)
  | and _ _ iha ihb => exact and_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | or _ _ iha ihb => exact or_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | implies _ _ iha ihb => exact imp_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | iff _ _ iha ihb => exact iff_congr (iha ha.1 ρ) (ihb ha.2 ρ)
  | xor _ _ iha ihb => exact not_congr (iff_congr (iha ha.1 ρ) (ihb ha.2 ρ))
  | ite _ _ _ ihc iha ihb =>
    exact and_congr (imp_congr (ihc ha.1 ρ) (iha ha.2.1 ρ))
      (imp_congr (not_congr (ihc ha.1 ρ)) (ihb ha.2.2 ρ))
  | quant q d _ ih =>
    exact Quantifier.congr q ((obs.domain d ρ s).getD ∅) (fun x _ => ih ha (ρ.push {x}))
  | letSet d _ ih => exact ih ha (ρ.push ((obs.domain d ρ s).getD ∅))
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

private theorem evalOneStepDenote_stateLocal_irrel (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (pos : Bool) (ρ : Environment U n) (s s₁ s₂ : TraceState C U) :
    evalOneStepDenote ids obs a (isOneStep_of_isStateLocal ha) pos ρ s s₁ ↔
      evalOneStepDenote ids obs a (isOneStep_of_isStateLocal ha) pos ρ s s₂ := by
  induction a generalizing pos with
  | truth | atom _ => rfl
  | not _ ih => exact ih ha (!pos) ρ
  | and _ _ iha ihb =>
    cases pos
    · exact or_congr (iha ha.1 false ρ) (ihb ha.2 false ρ)
    · exact and_congr (iha ha.1 true ρ) (ihb ha.2 true ρ)
  | or _ _ iha ihb =>
    cases pos
    · exact and_congr (iha ha.1 false ρ) (ihb ha.2 false ρ)
    · exact or_congr (iha ha.1 true ρ) (ihb ha.2 true ρ)
  | implies _ _ iha ihb =>
    cases pos
    · exact and_congr (iha ha.1 true ρ) (ihb ha.2 false ρ)
    · exact or_congr (iha ha.1 false ρ) (ihb ha.2 true ρ)
  | iff _ _ iha ihb =>
    cases pos
    · exact or_congr (and_congr (iha ha.1 true ρ) (ihb ha.2 false ρ))
        (and_congr (ihb ha.2 true ρ) (iha ha.1 false ρ))
    · exact and_congr (or_congr (iha ha.1 false ρ) (ihb ha.2 true ρ))
        (or_congr (ihb ha.2 false ρ) (iha ha.1 true ρ))
  | xor _ _ iha ihb =>
    cases pos
    · exact and_congr (or_congr (iha ha.1 false ρ) (ihb ha.2 true ρ))
        (or_congr (iha ha.1 true ρ) (ihb ha.2 false ρ))
    · exact or_congr (and_congr (iha ha.1 true ρ) (ihb ha.2 false ρ))
        (and_congr (iha ha.1 false ρ) (ihb ha.2 true ρ))
  | ite _ _ _ ihc iha ihb =>
    cases pos
    · exact or_congr (and_congr (ihc ha.1 true ρ) (iha ha.2.1 false ρ))
        (and_congr (ihc ha.1 false ρ) (ihb ha.2.2 false ρ))
    · exact and_congr (or_congr (ihc ha.1 false ρ) (iha ha.2.1 true ρ))
        (or_congr (ihc ha.1 true ρ) (ihb ha.2.2 true ρ))
  | quant q d body ih =>
    cases q with
    | all =>
      cases pos
      · exact exists_congr fun x => and_congr_right fun _ => ih ha false (ρ.push {x})
      · exact forall₂_congr fun x _ => ih ha true (ρ.push {x})
    | some =>
      cases pos
      · exact forall₂_congr fun x _ => ih ha false (ρ.push {x})
      · exact exists_congr fun x => and_congr_right fun _ => ih ha true (ρ.push {x})
    | no =>
      cases pos
      · exact exists_congr fun x => and_congr_right fun _ => ih ha true (ρ.push {x})
      · exact forall₂_congr fun x _ => ih ha false (ρ.push {x})
    | one =>
      have hq := Quantifier.congr .one ((obs.domain d ρ s).getD ∅)
        (fun x _ => evalOneStepRaw_stateLocal_irrel ids obs body ha (ρ.push {x}) s s₁ s₂)
      cases pos <;> simp [evalOneStepDenote, polarity, hq]
    | lone =>
      have hq := Quantifier.congr .lone ((obs.domain d ρ s).getD ∅)
        (fun x _ => evalOneStepRaw_stateLocal_irrel ids obs body ha (ρ.push {x}) s s₁ s₂)
      cases pos <;> simp [evalOneStepDenote, polarity, hq]
  | letSet d _ ih => exact ih ha pos (ρ.push ((obs.domain d ρ s).getD ∅))
  | next _ | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

-- [proof->req~behavioral-k-induction~1]
theorem evalOneStepDefined_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsOneStep a)
    (ρ : Environment U n) (t : Nat) :
    evalOneStepDefined ids obs a ha ρ (σ t) (σ (t + 1)) ↔
      a.Defined (toTrace ids σ) (obs.toPartial (toTrace ids σ)) ρ t := by
  induction a generalizing t with
  | truth | atom _ => rfl
  | not _ ih => exact ih ha ρ t
  | and _ _ iha ihb | or _ _ iha ihb | implies _ _ iha ihb | iff _ _ iha ihb | xor _ _ iha ihb =>
    exact and_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | ite _ _ _ ihc iha ihb =>
    exact and_congr (ihc ha.1 ρ t) (and_congr (iha ha.2.1 ρ t) (ihb ha.2.2 ρ t))
  | next inner ih =>
    exact imp_congr Iff.rfl
      ((evalOneStepDefined_stateLocal_irrel ids obs inner ha ρ (σ (t + 1)) (σ (t + 1)) (σ (t + 2))).trans
        (ih (isOneStep_of_isStateLocal ha) ρ (t + 1)))
  | quant _ _ _ ih =>
    exact exists_congr fun S => and_congr_right fun _ => forall₂_congr fun x _ => ih ha (ρ.push {x}) t
  | letSet _ _ ih =>
    exact exists_congr fun S => and_congr_right fun _ => ih ha (ρ.push S) t
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

theorem evalOneStepRaw_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsOneStep a)
    (ρ : Environment U n) (t : Nat) :
    evalOneStepRaw ids obs a ha ρ (σ t) (σ (t + 1)) ↔
      a.raw (toTrace ids σ) (obs.toPartial (toTrace ids σ)).canonical ρ t := by
  induction a generalizing t with
  | truth | atom _ => rfl
  | not _ ih => exact not_congr (ih ha ρ t)
  | and _ _ iha ihb => exact and_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | or _ _ iha ihb => exact or_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | implies _ _ iha ihb => exact imp_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | iff _ _ iha ihb => exact iff_congr (iha ha.1 ρ t) (ihb ha.2 ρ t)
  | xor _ _ iha ihb => exact not_congr (iff_congr (iha ha.1 ρ t) (ihb ha.2 ρ t))
  | ite _ _ _ ihc iha ihb =>
    exact and_congr (imp_congr (ihc ha.1 ρ t) (iha ha.2.1 ρ t))
      (imp_congr (not_congr (ihc ha.1 ρ t)) (ihb ha.2.2 ρ t))
  | next inner ih =>
    exact imp_congr Iff.rfl
      ((evalOneStepRaw_stateLocal_irrel ids obs inner ha ρ (σ (t + 1)) (σ (t + 1)) (σ (t + 2))).trans
        (ih (isOneStep_of_isStateLocal ha) ρ (t + 1)))
  | quant q d _ ih =>
    exact Quantifier.congr q ((obs.domain d ρ (σ t)).getD ∅) (fun x _ => ih ha (ρ.push {x}) t)
  | letSet d _ ih => exact ih ha (ρ.push ((obs.domain d ρ (σ t)).getD ∅)) t
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

-- [proof->req~behavioral-k-induction~1]
theorem evalOneStepDenote_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsOneStep a)
    (pos : Bool) (ρ : Environment U n) (t : Nat) :
    evalOneStepDenote ids obs a ha pos ρ (σ t) (σ (t + 1)) ↔
      a.denote (toTrace ids σ) (obs.toPartial (toTrace ids σ)).canonical pos ρ t := by
  induction a generalizing pos t with
  | truth | atom _ => rfl
  | not _ ih => exact ih ha (!pos) ρ t
  | and _ _ iha ihb =>
    cases pos
    · exact or_congr (iha ha.1 false ρ t) (ihb ha.2 false ρ t)
    · exact and_congr (iha ha.1 true ρ t) (ihb ha.2 true ρ t)
  | or _ _ iha ihb =>
    cases pos
    · exact and_congr (iha ha.1 false ρ t) (ihb ha.2 false ρ t)
    · exact or_congr (iha ha.1 true ρ t) (ihb ha.2 true ρ t)
  | implies _ _ iha ihb =>
    cases pos
    · exact and_congr (iha ha.1 true ρ t) (ihb ha.2 false ρ t)
    · exact or_congr (iha ha.1 false ρ t) (ihb ha.2 true ρ t)
  | iff _ _ iha ihb =>
    cases pos
    · exact or_congr (and_congr (iha ha.1 true ρ t) (ihb ha.2 false ρ t))
        (and_congr (ihb ha.2 true ρ t) (iha ha.1 false ρ t))
    · exact and_congr (or_congr (iha ha.1 false ρ t) (ihb ha.2 true ρ t))
        (or_congr (ihb ha.2 false ρ t) (iha ha.1 true ρ t))
  | xor _ _ iha ihb =>
    cases pos
    · exact and_congr (or_congr (iha ha.1 false ρ t) (ihb ha.2 true ρ t))
        (or_congr (iha ha.1 true ρ t) (ihb ha.2 false ρ t))
    · exact or_congr (and_congr (iha ha.1 true ρ t) (ihb ha.2 false ρ t))
        (and_congr (iha ha.1 false ρ t) (ihb ha.2 true ρ t))
  | ite _ _ _ ihc iha ihb =>
    cases pos
    · exact or_congr (and_congr (ihc ha.1 true ρ t) (iha ha.2.1 false ρ t))
        (and_congr (ihc ha.1 false ρ t) (ihb ha.2.2 false ρ t))
    · exact and_congr (or_congr (ihc ha.1 false ρ t) (iha ha.2.1 true ρ t))
        (or_congr (ihc ha.1 true ρ t) (ihb ha.2.2 true ρ t))
  | next inner ih =>
    exact imp_congr Iff.rfl
      ((evalOneStepDenote_stateLocal_irrel ids obs inner ha pos ρ (σ (t + 1)) (σ (t + 1)) (σ (t + 2))).trans
        (ih (isOneStep_of_isStateLocal ha) pos ρ (t + 1)))
  | quant q d body ih =>
    cases q with
    | all =>
      cases pos
      · exact exists_congr fun x => and_congr_right fun _ => ih ha false (ρ.push {x}) t
      · exact forall₂_congr fun x _ => ih ha true (ρ.push {x}) t
    | some =>
      cases pos
      · exact forall₂_congr fun x _ => ih ha false (ρ.push {x}) t
      · exact exists_congr fun x => and_congr_right fun _ => ih ha true (ρ.push {x}) t
    | no =>
      cases pos
      · exact exists_congr fun x => and_congr_right fun _ => ih ha true (ρ.push {x}) t
      · exact forall₂_congr fun x _ => ih ha false (ρ.push {x}) t
    | one =>
      have hq := Quantifier.congr .one ((obs.domain d ρ (σ t)).getD ∅)
        (fun x _ => evalOneStepRaw_iff ids obs σ body ha (ρ.push {x}) t)
      cases pos <;> simp [evalOneStepDenote, Formula.denote, polarity,
        PartialObservation.canonical, PartialObservation.complete, StateLocalPartialObs.toPartial, hq]
    | lone =>
      have hq := Quantifier.congr .lone ((obs.domain d ρ (σ t)).getD ∅)
        (fun x _ => evalOneStepRaw_iff ids obs σ body ha (ρ.push {x}) t)
      cases pos <;> simp [evalOneStepDenote, Formula.denote, polarity,
        PartialObservation.canonical, PartialObservation.complete, StateLocalPartialObs.toPartial, hq]
  | letSet d _ ih => exact ih ha pos (ρ.push ((obs.domain d ρ (σ t)).getD ∅)) t
  | eventually _ | always _ | strongUntil _ _ | weakUntil _ _
  | previous _ | weakPrevious _ | once _ | historically _ | since _ _
  | triggered _ _ | initially _ | «finally» _ => exact ha.elim

theorem evalStateLocalDefined_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (ρ : Environment U n) (t : Nat) :
    evalStateLocalDefined ids obs a ha ρ (σ t) ↔
      a.Defined (toTrace ids σ) (obs.toPartial (toTrace ids σ)) ρ t :=
  (evalOneStepDefined_stateLocal_irrel ids obs a ha ρ (σ t) (σ t) (σ (t + 1))).trans
    (evalOneStepDefined_iff ids obs σ a (isOneStep_of_isStateLocal ha) ρ t)

theorem evalStateLocalRaw_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (ρ : Environment U n) (t : Nat) :
    evalStateLocalRaw ids obs a ha ρ (σ t) ↔
      a.raw (toTrace ids σ) (obs.toPartial (toTrace ids σ)).canonical ρ t :=
  (evalOneStepRaw_stateLocal_irrel ids obs a ha ρ (σ t) (σ t) (σ (t + 1))).trans
    (evalOneStepRaw_iff ids obs σ a (isOneStep_of_isStateLocal ha) ρ t)

theorem evalStateLocalDenote_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsStateLocal a)
    (pos : Bool) (ρ : Environment U n) (t : Nat) :
    evalStateLocalDenote ids obs a ha pos ρ (σ t) ↔
      a.denote (toTrace ids σ) (obs.toPartial (toTrace ids σ)).canonical pos ρ t :=
  (evalOneStepDenote_stateLocal_irrel ids obs a ha pos ρ (σ t) (σ t) (σ (t + 1))).trans
    (evalOneStepDenote_iff ids obs σ a (isOneStep_of_isStateLocal ha) pos ρ t)

-- [proof->req~behavioral-k-induction~1]
/-- Exact 2-state strict satisfaction equivalence (`Defined ∧ denote`, preserving T2
parent-lifetime cancellation in both signs) for every `IsOneStep` surface formula. -/
theorem evalOneStepSatisfies_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (σ : Nat → TraceState C U) {n : Nat} (a : Formula A D n) (ha : IsOneStep a)
    (pos : Bool) (ρ : Environment U n) (t : Nat) :
    evalOneStepSatisfies ids obs a ha pos ρ (σ t) (σ (t + 1)) ↔
      a.Satisfies (toTrace ids σ) (obs.toPartial (toTrace ids σ)) pos ρ t :=
  and_congr (evalOneStepDefined_iff ids obs σ a ha ρ t)
    (evalOneStepDenote_iff ids obs σ a ha pos ρ t)

-- [proof->req~behavioral-k-induction~1]
/-- Pointwise agreement between the syntactic `Core` 2-state evaluator on
`a.checkedCore pos` and the direct surface 2-state evaluator `evalOneStepSatisfies`. -/
theorem evalCoreOneStep_checkedCore_iff (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U) {n : Nat} (a : Formula A D n)
    (ha : IsOneStep a) (pos : Bool) (ρ : Environment U n)
    (s s' : TraceState C U) :
    evalCoreOneStep ids obs.checked (a.checkedCore pos)
        (checkedCore_isOneStep a pos ha) ρ s s' ↔
      evalOneStepSatisfies ids obs a ha pos ρ s s' := by
  let σ : Nat → TraceState C U := fun
    | 0 => s
    | _ + 1 => s'
  have hcore := evalCoreOneStep_iff ids obs.checked σ (a.checkedCore pos)
    (checkedCore_isOneStep a pos ha) ρ 0
  rw [obs.checked_toObservation (toTrace ids σ),
    Formula.checkedCore_agrees (toTrace ids σ) (obs.toPartial (toTrace ids σ)) a pos ρ 0] at hcore
  exact hcore.trans (evalOneStepSatisfies_iff ids obs σ a ha pos ρ 0).symm

-- [proof->req~behavioral-k-induction~1]
/-- Exact 1-step relational past-future safety duality: an adjacent-step property
`rel (σ t) (σ (t + 1))` holds for every `t : Nat` iff its 1-step delayed deterministic
verdict (`True` at `t = 0`, `rel (σ t) (σ (t + 1))` at `t + 1`) holds invariantly. -/
theorem forall_oneStep_iff_delayed {S : Type u} (rel : S → S → Prop) (σ : Nat → S) :
    (∀ t, rel (σ t) (σ (t + 1))) ↔
      (∀ t, match t with | 0 => True | t + 1 => rel (σ t) (σ (t + 1))) := by
  constructor
  · intro h t
    cases t with
    | zero => trivial
    | succ t => exact h t
  · intro h t
    exact h (t + 1)

/-- Surface 1-step safety duality for attached `IsOneStep` assertions (covering
`let`-captured guarded `X`, `X p => X q`, nested `let`, quantifiers, and all
Boolean connectives with strict `Defined` and T2 parent-lifetime cancellation). -/
theorem forall_oneStep_surface_iff_delayed (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U) (ctx : TraceState C U → Set U)
    (body : Formula A D 0) (hb : IsOneStep body) (σ : Nat → TraceState C U) :
    (∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
      body.Satisfies (toTrace ids σ) (obs.toPartial (toTrace ids σ)) true (.closed x) t) ↔
    (∀ t, match t with
      | 0 => True
      | t + 1 => ∀ x, x ∈ ctx (σ t) → x ∈ (σ t).live →
          evalOneStepSatisfies ids obs body hb true (.closed x) (σ t) (σ (t + 1))) := by
  exact (forall_congr' fun t => forall_congr' fun x =>
    imp_congr Iff.rfl (imp_congr Iff.rfl
      (evalOneStepSatisfies_iff ids obs σ body hb true (.closed x) t).symm)).trans
    (forall_oneStep_iff_delayed
      (fun s s' => ∀ x, x ∈ ctx s → x ∈ s.live →
        evalOneStepSatisfies ids obs body hb true (.closed x) s s') σ)

end SafetyDuality

end Clafer.Behavioral.TemporalTester
