module

public import Clafer.Behavioral.ModelVerification
public import Clafer.Behavioral.KInductionExamples

/-!
# Kernel-checked witnesses for strengthened `l2s`, unbounded feasibility, and vacuity

Exercises positive proofs, counterexample certification, and explicit soundness
boundaries for:

1. **Lemma-strengthened generalized Büchi `l2s` (`#218` item 4):**
   - `strengthenTS`: unreachable violating self-loop causes plain `l2s` 1-induction
     (`SimpleStepObs` at `k = 1`) to fail, while strengthening with the 1-inductive
     invariant `L s := s ≠ 2` makes `seenViol = false` 1-inductive on
     `l2sSystemStrengthened` and proves fair safety via
     `finite_l2sSystem_strengthened_proves_fair_safety`.
   - `savedOkTS`: direct `k = 1` `SimpleStepObs` strengthened `l2s` proof of fair
     safety via `finite_l2sSystem_strengthened_kInduction_proves_fair_safety`.
   - `infBranchTS`: on an infinite state space (`Fin 4 × Int`), a non-invariant
     `obs`-respecting restriction `L` still soundly certifies a genuine fair
     counterexample via `l2sSystem_strengthened_bad_certifies_fair_counterexample`
     and `l2sSystem_strengthened_bad_certifies_restricted_fair_counterexample`.
2. **Soundness boundaries for `l2s` strengthening:**
   - `hiddenInvTS`: an invariant `L` that does NOT respect `obs` breaks
     `FairObsCongruence` on `ts.restrict L`.
   - `hiddenFlipTS`: a non-`obs`-respecting predicate `L` breaks `SimpleStepObs`
     soundness (passes `BaseHolds` and `SimpleStepObs` at `k = 1`, yet fails `Invariant`).
   - `nonInvRestrictTS`: restricting by an `obs`-respecting predicate `L` that is
     NOT a fair-run invariant makes `l2s` proof unsound (no bad lasso in
     `l2sSystemStrengthened`, yet `ts` has a fair violating run).
3. **Unbounded model emptiness (`NO_RUN`), vacuity transfer (`#215`), and
   feasibility (`HAS_RUN`, `#185` / `#217`):**
   - `vacuousFairTS`: every finite prefix length `k` is satisfiable (`¬ NoInitPath k`),
     yet finite-state `l2s` emptiness (`viol := fun _ => True`) proves
     `¬ HasFairRun fair` (`NO_RUN`).
   - `feasibleInfTS`: infinite-state (`Fin 2 × Int`) fair lasso certifies
     `HasFairRun fair` (`HAS_RUN`) via `l2sSystem_emptiness_certifies_hasFairRun`.
   - `counter_l2s_emptiness_unsound_infinite`: on infinite-state `counterTS`,
     `l2s` emptiness proves `ReachInvariant (¬ l2sBad)` despite `HasFairRun`,
     witnessing why `NO_RUN` requires `[Fintype O]`.
4. **End-to-end compiled `scopedBehavioralModel` witnesses:**
   - `compiled_vacModel_emptiness_and_vacuity`: finite-state `l2s` emptiness proves
     `¬ Possible ∅` and vacuous assertion of ALL assertions (including `assert [ !true ]`
     and arbitrary unconfirmed assertions).
   - `compiled_feasibleModel_possible`: certified fair lasso proves `Possible ∅`.
   - `compiled_feasibleModel_strengthened_by_assertion`: proves the prerequisite
     state-local assertion `lemmaA := [ !atom () ]` on `scopedBehavioralModel`.
   - `compiled_feasibleModel_strengthened_l2s_proves_always_not_atom`: uses the
     previously proved state-local assertion `lemmaA := [ !atom () ]` to strengthen
     generalized Büchi `l2s` and prove the distinct temporal assertion
     `targetA := [ G (!atom ()) ]` via
     `compiled_behavioral_l2s_strengthened_by_assertion_asserts`.
   - `compiled_ads_vacuity_iff_one_eq_zero`: `¬ Possible ∅ ↔ Asserts (assert [ 1 = 0 ])`
     on the repository's `adsModel` with `StateLocalPartialObs.primitives`.
-/

@[expose] public section
namespace Clafer.Behavioral.L2SStrengtheningExamples

open Clafer.Behavioral
open Clafer.Behavioral.TransitionSystem
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.TemporalTester
open Clafer.Behavioral.ModelVerification
open Clafer.Behavioral.KInductionExamples

/-! ## 1. Strengthened `l2s` succeeds at `k = 1` where plain `l2s` 1-induction fails -/

/-- 3-state fair system: reachable cycle `0 ↔ 1` (with `fair` at `1`), plus an
unreachable violating self-loop `2 → 2` (with both `fair` and `viol` at `2`). -/
def strengthenTS : System (Fin 3) where
  init s := s = 0
  trans s s' :=
    (s = 0 ∧ s' = 1) ∨
    (s = 1 ∧ s' = 0) ∨
    (s = 2 ∧ s' = 2)

def strengthenFair : Fin 1 → Fin 3 → Prop := fun _ s => s = 1 ∨ s = 2
def strengthenViol : Fin 3 → Prop := fun s => s = 2
def strengthenLemma : Fin 3 → Prop := fun s => s ≠ 2

-- [utest->req~behavioral-k-induction~1]
theorem strengthenTS_fairObsCongruence :
    strengthenTS.FairObsCongruence id strengthenFair strengthenViol where
  trans _ _ _ h := by subst h; exact Iff.rfl
  viol _ _ h := by subst h; exact Iff.rfl
  fair _ _ _ h := by subst h; exact Iff.rfl

theorem strengthenTS_lemma_reachInvariant :
    strengthenTS.ReachInvariant strengthenLemma := by
  refine strengthenTS.kInduction_sound (k := 1) ?_ ?_
  · intro p m hm hp
    have hm0 : m = 0 := by omega
    subst hm0
    rw [hp.1]
    simp [strengthenLemma]
  · intro p hp hprev
    have h0 : p 0 ≠ 2 := hprev 0 (by omega)
    rcases hp 0 (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h2, _⟩
    · rw [h1]; simp [strengthenLemma]
    · rw [h1]; simp [strengthenLemma]
    · exact (h0 h2).elim

/-- Without lemma strengthening, 1-induction (`SimpleStepObs` at `k = 1`) on
`strengthenTS.l2sSystem` FAILS on the unreachable `2 → 2` transition. -/
theorem strengthenTS_plain_l2s_step1_fails :
    ¬ (strengthenTS.l2sSystem id strengthenFair strengthenViol).SimpleStepObs
        (System.l2sObs id) (fun st => ¬ System.l2sBad id st) 1 := by
  intro hstep
  let q : Nat → System.L2SState (Fin 3) (Fin 3) 1
    | 0 => ⟨2, false, none, true, fun _ => false⟩
    | _ + 1 => ⟨2, true, some 2, true, fun _ => true⟩
  have hpath : (strengthenTS.l2sSystem id strengthenFair strengthenViol).IsPath 1 q := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · simp [q, strengthenViol]
    · intro h; cases h
    · intro _ _; exact ⟨rfl, fun _ => by simp [q, strengthenFair]⟩
    · intro h; cases h
  have hsimple : System.SimplePathObs (System.l2sObs id) 1 q := by
    intro i j hij hj heq
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    have hsaved : (q 0).saved = (q 1).saved := (Prod.mk.inj (Prod.mk.inj heq).2).1
    cases hsaved
  have hprev : ∀ i, i < 1 → ¬ System.l2sBad id (q i) := by
    intro i hi hbad
    have hi0 : i = 0 := by omega
    subst hi0
    have hs : (q 0).saved = true := hbad.1
    cases hs
  exact hstep q hpath hsimple hprev ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Strengthening `l2s` with the 1-inductive invariant `strengthenLemma` (`s ≠ 2`)
makes `seenViol = false` 1-inductive on `strengthenTS.l2sSystemStrengthened`, proving
fair safety of `strengthenTS` via `finite_l2sSystem_strengthened_proves_fair_safety`. -/
theorem strengthenTS_strengthened_l2s_proves :
    ∀ σ, strengthenTS.IsFairRun strengthenFair σ → ∀ t, ¬ strengthenViol (σ t) := by
  have hL : strengthenTS.FairInvariant strengthenFair strengthenLemma :=
    strengthenTS.fairInvariant_of_reachInvariant strengthenTS_lemma_reachInvariant
  have hno_viol : (strengthenTS.l2sSystemStrengthened id strengthenFair strengthenViol
      strengthenLemma).ReachInvariant (fun st => st.seenViol = false) := by
    refine System.kInduction_sound _ (k := 1) ?_ ?_
    · intro p m hm hp
      have hm0 : m = 0 := by omega
      subst hm0
      exact hp.1.1.2.2.2.1
    · intro p hp hprev
      have h0 : (p 0).seenViol = false := hprev 0 (by omega)
      have hstep := hp 0 (by omega)
      have hne2 : (p 0).cur ≠ 2 := hstep.1.1.2.1
      cases hv : (p 1).seenViol
      · rfl
      · rcases hstep.1.2.2.1.mp hv with htrue | hcur2
        · rw [h0] at htrue; cases htrue
        · exact (hne2 hcur2).elim
  exact strengthenTS.finite_l2sSystem_strengthened_proves_fair_safety hL
    (fun st hreach hbad => Bool.false_ne_true ((hno_viol st hreach).symm.trans hbad.2.2.1))

/-- Direct `k = 1` `SimpleStepObs` strengthened `l2s` witness (`savedOkTS`):
`0 → 0` (init, not fair, not viol) and unreachable `1 → 1` (fair and viol).
Plain `l2s` 1-induction fails on `1 → 1`, whereas `l2sSystemStrengthened` with
`L s := s = 0` proves fair safety directly at `k = 1` via
`finite_l2sSystem_strengthened_kInduction_proves_fair_safety`. -/
def savedOkTS : System (Fin 2) where
  init s := s = 0
  trans s s' := (s = 0 ∧ s' = 0) ∨ (s = 1 ∧ s' = 1)

theorem savedOkTS_strengthened_l2s_k1_proves :
    ∀ σ, savedOkTS.IsFairRun (fun (_ : Fin 1) s => s = 1) σ → ∀ t, ¬ (σ t = 1) := by
  let fair : Fin 1 → Fin 2 → Prop := fun _ s => s = 1
  let viol : Fin 2 → Prop := fun s => s = 1
  let L : Fin 2 → Prop := fun s => s = 0
  have hcong : savedOkTS.FairObsCongruence id fair viol :=
    ⟨fun _ _ _ h => by subst h; exact Iff.rfl,
     fun _ _ h => by subst h; exact Iff.rfl,
     fun _ _ _ h => by subst h; exact Iff.rfl⟩
  have hL_obs : ∀ s₁ s₂ : Fin 2, id s₁ = id s₂ → (L s₁ ↔ L s₂) := by
    intro _ _ h; subst h; exact Iff.rfl
  have hL_reach : savedOkTS.ReachInvariant L := by
    refine savedOkTS.kInduction_sound (k := 1) ?_ ?_
    · intro p m hm hp
      have hm0 : m = 0 := by omega
      subst hm0
      exact hp.1
    · intro p hp hprev
      have h0 : p 0 = 0 := hprev 0 (by omega)
      rcases hp 0 (by omega) with ⟨_, h1⟩ | ⟨habs, _⟩
      · exact h1
      · rw [h0] at habs; cases habs
  have hL : savedOkTS.FairInvariant fair L := savedOkTS.fairInvariant_of_reachInvariant hL_reach
  refine savedOkTS.finite_l2sSystem_strengthened_kInduction_proves_fair_safety
    hcong hL_obs hL (k := 1) ?_ ?_
  · intro p m hm hp hbad
    have hm0 : m = 0 := by omega
    subst hm0
    have hs0 : (p 0).saved = false := hp.1.1.2.1
    exact Bool.false_ne_true (hs0.symm.trans hbad.1)
  · intro p hp _ hprev hbad
    have hstep := hp 0 (by omega)
    have hcur0 : (p 0).cur = 0 := hstep.1.1.2.1
    have hcur1 : (p 1).cur = 0 := hstep.1.1.2.2
    cases hs0 : (p 0).saved
    · have hsnap := hstep.1.2.2.2.2.1 hs0 hbad.1
      have hf0 : fair 0 (p 0).cur := (hsnap.2 0).mp (hbad.2.2.2 0)
      rw [hcur0] at hf0
      cases hf0
    · have hhold := hstep.1.2.2.2.2.2 hs0
      have hsavedObs0 : (p 0).savedObs = some (id (p 0).cur) := by
        rw [← hhold.1, hbad.2.1, hcur1, hcur0]
      have hseenViol0 : (p 0).seenViol = true := by
        rcases hstep.1.2.2.1.mp hbad.2.2.1 with hv0 | hcur_viol
        · exact hv0
        · rw [hcur0] at hcur_viol; cases hcur_viol
      have hseenFair0 : ∀ r : Fin 1, (p 0).seenFair r = true := by
        intro r
        rcases (hhold.2 r).mp (hbad.2.2.2 r) with hf0 | hcur_fair
        · exact hf0
        · rw [hcur0] at hcur_fair; cases hcur_fair
      exact hprev 0 (by omega) ⟨hs0, hsavedObs0, hseenViol0, hseenFair0⟩

/-! ## 2. Strengthened `l2s` counterexample certification on an infinite state space -/

/-- Infinite-state (`Fin 4 × Int`) fair system with an extra branch `0 → 3 → 3`:
restricting by the NON-invariant `L p := p.1 ≠ 3` still soundly certifies a genuine
fair counterexample reaching `viol` (`p.1 = 2`) while visiting `fair` (`p.1 = 1`). -/
def infBranchTS : System (Fin 4 × Int) where
  init p := p.1 = 0 ∧ p.2 = 0
  trans p q :=
    (p.1 = 0 ∧ (q.1 = 1 ∨ q.1 = 2 ∨ q.1 = 3)) ∨
    (p.1 = 1 ∧ q.1 = 0) ∨
    (p.1 = 2 ∧ q.1 = 1) ∨
    (p.1 = 3 ∧ q.1 = 3)

def infBranchObs (p : Fin 4 × Int) : Fin 4 := p.1
def infBranchFair : Fin 1 → Fin 4 × Int → Prop := fun _ p => p.1 = 1
def infBranchViol : Fin 4 × Int → Prop := fun p => p.1 = 2
def infBranchLemma : Fin 4 × Int → Prop := fun p => p.1 ≠ 3

-- [utest->req~behavioral-k-induction~1]
theorem infBranchTS_lemma_not_invariant : ¬ infBranchTS.Invariant infBranchLemma := by
  intro hinv
  let σ : Nat → Fin 4 × Int
    | 0 => (0, 0)
    | _ + 1 => (3, 0)
  have hrun : infBranchTS.IsRun σ := by
    refine ⟨⟨rfl, rfl⟩, fun t => ?_⟩
    cases t with
    | zero => exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
    | succ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact hinv σ hrun 1 rfl

theorem infBranchTS_strengthened_certifies_fair_counterexample :
    (∃ σ, infBranchTS.IsFairRun infBranchFair σ ∧ ∃ t, infBranchViol (σ t)) ∧
    (∃ σ, (infBranchTS.restrict infBranchLemma).IsFairRun infBranchFair σ ∧
      infBranchTS.IsFairRun infBranchFair σ ∧ (∀ t, infBranchLemma (σ t)) ∧
      ∃ t, infBranchViol (σ t)) := by
  have hcong : infBranchTS.FairObsCongruence infBranchObs infBranchFair infBranchViol := by
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ p₂ q heq
      change p₁.1 = p₂.1 at heq
      simp [infBranchTS, heq]
    · intro p₁ p₂ heq
      change p₁.1 = p₂.1 at heq
      simp [infBranchViol, heq]
    · intro _ p₁ p₂ heq
      change p₁.1 = p₂.1 at heq
      simp [infBranchFair, heq]
  have hL_obs : ∀ p₁ p₂, infBranchObs p₁ = infBranchObs p₂ →
      (infBranchLemma p₁ ↔ infBranchLemma p₂) := by
    intro p₁ p₂ heq
    change p₁.1 = p₂.1 at heq
    simp [infBranchLemma, heq]
  let q : Nat → System.L2SState (Fin 4 × Int) (Fin 4) 1
    | 0 => ⟨(0, 0), false, none, false, fun _ => false⟩
    | 1 => ⟨(2, 1), true, some 0, false, fun _ => false⟩
    | 2 => ⟨(1, 2), true, some 0, true, fun _ => false⟩
    | _ + 3 => ⟨(0, 3), true, some 0, true, fun _ => true⟩
  have hpath_res : ((infBranchTS.restrict infBranchLemma).l2sSystem
      infBranchObs infBranchFair infBranchViol).IsInitPath 3 q := by
    refine ⟨⟨⟨⟨rfl, rfl⟩, by simp [q, infBranchLemma]⟩, rfl, rfl, rfl, fun _ => rfl⟩, fun i hi => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · refine ⟨⟨Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩, by simp [q, infBranchLemma], by simp [q, infBranchLemma]⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · simp [q, infBranchViol]
      · intro h; cases h
      · intro _ _; exact ⟨rfl, fun _ => by simp [q, infBranchFair]⟩
      · intro h; cases h
    · refine ⟨⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [q, infBranchLemma], by simp [q, infBranchLemma]⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp [q, infBranchViol]
      · intro h; cases h
      · intro h _; cases h
      · intro _; exact ⟨rfl, fun _ => by simp [q, infBranchFair]⟩
    · refine ⟨⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [q, infBranchLemma], by simp [q, infBranchLemma]⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp [q, infBranchViol]
      · intro h; cases h
      · intro h _; cases h
      · intro _; exact ⟨rfl, fun _ => by simp [q, infBranchFair]⟩
  have hreach : (infBranchTS.l2sSystemStrengthened infBranchObs infBranchFair
      infBranchViol infBranchLemma).Reachable (q 3) :=
    (infBranchTS.l2sSystemStrengthened_reachable_iff).mpr ⟨3, q, hpath_res, rfl⟩
  have hbad : System.l2sBad infBranchObs (q 3) := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  exact ⟨infBranchTS.l2sSystem_strengthened_bad_certifies_fair_counterexample hcong hreach hbad,
    infBranchTS.l2sSystem_strengthened_bad_certifies_restricted_fair_counterexample
      hcong hL_obs hreach hbad⟩

/-! ## 3. Soundness boundary witnesses for `l2s` strengthening -/

/-- Base system over `Bool × Bool` with observable projection `Prod.fst` and hidden
component `Prod.snd`: `trans` ignores the source hidden component, so `FairObsCongruence`
holds on `hiddenInvTS`, yet restricting by the non-`obs`-respecting invariant `p.2 = false`
breaks `FairObsCongruence`. -/
def hiddenInvTS : System (Bool × Bool) where
  init p := p.1 = false ∧ p.2 = false
  trans p q := q.1 = p.1 ∧ q.2 = false

-- [utest->req~behavioral-k-induction~1]
theorem hiddenInv_restrict_breaks_fairObsCongruence :
    hiddenInvTS.FairObsCongruence Prod.fst (fun (_ : Fin 1) p => p.1 = false) (fun p => p.1 = true) ∧
    hiddenInvTS.ReachInvariant (fun p => p.2 = false) ∧
    ¬ (∀ s₁ s₂ : Bool × Bool, s₁.1 = s₂.1 → (s₁.2 = false ↔ s₂.2 = false)) ∧
    ¬ (hiddenInvTS.restrict (fun p => p.2 = false)).FairObsCongruence
        Prod.fst (fun (_ : Fin 1) p => p.1 = false) (fun p => p.1 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun p₁ p₂ q h => by simp [hiddenInvTS, h],
      fun p₁ p₂ h => by simp [h], fun _ p₁ p₂ h => by simp [h]⟩
  · refine hiddenInvTS.kInduction_sound (k := 1) ?_ ?_
    · intro p m hm hp
      have hm0 : m = 0 := by omega
      subst hm0
      exact hp.1.2
    · intro p hp _
      exact (hp 0 (by omega)).2
  · intro h
    have hiff := h (false, false) (false, true) rfl
    have htr : true = false := hiff.mp rfl
    cases htr
  · intro hcong
    have hiff := hcong.trans (false, false) (false, true) (false, false) rfl
    have hl : (hiddenInvTS.restrict (fun p => p.2 = false)).trans (false, false) (false, false) :=
      ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    have hr := hiff.mp hl
    cases hr.2.1

/-- Hidden-bit flip system showing that a non-`obs`-respecting predicate `L` breaks
`SimpleStepObs` soundness directly: `BaseHolds L 1` and `SimpleStepObs Prod.fst L 1`
both hold, yet `L` is false at `t = 1`. -/
def hiddenFlipTS : System (Bool × Bool) where
  init p := p.1 = false ∧ p.2 = false
  trans p q := q.1 = p.1 ∧ q.2 = true

-- [utest->req~behavioral-k-induction~1]
theorem nonObsRespecting_breaks_simpleStepObs :
    hiddenFlipTS.ObsCongruence (fun _ => True) Prod.fst ∧
    hiddenFlipTS.BaseHolds (fun p => p.2 = false) 1 ∧
    hiddenFlipTS.SimpleStepObs Prod.fst (fun p => p.2 = false) 1 ∧
    ¬ hiddenFlipTS.Invariant (fun p => p.2 = false) := by
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ h => by simp [hiddenFlipTS, h]⟩, ?_, ?_, ?_⟩
  · intro p m hm hp
    have hm0 : m = 0 := by omega
    subst hm0
    exact hp.1.2
  · intro p hp hsimple _
    have hobs : (p 1).1 = (p 0).1 := (hp 0 (by omega)).1
    exact (hsimple 0 1 (by omega) (by omega) hobs.symm).elim
  · intro hinv
    let σ : Nat → Bool × Bool
      | 0 => (false, false)
      | _ + 1 => (false, true)
    have hrun : hiddenFlipTS.IsRun σ := by
      refine ⟨⟨rfl, rfl⟩, fun t => ?_⟩
      cases t <;> exact ⟨rfl, rfl⟩
    have h1 := hinv σ hrun 1
    cases h1

/-- Non-invariant `obs`-respecting restriction makes `l2s` proof UNSOUND:
restricting `nonInvRestrictTS` (`0 → 1 | 2`, `1 → 0`, `2 → 1`) by `L s := s ≠ 2`
eliminates every `l2sBad` state, yet `nonInvRestrictTS` has a fair violating run `0 → 2 → 1 → 0 → …`. -/
def nonInvRestrictTS : System (Fin 3) where
  init s := s = 0
  trans s s' :=
    (s = 0 ∧ (s' = 1 ∨ s' = 2)) ∨
    (s = 1 ∧ s' = 0) ∨
    (s = 2 ∧ s' = 1)

-- [utest->req~behavioral-k-induction~1]
theorem nonInvariant_restrict_l2s_unsound :
    (∀ s₁ s₂ : Fin 3, id s₁ = id s₂ → (s₁ ≠ 2 ↔ s₂ ≠ 2)) ∧
    (nonInvRestrictTS.l2sSystemStrengthened id
      (fun (_ : Fin 1) s => s = 1) (fun s => s = 2) (fun s => s ≠ 2)).ReachInvariant
        (fun st => ¬ System.l2sBad id st) ∧
    (∃ σ, nonInvRestrictTS.IsFairRun (fun (_ : Fin 1) s => s = 1) σ ∧ ∃ t, σ t = 2) := by
  refine ⟨fun _ _ h => by subst h; exact Iff.rfl, ?_, ?_⟩
  · -- On `nonInvRestrictTS.restrict (· ≠ 2)`, `seenViol` is never set (`ReachInvariant (¬ seenViol)`).
    have hno_viol : (nonInvRestrictTS.l2sSystemStrengthened id
        (fun (_ : Fin 1) s => s = 1) (fun s => s = 2) (fun s => s ≠ 2)).ReachInvariant
          (fun st => st.seenViol = false) := by
      refine System.kInduction_sound _ (k := 1) ?_ ?_
      · intro p m hm hp
        have hm0 : m = 0 := by omega
        subst hm0
        exact hp.1.1.2.2.2.1
      · intro p hp hprev
        have h0 : (p 0).seenViol = false := hprev 0 (by omega)
        have hstep := hp 0 (by omega)
        have hne2 : (p 0).cur ≠ 2 := hstep.1.1.2.1
        have hiff := hstep.1.2.2.1
        cases hv : (p 1).seenViol
        · rfl
        · rcases hiff.mp hv with htrue | hcur2
          · rw [h0] at htrue; cases htrue
          · exact (hne2 hcur2).elim
    intro st hreach hbad
    exact Bool.false_ne_true ((hno_viol st hreach).symm.trans hbad.2.2.1)
  · -- Fair counterexample `0 → 2 → 1 → 0 → 2 → 1 → …` of unrestricted `nonInvRestrictTS`.
    let q : Nat → Fin 3
      | 0 => 0
      | 1 => 2
      | 2 => 1
      | _ + 3 => 0
    have hcong : nonInvRestrictTS.FairObsCongruence id (fun (_ : Fin 1) s => s = 1) (fun s => s = 2) :=
      ⟨fun _ _ _ h => by subst h; exact Iff.rfl,
       fun _ _ h => by subst h; exact Iff.rfl,
       fun _ _ _ h => by subst h; exact Iff.rfl⟩
    have hlasso : nonInvRestrictTS.HasFairViolatingLasso id
        (fun (_ : Fin 1) s => s = 1) (fun s => s = 2) := by
      refine ⟨0, 2, q, ⟨rfl, fun i hi => ?_⟩, rfl, ⟨1, by omega, rfl⟩, fun _ => ⟨2, by omega, by omega, rfl⟩⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    exact nonInvRestrictTS.fair_lasso_certifies_fair_counterexample hcong hlasso

/-! ## 4. Unbounded emptiness (`NO_RUN`), feasibility (`HAS_RUN`), and infinite boundary -/

/-- Fair-unsatisfiable finite system (`[ G !done && F done ]`): every finite prefix
length `k` is satisfiable (`¬ NoInitPath k`), yet finite-state `l2s` emptiness
(`viol := fun _ => True`) proves `¬ HasFairRun`. -/
def vacuousFairTS : System Bool where
  init b := b = false
  trans _ b' := b' = false

-- [utest->req~behavioral-k-induction~1]
theorem vacuousFairTS_no_fair_run_despite_all_prefixes :
    (∀ k, ¬ vacuousFairTS.NoInitPath k) ∧
    (vacuousFairTS.l2sSystem id (fun (_ : Fin 1) b => b = true) (fun _ => True)).ReachInvariant
      (fun st => ¬ System.l2sBad id st) ∧
    ¬ vacuousFairTS.HasFairRun (fun (_ : Fin 1) b => b = true) := by
  have hall_pref : ∀ k, ¬ vacuousFairTS.NoInitPath k := by
    intro k hno
    exact hno (fun _ => false) ⟨rfl, fun _ _ => rfl⟩
  have hinv : (vacuousFairTS.l2sSystem id (fun (_ : Fin 1) b => b = true) (fun _ => True)).ReachInvariant
      (fun st => ¬ System.l2sBad id st) := by
    have hstrong : (vacuousFairTS.l2sSystem id (fun (_ : Fin 1) b => b = true) (fun _ => True)).ReachInvariant
        (fun st => st.cur = false ∧ st.seenFair 0 = false) := by
      refine System.kInduction_sound _ (k := 1) ?_ ?_
      · intro p m hm hp
        have hm0 : m = 0 := by omega
        subst hm0
        exact ⟨hp.1.1, hp.1.2.2.2.2 0⟩
      · intro p hp hprev
        obtain ⟨hcur0, hfair0⟩ := hprev 0 (by omega)
        have hstep := hp 0 (by omega)
        refine ⟨hstep.1, ?_⟩
        cases hs0 : (p 0).saved
        · cases hs1 : (p 1).saved
          · exact (hstep.2.2.2.1 hs1).2 0
          · cases hf1 : (p 1).seenFair 0
            · rfl
            · have hcur_t := ((hstep.2.2.2.2.1 hs0 hs1).2 0).mp hf1
              rw [hcur0] at hcur_t; cases hcur_t
        · cases hf1 : (p 1).seenFair 0
          · rfl
          · rcases ((hstep.2.2.2.2.2 hs0).2 0).mp hf1 with hprev_t | hcur_t
            · rw [hfair0] at hprev_t; cases hprev_t
            · rw [hcur0] at hcur_t; cases hcur_t
    intro st hreach hbad
    have hf := (hstrong st hreach).2
    have ht := hbad.2.2.2 0
    rw [hf] at ht
    cases ht
  exact ⟨hall_pref, hinv, vacuousFairTS.finite_l2sSystem_emptiness_proves_noFairRun hinv⟩

/-- Infinite-state (`Fin 2 × Int`) feasible fair system: an explicit 2-step `l2s`
emptiness path certifies `HasFairRun` (`HAS_RUN`) on an infinite state space. -/
def feasibleInfTS : System (Fin 2 × Int) where
  init p := p.1 = 0 ∧ p.2 = 0
  trans p q :=
    (p.1 = 0 ∧ q.1 = 1) ∨
    (p.1 = 1 ∧ q.1 = 0)

-- [utest->req~behavioral-k-induction~1]
theorem feasibleInfTS_emptiness_certifies_hasFairRun :
    feasibleInfTS.HasFairRun (fun (_ : Fin 1) p => p.1 = 1) := by
  let fair : Fin 1 → Fin 2 × Int → Prop := fun _ p => p.1 = 1
  have hcong : feasibleInfTS.FairObsCongruence Prod.fst fair (fun _ => True) :=
    feasibleInfTS.fairObsCongruence_true
      (fun p₁ p₂ q h => by simp [feasibleInfTS, h])
      (fun _ p₁ p₂ h => by simp [fair, h])
  let q : Nat → System.L2SState (Fin 2 × Int) (Fin 2) 1
    | 0 => ⟨(0, 0), false, none, false, fun _ => false⟩
    | 1 => ⟨(1, 1), true, some 0, true, fun _ => false⟩
    | _ + 2 => ⟨(0, 2), true, some 0, true, fun _ => true⟩
  have hpath : (feasibleInfTS.l2sSystem Prod.fst fair (fun _ => True)).IsInitPath 2 q := by
    refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩, fun i hi => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · simp [q]
      · intro h; cases h
      · intro _ _; exact ⟨rfl, fun _ => by simp [q, fair]⟩
      · intro h; cases h
    · refine ⟨Or.inr ⟨rfl, rfl⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp [q]
      · intro h; cases h
      · intro h _; cases h
      · intro _; exact ⟨rfl, fun _ => by simp [q, fair]⟩
  exact feasibleInfTS.l2sSystem_emptiness_certifies_hasFairRun hcong
    ⟨2, q, hpath, rfl⟩ ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Infinite-state `l2s` emptiness boundary: on unbounded `counterTS`, NO fair lasso
exists (so `ReachInvariant (¬ l2sBad)` holds for `viol := fun _ => True`), YET
`counterTS.HasFairRun Fin.elim0` holds (`σ t = t`). Hence `NO_RUN` via `l2s` emptiness
requires `[Fintype O]`, whereas `HAS_RUN` is sound on arbitrary state spaces. -/
-- [utest->req~behavioral-k-induction~1]
theorem counter_l2s_emptiness_unsound_infinite :
    (counterTS.l2sSystem id Fin.elim0 (fun _ => True)).ReachInvariant
      (fun st => ¬ System.l2sBad id st) ∧
    counterTS.HasFairRun Fin.elim0 := by
  constructor
  · intro st hreach hbad
    obtain ⟨pref, cyc, p, hpath, hclose, _, _⟩ :=
      (counterTS.l2sSystem_emptiness_reachable_bad_iff).mp ⟨st, hreach, hbad⟩
    exact counter_no_lasso ⟨pref, cyc, p, hpath, hclose, fun _ _ => trivial⟩
  · exact ⟨fun t => (t : Int), ⟨rfl, fun _ => rfl⟩, fun r => Fin.elim0 r⟩

/-! ## 5. End-to-end compiled `scopedBehavioralModel` witnesses -/

/-- Minimal 2-declaration structural model: synthetic root `0` and disallowed
`0..0` child `1` (so `1` can never be live in any valid state). -/
def vacModelCore : Structural.Core 2 where
  family := {
    root := 0
    parent := fun d => match d with
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some 0
    reference := fun _ => .basic
    super := fun _ => none
    origin := fun d => if d = 0 then .syntheticRoot else .user
    isAbstract := fun _ => false
    name := fun _ => ""
    multiplicity := fun d => match d with
      | ⟨0, _⟩ => unrestricted
      | ⟨1, _⟩ => ⟨0, .finite 0⟩ }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false

def vacPool : Identities (Fin 2) (Fin 2) where
  root := 0
  directType := id
  parent
    | 0 => none
    | 1 => some 0

def vacScopes : Fin 2 → Option Nat :=
  userScopes vacModelCore.toEffectiveCore (fun _ => 1)

/-- Total state-local observation: `atom ()` is `some ((1 : Fin 2) ∈ s.live)`. -/
def vacObs : StateLocalPartialObs toyAtom toyDomain (Fin 2) (Fin 2) where
  atom _ _ s := some ((1 : Fin 2) ∈ s.live)
  domain d _ _ := Empty.elim d

def vacConstraints : Fin 1 → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2)
  | 0 => ⟨fun _ => {0}, .eventually (.atom ())⟩

private theorem vac_ancestor_iff (a b : Fin 2) :
    vacModelCore.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ edge _ => cases edge
  · rintro rfl; exact .refl

private theorem vac_stateOk_no_child (s : TraceState (Fin 2) (Fin 2))
    (hok : StructuralStateOk vacModelCore vacPool s) : (1 : Fin 2) ∉ s.live := by
  intro h1
  have hroot : (0 : Fin 2) ∈ s.live := hok.1
  have hhead0 : (0 : Fin 2) ∈ ((toTrace vacPool (fun _ => s)).raw vacModelCore.toEffectiveCore 0).head 0 :=
    ⟨hroot, .refl⟩
  have hmult := hok.2.2.multiplicities 1 0 rfl 0 hhead0
  obtain ⟨g⟩ := hmult.2
  have hchild1 : ((toTrace vacPool (fun _ => s)).raw vacModelCore.toEffectiveCore 0).contains 1 0 1 :=
    ⟨⟨hroot, h1, rfl⟩, .refl, by decide⟩
  exact Fin.elim0 (g ⟨1, hchild1⟩)

private theorem vac_model_wellFormed : vacModelCore.WellFormed := by
  constructor
  · decide
  · simp [vacModelCore]
  · intro d p hp; fin_cases d <;> simp [vacModelCore] at hp ⊢
  · intro d e p hd he; fin_cases d <;> fin_cases e <;> simp [vacModelCore] at hd he ⊢
  · decide
  · decide
  · decide
  · intro d s o a b hs; cases hs
  · exact ⟨fun d => match d with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro a b he; exact Fin.ext (congrArg Clafer.DeclId.value he)
  · intro d; fin_cases d <;> simp [vacModelCore, ValidRange, unrestricted]
  · intro d; trivial
  · intro d; rfl

/-- End-to-end compiled vacuity witness on `scopedBehavioralModel`:
constraint `[ F flag ]` over a `0..0` child has finite-state `l2s` emptiness (`NO_RUN`),
proving `¬ Possible ∅`, vacuous assertion of ALL assertions (including `assert [ !true ]`
and an arbitrary unrelated assertion `a`), and exact equivalence with `assert [ !true ]`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_vacModel_emptiness_and_vacuity :
    let m := scopedBehavioralModel vacModelCore vacPool (fun _ => ∅) vacScopes vacObs vacConstraints
    ¬ m.Possible ∅ ∧
    (∀ a, m.Asserts a) ∧
    m.Asserts (falseAssertion vacPool).toConstraint := by
  let m := scopedBehavioralModel vacModelCore vacPool (fun _ => ∅) vacScopes vacObs vacConstraints
  let base := behavioralSystem vacModelCore vacPool (fun _ => ∅) vacScopes
  let ts := compileModelSystem vacPool vacObs base BehavioralState.state vacConstraints
  -- Pick the single Büchi fairness signal `¬ v ∨ (¬ parentPresent ∨ (1 ∈ live))` emitted by `eventually (atom ())` at `(0, 0)`.
  let innerT := compileCore vacPool vacObs.checked
    (Core.mapAtoms (fun {n} => CheckedAtom.value)
      (.or (.not (.atom .parentPresent)) (.atom (.source ())))) (.closed 0)
  let gFair : TraceState (Fin 2) (Fin 2) →
      (compileCore vacPool vacObs.checked ((vacConstraints 0).body.checkedCore true) (.closed 0)).Aux → Prop :=
    fun s q => ¬ q.2.2.val ∨ innerT.out s q.2.1
  have hg_mem : gFair ∈ (compileCore vacPool vacObs.checked
      ((vacConstraints 0).body.checkedCore true) (.closed 0)).fair :=
    Or.inr ⟨fun s q2 => ¬ q2.2.val ∨ innerT.out s q2.1, Or.inr rfl, rfl⟩
  let fair : Fin 1 → (BehavioralState (Fin 2) (Fin 2) ×
      (compileConstraints vacPool vacObs vacConstraints).Aux) → Prop :=
    fun _ r => gFair r.1.state (r.2 (0, 0))
  have hfair_sub : ∀ idx : Fin 1,
      ∃ f ∈ (compileConstraints vacPool vacObs vacConstraints).fair,
        ∀ r, f r.1.state r.2 → fair idx r := by
    intro idx
    fin_cases idx
    exact ⟨fun s f => gFair s (f (0, 0)), ⟨(0, 0), gFair, hg_mem, rfl⟩, fun _ h => h⟩
  have hfair_false_on_reach : ∀ r, (ts.init r → ¬ fair 0 r) ∧ (∀ r', ts.trans r r' → ¬ fair 0 r') := by
    intro r
    constructor
    · intro hinit hfr
      have hroot : (0 : Fin 2) ∈ r.1.state.live := hinit.1.2.2.1.1
      have hno1 : (1 : Fin 2) ∉ r.1.state.live := vac_stateOk_no_child r.1.state hinit.1.2.2.1
      have hout := hinit.2.2 (0, 0) ⟨rfl, hroot⟩
      have hv : (r.2 (0, 0)).2.2.val := hout.2
      rcases hfr with hnv | hinner
      · exact hnv hv
      · rcases hinner with hnp | h1
        · exact hnp (Or.inl rfl)
        · exact hno1 h1
    · intro r' htr hfr
      have hroot : (0 : Fin 2) ∈ r'.1.state.live := htr.1.2.1.1
      have hno1 : (1 : Fin 2) ∉ r'.1.state.live := vac_stateOk_no_child r'.1.state htr.1.2.1
      have hout := htr.2.2 (0, 0) ⟨rfl, hroot⟩
      have hv : (r'.2 (0, 0)).2.2.val := hout.2
      rcases hfr with hnv | hinner
      · exact hnv hv
      · rcases hinner with hnp | h1
        · exact hnp (Or.inl rfl)
        · exact hno1 h1
  have hinv : (ts.l2sSystem (fun _ => ()) fair (fun _ => True)).ReachInvariant
      (fun st => ¬ System.l2sBad (fun _ => ()) st) := by
    have hstrong : (ts.l2sSystem (fun _ => ()) fair (fun _ => True)).ReachInvariant
        (fun st => ¬ fair 0 st.cur ∧ st.seenFair 0 = false) := by
      refine System.kInduction_sound _ (k := 1) ?_ ?_
      · intro p k hk hp
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨(hfair_false_on_reach (p 0).cur).1 hp.1.1, hp.1.2.2.2.2 0⟩
      · intro p hp hprev
        obtain ⟨hnf0, hsf0⟩ := hprev 0 (by omega)
        have hstep := hp 0 (by omega)
        refine ⟨(hfair_false_on_reach (p 0).cur).2 (p 1).cur hstep.1, ?_⟩
        cases hs0 : (p 0).saved
        · cases hs1 : (p 1).saved
          · exact (hstep.2.2.2.1 hs1).2 0
          · cases hf1 : (p 1).seenFair 0
            · rfl
            · exact (hnf0 (((hstep.2.2.2.2.1 hs0 hs1).2 0).mp hf1)).elim
        · cases hf1 : (p 1).seenFair 0
          · rfl
          · rcases ((hstep.2.2.2.2.2 hs0).2 0).mp hf1 with hsf_t | hf0
            · rw [hsf0] at hsf_t; cases hsf_t
            · exact (hnf0 hf0).elim
    intro st hreach hbad
    have hf := (hstrong st hreach).2
    have ht := hbad.2.2.2 0
    rw [hf] at ht
    cases ht
  obtain ⟨hnot, hall⟩ := compiled_behavioral_l2s_emptiness_proves_not_possible
    vacModelCore vacPool (fun _ => ∅) vacScopes vacObs vacConstraints
    (fun _ => ()) fair hfair_sub hinv
  exact ⟨hnot, hall, hall (falseAssertion vacPool).toConstraint⟩

/-- End-to-end compiled feasibility (`HAS_RUN`) witness on `scopedBehavioralModel`:
on `vacModelCore` with empty constraints, a 1-step closed lasso certifies `Possible ∅`
via `compiled_behavioral_l2s_feasibility_certifies_possible`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_feasibleModel_possible :
    let cs : Empty → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) := Empty.elim
    (scopedBehavioralModel vacModelCore vacPool (fun _ => ∅) vacScopes vacObs cs).Possible ∅ := by
  let cs : Empty → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) := Empty.elim
  let base := behavioralSystem vacModelCore vacPool (fun _ => ∅) vacScopes
  let ts := compileModelSystem vacPool vacObs base BehavioralState.state cs
  let fair : Fin 0 → (BehavioralState (Fin 2) (Fin 2) ×
      (compileConstraints vacPool vacObs cs).Aux) → Prop := fun idx => Fin.elim0 idx
  have hfair_cov : ∀ f ∈ (compileConstraints vacPool vacObs cs).fair,
      ∃ idx : Fin 0, ∀ r, fair idx r → f r.1.state r.2 := by
    rintro f ⟨⟨i, _⟩, _⟩
    exact Empty.elim i
  have hcong : ts.FairObsCongruence id fair (fun _ => True) :=
    ts.fairObsCongruence_true
      (fun _ _ _ h => by subst h; exact Iff.rfl)
      (fun r => Fin.elim0 r)
  let s0 : TraceState (Fin 2) (Fin 2) := ⟨{0}, fun _ _ _ => False⟩
  have hidValid : Structural.IdentitiesValid vacModelCore (toTrace vacPool (fun _ => s0)) := by
    refine ⟨rfl, fun x hx => ?_, fun _ => rfl, rfl, fun x hx => ?_, fun x p hp => ?_⟩
    · fin_cases x
      · rfl
      · simp [vacPool, vacModelCore, toTrace] at hx
    · fin_cases x
      · exact (hx rfl).elim
      · exact ⟨0, rfl⟩
    · fin_cases x
      · simp [vacPool, toTrace] at hp
      · simp [vacPool, toTrace] at hp
        subst hp
        exact ⟨0, rfl, .refl⟩
  have hstOk : StructuralStateOk vacModelCore vacPool s0 := by
    refine ⟨rfl, fun x p hx hp => ?_, ?_⟩
    · have hx0 : x = 0 := hx
      subst hx0
      simp [vacPool] at hp
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- typed
        refine ⟨fun d x y h => ?_, fun d x y h => False.elim h⟩
        have hy0 : y = 0 := h.1.2.1
        subst hy0
        have hpar := h.1.2.2
        simp [vacPool, toTrace] at hpar
      · -- root_head
        intro x
        constructor
        · intro hx; exact hx.1
        · rintro rfl; exact ⟨rfl, .refl⟩
      · -- root_separate
        intro d hd hmem
        have hanc := (vac_ancestor_iff 0 d).mp hmem.2
        exact hd hanc.symm
      · -- inherits
        intro a b hab x hx
        exact ⟨hx.1, Relation.ReflTransGen.tail hx.2 hab⟩
      · -- abstracts
        intro d h
        simp [vacModelCore] at h
      · -- parents
        intro d c hc x hx
        fin_cases d
        · simp [vacModelCore] at hc
        · have hx0 : x = 0 := hx.1
          subst hx0
          have h01 := (vac_ancestor_iff 0 1).mp hx.2
          cases h01
      · -- references
        intro d c hc
        fin_cases d <;> simp [vacModelCore, MCS.ReferenceTo.target] at hc
      · -- coherent
        intro d₁ d₂ x y₁ y₂ h₁ _
        exact False.elim h₁
      · -- keys
        intro d t _ _ p y c₁ c₂ _ h₁ _ _
        obtain ⟨_, _, _, hlink⟩ := h₁
        exact False.elim hlink
      · -- multiplicities
        intro d p hp x hx
        fin_cases d
        · simp [vacModelCore] at hp
        · simp [vacModelCore] at hp
          subst hp
          refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ⟨⟨fun y => ?_, fun y => ?_⟩⟩⟩
          · exfalso
            have hy0 : y.val = 0 := y.property.1.2.1
            have hpar := y.property.1.2.2
            rw [hy0] at hpar
            cases hpar
          · exfalso
            have hy0 : y.val = 0 := y.property.1.2.1
            have hpar := y.property.1.2.2
            rw [hy0] at hpar
            cases hpar
      · -- groups
        intro d x hx
        refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, trivial⟩
      · -- disjoint
        intro d₁ d₂ x hx₁ hx₂
        have h1 := (vac_ancestor_iff _ _).mp hx₁.2
        have h2 := (vac_ancestor_iff _ _).mp hx₂.2
        exact Or.inl (by rw [← h1, h2]; exact .refl)
      · -- reachable
        intro x hx
        have hx0 : x = 0 := hx
        subst hx0
        exact Relation.ReflTransGen.refl
  have hscopeOk : ScopeOk vacModelCore.toEffectiveCore vacPool vacScopes {0} := by
    intro d n hdn
    fin_cases d
    · have hn1 : n = 1 := by simpa [vacScopes, userScopes, vacModelCore] using hdn.symm
      subst hn1
      have hsub : {x : Fin 2 | x ∈ ({0} : Set (Fin 2)) ∧ vacModelCore.toEffectiveCore.Ancestor (vacPool.directType x) 0} ⊆ {0} :=
        fun _ h => h.1
      calc ({x : Fin 2 | x ∈ ({0} : Set (Fin 2)) ∧ vacModelCore.toEffectiveCore.Ancestor (vacPool.directType x) 0}).encard
          ≤ ({0} : Set (Fin 2)).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton 0
    · have hn1 : n = 1 := by simpa [vacScopes, userScopes, vacModelCore] using hdn.symm
      subst hn1
      have hemp : {x : Fin 2 | x ∈ ({0} : Set (Fin 2)) ∧ vacModelCore.toEffectiveCore.Ancestor (vacPool.directType x) 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl hanc
        have h01 := (vac_ancestor_iff 0 1).mp hanc
        cases h01
      change ({x : Fin 2 | x ∈ ({0} : Set (Fin 2)) ∧ vacModelCore.toEffectiveCore.Ancestor (vacPool.directType x) 1}).encard ≤ (1 : Nat)
      rw [hemp, Set.encard_empty]
      simp
  let b0 : BehavioralState (Fin 2) (Fin 2) := ⟨s0, {0}, none⟩
  let b1 : BehavioralState (Fin 2) (Fin 2) := ⟨s0, {0}, some {0}⟩
  let qAux : (compileConstraints vacPool vacObs cs).Aux := fun ix => Empty.elim ix.1
  let r0 := (b0, qAux)
  let r1 := (b1, qAux)
  have hnoMod : ∀ d (mod : Modifiers.Modifier), ¬ Modifiers.Effective vacModelCore.family (fun _ => ∅) d mod := by
    intro d mod h
    rcases h with ⟨a, _, ha⟩
    exact ha
  have hb0_init : base.init b0 :=
    ⟨vac_model_wellFormed, hidValid, hstOk, rfl, hscopeOk, rfl,
      fun d hmod => (hnoMod d .initial hmod).elim⟩
  have hb01 : base.trans b0 b1 :=
    ⟨hstOk, hstOk, by simp [b0, b1, s0], hscopeOk, rfl,
      fun d hmod => (hnoMod d .initial hmod).elim,
      fun d => ⟨fun hmod => (hnoMod d .final hmod).elim,
        fun hmod => (hnoMod d .finalref hmod).elim,
        fun hmod => (hnoMod d .finaltarget hmod).elim⟩⟩
  have hb11 : base.trans b1 b1 :=
    ⟨hstOk, hstOk, by simp [b1, s0], hscopeOk, rfl,
      fun d hmod => (hnoMod d .initial hmod).elim,
      fun d => ⟨fun hmod => (hnoMod d .final hmod).elim,
        fun hmod => (hnoMod d .finalref hmod).elim,
        fun hmod => (hnoMod d .finaltarget hmod).elim⟩⟩
  let q : Nat → System.L2SState _ _ 0
    | 0 => ⟨r0, false, none, false, Fin.elim0⟩
    | 1 => ⟨r1, false, none, true, Fin.elim0⟩
    | _ + 2 => ⟨r1, true, some r1, true, Fin.elim0⟩
  have hpath : (ts.l2sSystem id fair (fun _ => True)).IsInitPath 2 q := by
    refine ⟨⟨⟨hb0_init, fun ix => Empty.elim ix.1, fun ix => Empty.elim ix.1⟩,
      rfl, rfl, rfl, fun r => Fin.elim0 r⟩, fun i hi => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · refine ⟨⟨hb01, fun ix => Empty.elim ix.1, fun ix => Empty.elim ix.1⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · simp [q]
      · intro _; exact ⟨rfl, fun r => Fin.elim0 r⟩
      · intro _ h; cases h
      · intro h; cases h
    · refine ⟨⟨hb11, fun ix => Empty.elim ix.1, fun ix => Empty.elim ix.1⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · simp [q]
      · intro h; cases h
      · intro _ _; exact ⟨rfl, fun r => Fin.elim0 r⟩
      · intro h; cases h
  exact compiled_behavioral_l2s_feasibility_certifies_possible
    vacModelCore vacPool (fun _ => ∅) vacScopes vacObs cs id fair hfair_cov hcong
    (q 2) ⟨2, q, hpath, rfl⟩ ⟨rfl, rfl, rfl, fun r => Fin.elim0 r⟩

/-- Prerequisite state-local assertion `lemmaA := [ !atom () ]` proved directly on
`scopedBehavioralModel` (used to strengthen `l2s` in
`compiled_feasibleModel_strengthened_l2s_proves_always_not_atom`). -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_feasibleModel_strengthened_by_assertion :
    let cs : Empty → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) := Empty.elim
    let lemmaA : StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) :=
      ⟨fun _ => {0}, .not (.atom ())⟩
    (scopedBehavioralModel vacModelCore vacPool (fun _ => ∅) vacScopes vacObs cs).Asserts
      lemmaA.toConstraint := by
  intro cs lemmaA τ hsat t x hctx hlive
  have hx0 : x = 0 := hctx
  subst hx0
  have hno1 : (1 : Fin 2) ∉ τ.live t := by
    have hids := hsat.1.1
    have htr : toTrace vacPool (ofTrace τ) = τ := by
      cases τ with
      | mk tids tlive tderef =>
        have h : tids = vacPool := hids
        subst h
        rfl
    have hst : StructuralStateOk vacModelCore vacPool (ofTrace τ t) := by
      have hrun := (structuralSystem_isRun_iff vacModelCore vacPool (ofTrace τ)).mpr
        (by rw [htr]; exact hsat.1.2.2.1)
      cases t with
      | zero => exact hrun.1.2
      | succ k => exact (hrun.2 k).2
    exact vac_stateOk_no_child (ofTrace τ t) hst
  refine ⟨⟨(1 : Fin 2) ∈ τ.live t, rfl⟩, ?_⟩
  simpa [scopedBehavioralModel, StateLocalConstraint.toConstraint, lemmaA, vacObs, ofTrace,
    StateLocalPartialObs.toPartial, PartialObservation.canonical,
    PartialObservation.complete, Formula.denote, polarity] using hno1

/-- End-to-end strengthened generalized Büchi `l2s` proof on `scopedBehavioralModel`:
uses the previously proved state-local assertion `lemmaA := [ !atom () ]`
(`compiled_feasibleModel_strengthened_by_assertion`) to strengthen `l2s` and prove
the distinct temporal assertion `targetA := [ G (!atom ()) ]` (with the two
`weakUntil` Büchi fairness obligations for strict `Defined` and truth) via
`compiled_behavioral_l2s_strengthened_by_assertion_asserts`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_feasibleModel_strengthened_l2s_proves_always_not_atom :
    let cs : Empty → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) := Empty.elim
    let targetA : StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) :=
      ⟨fun _ => {0}, .always (.not (.atom ()))⟩
    (scopedBehavioralModel vacModelCore vacPool (fun _ => ∅) vacScopes vacObs cs).Asserts
      targetA.toConstraint := by
  let cs : Empty → StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) := Empty.elim
  let lemmaA : StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) :=
    ⟨fun _ => {0}, .not (.atom ())⟩
  let targetA : StateLocalConstraint (Fin 2) toyAtom toyDomain (Fin 2) :=
    ⟨fun _ => {0}, .always (.not (.atom ()))⟩
  have hloc : SafetyDuality.IsStateLocal lemmaA.body := trivial
  let base := behavioralSystem vacModelCore vacPool (fun _ => ∅) vacScopes
  let ts := compileFairProduct vacPool vacObs base BehavioralState.state cs targetA
  let viol := compileFairProduct_viol vacPool vacObs BehavioralState.state cs targetA
  let L := fun r : (BehavioralState (Fin 2) (Fin 2) × (compileConstraints vacPool vacObs cs).Aux) ×
      (compileAssertionTester vacPool vacObs targetA).Aux =>
    stateLocalPred vacPool vacObs lemmaA hloc r.1.1.state
  let gDef : TraceState (Fin 2) (Fin 2) →
      (compileCore vacPool vacObs.checked (targetA.body.checkedCore true) (.closed 0)).Aux → Prop :=
    fun s q => q.1.2.val ∨ ¬ (stateParentPresent vacPool 0 s ∧ (∃ p, vacObs.atom () (.closed 0) s = some p))
  let gVal : TraceState (Fin 2) (Fin 2) →
      (compileCore vacPool vacObs.checked (targetA.body.checkedCore true) (.closed 0)).Aux → Prop :=
    fun s q => q.2.2.val ∨ ¬ (stateParentPresent vacPool 0 s ∧ ¬ vacObs.checked.atom (.value ()) (.closed 0) s)
  have hgDef_mem : gDef ∈ (compileCore vacPool vacObs.checked (targetA.body.checkedCore true) (.closed 0)).fair :=
    Or.inl ⟨fun s q1 => q1.2.val ∨ ¬ (stateParentPresent vacPool 0 s ∧ (∃ p, vacObs.atom () (.closed 0) s = some p)),
      Or.inr rfl, rfl⟩
  have hgVal_mem : gVal ∈ (compileCore vacPool vacObs.checked (targetA.body.checkedCore true) (.closed 0)).fair :=
    Or.inr ⟨fun s q2 => q2.2.val ∨ ¬ (stateParentPresent vacPool 0 s ∧ ¬ vacObs.checked.atom (.value ()) (.closed 0) s),
      Or.inr rfl, rfl⟩
  let fair : Fin 2 → ((BehavioralState (Fin 2) (Fin 2) × (compileConstraints vacPool vacObs cs).Aux) ×
      (compileAssertionTester vacPool vacObs targetA).Aux) → Prop
    | 0 => fun r => gDef r.1.1.state (r.2 0)
    | 1 => fun r => gVal r.1.1.state (r.2 0)
  have hfair_sub : ∀ idx : Fin 2,
      (∃ f ∈ (compileConstraints vacPool vacObs cs).fair, ∀ r, f r.1.1.state r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester vacPool vacObs targetA).fair, ∀ r, f r.1.1.state r.2 → fair idx r) := by
    intro idx
    fin_cases idx
    · exact Or.inr ⟨fun s f => gDef s (f 0), ⟨0, gDef, hgDef_mem, rfl⟩, fun _ h => h⟩
    · exact Or.inr ⟨fun s f => gVal s (f 0), ⟨0, gVal, hgVal_mem, rfl⟩, fun _ h => h⟩
  have hinv : (ts.l2sSystemStrengthened (fun _ => ()) fair viol L).ReachInvariant
      (fun st => ¬ System.l2sBad (fun _ => ()) st) := by
    have hstrong : (ts.l2sSystemStrengthened (fun _ => ()) fair viol L).ReachInvariant
        (fun st =>
          (¬ (st.cur.2 0).1.2.val → st.seenFair 0 = false) ∧
          (¬ (st.cur.2 0).2.2.val → st.seenFair 1 = false) ∧
          (st.seenViol = true → ¬ (st.cur.2 0).1.2.val ∨ ¬ (st.cur.2 0).2.2.val)) := by
      refine System.kInduction_sound _ (k := 1) ?_ ?_
      · intro p m hm hp
        have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨fun _ => hp.1.1.2.2.2.2 0, fun _ => hp.1.1.2.2.2.2 1, fun hsv => ?_⟩
        rw [hp.1.1.2.2.2.1] at hsv
        cases hsv
      · intro p hp hprev
        obtain ⟨hdef0, hval0, hviol0⟩ := hprev 0 (by omega)
        have hstep := hp 0 (by omega)
        have hroot0 : (0 : Fin 2) ∈ (p 0).cur.1.1.state.live := hstep.1.1.1.1.1.1.1
        have hpar0 : stateParentPresent vacPool 0 (p 0).cur.1.1.state := Or.inl rfl
        have hloc0 := hstep.1.1.2.1 0 rfl hroot0
        have hatomDef0 : ∃ b, vacObs.atom () (.closed 0) (p 0).cur.1.1.state = some b :=
          ⟨(1 : Fin 2) ∈ (p 0).cur.1.1.state.live, rfl⟩
        have hnotAtom0 : ¬ vacObs.checked.atom (.value ()) (.closed 0) (p 0).cur.1.1.state :=
          hloc0.2
        have htrA := hstep.1.1.1.2 0
        have hv1_iff : (p 0).cur.2 0 |>.1.2.val ↔ ((p 1).cur.2 0).1.2.val := by
          have h := htrA.1.2.2
          constructor
          · intro h0
            rcases h.mp h0 with hnp | ⟨_, h1⟩
            · exact (hnp hpar0).elim
            · exact h1
          · intro h1
            exact h.mpr (Or.inr ⟨⟨hpar0, hatomDef0⟩, h1⟩)
        have hv2_iff : (p 0).cur.2 0 |>.2.2.val ↔ ((p 1).cur.2 0).2.2.val := by
          have h := htrA.2.2.2
          constructor
          · intro h0
            rcases h.mp h0 with hnp | ⟨_, h1⟩
            · exact (hnp hpar0).elim
            · exact h1
          · intro h1
            exact h.mpr (Or.inr ⟨⟨hpar0, hnotAtom0⟩, h1⟩)
        have hsf_step : ∀ (r : Fin 2) (hprev_sf : (p 0).seenFair r = false)
            (hnf : ¬ fair r (p 0).cur), (p 1).seenFair r = false := by
          intro r hprev_sf hnf
          cases hs0 : (p 0).saved
          · cases hs1 : (p 1).saved
            · exact (hstep.1.2.2.2.1 hs1).2 r
            · cases hf1 : (p 1).seenFair r
              · rfl
              · exact (hnf (((hstep.1.2.2.2.2.1 hs0 hs1).2 r).mp hf1)).elim
          · cases hf1 : (p 1).seenFair r
            · rfl
            · rcases ((hstep.1.2.2.2.2.2 hs0).2 r).mp hf1 with hprev_t | hfr0
              · rw [hprev_sf] at hprev_t; cases hprev_t
              · exact (hnf hfr0).elim
        refine ⟨fun hnv1 => ?_, fun hnv2 => ?_, fun hsv1 => ?_⟩
        · have hnv1_0 : ¬ ((p 0).cur.2 0).1.2.val := fun h0 => hnv1 (hv1_iff.mp h0)
          exact hsf_step 0 (hdef0 hnv1_0) (fun hf0 => by
            rcases hf0 with hv | hna
            · exact hnv1_0 hv
            · exact hna ⟨hpar0, hatomDef0⟩)
        · have hnv2_0 : ¬ ((p 0).cur.2 0).2.2.val := fun h0 => hnv2 (hv2_iff.mp h0)
          exact hsf_step 1 (hval0 hnv2_0) (fun hf1 => by
            rcases hf1 with hv | hna
            · exact hnv2_0 hv
            · exact hna ⟨hpar0, hnotAtom0⟩)
        · rcases hstep.1.2.2.1.mp hsv1 with hsv0 | hviol_cur
          · rcases hviol0 hsv0 with hnv1_0 | hnv2_0
            · exact Or.inl (fun h1 => hnv1_0 (hv1_iff.mpr h1))
            · exact Or.inr (fun h2 => hnv2_0 (hv2_iff.mpr h2))
          · by_cases hv1 : ((p 0).cur.2 0).1.2.val
            · by_cases hv2 : ((p 0).cur.2 0).2.2.val
              · exfalso
                apply hviol_cur
                intro x ⟨hctx, _⟩
                have hx0 : x = 0 := hctx
                subst hx0
                exact ⟨hv1, hv2⟩
              · exact Or.inr (fun h2 => hv2 (hv2_iff.mpr h2))
            · exact Or.inl (fun h1 => hv1 (hv1_iff.mpr h1))
    intro st hreach hbad
    obtain ⟨hdef, hval, hviol_st⟩ := hstrong st hreach
    rcases hviol_st hbad.2.2.1 with hnv1 | hnv2
    · exact Bool.false_ne_true ((hdef hnv1).symm.trans (hbad.2.2.2 0))
    · exact Bool.false_ne_true ((hval hnv2).symm.trans (hbad.2.2.2 1))
  exact compiled_behavioral_l2s_strengthened_by_assertion_asserts
    vacModelCore vacPool (fun _ => ∅) vacScopes vacObs cs targetA lemmaA hloc
    (fun _ => ()) fair hfair_sub
    compiled_feasibleModel_strengthened_by_assertion hinv

/-- Equivalence between model vacuity (`¬ Possible ∅`) and asserting `assert [ 1 = 0 ]`
on the repository's `adsModel` with real `StateLocalPartialObs.primitives`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_ads_vacuity_iff_one_eq_zero :
    ¬ (scopedBehavioralModel adsModel adsPool (fun _ => ∅) adsScopes adsObs adsConstraints).Possible ∅ ↔
    (scopedBehavioralModel adsModel adsPool (fun _ => ∅) adsScopes adsObs adsConstraints).Asserts
      (falseIntAssertion adsPool).toConstraint :=
  scopedBehavioralModel_not_possible_iff_asserts_one_eq_zero
    adsModel adsPool (fun _ => ∅) adsScopes adsIntegers adsConstraints

end Clafer.Behavioral.L2SStrengtheningExamples
