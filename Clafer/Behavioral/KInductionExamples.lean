module

public import Clafer.Behavioral.ModelVerification
public import Clafer.Behavioral.PrimitiveExpressionExamples
public import Mathlib.Data.Int.Basic

/-!
# Kernel-checked witnesses for k-induction, T1 scopes, temporal testers and boundaries

Exercises positive proofs, negative countermodels and explicit soundness
boundaries for `TransitionSystem`, `TraceSystem`, `TemporalTester`, and
`ModelVerification`:

1. Infinite-state non-lasso counter (`x₀ = 0, x' = x + 1`): 1-induction proof of
   `x ≥ 0`, proof that no lasso exists, and certified non-lasso counterexample
   to `x < 5` via left-totality.
2. Unreachable self-loop requiring `k = 2` with `SimplePath`, plus unbounded
   absent-slot reference canonicalization via `ObsCongruence`.
3. T1 trace-wide `everAlive` scope latch (replacement vs. reappearance) and
   unbounded primitive `Int` scope regression on `PrimitiveExpressionExamples`.
4. Declarative dead-end state producing a spurious BMC prefix while the safety
   invariant holds on all infinite runs.
5. Model liveness relaxation: `strongUntil` stuttering, counterexample to
   blanket syntactic relaxation under `one x : {a,b} | F p(x)`, universal
   soundness of dropping Büchi fairness in `compileCore`, and monotone
   syntactic relaxation (`relaxLiveness_sound_monotone`).
6. Finite-state `l2s` soundness vs. infinite-state `l2s` countermodel
   (`x₀ = 0, x' = x + 1, F (x < 0)`).
7. End-to-end compiled `Properties.Model` verification via `compileModelSystem`
   and `SafetySpec`: compiled `G` safety proof, compiled T2 parent-lifetime
   cancellation, compiled `IsPositiveSafety` certified lasso counterexample,
   multi-step compiled scenario impossibility (`NoInitPath 2` with satisfiable
   `k = 0, 1`), and the infinite-state countdown boundary.
8. Generalized Büchi `l2s` product: finite-state proof of safety under `GF`
   fairness (`finite_l2sSystem_proves_fair_safety`) and fair-lasso certification
   on both finite and infinite state spaces (`l2sSystem_bad_certifies_fair_counterexample`).
9. Captured-`previous` history extension: naive `cur`-only projection breaks
   `ObsCongruence` while `prevObs` restores it, and
   `prevHistorySystem_lasso_loop_ge_one` + `NoInitPath 2` block invalid loops.
10. Captured-`next` registered 1-step edge latch:
    `edgeLatchSystem_nestedNext_lasso_boundary` fixes the terminal latch across
    loop closure, contrasted with an unregistered terminal bit admitting a bogus
    single-state loop.
-/

@[expose] public section
namespace Clafer.Behavioral.KInductionExamples

open Clafer.Behavioral
open Clafer.Behavioral.TransitionSystem
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.TemporalTester
open Clafer.Behavioral.ModelVerification

/-! ## 1. Infinite-state non-lasso counter -/

-- [utest->req~behavioral-k-induction~1]
def counterTS : System Int where
  init x := x = 0
  trans x x' := x' = x + 1

theorem counter_nonneg : counterTS.Invariant (fun x => 0 ≤ x) := by
  refine counterTS.invariant_of_reachInvariant (counterTS.kInduction_sound (k := 1) ?_ ?_)
  · intro p m hm hp
    have hm0 : m = 0 := by omega
    subst hm0
    have h0 : p 0 = 0 := hp.1
    omega
  · intro p hp hprev
    have h0 : 0 ≤ p 0 := hprev 0 (by omega)
    have h1 : p 1 = p 0 + 1 := hp 0 (by omega)
    omega

theorem counter_path_eq {n : Nat} {p : Nat → Int} (hp : counterTS.IsInitPath n p) :
    ∀ t, t ≤ n → p t = (t : Int) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hp.1
  | succ t ih =>
    intro ht
    have hstep : p (t + 1) = p t + 1 := hp.2 t (by omega)
    rw [hstep, ih (by omega)]
    omega

/-- No lasso of any length exists on `counterTS`, illustrating why bounded lasso
checking makes unbounded monotone models vacuously UNSAT at every `tl`. -/
theorem counter_no_lasso : ¬ counterTS.HasBadLasso (fun _ => True) := by
  rintro ⟨pref, cyc, p, hp, hloop, _⟩
  have h1 := counter_path_eq hp (pref + cyc + 1) le_rfl
  have h2 := counter_path_eq hp pref (by omega)
  omega

theorem counter_leftTotal : counterTS.LeftTotal :=
  fun x => ⟨x + 1, rfl⟩

/-- Certified infinite (non-lasso) counterexample to `x < 5` found by BMC at `k = 5`. -/
theorem counter_refutes_lt5 : ∃ σ, counterTS.IsRun σ ∧ ¬ (σ 5 < 5) := by
  have hp : counterTS.IsInitPath 5 (fun t : Nat => (t : Int)) :=
    ⟨rfl, fun _ _ => rfl⟩
  exact counterTS.bmc_counterexample_of_suffix (P := fun x : Int => x < 5) hp
    (by decide) (counterTS.hasSuffix_of_leftTotal counter_leftTotal _)

/-! ## 2. SimplePath necessity and absent-slot observational congruence -/

inductive LoopState where
  | initOk
  | unreachableLoop
  | bad
  deriving DecidableEq

/-- `initOk → initOk`, plus an unreachable self-loop `unreachableLoop → unreachableLoop`
with an exit to `bad`. Plain 1-induction and non-simple 2-induction both fail,
whereas 2-induction with `SimplePath` proves `s ≠ .bad`. -/
def loopTS : System LoopState where
  init s := s = .initOk
  trans s s' :=
    (s = .initOk ∧ s' = .initOk) ∨
    (s = .unreachableLoop ∧ (s' = .unreachableLoop ∨ s' = .bad))

-- [utest->req~behavioral-k-induction~1]
theorem loopTS_plain_step1_fails : ¬ loopTS.StepHolds (fun s => s ≠ .bad) 1 := by
  intro h
  let p : Nat → LoopState := fun t => if t = 0 then .unreachableLoop else .bad
  have hp : loopTS.IsPath 1 p := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact Or.inr ⟨rfl, Or.inr rfl⟩
  have hprev : ∀ i, i < 1 → p i ≠ .bad := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [p]
  exact h p hp hprev rfl

theorem loopTS_plain_step2_fails : ¬ loopTS.StepHolds (fun s => s ≠ .bad) 2 := by
  intro h
  let p : Nat → LoopState := fun t => if t ≤ 1 then .unreachableLoop else .bad
  have hp : loopTS.IsPath 2 p := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inr rfl⟩
  have hprev : ∀ i, i < 2 → p i ≠ .bad := by
    intro i hi
    have hle : i ≤ 1 := by omega
    simp [p, hle]
  exact h p hp hprev rfl

theorem loopTS_simple_step2_proves : loopTS.Invariant (fun s => s ≠ .bad) := by
  refine loopTS.invariant_of_reachInvariant (loopTS.kInduction_simple_sound (k := 2) ?_ ?_)
  · intro p m hm hp
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · rw [hp.1]; decide
    · have h0 : p 0 = .initOk := hp.1
      have h1 := hp.2 0 (by omega)
      rcases h1 with ⟨_, h1⟩ | ⟨habs, _⟩
      · rw [h1]; decide
      · rw [h0] at habs; cases habs
  · intro p hp hsimple hprev
    have ht0 := hp 0 (by omega)
    have ht1 := hp 1 (by omega)
    rcases ht1 with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; decide
    · rcases ht0 with ⟨_, h1'⟩ | ⟨h0, _⟩
      · rw [h1] at h1'; cases h1'
      · exfalso
        exact hsimple 0 1 (by omega) (by omega) (h0.trans h1.symm)

/-- Infinite state space with an unobservable absent-slot integer reference:
observational congruence canonicalizes dead references into `Option Int` so
`SimpleStepObs` succeeds at `k = 2` despite infinitely many raw `(false, n)` states. -/
structure SlotRefState where
  alive : Bool
  ref : Int

def slotRefTS : System SlotRefState where
  init s := s.alive = true ∧ s.ref = 0
  trans s s' :=
    (s.alive = true ∧ s'.alive = true ∧ s'.ref = 0) ∨
    (s.alive = false ∧ s'.alive = false) ∨
    (s.alive = false ∧ s'.alive = true ∧ s'.ref = 1)

def slotObs (s : SlotRefState) : Option Int :=
  if s.alive then some s.ref else none

-- [utest->req~behavioral-k-induction~1]
theorem slotRef_congruence :
    slotRefTS.ObsCongruence (fun s => s.alive = true → s.ref = 0) slotObs := by
  constructor
  · intro s₁ s₂ h
    cases ha₁ : s₁.alive <;> cases ha₂ : s₂.alive <;> simp [slotObs, ha₁, ha₂] at h ⊢
    rw [h]
  · intro s₁ s₂ s' h
    cases ha₁ : s₁.alive <;> cases ha₂ : s₂.alive <;> simp [slotObs, ha₁, ha₂] at h ⊢
    all_goals simp [slotRefTS, ha₁, ha₂]

theorem slotRef_obs_simple_proves :
    slotRefTS.Invariant (fun s => s.alive = true → s.ref = 0) := by
  apply slotRefTS.kInduction_obs_invariant slotRef_congruence (k := 2)
  · intro p m hm hp
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · intro _; exact hp.1.2
    · have h0 : (p 0).alive = true := hp.1.1
      have h1 := hp.2 0 (by omega)
      rcases h1 with ⟨_, _, hr⟩ | ⟨hf, _⟩ | ⟨hf, _⟩
      · intro _; exact hr
      · rw [h0] at hf; cases hf
      · rw [h0] at hf; cases hf
  · intro p hp hsimple _ ha2
    have ht0 := hp 0 (by omega)
    have ht1 := hp 1 (by omega)
    rcases ht1 with ⟨_, _, hr⟩ | ⟨_, hf⟩ | ⟨hf1, _, _⟩
    · exact hr
    · rw [ha2] at hf; cases hf
    · rcases ht0 with ⟨_, ht, _⟩ | ⟨hf0, _⟩ | ⟨_, ht, _⟩
      · rw [hf1] at ht; cases ht
      · exfalso
        exact hsimple 0 1 (by omega) (by omega) (by simp [slotObs, hf0, hf1])
      · rw [hf1] at ht; cases ht

/-! ## 3. T1 trace-wide `everAlive` scope latch and unbounded primitives -/

-- [utest->req~behavioral-k-induction~1]
/-- Two distinct identities `1` and `2` of the same child declaration `1` under
root `0`: replacing `1` by `2` keeps per-state cardinality ≤ 1, yet violates
trace-wide scope `1`, whereas reappearance of `1` satisfies scope `1`. -/
def twoIdInventory : Identities (Fin 2) (Fin 3) where
  root := 0
  directType
    | 0 => 0
    | 1 => 1
    | 2 => 1
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 0

/-- Trace that replaces identity `1` with identity `2` at `t = 1`. -/
def replacementTrace : Trace (Fin 2) (Fin 3) where
  identities := twoIdInventory
  live
    | 0 => {0, 1}
    | _ + 1 => {0, 2}
  deref _ _ _ _ := False

/-- Trace where identity `1` disappears at `t = 1` and reappears at `t = 2`. -/
def reappearanceTrace : Trace (Fin 2) (Fin 3) where
  identities := twoIdInventory
  live
    | 0 => {0, 1}
    | 1 => {0}
    | _ + 2 => {0, 1}
  deref _ _ _ _ := False

/-- Every state of `replacementTrace` has only one live non-root identity, yet
the `everAlive` prefix union at `t = 1` already exceeds scope `1`. -/
theorem replacement_exceeds_everAlive_scope :
    ({x : Fin 3 | x ∈ (liftScoped replacementTrace 1).everAlive ∧ x ≠ 0}).encard = 2 := by
  have hset : {x : Fin 3 | x ∈ (liftScoped replacementTrace 1).everAlive ∧ x ≠ 0} = ({1, 2} : Set (Fin 3)) := by
    ext x
    fin_cases x
    · simp [liftScoped, ofTrace, replacementTrace]
    · simp only [liftScoped, ofTrace, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro _; left; rfl
      · intro _; exact ⟨⟨0, by omega, by simp [replacementTrace]⟩, by decide⟩
    · simp only [liftScoped, ofTrace, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro _; right; rfl
      · intro _; exact ⟨⟨1, by omega, by simp [replacementTrace]⟩, by decide⟩
  rw [hset]
  rw [Set.encard_pair (by decide : (1 : Fin 3) ≠ 2)]

/-- Reappearing with the same identity `1` keeps `everAlive` at cardinality `1`
for every step `t`, and hence across the entire infinite trace. -/
theorem reappearance_within_everAlive_scope :
    ∀ t, ({x : Fin 3 | x ∈ (liftScoped reappearanceTrace t).everAlive ∧ x ≠ 0}).encard ≤ 1 := by
  intro t
  have hsub : {x : Fin 3 | x ∈ (liftScoped reappearanceTrace t).everAlive ∧ x ≠ 0} ⊆ ({1} : Set (Fin 3)) := by
    rintro x ⟨⟨j, _, hxj⟩, hx0⟩
    rcases j with _ | _ | j
    · simp [reappearanceTrace] at hxj
      rcases hxj with rfl | rfl
      · exact (hx0 rfl).elim
      · rfl
    · simp [reappearanceTrace] at hxj
      exact (hx0 hxj).elim
    · simp [reappearanceTrace] at hxj
      rcases hxj with rfl | rfl
      · exact (hx0 rfl).elim
      · rfl
  exact le_trans (Set.encard_le_encard hsub) (by simp)

/-- Regression on the repository's structurally valid all-`Int` fixture
(`PrimitiveExpressionExamples`): assigning ANY finite bound `some n` to the
primitive integer declaration `2` rejects the trace. -/
-- [utest->req~behavioral-k-induction~1]
theorem primitive_int_fails_finite_scope (scopes : Fin 3 → Option Nat) (n : Nat)
    (hfin : scopes 2 = some n) :
    ¬ WithinScope PrimitiveExpressionExamples.model.toEffectiveCore
        PrimitiveExpressionExamples.trace scopes := by
  intro hwithin
  have hle := hwithin 2 n hfin
  have hsub : Set.range (Sum.inr : Int → PrimitiveExpressionExamples.Object) ⊆
      EverLive PrimitiveExpressionExamples.model.toEffectiveCore PrimitiveExpressionExamples.trace 2 := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨0, trivial⟩, Relation.ReflTransGen.refl⟩
  have hinf : (EverLive PrimitiveExpressionExamples.model.toEffectiveCore
      PrimitiveExpressionExamples.trace 2).Infinite :=
    (Set.infinite_range_of_injective Sum.inr_injective).mono hsub
  rw [hinf.encard_eq] at hle
  exact not_le_of_gt (WithTop.coe_lt_top n) hle

/-- With `userScopes` (which leaves `.primitive .int` unbounded as `none`), the
structurally valid all-`Int` fixture satisfies `PrimitiveUnbounded`, `WithinScope`,
and lifts cleanly to an infinite run of `scopedSystem`. -/
theorem primitive_int_within_userScopes :
    let scopes := userScopes PrimitiveExpressionExamples.model.toEffectiveCore (fun _ => 2)
    PrimitiveUnbounded PrimitiveExpressionExamples.model.toEffectiveCore scopes ∧
    WithinScope PrimitiveExpressionExamples.model.toEffectiveCore
      PrimitiveExpressionExamples.trace scopes ∧
    (scopedSystem PrimitiveExpressionExamples.model PrimitiveExpressionExamples.pool scopes).IsRun
      (liftScoped PrimitiveExpressionExamples.trace) := by
  let scopes := userScopes PrimitiveExpressionExamples.model.toEffectiveCore (fun _ => 2)
  have hunb : PrimitiveUnbounded PrimitiveExpressionExamples.model.toEffectiveCore scopes :=
    userScopes_primitiveUnbounded _ _
  have hwithin : WithinScope PrimitiveExpressionExamples.model.toEffectiveCore
      PrimitiveExpressionExamples.trace scopes := by
    intro d n hdn
    fin_cases d
    · have hn : n = 2 := by
        simpa [scopes, userScopes, PrimitiveExpressionExamples.model] using hdn.symm
      subst hn
      have hsub : EverLive PrimitiveExpressionExamples.model.toEffectiveCore
          PrimitiveExpressionExamples.trace 0 ⊆ ({Sum.inl 0} : Set PrimitiveExpressionExamples.Object) := by
        rintro x ⟨_, hanc⟩
        have hty : PrimitiveExpressionExamples.pool.directType x = 0 :=
          (PrimitiveExpressionExamples.ancestry _ 0).mp hanc
        cases x with
        | inl i =>
          fin_cases i
          · exact rfl
          · simp [PrimitiveExpressionExamples.pool] at hty
          · simp [PrimitiveExpressionExamples.pool] at hty
        | inr _ => simp [PrimitiveExpressionExamples.pool] at hty
      calc (EverLive PrimitiveExpressionExamples.model.toEffectiveCore
              PrimitiveExpressionExamples.trace 0).encard
          ≤ ({Sum.inl 0} : Set PrimitiveExpressionExamples.Object).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton _
        _ ≤ (2 : Nat) := by decide
    · have hn : n = 2 := by
        simpa [scopes, userScopes, PrimitiveExpressionExamples.model] using hdn.symm
      subst hn
      have hsub : EverLive PrimitiveExpressionExamples.model.toEffectiveCore
          PrimitiveExpressionExamples.trace 1 ⊆
            ({Sum.inl 1, Sum.inl 2} : Set PrimitiveExpressionExamples.Object) := by
        rintro x ⟨_, hanc⟩
        have hty : PrimitiveExpressionExamples.pool.directType x = 1 :=
          (PrimitiveExpressionExamples.ancestry _ 1).mp hanc
        cases x with
        | inl i =>
          fin_cases i
          · simp [PrimitiveExpressionExamples.pool] at hty
          · exact Or.inl rfl
          · exact Or.inr rfl
        | inr _ => simp [PrimitiveExpressionExamples.pool] at hty
      calc (EverLive PrimitiveExpressionExamples.model.toEffectiveCore
              PrimitiveExpressionExamples.trace 1).encard
          ≤ ({Sum.inl 1, Sum.inl 2} : Set PrimitiveExpressionExamples.Object).encard := Set.encard_le_encard hsub
        _ = 2 := Set.encard_pair (by decide : (Sum.inl 1 : PrimitiveExpressionExamples.Object) ≠ Sum.inl 2)
    · simp [scopes, userScopes, PrimitiveExpressionExamples.model] at hdn
  exact ⟨hunb, hwithin, scopedSystem_lift PrimitiveExpressionExamples.model PrimitiveExpressionExamples.pool scopes rfl PrimitiveExpressionExamples.valid hwithin⟩

/-! ## 4. Declarative dead end: spurious BMC prefix vs. infinite-run invariant -/

inductive DeadEndState where
  | a
  | b
  | c
  deriving DecidableEq

/-- `a → b | c`, `b → b`, and `c` has NO outgoing transition (`[ c => X false ]`). -/
def deadEndTS : System DeadEndState where
  init s := s = .a
  trans s s' :=
    (s = .a ∧ (s' = .b ∨ s' = .c)) ∨
    (s = .b ∧ s' = .b)

-- [utest->req~behavioral-k-induction~1]
/-- Over infinite runs, `c` is never visited, so `s ≠ .c` is an invariant! -/
theorem deadEnd_invariant_holds : deadEndTS.Invariant (fun s => s ≠ .c) := by
  intro σ hσ t htc
  have hnext := hσ.2 t
  rw [htc] at hnext
  rcases hnext with ⟨habs, _⟩ | ⟨habs, _⟩ <;> cases habs

/-- Yet plain BMC at depth `k = 2` fails on the dead-end prefix `a → c`, proving
why infinite-suffix certification is mandatory for refutations. -/
theorem deadEnd_bmc_spurious_prefix : ¬ deadEndTS.BaseHolds (fun s => s ≠ .c) 2 := by
  intro hbase
  let p : Nat → DeadEndState := fun t => if t = 0 then .a else .c
  have hp : deadEndTS.IsInitPath 1 p := by
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact Or.inl ⟨rfl, Or.inr rfl⟩
  exact hbase p 1 (by omega) hp rfl

/-! ## 5. Model liveness relaxation: fairness-dropping vs. syntactic relaxation -/

inductive CoffeeState where
  | idle
  | brewing
  | ready
  deriving DecidableEq

/-- Relaxing `brewing -->> ready` (`brewing U ready`) to its safety 1-step tester
`brewing W ready` lets 1-induction prove `brewing → X (brewing ∨ ready)` while
leaving a stuttering `brewing → brewing → ...` run in the over-approximation. -/
def coffeeSafeTS : System (CoffeeState × Bool) where
  init p := p.1 = .idle ∧ (p.2 = true → p.1 = .ready ∨ p.1 = .brewing)
  trans p q :=
    (p.1 = .brewing → p.2 = true) ∧
    (p.2 = true → p.1 = .ready ∨ (p.1 = .brewing ∧ q.2 = true))

-- [utest->req~behavioral-k-induction~1]
theorem coffee_safety_from_relaxed_until :
    ∀ σ, coffeeSafeTS.IsRun σ → ∀ t, (σ t).1 = .brewing →
      (σ (t + 1)).1 = .brewing ∨ (σ (t + 1)).1 = .ready := by
  intro σ hσ t hbr
  have h0 := hσ.2 t
  have h1 := hσ.2 (t + 1)
  have hv0 : (σ t).2 = true := h0.1 hbr
  have hnext := h0.2 hv0
  have hv1 : (σ (t + 1)).2 = true := by
    rcases hnext with habs | ⟨_, hv1⟩
    · rw [hbr] at habs; cases habs
    · exact hv1
  rcases h1.2 hv1 with hr | ⟨hb, _⟩
  · exact Or.inr hr
  · exact Or.inl hb

/-- Dropping Büchi fairness on `brewing U ready` admits a stuttering run
`idle → brewing → brewing → ...` that never reaches `ready`. That over-approximation
is sound for safety proofs (`strongUntil_relax_sound`), but means a prefix ending
in `brewing` cannot certify a counterexample to `F ready` under the original model. -/
theorem coffee_relaxed_admits_stuttering :
    ∃ σ, coffeeSafeTS.IsRun σ ∧ (∀ t, 1 ≤ t → (σ t).1 = .brewing) ∧
      ∀ t, (σ t).1 ≠ .ready := by
  let σ : Nat → CoffeeState × Bool := fun t =>
    if t = 0 then (.idle, false) else (.brewing, true)
  refine ⟨σ, ⟨⟨rfl, fun h => by cases h⟩, fun t => ?_⟩, fun t ht => by
      have hne : t ≠ 0 := by omega
      simp [σ, hne], fun t => ?_⟩
  · cases t with
    | zero => simp [σ, coffeeSafeTS]
    | succ t => simp [σ, coffeeSafeTS]
  · cases t with
    | zero => simp [σ]
    | succ t => simp [σ]

/-- Direct exercise of `Tester.strongUntil_relax_sound` and
`SafetyDuality.forall_weakUntil_iff_since`: any signal satisfying the 1-step
`StrongUntil` tester satisfies `WeakUntil`. -/
theorem tester_relax_sound_witness {a b v : Signal} (h : Tester.StrongUntil a b v)
    (hg : ∀ t, a t → v t) :
    ∀ t, Temporal.since (fun j => ¬ b j) (fun j => a j ∧ ¬ b j) t → a t :=
  (SafetyDuality.forall_weakUntil_iff_since a a b).mp
    (fun t ha => Tester.strongUntil_relax_sound h t (hg t ha))

/-- Two-element universe `{false, true}` (`{a, b}`) for the `one x : {a,b} | F p(x)`
liveness-relaxation regression. -/
def twoElemIds : Identities Unit Bool where
  root := false
  directType _ := ()
  parent
    | false => none
    | true => some false

/-- State-local observation where domain `()` is `{false, true}` (`Set.univ`)
and atom `v : Fin n` tests whether the bound variable `v` is currently live. -/
def boundLiveObs : StateLocalObs (fun n => Fin n) (fun _ => Unit) Unit Bool where
  atom v ρ s := (ρ.lookup v ∩ s.live).Nonempty
  domain _ _ _ := Set.univ

/-- Trace where `false` (`a`) is always live and `true` (`b`) is never live. -/
def oneLiveTrace : Trace Unit Bool where
  identities := twoElemIds
  live _ := {false}
  deref _ _ _ _ := False

/-- Formula `one x : {a, b} | F p(x)`. -/
def oneEventuallyFormula : Core (fun n => Fin n) (fun _ => Unit) 0 :=
  .quant .one () (.eventually (.atom (.source 0)))

-- [utest->req~behavioral-k-induction~1]
/-- Counterexample to blanket syntactic relaxation (`F → True`, `U → W`):
on `oneLiveTrace`, `one x : {a,b} | F p(x)` holds (uniquely for `a = false`),
whereas `CoreFragments.relaxLiveness` (`one x : {a,b} | True`) is FALSE because
both `a` and `b` satisfy `True`, illegally removing a valid behavior! -/
theorem one_eventually_syntactic_relax_unsound :
    oneEventuallyFormula.eval oneLiveTrace (boundLiveObs.toObservation oneLiveTrace) (.closed false) 0 ∧
    ¬ (CoreFragments.relaxLiveness oneEventuallyFormula).eval
        oneLiveTrace (boundLiveObs.toObservation oneLiveTrace) (.closed false) 0 := by
  constructor
  · refine ⟨false, ⟨trivial, ⟨0, Nat.zero_le 0, ⟨false, rfl, rfl⟩⟩⟩, ?_⟩
    rintro y ⟨_, j, _, z, hz1, hz2⟩
    have hyz : z = y := hz1
    have hz0 : z = false := hz2
    exact hyz.symm.trans hz0
  · rintro ⟨x, _, huniq⟩
    have hfalse : false = x := huniq false ⟨trivial, trivial⟩
    have htrue : true = x := huniq true ⟨trivial, trivial⟩
    have : (false : Bool) = true := hfalse.trans htrue.symm
    cases this

/-- Contrast: compiling `one x : {a,b} | F p(x)` with `compileCore` and dropping
Büchi fairness while retaining the 1-step tester equations IS universally sound
(`compileCore_canonical`), preserving `oneLiveTrace` through `one`! -/
theorem one_eventually_drop_fairness_sound :
    ∃ q, (compileCore twoElemIds boundLiveObs oneEventuallyFormula (.closed false)).IsRun
        (ofTrace oneLiveTrace) q ∧
      ∀ t, (compileCore twoElemIds boundLiveObs oneEventuallyFormula (.closed false)).out
        (ofTrace oneLiveTrace t) (q t) := by
  obtain ⟨q, hfair, hout⟩ :=
    compileCore_canonical twoElemIds boundLiveObs (ofTrace oneLiveTrace)
      oneEventuallyFormula (.closed false)
  refine ⟨q, hfair.1, fun t => (hout t).mpr ?_⟩
  refine ⟨false, ⟨trivial, ⟨t, le_rfl, ⟨false, rfl, rfl⟩⟩⟩, ?_⟩
  rintro y ⟨_, j, _, z, hz1, hz2⟩
  have hyz : z = y := hz1
  have hz0 : z = false := hz2
  exact hyz.symm.trans hz0

/-- Positive exercise of `CoreFragments.relaxLiveness_sound_monotone`: under a
monotone quantifier (`all`), relaxing `a U b ↦ a W b` IS sound. -/
theorem positive_monotone_relax_sound :
    let f : Core (fun n => Fin n) (fun _ => Unit) 0 :=
      .quant .all () (.strongUntil (.atom (.source 0)) (.atom (.source 0)))
    CoreFragments.IsPositiveMonotone f ∧
    ∀ t, f.eval oneLiveTrace (boundLiveObs.toObservation oneLiveTrace) (.closed false) t →
      (CoreFragments.relaxLiveness f).eval
        oneLiveTrace (boundLiveObs.toObservation oneLiveTrace) (.closed false) t := by
  intro f
  refine ⟨⟨trivial, trivial⟩, fun t h => ?_⟩
  exact CoreFragments.relaxLiveness_sound_monotone oneLiveTrace
    (boundLiveObs.toObservation oneLiveTrace) f ⟨trivial, trivial⟩ (.closed false) t h

/-! ## 6. Liveness-to-safety (`l2s`) finite-state vs. infinite-state boundary -/

/-- Infinite-state `l2s` countermodel: on `counterTS`, NO bad lasso exists for
`bad x := 0 ≤ x`, yet `F (x < 0)` is FALSE on the infinite run `σ t = t`! -/
-- [utest->req~behavioral-k-induction~1]
theorem l2s_unsound_on_infinite_state :
    ¬ counterTS.HasBadLasso (fun x => 0 ≤ x) ∧
    ∃ σ, counterTS.IsRun σ ∧ ∀ t, ¬ (σ t < 0) := by
  refine ⟨?_, fun t => (t : Int), ⟨rfl, fun _ => rfl⟩, fun t => by dsimp; omega⟩
  intro hbad
  exact counter_no_lasso (by
    obtain ⟨pref, cyc, p, hp, hloop, _⟩ := hbad
    exact ⟨pref, cyc, p, hp, hloop, fun _ _ => trivial⟩)

/-- Finite-state contrast: on a 2-state toggle `false ↔ true`, `finite_l2s_sound`
soundly proves `F (s = true)` from the absence of a bad lasso staying in `false`. -/
def toggleTS : System Bool where
  init b := b = false
  trans b b' := b' = !b

theorem toggle_l2s_proves_liveness :
    ∀ σ, toggleTS.IsRun σ → ∃ t, σ t = true := by
  have hno : ¬ toggleTS.HasBadLasso (fun b => b = false) := by
    rintro ⟨pref, cyc, p, hp, hloop, hbad⟩
    have h0 : p pref = false := hbad pref (by omega)
    have h1 : p (pref + 1) = false := by
      cases cyc with
      | zero => simpa [h0] using hloop
      | succ c => exact hbad (pref + 1) (by omega)
    have hstep : p (pref + 1) = !p pref := hp.2 pref (by omega)
    rw [h0, h1] at hstep
    cases hstep
  have h := toggleTS.finite_l2s_sound hno
  intro σ hσ
  obtain ⟨t, ht⟩ := h σ hσ
  cases hst : σ t
  · exact (ht hst).elim
  · exact ⟨t, hst⟩

/-! ## 7. End-to-end compiled Clafer `Properties.Model` verification -/

def toyIds : Identities Unit Bool where
  root := false
  directType _ := ()
  parent
    | false => none
    | true => some false

def toyAtom : Nat → Type
  | _ => Unit

def toyDomain : Nat → Type
  | _ => Empty

/-- State-local partial observation: `atom ()` is defined and `True` iff `true`
is currently live, and `none` (undefined) otherwise. -/
noncomputable def toyStateObs : StateLocalPartialObs toyAtom toyDomain Unit Bool where
  atom _ _ s := by
    classical
    exact if true ∈ s.live then some True else none
  domain d _ _ := Empty.elim d

/-- Base system enforcing only that root `false` is always live. -/
def toyRootBase : System (TraceState Unit Bool) where
  init s := false ∈ s.live
  trans s s' := false ∈ s.live ∧ false ∈ s'.live

def toyAdmissible : Set (Trace Unit Bool) :=
  {τ | τ.identities = toyIds ∧ ∀ t, false ∈ τ.live t}

def toyDomainSet : Set (Trace Unit Bool) :=
  {τ | τ.identities = toyIds}

/-- Compiled model constraints for `toyModel`:
- `0`: at root `false`, `initially (atom ())` (so `true` is live at `t = 0`),
- `1`: at child `true`, `next (atom ())` (whenever `true` is live, `true` stays live). -/
def toyConstraints : Fin 2 → StateLocalConstraint Unit toyAtom toyDomain Bool
  | 0 => ⟨fun _ => {false}, .initially (.atom ())⟩
  | 1 => ⟨fun _ => {true}, .next (.atom ())⟩

/-- End-to-end compiled k-induction proof of `G (atom ())` at root `false`:
compiles both model constraints via `compileModelSystem` and the assertion
(strict `Defined` and signed truth) via `SafetySpec.lifetimeAlways` +
`SafetySpec.ofAlways_holds_iff` + `compiled_kInduction_proves_safety`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_toyModel_proves_assertion :
    let m : Properties.Model Unit toyAtom toyDomain Bool :=
      ⟨toyAdmissible, toyStateObs.toPartial, Set.range (fun i => (toyConstraints i).toConstraint)⟩
    let assertAlways : Properties.Constraint Unit toyAtom toyDomain Bool :=
      ⟨fun _ _ => {false}, .always (.atom ())⟩
    ∀ τ, τ ∈ toyDomainSet → m.Satisfies τ → assertAlways.Holds τ (m.observations τ) := by
  classical
  let m : Properties.Model Unit toyAtom toyDomain Bool :=
    ⟨toyAdmissible, toyStateObs.toPartial, Set.range (fun i => (toyConstraints i).toConstraint)⟩
  let assertAlways : Properties.Constraint Unit toyAtom toyDomain Bool :=
    ⟨fun _ _ => {false}, .always (.atom ())⟩
  have hbase : SoundBase toyAdmissible toyDomainSet toyRootBase id :=
    ⟨fun τ _ ⟨_, hroot⟩ => ⟨ofTrace τ, ⟨hroot 0, fun t => ⟨hroot t, hroot (t + 1)⟩⟩, fun _ => rfl⟩⟩
  have hp_atom : CoreFragments.IsPastOnly ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) :=
    ⟨trivial, trivial⟩
  let spec : SafetySpec (CheckedAtom toyAtom toyDomain) toyDomain Unit Bool :=
    .lifetimeAlways (fun _ => {false}) ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) hp_atom
  have hspec_imp : ∀ τ, τ ∈ toyDomainSet → spec.Holds toyIds toyStateObs.checked (ofTrace τ) →
      assertAlways.Holds τ (toyStateObs.toPartial τ) :=
    fun τ hdom hs => (SafetySpec.ofAlways_holds_iff toyIds toyStateObs (fun _ => {false}) (.atom ()) hp_atom τ hdom).mp hs
  let tsModel := compileModelSystem toyIds toyStateObs toyRootBase id toyConstraints
  let mon := spec.compile toyIds toyStateObs.checked
  let ts := tsModel.extendDet (fun p => mon.m0 p.1) (fun p q p' => mon.mStep p.1 q p'.1)
  let P : ((TraceState Unit Bool × (compileConstraints toyIds toyStateObs toyConstraints).Aux) × mon.Aux) → Prop :=
    fun r => mon.out r.1.1 r.2
  have hmon_true : ∀ (s : TraceState Unit Bool) (q : mon.Aux),
      true ∈ s.live → mon.out s q := by
    intro s q hlive x
    right
    refine ⟨⟨True, by simp [toyStateObs, hlive]⟩, ?_⟩
    change (toyStateObs.atom () (.closed x) s).getD False
    simp [toyStateObs, hlive]
  have hbase_k : ts.BaseHolds P 2 := by
    intro p k hk hpath
    have hinit := hpath.1.1
    have hroot0 : false ∈ (p 0).1.1.live := hinit.1
    have hout0 := hinit.2.2 (0, false) ⟨rfl, hroot0⟩
    have hstarts_prev_false : ¬ ((p 0).1.2 (0, false)).1.1.2.2.val := hinit.2.1 (0, false) |>.1.1.2.2
    have hdef0 : ∃ prop, toyStateObs.atom () (.closed false) (p 0).1.1 = some prop := by
      rcases hout0.1 with hnot_starts | hdef
      · exfalso
        exact hnot_starts ⟨hroot0, hstarts_prev_false⟩
      · exact hdef
    have hlive0 : true ∈ (p 0).1.1.live := by
      by_contra hnt
      obtain ⟨prop, hprop⟩ := hdef0
      simp [toyStateObs, hnt] at hprop
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · exact hmon_true (p 0).1.1 (p 0).2 hlive0
    · have htr01 := (hpath.2 0 (by omega)).1
      have hroot1 : false ∈ (p 1).1.1.live := htr01.1.2
      have hout_cs1_0 := hinit.2.2 (1, true) ⟨rfl, hlive0⟩
      have htr_cs1 := htr01.2.1 (1, true)
      have hnext_def : ¬ stateParentPresent toyIds true (p 1).1.1 ∨
          ∃ prop, toyStateObs.atom () (.closed true) (p 1).1.1 = some prop :=
        htr_cs1.1.2.mp hout_cs1_0.1
      have hpar1 : stateParentPresent toyIds true (p 1).1.1 := Or.inr ⟨false, rfl, hroot1⟩
      have hdef1 : ∃ prop, toyStateObs.atom () (.closed true) (p 1).1.1 = some prop :=
        hnext_def.resolve_left (not_not.mpr hpar1)
      have hlive1 : true ∈ (p 1).1.1.live := by
        by_contra hnt
        obtain ⟨prop, hprop⟩ := hdef1
        simp [toyStateObs, hnt] at hprop
      exact hmon_true (p 1).1.1 (p 1).2 hlive1
  have hstep_k : ts.SimpleStepObs id P 2 := by
    intro p hp _ hprev
    have hprev1 : P (p 1) := hprev 1 (by omega)
    have htr01 := hp 0 (by omega)
    have htr12 := hp 1 (by omega)
    have hroot1 : false ∈ (p 1).1.1.live := htr01.1.1.2
    have hroot2 : false ∈ (p 2).1.1.live := htr12.1.1.2
    -- Monitor `onceP` at `p 1` for root `false` holds deterministically via `mon.mStep` on `p 0 → p 1`.
    have honce1 : ((p 1).2 false).1.2.val := by
      have hm1 := congrFun htr01.2 false
      have hstep_eq : ((p 1).2 false).1.2.val ↔
          (stateParentPresent toyIds false (p 1).1.1 ∧ (false ∈ ({false} : Set Bool) ∧ false ∈ (p 1).1.1.live)) ∨
          (stateParentPresent toyIds false (p 1).1.1 ∧ ((p 0).2 false).1.2.val) := by
        rw [hm1]
        rfl
      exact hstep_eq.mpr (Or.inl ⟨Or.inl rfl, rfl, hroot1⟩)
    -- From `P (p 1)` and `onceP` holding at `p 1`, `atom ()` is defined at `p 1`, so `true ∈ live 1`.
    have hdef1 : ∃ prop, toyStateObs.atom () (.closed false) (p 1).1.1 = some prop := by
      have hp1_false := hprev1 false
      rcases hp1_false with hno | ⟨hdef, _⟩
      · exact (hno honce1).elim
      · exact hdef
    have hlive1 : true ∈ (p 1).1.1.live := by
      by_contra hnt
      obtain ⟨prop, hprop⟩ := hdef1
      simp [toyStateObs, hnt] at hprop
    -- From `tsModel.trans` on `p 0 → p 1`, `cs 1` (`next (atom ())`) holds at `p 1` for live `true`.
    have hout_cs1_1 := htr01.1.2.2 (1, true) ⟨rfl, hlive1⟩
    -- From `tsModel.trans` on `p 1 → p 2`, `cs 1`'s `next` transition forces `atom ()` defined at `p 2`.
    have htr_cs1 := htr12.1.2.1 (1, true)
    have hnext_def : ¬ stateParentPresent toyIds true (p 2).1.1 ∨
        ∃ prop, toyStateObs.atom () (.closed true) (p 2).1.1 = some prop :=
      htr_cs1.1.2.mp hout_cs1_1.1
    have hpar2 : stateParentPresent toyIds true (p 2).1.1 := Or.inr ⟨false, rfl, hroot2⟩
    have hdef2 : ∃ prop, toyStateObs.atom () (.closed true) (p 2).1.1 = some prop :=
      hnext_def.resolve_left (not_not.mpr hpar2)
    have hlive2 : true ∈ (p 2).1.1.live := by
      by_contra hnt
      obtain ⟨prop, hprop⟩ := hdef2
      simp [toyStateObs, hnt] at hprop
    exact hmon_true (p 2).1.1 (p 2).2 hlive2
  exact compiled_kInduction_proves_safety toyIds toyStateObs toyAdmissible toyDomainSet
    (fun _ h => h) toyRootBase id hbase toyConstraints assertAlways spec hspec_imp
    (ts.obsCongruence_id P) hbase_k hstep_k

/-- T2 parent-lifetime cancellation model: root `0`, non-root parent `1`, and
child `2` (`parent 2 = some 1`). `atom ()` is defined and `True` iff parent `1`
is live; model constraint `cs 0` enforces `atom ()` whenever `2` is live. -/
def cancelIds : Identities Unit (Fin 3) where
  root := 0
  directType _ := ()
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 1

noncomputable def cancelStateObs : StateLocalPartialObs toyAtom toyDomain Unit (Fin 3) where
  atom _ _ s := by
    classical
    exact if (1 : Fin 3) ∈ s.live then some True else none
  domain d _ _ := Empty.elim d

def cancelRootBase : System (TraceState Unit (Fin 3)) where
  init s := (0 : Fin 3) ∈ s.live
  trans s s' := (0 : Fin 3) ∈ s.live ∧ (0 : Fin 3) ∈ s'.live

def cancelAdmissible : Set (Trace Unit (Fin 3)) :=
  {τ | τ.identities = cancelIds ∧ ∀ t, (0 : Fin 3) ∈ τ.live t}

def cancelDomainSet : Set (Trace Unit (Fin 3)) :=
  {τ | τ.identities = cancelIds}

def cancelConstraints : Fin 1 → StateLocalConstraint Unit toyAtom toyDomain (Fin 3)
  | 0 => ⟨fun _ => {2}, .atom ()⟩

/-- Compiled T2 parent-lifetime cancellation proof via `compileModelSystem` +
`SafetySpec.lifetimeNext` + `compiled_kInduction_proves_safety`: even though
parent `1` may disappear at any step, the nested assertion `X (atom ())` on
child `2` holds across all infinite traces because parent absence cancels both
strict `Defined` and truth obligations (T2). -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_cancelModel_t2_cancellation :
    let m : Properties.Model Unit toyAtom toyDomain (Fin 3) :=
      ⟨cancelAdmissible, cancelStateObs.toPartial, Set.range (fun i => (cancelConstraints i).toConstraint)⟩
    let cancelAssertion : Properties.Constraint Unit toyAtom toyDomain (Fin 3) :=
      ⟨fun _ _ => {2}, .next (.atom ())⟩
    ∀ τ, τ ∈ cancelDomainSet → m.Satisfies τ → cancelAssertion.Holds τ (m.observations τ) := by
  classical
  let m : Properties.Model Unit toyAtom toyDomain (Fin 3) :=
    ⟨cancelAdmissible, cancelStateObs.toPartial, Set.range (fun i => (cancelConstraints i).toConstraint)⟩
  let cancelAssertion : Properties.Constraint Unit toyAtom toyDomain (Fin 3) :=
    ⟨fun _ _ => {2}, .next (.atom ())⟩
  have hbase : SoundBase cancelAdmissible cancelDomainSet cancelRootBase id :=
    ⟨fun τ _ ⟨_, hroot⟩ => ⟨ofTrace τ, ⟨hroot 0, fun t => ⟨hroot t, hroot (t + 1)⟩⟩, fun _ => rfl⟩⟩
  have hp_atom : CoreFragments.IsPastOnly ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) :=
    ⟨trivial, trivial⟩
  let spec : SafetySpec (CheckedAtom toyAtom toyDomain) toyDomain Unit (Fin 3) :=
    .lifetimeNext (fun _ => {2}) ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) hp_atom
  have hspec_imp : ∀ τ, τ ∈ cancelDomainSet → spec.Holds cancelIds cancelStateObs.checked (ofTrace τ) →
      cancelAssertion.Holds τ (cancelStateObs.toPartial τ) :=
    fun τ hdom hs => (SafetySpec.ofNext_holds_iff cancelIds cancelStateObs (fun _ => {2}) (.atom ()) hp_atom τ hdom).mp hs
  let tsModel := compileModelSystem cancelIds cancelStateObs cancelRootBase id cancelConstraints
  let mon := spec.compile cancelIds cancelStateObs.checked
  let ts := tsModel.extendDet (fun p => mon.m0 p.1) (fun p q p' => mon.mStep p.1 q p'.1)
  let P : ((TraceState Unit (Fin 3) × (compileConstraints cancelIds cancelStateObs cancelConstraints).Aux) × mon.Aux) → Prop :=
    fun r => mon.out r.1.1 r.2
  have hbase_k : ts.BaseHolds P 1 := by
    intro p k hk hpath
    have hk0 : k = 0 := by omega
    subst hk0
    intro x
    left
    rintro ⟨hprev, _⟩
    have hm0 := congrFun hpath.1.2 x
    rw [hm0] at hprev
    exact hprev
  have hstep_k : ts.SimpleStepObs id P 1 := by
    intro p hp _ _ x
    have hm1 := congrFun (hp 0 (by omega)).2 x
    by_cases hx2 : x = 2
    · subst hx2
      by_cases h1 : (1 : Fin 3) ∈ (p 1).1.1.live
      · right
        refine ⟨⟨True, by simp [cancelStateObs, h1]⟩, ?_⟩
        change (cancelStateObs.atom () (.closed 2) (p 1).1.1).getD False
        simp [cancelStateObs, h1]
      · left
        rintro ⟨_, hpar⟩
        rcases hpar with habs | ⟨q, hq, hqlive⟩
        · cases habs
        · simp [cancelIds] at hq
          subst hq
          exact h1 hqlive
    · left
      rintro ⟨hprev, _⟩
      rw [hm1] at hprev
      exact hx2 hprev.1
  exact compiled_kInduction_proves_safety cancelIds cancelStateObs cancelAdmissible cancelDomainSet
    (fun _ h => h) cancelRootBase id hbase cancelConstraints cancelAssertion spec hspec_imp
    (ts.obsCongruence_id P) hbase_k hstep_k

/-- Compiled certified counterexample exercising `compileModel_exactAbstraction`
and `compiled_bmc_certifies_counterexample`: on the compiled `IsPositiveSafety`
`cancelModel`, asserting `atom ()` at root `0` is refuted at `t = 0` by a
1-state self-loop lasso where parent `1` and child `2` are absent. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_cancelModel_certified_lasso_counterexample :
    let m : Properties.Model Unit toyAtom toyDomain (Fin 3) :=
      ⟨cancelAdmissible, cancelStateObs.toPartial, Set.range (fun i => (cancelConstraints i).toConstraint)⟩
    let falseRootAssertion : Properties.Constraint Unit toyAtom toyDomain (Fin 3) :=
      ⟨fun _ _ => {0}, .atom ()⟩
    ∃ τ, τ ∈ cancelDomainSet ∧ m.Counterexample falseRootAssertion τ := by
  classical
  let m : Properties.Model Unit toyAtom toyDomain (Fin 3) :=
    ⟨cancelAdmissible, cancelStateObs.toPartial, Set.range (fun i => (cancelConstraints i).toConstraint)⟩
  let falseRootAssertion : Properties.Constraint Unit toyAtom toyDomain (Fin 3) :=
    ⟨fun _ _ => {0}, .atom ()⟩
  have hbase : ExactBase cancelIds cancelAdmissible cancelDomainSet cancelRootBase id :=
    ⟨⟨fun τ _ ⟨_, hroot⟩ => ⟨ofTrace τ, ⟨hroot 0, fun t => ⟨hroot t, hroot (t + 1)⟩⟩, fun _ => rfl⟩⟩,
      fun β hβ => ⟨rfl, rfl, fun t => by cases t with | zero => exact hβ.1 | succ t => exact (hβ.2 t).2⟩⟩
  have hsafe : ∀ i : Fin 1, CoreFragments.IsPositiveSafety ((cancelConstraints i).body.checkedCore true) :=
    fun i => by fin_cases i; exact ⟨trivial, trivial⟩
  have hp_atom : CoreFragments.IsPastOnly ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) :=
    ⟨trivial, trivial⟩
  let spec : SafetySpec (CheckedAtom toyAtom toyDomain) toyDomain Unit (Fin 3) :=
    .past (fun _ => {0}) ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) hp_atom
  have hspec_only : ∀ τ, τ ∈ cancelDomainSet →
      falseRootAssertion.Holds τ (cancelStateObs.toPartial τ) →
      spec.Holds cancelIds cancelStateObs.checked (ofTrace τ) :=
    fun τ hdom hh => (SafetySpec.ofPast_holds_iff cancelIds cancelStateObs (fun _ => {0}) (.atom ()) hp_atom τ hdom).mpr hh
  let tsModel := compileModelSystem cancelIds cancelStateObs cancelRootBase id cancelConstraints
  let mon := spec.compile cancelIds cancelStateObs.checked
  let ts := tsModel.extendDet (fun p => mon.m0 p.1) (fun p q p' => mon.mStep p.1 q p'.1)
  let P : ((TraceState Unit (Fin 3) × (compileConstraints cancelIds cancelStateObs cancelConstraints).Aux) × mon.Aux) → Prop :=
    fun r => mon.out r.1.1 r.2
  let badState : TraceState Unit (Fin 3) := ⟨{0}, fun _ _ _ => False⟩
  let badAux : (compileConstraints cancelIds cancelStateObs cancelConstraints).Aux := fun
    | (⟨0, _⟩, _) => (PUnit.unit, PUnit.unit)
  let badFull : (TraceState Unit (Fin 3) × (compileConstraints cancelIds cancelStateObs cancelConstraints).Aux) × mon.Aux :=
    ((badState, badAux), mon.m0 badState)
  have hinit_model : tsModel.init (badState, badAux) := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨i, x⟩
      fin_cases i
      exact ⟨trivial, trivial⟩
    · rintro ⟨i, x⟩ ⟨hctx, hlive⟩
      fin_cases i
      have hx2 : x = 2 := hctx
      subst hx2
      simp [badState] at hlive
  have htrans_model : tsModel.trans (badState, badAux) (badState, badAux) := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · rintro ⟨i, x⟩
      fin_cases i
      exact ⟨trivial, trivial⟩
    · rintro ⟨i, x⟩ ⟨hctx, hlive⟩
      fin_cases i
      have hx2 : x = 2 := hctx
      subst hx2
      simp [badState] at hlive
  have hstep_mon : mon.mStep badState (mon.m0 badState) badState = mon.m0 badState := rfl
  have hp : ts.IsInitPath 0 (fun _ => badFull) :=
    ⟨⟨hinit_model, rfl⟩, fun _ hi => by omega⟩
  have hbad : ¬ P badFull := by
    intro hP
    have h0 := hP 0
    rcases h0 with hnot | ⟨⟨prop, hprop⟩, _⟩
    · exact hnot ⟨rfl, rfl⟩
    · simp [cancelStateObs] at hprop
      have h10 : (1 : Fin 3) = 0 := hprop.1
      cases h10
  let lasso : ts.LassoSuffix badFull := {
    len := 0
    loop := 0
    loop_le := le_rfl
    states := fun _ => badFull
    start := rfl
    path := fun _ hi => by omega
    edge := ⟨htrans_model, hstep_mon.symm⟩
  }
  exact compiled_bmc_certifies_counterexample cancelIds cancelStateObs cancelAdmissible cancelDomainSet
    (fun _ h => h) cancelRootBase id hbase cancelConstraints hsafe falseRootAssertion spec hspec_only
    (fun _ => badFull) hp hbad (ts.hasSuffix_of_lassoSuffix lasso)

/-- Multi-step compiled scenario impossibility witness:
root `0` is always live, `cs 0` enforces `initially (live 1)`, `cs 1` enforces
`1 => X (live 2)`, and scenario `sc 0` enforces `2 => X (¬ live 0)`.
The contradiction arises only after 2 transitions: both `init` (`k = 0`) and
1-step initial paths (`k = 1`) are satisfiable, yet `NoInitPath 2` holds and
proves impossibility via `compiled_scenario_impossible`. -/
def stepIds : Identities Unit (Fin 3) where
  root := 0
  directType _ := ()
  parent
    | 0 => none
    | 1 => some 0
    | 2 => some 0

abbrev stepAtom : Nat → Type
  | _ => Fin 3

def stepStateObs : StateLocalPartialObs stepAtom toyDomain Unit (Fin 3) where
  atom i _ s := some (i ∈ s.live)
  domain d _ _ := Empty.elim d

def stepBase : System (TraceState Unit (Fin 3)) where
  init s := (0 : Fin 3) ∈ s.live
  trans s s' := (0 : Fin 3) ∈ s.live ∧ (0 : Fin 3) ∈ s'.live

def stepAdmissible : Set (Trace Unit (Fin 3)) :=
  {τ | τ.identities = stepIds ∧ ∀ t, (0 : Fin 3) ∈ τ.live t}

def stepDomainSet : Set (Trace Unit (Fin 3)) :=
  {τ | τ.identities = stepIds}

def stepCs : Fin 2 → StateLocalConstraint Unit stepAtom toyDomain (Fin 3)
  | 0 => ⟨fun _ => {0}, .initially (.atom 1)⟩
  | 1 => ⟨fun _ => {1}, .next (.atom 2)⟩

def stepSc : Fin 1 → StateLocalConstraint Unit stepAtom toyDomain (Fin 3)
  | 0 => ⟨fun _ => {2}, .next (.not (.atom 0))⟩

-- [utest->req~behavioral-k-induction~1]
theorem compiled_multistep_scenario_impossible :
    let ts := compileModelSystem stepIds stepStateObs stepBase id (Sum.elim stepCs stepSc)
    let m : Properties.Model Unit stepAtom toyDomain (Fin 3) :=
      ⟨stepAdmissible, stepStateObs.toPartial, Set.range (fun i => (stepCs i).toConstraint)⟩
    let scenario : Set (Properties.Constraint Unit stepAtom toyDomain (Fin 3)) :=
      Set.range (fun j => (stepSc j).toConstraint)
    (¬ ts.NoInitPath 0) ∧
    (¬ ts.NoInitPath 1) ∧
    ts.NoInitPath 2 ∧
    ¬ ∃ τ, τ ∈ stepDomainSet ∧ m.Satisfies τ ∧ ∀ c ∈ scenario, c.Holds τ (m.observations τ) := by
  let ts := compileModelSystem stepIds stepStateObs stepBase id (Sum.elim stepCs stepSc)
  have hbase : SoundBase stepAdmissible stepDomainSet stepBase id :=
    ⟨fun τ _ ⟨_, hroot⟩ => ⟨ofTrace τ, ⟨hroot 0, fun t => ⟨hroot t, hroot (t + 1)⟩⟩, fun _ => rfl⟩⟩
  -- Construct an explicit 1-step initial path `s₀ → s₁` witnessing `¬ NoInitPath 0` and `¬ NoInitPath 1`.
  let s0 : TraceState Unit (Fin 3) := ⟨{0, 1}, fun _ _ _ => False⟩
  let s1 : TraceState Unit (Fin 3) := ⟨{0, 2}, fun _ _ _ => False⟩
  let q0 : (compileConstraints stepIds stepStateObs (Sum.elim stepCs stepSc)).Aux := fun
    | (.inl ⟨0, _⟩, _) =>
      (((PUnit.unit, (PUnit.unit, PropBox.mk False)), PUnit.unit),
       ((PUnit.unit, (PUnit.unit, PropBox.mk False)), PUnit.unit))
    | (.inl ⟨1, _⟩, _) =>
      (((PUnit.unit, PUnit.unit), PropBox.mk True),
       ((PUnit.unit, PUnit.unit), PropBox.mk True))
    | (.inr ⟨0, _⟩, _) =>
      (((PUnit.unit, PUnit.unit), PropBox.mk True),
       ((PUnit.unit, PUnit.unit), PropBox.mk False))
  let q1 : (compileConstraints stepIds stepStateObs (Sum.elim stepCs stepSc)).Aux := fun
    | (.inl ⟨0, _⟩, x) =>
      (((PUnit.unit, (PUnit.unit, PropBox.mk (x ∈ s0.live))), PUnit.unit),
       ((PUnit.unit, (PUnit.unit, PropBox.mk (x ∈ s0.live))), PUnit.unit))
    | (.inl ⟨1, _⟩, _) =>
      (((PUnit.unit, PUnit.unit), PropBox.mk True),
       ((PUnit.unit, PUnit.unit), PropBox.mk True))
    | (.inr ⟨0, _⟩, _) =>
      (((PUnit.unit, PUnit.unit), PropBox.mk True),
       ((PUnit.unit, PUnit.unit), PropBox.mk True))
  let path01 : Nat → _ := fun t => if t = 0 then (s0, q0) else (s1, q1)
  have hinit0 : ts.init (s0, q0) := by
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · rintro ⟨i | j, x⟩
      · fin_cases i
        · exact ⟨⟨⟨trivial, trivial, id⟩, trivial⟩, ⟨⟨trivial, trivial, id⟩, trivial⟩⟩
        · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      · fin_cases j
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    · rintro ⟨i | j, x⟩ ⟨hctx, hlive⟩
      · fin_cases i
        · exact ⟨Or.inr ⟨_, rfl⟩, Or.inr (Or.inr rfl)⟩
        · exact ⟨trivial, trivial⟩
      · fin_cases j
        have hx2 : x = 2 := hctx
        subst hx2
        simp [s0] at hlive
  have htrans01 : ts.trans (s0, q0) (s1, q1) := by
    refine ⟨⟨Or.inl rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rintro ⟨i | j, x⟩
      · fin_cases i
        · exact ⟨⟨⟨trivial, trivial, Iff.rfl⟩, trivial⟩, ⟨⟨trivial, trivial, Iff.rfl⟩, trivial⟩⟩
        · refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
          · exact ⟨fun _ => Or.inr ⟨_, rfl⟩, fun _ => trivial⟩
          · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => trivial⟩
      · fin_cases j
        refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
        · exact ⟨fun _ => Or.inr ⟨_, rfl⟩, fun _ => trivial⟩
        · constructor
          · exact False.elim
          · rintro (hnp | hnot0)
            · fin_cases x
              · exact hnp (Or.inl rfl)
              · exact hnp (Or.inr ⟨0, rfl, Or.inl rfl⟩)
              · exact hnp (Or.inr ⟨0, rfl, Or.inl rfl⟩)
            · exact hnot0 (Or.inl rfl)
    · rintro ⟨i | j, x⟩ ⟨hctx, hlive⟩
      · fin_cases i
        · have hx0 : x = 0 := hctx
          subst hx0
          exact ⟨Or.inl (fun h => h.2 (Or.inl rfl)), Or.inl (fun h => h.2 (Or.inl rfl))⟩
        · exact ⟨trivial, trivial⟩
      · fin_cases j
        exact ⟨trivial, trivial⟩
  have hpath1 : ts.IsInitPath 1 path01 := by
    refine ⟨hinit0, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact htrans01
  have hnot0 : ¬ ts.NoInitPath 0 := fun hno => hno path01 ⟨hinit0, fun _ hi => by omega⟩
  have hnot1 : ¬ ts.NoInitPath 1 := fun hno => hno path01 hpath1
  -- Now prove `NoInitPath 2`: every 2-step initial path hits a contradiction at `t = 2`.
  have hno2 : ts.NoInitPath 2 := by
    intro p hp
    have hinit := hp.1
    have htr01 := hp.2 0 (by omega)
    have htr12 := hp.2 1 (by omega)
    have hroot0 : (0 : Fin 3) ∈ (p 0).1.live := hinit.1
    have hroot1 : (0 : Fin 3) ∈ (p 1).1.live := htr01.1.2
    have hroot2 : (0 : Fin 3) ∈ (p 2).1.live := htr12.1.2
    -- At `t = 0`: `stepCs 0` (`initially (atom 1)`) forces `1 ∈ live 0`.
    have hout_cs0 := hinit.2.2 (Sum.inl 0, 0) ⟨rfl, hroot0⟩
    have hprev_cs0 : ¬ ((p 0).2 (Sum.inl 0, 0)).2.1.2.2.val := (hinit.2.1 (Sum.inl 0, 0)).2.1.2.2
    have hlive1_0 : (1 : Fin 3) ∈ (p 0).1.live := by
      rcases hout_cs0.2 with hnot_starts | hv
      · exact (hnot_starts ⟨hroot0, hprev_cs0⟩).elim
      · exact hv
    -- At `t = 0 → 1`: `stepCs 1` (`next (atom 2)`) at live `1` forces `2 ∈ live 1`.
    have hout_cs1 := hinit.2.2 (Sum.inl 1, 1) ⟨rfl, hlive1_0⟩
    have hnext_cs1 := (htr01.2.1 (Sum.inl 1, 1)).2.2.mp hout_cs1.2
    have hpar1_1 : stateParentPresent stepIds 1 (p 1).1 := Or.inr ⟨0, rfl, hroot1⟩
    have hlive2_1 : (2 : Fin 3) ∈ (p 1).1.live :=
      hnext_cs1.resolve_left (not_not.mpr hpar1_1)
    -- At `t = 1 → 2`: `stepSc 0` (`next (¬ atom 0)`) at live `2` forces `0 ∉ live 2`.
    have hout_sc0 := htr01.2.2 (Sum.inr 0, 2) ⟨rfl, hlive2_1⟩
    have hnext_sc0 := (htr12.2.1 (Sum.inr 0, 2)).2.2.mp hout_sc0.2
    have hpar2_2 : stateParentPresent stepIds 2 (p 2).1 := Or.inr ⟨0, rfl, hroot2⟩
    have hnot_root2 : (0 : Fin 3) ∉ (p 2).1.live :=
      hnext_sc0.resolve_left (not_not.mpr hpar2_2)
    exact hnot_root2 hroot2
  exact ⟨hnot0, hnot1, hno2,
    compiled_scenario_impossible stepIds stepStateObs stepAdmissible stepDomainSet
      (fun _ h => h) stepBase id hbase stepCs stepSc hno2⟩

/-- Infinite-state boundary for `NoInitPath` completeness: on `countdownTS`
(`x' = x - 1` over `Nat`), NO infinite run exists, yet EVERY finite horizon `k`
admits an initial path `k, k - 1, …, 0`. Thus `finite_noRun_iff_noInitPath`
genuinely requires `[Fintype S]`. -/
def countdownTS : System Nat where
  init _ := True
  trans x x' := x = x' + 1

-- [utest->req~behavioral-k-induction~1]
theorem countdown_no_run_yet_all_prefixes :
    (∀ σ, ¬ countdownTS.IsRun σ) ∧ (∀ k, ¬ countdownTS.NoInitPath k) := by
  constructor
  · intro σ hσ
    have hdec : ∀ t, σ 0 = σ t + t := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        have hstep : σ t = σ (t + 1) + 1 := hσ.2 t
        omega
    have := hdec (σ 0 + 1)
    omega
  · intro k hno
    refine hno (fun t => k - t) ⟨trivial, fun i hi => ?_⟩
    change k - i = k - (i + 1) + 1
    omega

/-! ## 8. Generalized Büchi `l2s` proof soundness and fair-lasso certification -/

/-- Three-state system (`0 = ok`, `1 = goal`, `2 = absorbing trap`):
`0 → 1 | 2`, `1 → 0`, `2 → 2`. Under Büchi fairness `GF (s = 1)`, `s = 2` is
unreachable on fair runs even though unfair runs `0 → 2 → 2 → …` exist. -/
def buchiTrapTS : System (Fin 3) where
  init s := s = 0
  trans s s' :=
    (s = 0 ∧ (s' = 1 ∨ s' = 2)) ∨
    (s = 1 ∧ s' = 0) ∨
    (s = 2 ∧ s' = 2)

def buchiFair : Fin 1 → Fin 3 → Prop
  | _, s => s = 1

def buchiViol (s : Fin 3) : Prop := s = 2

-- [utest->req~behavioral-k-induction~1]
/-- Finite-state generalized Büchi `l2s` proof: `¬ l2sBad` is reach-invariant on
`buchiTrapTS.l2sSystem`, so `finite_l2sSystem_proves_fair_safety` proves that no
fair run ever visits the trap state `2`. -/
theorem buchiTrap_l2s_proves_fair_safety :
    ∀ σ, buchiTrapTS.IsFairRun buchiFair σ → ∀ t, σ t ≠ 2 := by
  have hinv : (buchiTrapTS.l2sSystem id buchiFair buchiViol).ReachInvariant
      (fun st => ¬ System.l2sBad id st) := by
    rintro st ⟨n, q, hq, rfl⟩
    -- Inductive invariant along `0 .. n`: once `seenViol = true`, `cur = 2`,
    -- and if `savedObs = some 2` then `seenFair 0 = false`.
    have hloop : ∀ k, k ≤ n →
        ((q k).seenViol = true → (q k).cur = 2) ∧
        ((q k).saved = true → (q k).savedObs = some 2 → (q k).cur = 2 ∧ (q k).seenFair 0 = false) := by
      intro k
      induction k with
      | zero =>
        intro _
        constructor
        · intro hv; rw [hq.1.2.2.2.1] at hv; cases hv
        · intro hs; rw [hq.1.2.1] at hs; cases hs
      | succ k ih =>
        intro hle
        obtain ⟨ihv, ihs⟩ := ih (by omega)
        have hstep := hq.2 k (by omega)
        have htrap : (q k).cur = 2 → (q (k + 1)).cur = 2 := by
          intro h2
          rcases hstep.1 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2'⟩
          · rw [h2] at h0; cases h0
          · rw [h2] at h1; cases h1
          · exact h2'
        constructor
        · intro hv'
          rcases hstep.2.2.1.mp hv' with hv | hcur2
          · exact htrap (ihv hv)
          · exact htrap hcur2
        · intro hs' hobs'
          by_cases hsk : (q k).saved = true
          · have hhold := hstep.2.2.2.2.2 hsk
            have hobs_k : (q k).savedObs = some 2 := hhold.1.symm.trans hobs'
            obtain ⟨hcur2, hfair0⟩ := ihs hsk hobs_k
            refine ⟨htrap hcur2, ?_⟩
            cases hf : (q (k + 1)).seenFair 0
            · rfl
            · rcases (hhold.2 0).mp hf with hf_prev | hf_cur
              · rw [hfair0] at hf_prev; cases hf_prev
              · change (q k).cur = 1 at hf_cur
                rw [hcur2] at hf_cur; cases hf_cur
          · have hsf : (q k).saved = false := by
              cases h : (q k).saved
              · rfl
              · exact (hsk h).elim
            have hsnap := hstep.2.2.2.2.1 hsf hs'
            have hcur2 : (q k).cur = 2 := Option.some.inj (hsnap.1.symm.trans hobs')
            refine ⟨htrap hcur2, ?_⟩
            cases hf : (q (k + 1)).seenFair 0
            · rfl
            · have h1 : (q k).cur = 1 := (hsnap.2 0).mp hf
              rw [hcur2] at h1; cases h1
    intro hbad
    obtain ⟨hv_imp, hs_imp⟩ := hloop n le_rfl
    have hcur2 : (q n).cur = 2 := hv_imp hbad.2.2.1
    have hobs2 : (q n).savedObs = some 2 := by simpa [hcur2] using hbad.2.1
    have hfair_false : (q n).seenFair 0 = false := (hs_imp hbad.1 hobs2).2
    have hfair_true : (q n).seenFair 0 = true := hbad.2.2.2 0
    rw [hfair_false] at hfair_true
    cases hfair_true
  exact buchiTrapTS.finite_l2sSystem_proves_fair_safety hinv

/-- Variant of `buchiTrapTS` with an infinite unobservable dead-slot integer component
(`Fin 3 × Int`) and a return edge `2 → 1`: demonstrates that fair-lasso certification
(`l2sSystem_bad_certifies_fair_counterexample`) works even on an INFINITE state space
via `FairObsCongruence`. -/
def buchiReturnInfTS : System (Fin 3 × Int) where
  init p := p.1 = 0 ∧ p.2 = 0
  trans p q :=
    (p.1 = 0 ∧ (q.1 = 1 ∨ q.1 = 2)) ∨
    (p.1 = 1 ∧ q.1 = 0) ∨
    (p.1 = 2 ∧ q.1 = 1)

def buchiReturnObs (p : Fin 3 × Int) : Fin 3 := p.1

-- [utest->req~behavioral-k-induction~1]
theorem buchiReturnInf_l2s_certifies_fair_counterexample :
    ∃ σ, buchiReturnInfTS.IsFairRun (fun (_ : Fin 1) p => p.1 = 1) σ ∧ ∃ t, (σ t).1 = 2 := by
  let fair : Fin 1 → Fin 3 × Int → Prop := fun _ p => p.1 = 1
  let viol : Fin 3 × Int → Prop := fun p => p.1 = 2
  have hcong : buchiReturnInfTS.FairObsCongruence buchiReturnObs fair viol := by
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ p₂ q heq
      change p₁.1 = p₂.1 at heq
      simp [buchiReturnInfTS, heq]
    · intro p₁ p₂ heq
      change p₁.1 = p₂.1 at heq
      simp [viol, heq]
    · intro _ p₁ p₂ heq
      change p₁.1 = p₂.1 at heq
      simp [fair, heq]
  -- Explicit 3-step `l2sSystem` path `(0,0) → (2,1) → (1,2) → (0,3)` snapping at `t = 0`:
  -- closes observationally `obs (0,3) = 0 = obs (0,0)` despite distinct unobservable `Int` payloads.
  let q : Nat → System.L2SState (Fin 3 × Int) (Fin 3) 1
    | 0 => ⟨(0, 0), false, none, false, fun _ => false⟩
    | 1 => ⟨(2, 1), true, some 0, false, fun _ => false⟩
    | 2 => ⟨(1, 2), true, some 0, true, fun _ => false⟩
    | _ + 3 => ⟨(0, 3), true, some 0, true, fun _ => true⟩
  have hpath : (buchiReturnInfTS.l2sSystem buchiReturnObs fair viol).IsInitPath 3 q := by
    refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩, fun i hi => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · refine ⟨Or.inl ⟨rfl, Or.inr rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · simp [q, viol]
      · intro h; cases h
      · intro _ _; exact ⟨rfl, fun _ => by simp [q, fair]⟩
      · intro h; cases h
    · refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp [q, viol]
      · intro h; cases h
      · intro h _; cases h
      · intro _; exact ⟨rfl, fun _ => by simp [q, fair]⟩
    · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp [q, viol]
      · intro h; cases h
      · intro h _; cases h
      · intro _; exact ⟨rfl, fun _ => by simp [q, fair]⟩
  have hbad : System.l2sBad buchiReturnObs (q 3) :=
    ⟨rfl, rfl, rfl, fun _ => rfl⟩
  exact buchiReturnInfTS.l2sSystem_bad_certifies_fair_counterexample hcong ⟨3, q, hpath, rfl⟩ hbad

/-! ## 9. Captured-`previous` history extension and observational congruence -/

/-- History-dependent transition relation over `Fin 4`: `initially x = 3`, and
`if x = 0 then (if previous (x = 3) then X (x = 1) else X (x = 2))
 else X (x = if x = 3 || x = 1 then 0 else 2)`. -/
def prevReproR : Option (Fin 4) → Fin 4 → Fin 4 → Prop
  | prev, 0, next => if prev = some 3 then next = 1 else next = 2
  | _, 1, next => next = 0
  | _, 2, next => next = 2
  | _, 3, next => next = 0

def prevReproTS : System (System.PrevState (Fin 4) (Fin 4)) :=
  System.prevHistorySystem id (fun x => x = 3) prevReproR

-- [utest->req~behavioral-k-induction~1]
/-- Dropping predecessor history from the observable state (`fun st => st.cur`) breaks
`ObsCongruence` on `prevReproTS` (allowing unsound simple-path pruning at `k = 3`). -/
theorem prevRepro_curOnly_fails_obsCongruence :
    ¬ prevReproTS.ObsCongruence (fun st => st.cur ≠ 2) (fun st => st.cur) := by
  intro hcong
  have hiff := hcong.trans ⟨some 3, 0⟩ ⟨some 1, 0⟩ ⟨some 0, 1⟩ rfl
  have hl : prevReproTS.trans ⟨some 3, 0⟩ ⟨some 0, 1⟩ := ⟨rfl, by simp [prevReproR]⟩
  have hr := hiff.mp hl
  simp [prevReproTS, System.prevHistorySystem, prevReproR] at hr

/-- Recording `(hasPrev, prevObs)` via `prevObs id` restores `ObsCongruence` on `prevReproTS`. -/
theorem prevRepro_prevObs_obsCongruence :
    prevReproTS.ObsCongruence (fun st => st.cur ≠ 2) (System.prevObs id) :=
  System.prevHistorySystem_obsCongruence
    (fun _ c₁ c₂ _ hc => by
      change c₁ = c₂ at hc
      subst hc; exact Iff.rfl)
    (fun st₁ st₂ heq => by
      change (st₁.prev, st₁.cur) = (st₂.prev, st₂.cur) at heq
      have hc : st₁.cur = st₂.cur := (Prod.mk.inj heq).2
      rw [hc])

/-- The concrete infinite trace `3 → 0 → 1 → 0 → 2 → 2 → …` is a valid run of
`prevReproTS` reaching `cur = 2` at `t = 4`. -/
theorem prevRepro_valid_run_reaches_2 :
    ∃ ρ, prevReproTS.IsRun ρ ∧ (ρ 4).cur = 2 := by
  let τ : Nat → Fin 4
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 0
    | _ + 4 => 2
  refine ⟨fun t => ⟨System.tracePrevObs id τ t, τ t⟩,
    (System.prevHistorySystem_isRun_iff).mp ⟨rfl, fun t => ?_⟩, rfl⟩
  rcases t with _ | _ | _ | _ | t <;> simp [τ, System.tracePrevObs, prevReproR]

/-- Strictly decreasing `x ∈ {0, 1}` under `!(previous (x <= now))`: `NoInitPath 2`
proves no infinite run exists, and `prevObs` blocks constant single-state loops
via `prevHistorySystem_lasso_loop_ge_one`. -/
def prevDecreaseR (prev : Option (Fin 2)) (cur next : Fin 2) : Prop :=
  (match prev with | none => True | some p => cur < p) ∧ next < cur

def prevDecreaseTS : System (System.PrevState (Fin 2) (Fin 2)) :=
  System.prevHistorySystem id (fun _ => True) prevDecreaseR

-- [utest->req~behavioral-k-induction~1]
theorem prevDecrease_noInitPath2_and_no_lasso :
    prevDecreaseTS.NoInitPath 2 ∧
    (∀ σ, ¬ prevDecreaseTS.IsRun σ) ∧
    ¬ ∃ (loop cycleLen : Nat) (p : Nat → System.PrevState (Fin 2) (Fin 2)),
        prevDecreaseTS.IsInitPath (loop + cycleLen + 1) p ∧
        System.prevObs id (p (loop + cycleLen + 1)) = System.prevObs id (p loop) := by
  have hno2 : prevDecreaseTS.NoInitPath 2 := by
    intro p hp
    have h01 : (p 1).cur < (p 0).cur := (hp.2 0 (by omega)).2.2
    have h12 : (p 2).cur < (p 1).cur := (hp.2 1 (by omega)).2.2
    omega
  refine ⟨hno2, prevDecreaseTS.noRun_of_noInitPath hno2, ?_⟩
  rintro ⟨loop, cycleLen, p, hpath, hclose⟩
  obtain ⟨hge1, _⟩ := System.prevHistorySystem_lasso_loop_ge_one hpath hclose
  exact hno2 p ⟨hpath.1, fun i hi => hpath.2 i (by omega)⟩

/-! ## 10. Captured-`next` registered 1-step edge latch and loop-boundary consistency -/

/-- Constant `x = 0` system extended with an inner captured-`next` latch `edge s s' := s' = s`
(`let old = x.dref in X (x = old)`) under an outer `X` latch (`w = true ↔ v' = true`). -/
def constZeroTS : System Int where
  init x := x = 0
  trans x x' := x = 0 ∧ x' = 0

def constZeroNestedTS : System ((Int × Bool) × Bool) :=
  (constZeroTS.edgeLatchSystem (fun x x' => x' = x)).edgeLatchSystem (fun _ q => q.2 = true)

-- [utest->req~behavioral-k-induction~1]
/-- With registered 1-step edge latches (`edgeLatchObs`), no closed lasso of
`constZeroNestedTS` can set the outer `X` latch `w = false` across the loop cycle
(preventing a false counterexample to `F (X (let old = x.dref in X (x = old)))`). -/
theorem capturedNext_registered_prevents_bogus_lasso :
    (∀ σ, constZeroNestedTS.IsRun σ → ∀ t, (σ t).2 = true) ∧
    ¬ ∃ (loop cycleLen : Nat) (p : Nat → (Int × Bool) × Bool),
        constZeroNestedTS.IsInitPath (loop + cycleLen + 1) p ∧
        System.edgeLatchObs (System.edgeLatchObs id) (p (loop + cycleLen + 1)) =
          System.edgeLatchObs (System.edgeLatchObs id) (p loop) ∧
        (p (loop + cycleLen)).2 = false := by
  constructor
  · intro σ hσ t
    have hstep0 := hσ.2 t
    have hstep1 := hσ.2 (t + 1)
    have hx1 : (σ (t + 1)).1.1 = 0 := hstep0.1.1.2
    have hx2 : (σ (t + 2)).1.1 = 0 := hstep1.1.1.2
    have hv1 : (σ (t + 1)).1.2 = true := hstep1.1.2.mpr (hx2.trans hx1.symm)
    exact hstep0.2.mpr hv1
  · rintro ⟨loop, cycleLen, p, hpath, hclose, hfalse⟩
    have hbd := constZeroTS.edgeLatchSystem_nestedNext_lasso_boundary (obs := id) hpath hclose
    have hstep_loop := hpath.2 loop (by omega)
    have hxeq : (p (loop + 1)).1.1 = (p loop).1.1 :=
      hstep_loop.1.1.2.trans hstep_loop.1.1.1.symm
    have htrue : (p (loop + cycleLen)).2 = true := hbd.mpr hxeq
    rw [hfalse] at htrue
    cases htrue

/-- Contrast: omitting the inner captured-`next` latch from loop-closure equality
(leaving the terminal boundary value unconstrained) admits a bogus single-state
loop `p 0 = ((0, true), false) → p 1 = ((0, false), false)` closing on the base
state `0 = 0` and outer latch `false = false`. -/
theorem capturedNext_unregistered_admits_bogus_loop :
    ∃ p : Nat → (Int × Bool) × Bool,
      constZeroNestedTS.IsInitPath 1 p ∧
      (p 1).1.1 = (p 0).1.1 ∧
      (p 1).2 = (p 0).2 ∧
      (p 0).2 = false := by
  let p : Nat → (Int × Bool) × Bool := fun t =>
    if t = 0 then ((0, true), false) else ((0, false), false)
  refine ⟨p, ⟨rfl, fun i hi => ?_⟩, rfl, rfl, rfl⟩
  have hi0 : i = 0 := by omega
  subst hi0
  refine ⟨⟨⟨rfl, rfl⟩, by simp [p]⟩, by simp [p]⟩

/-- Concrete end-to-end `Properties.Model.Asserts` witness over `scopedBehavioralModel`
using `behavioralSystem` (no manual `SoundBase`/`ExactBase` hypothesis): on the
`PrimitiveExpressionExamples` structural model with unbounded primitive `Int` scopes,
root presence (`G (atom ())` when root is live) is proved directly as `Model.Asserts`. -/
-- [utest->req~behavioral-k-induction~1]
theorem compiled_behavioral_primitive_root_asserts :
    let scopes := userScopes PrimitiveExpressionExamples.model.toEffectiveCore (fun _ => 2)
    let obs : StateLocalPartialObs toyAtom toyDomain (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨fun _ _ s => by classical exact if PrimitiveExpressionExamples.pool.root ∈ s.live then some True else none,
       fun d _ _ => Empty.elim d⟩
    let cs : Empty → StateLocalConstraint (Fin 3) toyAtom toyDomain PrimitiveExpressionExamples.Object := Empty.elim
    let a : Properties.Constraint (Fin 3) toyAtom toyDomain PrimitiveExpressionExamples.Object :=
      ⟨fun _ _ => {PrimitiveExpressionExamples.pool.root}, .always (.atom ())⟩
    (scopedBehavioralModel PrimitiveExpressionExamples.model PrimitiveExpressionExamples.pool
      (fun _ => ∅) scopes obs cs).Asserts a := by
  classical
  let scopes := userScopes PrimitiveExpressionExamples.model.toEffectiveCore (fun _ => 2)
  let obs : StateLocalPartialObs toyAtom toyDomain (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨fun _ _ s => if PrimitiveExpressionExamples.pool.root ∈ s.live then some True else none,
     fun d _ _ => Empty.elim d⟩
  let cs : Empty → StateLocalConstraint (Fin 3) toyAtom toyDomain PrimitiveExpressionExamples.Object := Empty.elim
  let a : Properties.Constraint (Fin 3) toyAtom toyDomain PrimitiveExpressionExamples.Object :=
    ⟨fun _ _ => {PrimitiveExpressionExamples.pool.root}, .always (.atom ())⟩
  have hp_atom : CoreFragments.IsPastOnly ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) :=
    ⟨trivial, trivial⟩
  let spec : SafetySpec (CheckedAtom toyAtom toyDomain) toyDomain (Fin 3) PrimitiveExpressionExamples.Object :=
    .lifetimeAlways (fun _ => {PrimitiveExpressionExamples.pool.root})
      ((Formula.atom () : Formula toyAtom toyDomain 0).checkedCore true) hp_atom
  have hspec_imp : ∀ τ, τ.identities = PrimitiveExpressionExamples.pool →
      spec.Holds PrimitiveExpressionExamples.pool obs.checked (ofTrace τ) →
      a.Holds τ (obs.toPartial τ) :=
    fun τ hids hs => (SafetySpec.ofAlways_holds_iff PrimitiveExpressionExamples.pool obs
      (fun _ => {PrimitiveExpressionExamples.pool.root}) (.atom ()) hp_atom τ hids).mp hs
  let base := behavioralSystem PrimitiveExpressionExamples.model PrimitiveExpressionExamples.pool (fun _ => ∅) scopes
  let tsModel := compileModelSystem PrimitiveExpressionExamples.pool obs base BehavioralState.state cs
  let mon := spec.compile PrimitiveExpressionExamples.pool obs.checked
  let ts := tsModel.extendDet (fun p => mon.m0 p.1.state) (fun p q p' => mon.mStep p.1.state q p'.1.state)
  let P : ((BehavioralState (Fin 3) PrimitiveExpressionExamples.Object ×
      (compileConstraints PrimitiveExpressionExamples.pool obs cs).Aux) × mon.Aux) → Prop :=
    fun r => mon.out r.1.1.state r.2
  have hmon_of_root : ∀ s q, PrimitiveExpressionExamples.pool.root ∈ s.live → mon.out s q := by
    intro s q hroot x
    right
    refine ⟨⟨True, by simp [obs, hroot]⟩, ?_⟩
    change (obs.atom () (.closed x) s).getD False
    simp [obs, hroot]
  have hbase_k : ts.BaseHolds P 1 := by
    intro p k hk hpath
    have hk0 : k = 0 := by omega
    subst hk0
    exact hmon_of_root (p 0).1.1.state (p 0).2 hpath.1.1.1.2.2.1.1
  have hstep_k : ts.SimpleStepObs id P 1 := by
    intro p hp _ _
    exact hmon_of_root (p 1).1.1.state (p 1).2 (hp 0 (by omega)).1.1.2.1.1
  exact compiled_behavioral_kInduction_asserts PrimitiveExpressionExamples.model
    PrimitiveExpressionExamples.pool (fun _ => ∅) scopes obs cs a spec hspec_imp
    (ts.obsCongruence_id P) hbase_k hstep_k

/-! ## 11. Let-captured 1-step guarded safety assertions (`SafetySpec.ofOneStep`) -/

section OneStepGuardedSafetyExamples

open DPGraph.Predicates

/-- Object carrier for the compiled ADS deceleration model (`#433`):
- `Sum.inl 0`: synthetic root `Root`
- `Sum.inl 1`: `Ego` (`1..1` under `Root`)
- `Sum.inl 2`: `speed` (`1..1` under `Ego`, bag reference to `Int`)
- `Sum.inl 3`: `mrmActive` (`0..1` under `Ego`, dedicated MRM flag)
- `Sum.inl 4`: `braking` (`0..1` under `Ego`, dedicated braking actuator flag)
- `Sum.inl 5`: `subsystem` (`0..1` under `Root`, dedicated parent for T2 lifetime tests)
- `Sum.inl 6`: `subtask` (`0..1` under `subsystem`, dedicated child for T2 lifetime tests)
- `Sum.inr z`: unbounded mathematical integers `z : Int`. -/
abbrev AdsObject := Fin 7 ⊕ Int

/-- Resolved `Structural.Core 8` ADS model with separate `mrmActive`, `braking`,
and T2 `subsystem`/`subtask` declarations, plus unbounded primitive `Int`. -/
def adsModel : Structural.Core 8 where
  family := {
    root := 0
    parent := fun d => match d with
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some 0
      | ⟨2, _⟩ => some 1
      | ⟨3, _⟩ => some 1
      | ⟨4, _⟩ => some 1
      | ⟨5, _⟩ => some 0
      | ⟨6, _⟩ => some 5
      | ⟨7, _⟩ => some 0
    reference := fun d => if d = 2 then .bag 7 else .basic
    super := fun _ => none
    origin := fun d =>
      if d = 0 then .syntheticRoot
      else if d = 7 then .primitive .int
      else .user
    isAbstract := fun _ => false
    name := fun _ => ""
    multiplicity := fun d => match d with
      | ⟨1, _⟩ | ⟨2, _⟩ => ⟨1, .finite 1⟩
      | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => ⟨0, .finite 1⟩
      | ⟨0, _⟩ | ⟨7, _⟩ => unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false

def adsPool : Identities (Fin 8) AdsObject where
  root := Sum.inl 0
  directType := fun x => match x with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr _ => 7
  parent := fun x => match x with
    | Sum.inl ⟨0, _⟩ => none
    | Sum.inl ⟨1, _⟩ => some (Sum.inl 0)
    | Sum.inl ⟨2, _⟩ => some (Sum.inl 1)
    | Sum.inl ⟨3, _⟩ => some (Sum.inl 1)
    | Sum.inl ⟨4, _⟩ => some (Sum.inl 1)
    | Sum.inl ⟨5, _⟩ => some (Sum.inl 0)
    | Sum.inl ⟨6, _⟩ => some (Sum.inl 5)
    | Sum.inr _ => some (Sum.inl 0)

def adsIntegers : Constraints.IntegerRealization AdsObject where
  encode := ⟨Sum.inr, Sum.inr_injective⟩
  decode := fun x => match x with | Sum.inr z => z | Sum.inl _ => 0
  decode_encode _ := rfl

/-- Real Clafer primitive partial observation (`StateLocalPartialObs.primitives`,
proved identical to `PartialObservation.primitives` via `primitives_toPartial`). -/
noncomputable def adsObs :
    StateLocalPartialObs (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) (Fin 8) AdsObject :=
  StateLocalPartialObs.primitives adsModel adsPool adsIntegers

/-- Primitive-unbounded T1 scopes: non-primitive declarations bounded to `1`,
and primitive `Int` (`7`) automatically left unbounded (`none`). -/
def adsScopes : Fin 8 → Option Nat :=
  userScopes adsModel.toEffectiveCore (fun _ => 1)

def adsEgoCtx : TraceState (Fin 8) AdsObject → Set AdsObject := fun _ => {Sum.inl 1}

/-- Navigation expressions in context `this = Ego` (`Sum.inl 1`). -/
def adsEgoSpeedExpr {n : Nat} : SetExpr (Fin 8) n := .step (.deref 2) (.thisStep (.child 2))
def adsMrmExpr {n : Nat} : SetExpr (Fin 8) n := .thisStep (.child 3)
def adsBrakingExpr {n : Nat} : SetExpr (Fin 8) n := .thisStep (.child 4)

/-- Real `PrimitiveExpression.Atom` version of the ADS TOR/deceleration assertion (`#433`),
using strict singleton extraction (`IntegerExpr.extract`):
`let s = this.speed.dref in ((this.mrmActive && 0 < extract s) => X (extract this.speed.dref < extract s))`. -/
def adsDecelAssertion : Formula (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) 0 :=
  .letSet (.set adsEgoSpeedExpr)
    (.implies
      (.and (.atom (.inhabited (.set adsMrmExpr)))
        (.atom (.less (.literal 0) (.extract (.set (.var 0))))))
      (.next (.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 0)))))))

theorem adsDecelAssertion_isOneStep : SafetyDuality.IsOneStep adsDecelAssertion := by
  simp [adsDecelAssertion, SafetyDuality.IsOneStep, SafetyDuality.IsStateLocal]

/-- Computable `Bool` checker witnesses (`SafetyDuality.isOneStep`): accepts
`adsDecelAssertion` and rejects non-1-step temporal formulas (`always`). -/
theorem adsDecelAssertion_bool_checker :
    SafetyDuality.isOneStep adsDecelAssertion = true ∧
    SafetyDuality.isOneStep (Formula.always adsDecelAssertion) = false :=
  ⟨(SafetyDuality.isOneStep_iff _).mpr adsDecelAssertion_isOneStep,
   Bool.eq_false_iff.mpr fun h => (SafetyDuality.isOneStep_iff _).mp h⟩

/-- Two independent model constraints (neither states `mrmActive && s > 0 => X (speed < s)` directly):
- `0` (policy): `this.mrmActive => this.braking`
- `1` (actuator dynamics): `let s = this.speed.dref in (this.braking => X (extract this.speed.dref = extract s - 1))`. -/
def adsConstraints : Fin 2 → StateLocalConstraint (Fin 8) (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) AdsObject
  | 0 => ⟨adsEgoCtx,
      .implies (.atom (.inhabited (.set adsMrmExpr))) (.atom (.inhabited (.set adsBrakingExpr)))⟩
  | 1 => ⟨adsEgoCtx,
      .letSet (.set adsEgoSpeedExpr)
        (.implies (.atom (.inhabited (.set adsBrakingExpr)))
          (.next (.atom (.integerEqual
            (.extract (.set adsEgoSpeedExpr))
            (.binary .subtract (.extract (.set (.var 0))) (.literal 1))))))⟩

private theorem ads_ancestor_iff (a b : Fin 8) :
    adsModel.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ edge _ => cases edge
  · rintro rfl; exact .refl

private theorem ads_owner_two_iff (o : Fin 8) :
    InheritedReference.Owner adsModel.family 2 o ↔ o = 2 := by
  constructor
  · intro h
    cases h with
    | declared _ => rfl
    | inherited _ hsup _ => cases hsup
  · rintro rfl
    exact .declared (by simp [adsModel])

private theorem ads_directType_eq_inl (x : AdsObject) (i : Fin 7) :
    adsPool.directType x = ⟨i.val, by omega⟩ ↔ x = Sum.inl i := by
  cases x with
  | inl j =>
    constructor
    · intro h
      have hv : j.val = i.val := congrArg (@Fin.val 8) h
      exact congrArg Sum.inl (Fin.ext hv)
    · intro h
      cases h
      rfl
  | inr z =>
    constructor
    · intro h
      have hv : (7 : Nat) = i.val := congrArg Fin.val h
      omega
    · intro h; cases h

private theorem ads_directType_eq_seven (x : AdsObject) :
    adsPool.directType x = 7 ↔ ∃ z : Int, x = Sum.inr z := by
  cases x with
  | inl j =>
    constructor
    · intro h
      have hv : j.val = 7 := congrArg Fin.val h
      omega
    · rintro ⟨_, h⟩; cases h
  | inr z => exact ⟨fun _ => ⟨z, rfl⟩, fun _ => rfl⟩

private theorem ads_eval_mrm (s : TraceState (Fin 8) AdsObject) (hego : Sum.inl 1 ∈ s.live)
    {n : Nat} (ρ : Environment AdsObject n) (hthis : ρ.this = Sum.inl 1) :
    (adsMrmExpr.eval adsModel.toEffectiveCore
      (Structural.observed adsModel (toTrace adsPool (fun _ => s))) ρ 0).Nonempty ↔
      Sum.inl 3 ∈ s.live := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, hrel⟩ := hx
    have hp1 : p = Sum.inl 1 := hthis ▸ Set.mem_singleton_iff.mp hp
    subst hp1
    have htype : adsPool.directType x = 3 := (ads_ancestor_iff _ _).mp hrel.2.1
    have hx3 : x = Sum.inl 3 := (ads_directType_eq_inl x 3).mp htype
    subst hx3
    exact hrel.1.2.1
  · intro h3
    refine ⟨Sum.inl 3, Sum.inl 1, Set.mem_singleton_iff.mpr hthis.symm, ?_⟩
    refine ⟨⟨hego, h3, rfl⟩, .refl, by decide⟩

private theorem ads_eval_braking (s : TraceState (Fin 8) AdsObject) (hego : Sum.inl 1 ∈ s.live)
    {n : Nat} (ρ : Environment AdsObject n) (hthis : ρ.this = Sum.inl 1) :
    (adsBrakingExpr.eval adsModel.toEffectiveCore
      (Structural.observed adsModel (toTrace adsPool (fun _ => s))) ρ 0).Nonempty ↔
      Sum.inl 4 ∈ s.live := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp, hrel⟩ := hx
    have hp1 : p = Sum.inl 1 := hthis ▸ Set.mem_singleton_iff.mp hp
    subst hp1
    have htype : adsPool.directType x = 4 := (ads_ancestor_iff _ _).mp hrel.2.1
    have hx4 : x = Sum.inl 4 := (ads_directType_eq_inl x 4).mp htype
    subst hx4
    exact hrel.1.2.1
  · intro h4
    refine ⟨Sum.inl 4, Sum.inl 1, Set.mem_singleton_iff.mpr hthis.symm, ?_⟩
    refine ⟨⟨hego, h4, rfl⟩, .refl, by decide⟩

private theorem ads_eval_speed (s : TraceState (Fin 8) AdsObject)
    {n : Nat} (ρ : Environment AdsObject n) (hthis : ρ.this = Sum.inl 1) :
    adsEgoSpeedExpr.eval adsModel.toEffectiveCore
      (Structural.observed adsModel (toTrace adsPool (fun _ => s))) ρ 0 =
    {y | Sum.inl 1 ∈ s.live ∧ Sum.inl 2 ∈ s.live ∧ y ∈ s.live ∧ s.deref 2 (Sum.inl 2) y} := by
  ext y
  constructor
  · rintro ⟨x, ⟨p, hp, hchild⟩, hx_live, hy_live, hobs_deref⟩
    have hp1 : p = Sum.inl 1 := hthis ▸ Set.mem_singleton_iff.mp hp
    subst hp1
    have hx2 : x = Sum.inl 2 := (ads_directType_eq_inl x 2).mp ((ads_ancestor_iff _ _).mp hchild.2.1)
    subst hx2
    obtain ⟨o, hown, _, hlink⟩ := hobs_deref
    have ho2 : o = 2 := (ads_owner_two_iff o).mp hown
    subst ho2
    exact ⟨hchild.1.1, hx_live, hy_live, hlink⟩
  · rintro ⟨h1, h2, hy, hlink⟩
    refine ⟨Sum.inl 2, ⟨Sum.inl 1, Set.mem_singleton_iff.mpr hthis.symm, ⟨⟨h1, h2, rfl⟩, .refl, by decide⟩⟩,
      h2, hy, ⟨2, .declared (by simp [adsModel]), ⟨h2, .refl⟩, hlink⟩⟩

/-- From `StructuralStateOk adsModel adsPool s`, mandatory `1..1` multiplicity and
reference typing guarantee `Ego` and `speed` are live and `speed.dref` evaluates to
a unique integer singleton `{Sum.inr v}`. -/
private theorem ads_stateOk_has_speed (s : TraceState (Fin 8) AdsObject)
    (hok : StructuralStateOk adsModel adsPool s) :
    Sum.inl 1 ∈ s.live ∧ Sum.inl 2 ∈ s.live ∧
    ∃ v : Int, ∀ {n : Nat} (ρ : Environment AdsObject n), ρ.this = Sum.inl 1 →
      adsEgoSpeedExpr.eval adsModel.toEffectiveCore
        (Structural.observed adsModel (toTrace adsPool (fun _ => s))) ρ 0 = {Sum.inr v} := by
  have hroot : Sum.inl 0 ∈ s.live := hok.1
  have hhead0 : Sum.inl 0 ∈ ((toTrace adsPool (fun _ => s)).raw adsModel.toEffectiveCore 0).head 0 :=
    ⟨hroot, .refl⟩
  have hego_range := hok.2.2.multiplicities 1 0 rfl (Sum.inl 0) hhead0
  obtain ⟨f1⟩ := hego_range.1
  have hf1_cont := (f1 ⟨0, by simp [adsModel]⟩).property
  have hf1_eq : (f1 ⟨0, by simp [adsModel]⟩).val = Sum.inl 1 :=
    (ads_directType_eq_inl _ 1).mp ((ads_ancestor_iff _ _).mp hf1_cont.2.1)
  have hego : Sum.inl 1 ∈ s.live := hf1_eq ▸ hf1_cont.1.2.1
  have hhead1 : Sum.inl 1 ∈ ((toTrace adsPool (fun _ => s)).raw adsModel.toEffectiveCore 0).head 1 :=
    ⟨hego, .refl⟩
  have hsp_range := hok.2.2.multiplicities 2 1 rfl (Sum.inl 1) hhead1
  obtain ⟨f2⟩ := hsp_range.1
  have hf2_cont := (f2 ⟨0, by simp [adsModel]⟩).property
  have hf2_eq : (f2 ⟨0, by simp [adsModel]⟩).val = Sum.inl 2 :=
    (ads_directType_eq_inl _ 2).mp ((ads_ancestor_iff _ _).mp hf2_cont.2.1)
  have hsp : Sum.inl 2 ∈ s.live := hf2_eq ▸ hf2_cont.1.2.1
  have hhead2 : Sum.inl 2 ∈ ((toTrace adsPool (fun _ => s)).raw adsModel.toEffectiveCore 0).head 2 :=
    ⟨hsp, .refl⟩
  obtain ⟨y, hy_link, hy_uniq⟩ := hok.2.2.references 2 7 rfl (Sum.inl 2) hhead2
  obtain ⟨_, c, hc, hy_head⟩ := hok.2.2.typed.2 2 (Sum.inl 2) y hy_link
  have hc7 : c = 7 := by
    have : (some 7 : Option (Fin 8)) = some c := hc
    exact (Option.some.inj this).symm
  subst hc7
  have hy_live : y ∈ s.live := hy_head.1
  have hy_type : adsPool.directType y = 7 := (ads_ancestor_iff _ _).mp hy_head.2
  obtain ⟨v, rfl⟩ := (ads_directType_eq_seven y).mp hy_type
  refine ⟨hego, hsp, v, fun ρ hthis => ?_⟩
  rw [ads_eval_speed s ρ hthis]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hz => hy_uniq z hz.2.2.2, fun hz => hz ▸ ⟨hego, hsp, hy_live, hy_link⟩⟩

private theorem ads_extract_singleton (v : Int) :
    adsIntegers.extract {Sum.inr v} = some v :=
  adsIntegers.extract_encoded v

private theorem ads_extract_empty :
    adsIntegers.extract (∅ : Set AdsObject) = none :=
  adsIntegers.extract_empty

/-- `adsModel` is a well-formed `Structural.Core 8`. -/
theorem adsModel_wellFormed : adsModel.WellFormed := by
  constructor
  · decide
  · simp [adsModel]
  · intro d p hp; fin_cases d <;> simp [adsModel] at hp ⊢
  · intro d e p hd he; fin_cases d <;> fin_cases e <;> simp [adsModel] at hd he ⊢
  · decide
  · decide
  · decide
  · intro d s o a b hs; cases hs
  · exact ⟨fun d => match d with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2
      | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 1, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro a b he; exact Fin.ext (congrArg Clafer.DeclId.value he)
  · intro d; fin_cases d <;> simp [adsModel, ValidRange, unrestricted]
  · intro d; trivial
  · intro d; rfl

/-- Concrete infinite decelerating trace (`speed(t) = 10 - t`) over unbounded `Int`,
witnessing that `scopedBehavioralModel adsModel adsPool ...` is non-vacuous and has
no finite lasso. -/
def adsDecelTrace : Trace (Fin 8) AdsObject where
  identities := adsPool
  live _ := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4} ∪ Set.range Sum.inr
  deref t d x y := d = 2 ∧ x = Sum.inl 2 ∧ y = Sum.inr (10 - (t : Int))

-- [utest->req~behavioral-k-induction~1]
/-- Non-vacuity witness: `adsDecelTrace` satisfies the full `scopedBehavioralModel`
(`Structural.Valid`, `Modifiers.Holds`, T1 `WithinScope` with unbounded `Int`, and
both compiled constraints `cs 0` and `cs 1`). -/
theorem adsDecelTrace_satisfies_model :
    (scopedBehavioralModel adsModel adsPool (fun _ => ∅) adsScopes adsObs adsConstraints).Satisfies
      adsDecelTrace := by
  have hlive_inl : ∀ (t : Nat) (i : Fin 7),
      Sum.inl i ∈ adsDecelTrace.live t ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    intro t i
    simp [adsDecelTrace]
  have hlive_inr : ∀ (t : Nat) (z : Int), Sum.inr z ∈ adsDecelTrace.live t :=
    fun _ z => Or.inr ⟨z, rfl⟩
  have hhead_inl : ∀ (t : Nat) (i : Fin 7) (x : AdsObject),
      x ∈ (adsDecelTrace.raw adsModel.toEffectiveCore t).head ⟨i.val, by omega⟩ ↔
        x = Sum.inl i ∧ (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by
    intro t i x
    constructor
    · rintro ⟨hx_live, hx_anc⟩
      have hxeq : x = Sum.inl i := (ads_directType_eq_inl x i).mp ((ads_ancestor_iff _ _).mp hx_anc)
      subst hxeq
      exact ⟨rfl, (hlive_inl t i).mp hx_live⟩
    · rintro ⟨rfl, hi⟩
      exact ⟨(hlive_inl t i).mpr hi, .refl⟩
  have hhead_seven : ∀ (t : Nat) (x : AdsObject),
      x ∈ (adsDecelTrace.raw adsModel.toEffectiveCore t).head 7 ↔ ∃ z : Int, x = Sum.inr z := by
    intro t x
    constructor
    · rintro ⟨_, hx_anc⟩
      exact (ads_directType_eq_seven x).mp ((ads_ancestor_iff _ _).mp hx_anc)
    · rintro ⟨z, rfl⟩
      exact ⟨hlive_inr t z, .refl⟩
  have hvalid : Structural.Valid adsModel adsDecelTrace := by
    constructor
    · constructor
      · rfl
      · intro x hx; exact (ads_directType_eq_inl x 0).mp hx
      · intro x; rfl
      · rfl
      · intro x hx
        cases x with
        | inl i =>
          fin_cases i
          · exact (hx rfl).elim
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl 5, rfl⟩
        | inr _ => exact ⟨Sum.inl 0, rfl⟩
      · intro x p hp
        cases x with
        | inl i =>
          fin_cases i <;> simp [adsDecelTrace, adsPool] at hp
          · subst hp; exact ⟨0, rfl, .refl⟩
          · subst hp; exact ⟨1, rfl, .refl⟩
          · subst hp; exact ⟨1, rfl, .refl⟩
          · subst hp; exact ⟨1, rfl, .refl⟩
          · subst hp; exact ⟨0, rfl, .refl⟩
          · subst hp; exact ⟨5, rfl, .refl⟩
        | inr _ =>
          simp [adsDecelTrace, adsPool] at hp
          subst hp; exact ⟨0, rfl, .refl⟩
    · intro t; exact (hlive_inl t 0).mpr (Or.inl rfl)
    · intro t x p hx hp
      cases x with
      | inl i =>
        fin_cases i <;> simp [adsDecelTrace, adsPool] at hx hp
        · subst hp; exact (hlive_inl t 0).mpr (Or.inl rfl)
        · subst hp; exact (hlive_inl t 1).mpr (Or.inr (Or.inl rfl))
        · subst hp; exact (hlive_inl t 1).mpr (Or.inr (Or.inl rfl))
        · subst hp; exact (hlive_inl t 1).mpr (Or.inr (Or.inl rfl))
      | inr _ =>
        simp [adsDecelTrace, adsPool] at hp
        subst hp; exact (hlive_inl t 0).mpr (Or.inl rfl)
    · intro t
      have huniq_inl : ∀ (i : Fin 7) (p : AdsObject) (x : AdsObject),
          (adsDecelTrace.raw adsModel.toEffectiveCore t).contains ⟨i.val, by omega⟩ p x → x = Sum.inl i :=
        fun i _ x hc => (ads_directType_eq_inl x i).mp ((ads_ancestor_iff _ _).mp hc.2.1)
      have hin_exactOne : ∀ (i : Fin 7) (p : AdsObject),
          (adsDecelTrace.raw adsModel.toEffectiveCore t).contains ⟨i.val, by omega⟩ p (Sum.inl i) →
          InRange ⟨1, .finite 1⟩ {x | (adsDecelTrace.raw adsModel.toEffectiveCore t).contains ⟨i.val, by omega⟩ p x} :=
        fun i p hmem =>
          ⟨⟨{ toFun := fun _ => ⟨Sum.inl i, hmem⟩, inj' := fun a b _ => Subsingleton.elim a b }⟩,
           ⟨{ toFun := fun _ => 0,
              inj' := fun a b _ => Subtype.ext ((huniq_inl i p a.val a.property).trans (huniq_inl i p b.val b.property).symm) }⟩⟩
      have hin_opt : ∀ (i : Fin 7) (p : AdsObject),
          InRange ⟨0, .finite 1⟩ {x | (adsDecelTrace.raw adsModel.toEffectiveCore t).contains ⟨i.val, by omega⟩ p x} :=
        fun i p =>
          ⟨⟨{ toFun := Fin.elim0, inj' := fun k => Fin.elim0 k }⟩,
           ⟨{ toFun := fun _ => 0,
              inj' := fun a b _ => Subtype.ext ((huniq_inl i p a.val a.property).trans (huniq_inl i p b.val b.property).symm) }⟩⟩
      have hin_unr : ∀ (A : Type), InRange unrestricted A :=
        fun _ => ⟨⟨{ toFun := Fin.elim0, inj' := fun k => Fin.elim0 k }⟩, trivial⟩
      constructor
      · constructor
        · intro d p x hcont
          refine ⟨⟨hcont.1.2.1, hcont.2.1⟩, ?_⟩
          fin_cases d
          · exact (hcont.2.2 rfl).elim
          · have hx1 : x = Sum.inl 1 := huniq_inl 1 p x hcont
            subst hx1
            have hp0 : p = Sum.inl 0 := Option.some.inj hcont.1.2.2.symm
            subst hp0
            exact ⟨0, rfl, (hhead_inl t 0 _).mpr ⟨rfl, Or.inl rfl⟩⟩
          · have hx2 : x = Sum.inl 2 := huniq_inl 2 p x hcont
            subst hx2
            have hp1 : p = Sum.inl 1 := Option.some.inj hcont.1.2.2.symm
            subst hp1
            exact ⟨1, rfl, (hhead_inl t 1 _).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
          · have hx3 : x = Sum.inl 3 := huniq_inl 3 p x hcont
            subst hx3
            have hp1 : p = Sum.inl 1 := Option.some.inj hcont.1.2.2.symm
            subst hp1
            exact ⟨1, rfl, (hhead_inl t 1 _).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
          · have hx4 : x = Sum.inl 4 := huniq_inl 4 p x hcont
            subst hx4
            have hp1 : p = Sum.inl 1 := Option.some.inj hcont.1.2.2.symm
            subst hp1
            exact ⟨1, rfl, (hhead_inl t 1 _).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
          · have hx5 : x = Sum.inl 5 := huniq_inl 5 p x hcont
            subst hx5
            have h5 : False := by simpa [adsDecelTrace] using hcont.1.2.1
            exact h5.elim
          · have hx6 : x = Sum.inl 6 := huniq_inl 6 p x hcont
            subst hx6
            have h6 : False := by simpa [adsDecelTrace] using hcont.1.2.1
            exact h6.elim
          · obtain ⟨z, rfl⟩ := (ads_directType_eq_seven x).mp ((ads_ancestor_iff _ _).mp hcont.2.1)
            have hp0 : p = Sum.inl 0 := Option.some.inj hcont.1.2.2.symm
            subst hp0
            exact ⟨0, rfl, (hhead_inl t 0 _).mpr ⟨rfl, Or.inl rfl⟩⟩
        · intro d x y hlink
          rcases hlink with ⟨rfl, rfl, rfl⟩
          exact ⟨(hhead_inl t 2 _).mpr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, 7, rfl,
            (hhead_seven t _).mpr ⟨_, rfl⟩⟩
      · intro x
        exact (hhead_inl t 0 x).trans ⟨And.left, fun hx => ⟨hx, Or.inl rfl⟩⟩
      · intro d hd hx
        exact hd ((ads_ancestor_iff 0 d).mp hx.2).symm
      · intro d s hs; cases hs
      · intro d hd; cases hd
      · intro d p hd x hx
        fin_cases d
        · cases hd
        · have hx1 : x = Sum.inl 1 := ((hhead_inl t 1 x).mp hx).1
          subst hx1
          refine ⟨Sum.inl 0, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), hx.1, rfl⟩, .refl, by decide⟩,
            fun y hy => Option.some.inj hy.1.2.2.symm⟩
        · have hx2 : x = Sum.inl 2 := ((hhead_inl t 2 x).mp hx).1
          subst hx2
          refine ⟨Sum.inl 1, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx.1, rfl⟩, .refl, by decide⟩,
            fun y hy => Option.some.inj hy.1.2.2.symm⟩
        · have hx3 : x = Sum.inl 3 := ((hhead_inl t 3 x).mp hx).1
          subst hx3
          refine ⟨Sum.inl 1, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx.1, rfl⟩, .refl, by decide⟩,
            fun y hy => Option.some.inj hy.1.2.2.symm⟩
        · have hx4 : x = Sum.inl 4 := ((hhead_inl t 4 x).mp hx).1
          subst hx4
          refine ⟨Sum.inl 1, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx.1, rfl⟩, .refl, by decide⟩,
            fun y hy => Option.some.inj hy.1.2.2.symm⟩
        · have h5 := ((hhead_inl t 5 x).mp hx).2
          rcases h5 with h | h | h | h | h <;> cases h
        · have h6 := ((hhead_inl t 6 x).mp hx).2
          rcases h6 with h | h | h | h | h <;> cases h
        · obtain ⟨z, rfl⟩ := (hhead_seven t x).mp hx
          refine ⟨Sum.inl 0, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), hx.1, rfl⟩, .refl, by decide⟩,
            fun y hy => Option.some.inj hy.1.2.2.symm⟩
      · intro d c hd x hx
        have hd2 : d = 2 := by
          by_contra hne
          simp [adsModel, hne, MCS.ReferenceTo.target] at hd
        subst hd2
        have hx2 : x = Sum.inl 2 := ((hhead_inl t 2 x).mp hx).1
        subst hx2
        exact ⟨Sum.inr (10 - (t : Int)), ⟨rfl, rfl, rfl⟩, fun y hy => hy.2.2⟩
      · intro d e x y z hy hz
        exact hy.2.2.trans hz.2.2.symm
      · intro d o _ hk
        have noSet : ∀ o : Fin 8, (adsModel.family.reference o).kind ≠ .referenceSet := by decide
        exact (noSet o hk).elim
      · intro d p hd x hx
        fin_cases d
        · cases hd
        · have hp0 : p = 0 := Option.some.inj hd.symm
          subst hp0
          have hx0 : x = Sum.inl 0 := ((hhead_inl t 0 x).mp hx).1
          subst hx0
          exact hin_exactOne 1 (Sum.inl 0)
            ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), (hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), rfl⟩, .refl, by decide⟩
        · have hp1 : p = 1 := Option.some.inj hd.symm
          subst hp1
          have hx1 : x = Sum.inl 1 := ((hhead_inl t 1 x).mp hx).1
          subst hx1
          exact hin_exactOne 2 (Sum.inl 1)
            ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), (hlive_inl t 2).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, .refl, by decide⟩
        · exact hin_opt 3 x
        · exact hin_opt 4 x
        · exact hin_opt 5 x
        · exact hin_opt 6 x
        · exact hin_unr _
      · intro d _ x; exact hin_unr _
      · intro d e x hd he
        have h1 : adsPool.directType x = d := (ads_ancestor_iff _ _).mp hd.2
        have h2 : adsPool.directType x = e := (ads_ancestor_iff _ _).mp he.2
        exact Or.inl ((ads_ancestor_iff d e).mpr (h1.symm.trans h2))
      · intro x hx
        cases x with
        | inl i =>
          fin_cases i
          · exact .refl
          · exact .single ⟨1, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), hx, rfl⟩, .refl, by decide⟩⟩
          · exact .trans (.single ⟨1, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), (hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), rfl⟩, .refl, by decide⟩⟩)
              (.single ⟨2, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx, rfl⟩, .refl, by decide⟩⟩)
          · exact .trans (.single ⟨1, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), (hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), rfl⟩, .refl, by decide⟩⟩)
              (.single ⟨3, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx, rfl⟩, .refl, by decide⟩⟩)
          · exact .trans (.single ⟨1, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), (hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), rfl⟩, .refl, by decide⟩⟩)
              (.single ⟨4, ⟨⟨(hlive_inl t 1).mpr (Or.inr (Or.inl rfl)), hx, rfl⟩, .refl, by decide⟩⟩)
          · simp [adsDecelTrace] at hx
          · simp [adsDecelTrace] at hx
        | inr z =>
          exact .single ⟨7, ⟨⟨(hlive_inl t 0).mpr (Or.inl rfl), hx, rfl⟩, .refl, by decide⟩⟩
  have hscope : WithinScope adsModel.toEffectiveCore adsDecelTrace adsScopes := by
    intro d n hdn
    have hsub_singleton : ∀ (i : Fin 7),
        EverLive adsModel.toEffectiveCore adsDecelTrace ⟨i.val, by omega⟩ ⊆ {Sum.inl i} := by
      intro i x hx
      exact Set.mem_singleton_iff.mpr ((ads_directType_eq_inl x i).mp ((ads_ancestor_iff _ _).mp hx.2))
    fin_cases d
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 0)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 1)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 2)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 3)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 4)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 5)).trans (by simp)
    · have hn : n = 1 := Option.some.inj hdn.symm; subst hn
      exact (Set.encard_le_encard (hsub_singleton 6)).trans (by simp)
    · simp [adsScopes, userScopes, adsModel] at hdn
  have hmod : Modifiers.Holds adsModel adsDecelTrace (fun _ => ∅) := by
    intro d
    have hno : ∀ m, ¬ Modifiers.Effective adsModel.family (fun _ => ∅) d m := by
      intro m heff
      obtain ⟨a, _, hm⟩ := heff
      exact hm
    exact ⟨fun h => (hno .initial h).elim, fun h => (hno .final h).elim,
      fun h => (hno .finalref h).elim, fun h => (hno .finaltarget h).elim⟩
  have hsp_trace : ∀ (t : Nat) {n : Nat} (ρ : Environment AdsObject n), ρ.this = Sum.inl 1 →
      adsEgoSpeedExpr.eval adsModel.toEffectiveCore
        (Structural.observed adsModel (toTrace adsPool (fun _ => ofTrace adsDecelTrace t))) ρ 0 =
        {Sum.inr (10 - (t : Int))} := by
    intro t n ρ hthis
    rw [ads_eval_speed (ofTrace adsDecelTrace t) ρ hthis]
    ext y
    simp [ofTrace, adsDecelTrace]
    rintro rfl
    exact Or.inr ⟨_, rfl⟩
  refine ⟨⟨rfl, adsModel_wellFormed, hvalid, hmod, hscope⟩, ?_⟩
  rintro c ⟨i, rfl⟩ t x hx _
  fin_cases i
  · -- `cs 0`: `mrmActive => braking`
    have hx1 : x = Sum.inl 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    refine ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, Or.inr ?_⟩
    exact (ads_eval_braking (ofTrace adsDecelTrace t)
      ((hlive_inl t 1).mpr (Or.inr (Or.inl rfl))) (Environment.closed (Sum.inl 1)) rfl).mpr
      ((hlive_inl t 4).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · -- `cs 1`: `let s = speed.dref in (braking => X (speed.dref = s - 1))`
    have hx1 : x = Sum.inl 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    have hdom_t : (adsObs.toPartial adsDecelTrace).domain (.set adsEgoSpeedExpr) (Environment.closed (Sum.inl 1)) t =
        some {Sum.inr (10 - (t : Int))} :=
      congrArg some (hsp_trace t (Environment.closed (Sum.inl 1)) rfl)
    have hsub_t1 : (adsObs.toPartial adsDecelTrace).atom
        (.integerEqual (.extract (.set adsEgoSpeedExpr))
          (.binary .subtract (.extract (.set (.var 0))) (.literal 1)))
        ((Environment.closed (Sum.inl 1)).push {Sum.inr (10 - (t : Int))}) (t + 1) =
        some ((10 - ((t + 1 : Nat) : Int)) = (10 - (t : Int)) - 1) := by
      have hsp1 := hsp_trace (t + 1) ((Environment.closed (Sum.inl 1)).push {Sum.inr (10 - (t : Int))}) rfl
      simp [StateLocalPartialObs.toPartial, adsObs, StateLocalPartialObs.primitives,
        PrimitiveExpression.Atom.eval, PrimitiveExpression.integer, PrimitiveExpression.integerValue,
        PrimitiveExpression.collection, hsp1, SetExpr.eval, ads_extract_singleton,
        Arithmetic.Binary.eval, Arithmetic.Binary.apply, Constraints.lift₂]
    refine ⟨⟨{Sum.inr (10 - (t : Int))}, hdom_t, ⟨_, rfl⟩, fun _ => ⟨_, hsub_t1⟩⟩, ?_⟩
    simp only [scopedBehavioralModel, StateLocalConstraint.toConstraint, adsConstraints, Formula.denote,
      PartialObservation.canonical, PartialObservation.complete, hdom_t, Option.getD_some,
      Lifetime.next, polarity, ↓reduceIte]
    right
    intro _
    rw [hsub_t1, Option.getD_some]
    omega

-- [utest->req~behavioral-k-induction~1]
/-- End-to-end `Properties.Model.Asserts` proof over `scopedBehavioralModel` via
`compiled_behavioral_oneStep_kInduction_asserts` (`depth = 2`) using real
`StateLocalPartialObs.primitives` (`IntegerExpr.extract`), unbounded `Int` via
`userScopes`, and two independent compiled model constraints (`mrmActive => braking`
and `braking => X (speed = s - 1)`): neither constraint states the assertion directly. -/
theorem compiled_adsDecel_oneStep_asserts :
    (scopedBehavioralModel adsModel adsPool (fun _ => ∅) adsScopes adsObs adsConstraints).Asserts
      ⟨fun τ' t => adsEgoCtx (ofTrace τ' t), adsDecelAssertion⟩ := by
  let base := behavioralSystem adsModel adsPool (fun _ => ∅) adsScopes
  let tsModel := compileModelSystem adsPool adsObs base BehavioralState.state adsConstraints
  let spec := SafetySpec.ofOneStep adsEgoCtx adsDecelAssertion adsDecelAssertion_isOneStep
  let mon := spec.compile adsPool adsObs.checked
  let ts := tsModel.extendDet (fun p => mon.m0 p.1.state) (fun p q p' => mon.mStep p.1.state q p'.1.state)
  let P := fun r : (BehavioralState (Fin 8) AdsObject ×
      (compileConstraints adsPool adsObs adsConstraints).Aux) × mon.Aux =>
    mon.out r.1.1.state r.2
  -- Shared 1-step derivation: from `StructuralStateOk` at `s` and `s'`, constraint outputs at `s`,
  -- and constraint tester transition `s → s'`, derive `evalCoreOneStep` for `adsDecelAssertion`.
  have hstep_rel : ∀ (s s' : TraceState (Fin 8) AdsObject)
      (q q' : (compileConstraints adsPool adsObs adsConstraints).Aux),
      StructuralStateOk adsModel adsPool s →
      StructuralStateOk adsModel adsPool s' →
      (compileConstraints adsPool adsObs adsConstraints).out s q →
      (compileConstraints adsPool adsObs adsConstraints).trans s q s' q' →
      ∀ x, x ∈ adsEgoCtx s → x ∈ s.live →
        SafetyDuality.evalCoreOneStep adsPool adsObs.checked
          (adsDecelAssertion.checkedCore true)
          (SafetyDuality.checkedCore_isOneStep adsDecelAssertion true adsDecelAssertion_isOneStep)
          (.closed x) s s' := by
    intro s s' q q' hok hok' hout htr x hx _
    have hx1 : x = Sum.inl 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    obtain ⟨hego, _, v, hv⟩ := ads_stateOk_has_speed s hok
    obtain ⟨hego', _, v', hv'⟩ := ads_stateOk_has_speed s' hok'
    have hsp0 : adsObs.domain (.set adsEgoSpeedExpr) (Environment.closed (Sum.inl 1)) s = some {Sum.inr v} :=
      congrArg some (hv (Environment.closed (Sum.inl 1)) rfl)
    have hint_var : PrimitiveExpression.integer adsModel.toEffectiveCore
        (Structural.observed adsModel (toTrace adsPool (fun _ => s))) adsIntegers
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 (.extract (.set (.var 0))) = some v := by
      simp [PrimitiveExpression.integer, PrimitiveExpression.integerValue,
        PrimitiveExpression.collection, SetExpr.eval, ads_extract_singleton]
    have hint_var' : PrimitiveExpression.integer adsModel.toEffectiveCore
        (Structural.observed adsModel (toTrace adsPool (fun _ => s'))) adsIntegers
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 (.extract (.set (.var 0))) = some v := by
      simp [PrimitiveExpression.integer, PrimitiveExpression.integerValue,
        PrimitiveExpression.collection, SetExpr.eval, ads_extract_singleton]
    have hint_sp' : PrimitiveExpression.integer adsModel.toEffectiveCore
        (Structural.observed adsModel (toTrace adsPool (fun _ => s'))) adsIntegers
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 (.extract (.set adsEgoSpeedExpr)) = some v' := by
      have hsp' := hv' ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) rfl
      simp [PrimitiveExpression.integer, PrimitiveExpression.integerValue,
        PrimitiveExpression.collection, hsp', ads_extract_singleton]
    have hvar_pos_eval : adsObs.atom (.less (.literal 0) (.extract (.set (.var 0))))
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) s = some (0 < v) := by
      change (PrimitiveExpression.Atom.less (.literal 0) (.extract (.set (.var 0)))).eval
        adsModel.toEffectiveCore (Structural.observed adsModel (toTrace adsPool (fun _ => s)))
        adsIntegers ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 = some (0 < v)
      rw [PrimitiveExpression.Atom.eval, hint_var]
      simp [PrimitiveExpression.integer, PrimitiveExpression.integerValue, Constraints.lift₂]
    have hsp_lt_eval : adsObs.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 0))))
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) s' = some (v' < v) := by
      change (PrimitiveExpression.Atom.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 0)))).eval
        adsModel.toEffectiveCore (Structural.observed adsModel (toTrace adsPool (fun _ => s')))
        adsIntegers ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 = some (v' < v)
      rw [PrimitiveExpression.Atom.eval, hint_sp', hint_var']
      rfl
    have hsp_eq_sub_eval : adsObs.atom
        (.integerEqual (.extract (.set adsEgoSpeedExpr))
          (.binary .subtract (.extract (.set (.var 0))) (.literal 1)))
        ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) s' = some (v' = v - 1) := by
      change (PrimitiveExpression.Atom.integerEqual (.extract (.set adsEgoSpeedExpr))
          (.binary .subtract (.extract (.set (.var 0))) (.literal 1))).eval
        adsModel.toEffectiveCore (Structural.observed adsModel (toTrace adsPool (fun _ => s')))
        adsIntegers ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) 0 = some (v' = v - 1)
      rw [PrimitiveExpression.Atom.eval, hint_sp']
      simp [PrimitiveExpression.integer, PrimitiveExpression.integerValue,
        PrimitiveExpression.collection, SetExpr.eval, ads_extract_singleton,
        Arithmetic.Binary.eval, Arithmetic.Binary.apply, Constraints.lift₂]
    -- Rewrite to the direct surface 2-state evaluator `evalOneStepSatisfies`.
    rw [SafetyDuality.evalCoreOneStep_checkedCore_iff (ha := adsDecelAssertion_isOneStep)]
    constructor
    · -- Strict `Defined`: `speed.dref` is `{Sum.inr v}` at `s` and `{Sum.inr v'}` at `s'`.
      refine ⟨{Sum.inr v}, hsp0, ⟨⟨_, rfl⟩, ⟨0 < v, hvar_pos_eval⟩⟩, fun _ => ⟨v' < v, hsp_lt_eval⟩⟩
    · -- Signed `Denote`: combine `cs 0` (`mrmActive => braking`) and `cs 1` (`braking => X (speed = s - 1)`).
      simp only [adsDecelAssertion, SafetyDuality.evalOneStepDenote, hsp0, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte, polarity]
      by_cases hmrm : Sum.inl 3 ∈ s.live
      · -- From `cs 0` at `s`: `mrmActive` implies `braking`.
        have hcs0 := (hout (0, Sum.inl 1) ⟨rfl, hego⟩).2
        have hbraking : Sum.inl 4 ∈ s.live := by
          rcases hcs0 with hnot_mrm | hbrk
          · exfalso
            exact hnot_mrm ((ads_eval_mrm s hego (Environment.closed (Sum.inl 1)) rfl).mpr hmrm)
          · exact (ads_eval_braking s hego (Environment.closed (Sum.inl 1)) rfl).mp hbrk
        -- From `cs 1` at `s` and its tester transition `s → s'`: `braking` implies `v' = v - 1`.
        have hcs1_out := (hout (1, Sum.inl 1) ⟨rfl, hego⟩).2
        have hcs1_tr := (htr (1, Sum.inl 1)).2 {Sum.inr v}
        have hdom_eq : (adsObs.domain (.set adsEgoSpeedExpr) (Environment.closed (Sum.inl 1)) s).getD ∅ = {Sum.inr v} := by
          rw [hsp0]; rfl
        have hcs1_body : (¬ (adsObs.atom (.inhabited (.set adsBrakingExpr))
            ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) s).getD False) ∨
            ((q (1, Sum.inl 1)).2 {Sum.inr v}).2.2.val := by
          dsimp only [compileConstraints, adsConstraints, compileCore, Formula.checkedCore,
            Formula.normalize, Formula.lower, Core.mapAtoms, CoreTester.forallFamily,
            CoreTester.and, CoreTester.letSet, CoreTester.or, CoreTester.not,
            CoreTester.ofPred, CoreTester.next, StateLocalPartialObs.checked] at hcs1_out
          rw [hdom_eq] at hcs1_out
          exact hcs1_out
        have hnext_latch : ((q (1, Sum.inl 1)).2 {Sum.inr v}).2.2.val := by
          rcases hcs1_body with hnot_brk | hlatch
          · exfalso
            exact hnot_brk ((ads_eval_braking s hego ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) rfl).mpr hbraking)
          · exact hlatch
        have hnext_inner : ¬ stateParentPresent adsPool (Sum.inl 1) s' ∨
            (adsObs.atom (.integerEqual (.extract (.set adsEgoSpeedExpr))
              (.binary .subtract (.extract (.set (.var 0))) (.literal 1)))
              ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) s').getD False :=
          hcs1_tr.2.2.mp hnext_latch
        have hpar' : stateParentPresent adsPool (Sum.inl 1) s' :=
          Or.inr ⟨Sum.inl 0, rfl, hok'.1⟩
        have heq_sub : v' = v - 1 := by
          have hraw := hnext_inner.resolve_left (not_not.mpr hpar')
          rw [hsp_eq_sub_eval, Option.getD_some] at hraw
          exact hraw
        -- Arithmetic consequence: `v' = v - 1` implies `v' < v` (independent of `0 < v`).
        right
        intro _
        rw [hsp_lt_eval, Option.getD_some]
        omega
      · left
        left
        intro hm
        exact hmrm ((ads_eval_mrm s hego ((Environment.closed (Sum.inl 1)).push {Sum.inr v}) rfl).mp hm)
  have hbase_k : ts.BaseHolds P 2 := by
    intro p k hk hpath
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · have hq0 : (p 0).2 = PropBox.mk True := hpath.1.2
      change (p 0).2.val
      rw [hq0]
      trivial
    · have htr01 := hpath.2 0 (by omega)
      have hq1 : (p 1).2 = mon.mStep (p 0).1.1.state (p 0).2 (p 1).1.1.state := htr01.2
      change (p 1).2.val
      rw [hq1]
      exact hstep_rel (p 0).1.1.state (p 1).1.1.state (p 0).1.2 (p 1).1.2
        htr01.1.1.1 htr01.1.1.2.1 hpath.1.1.2.2 htr01.1.2.1
  have hstep_k : ts.SimpleStepObs id P 2 := by
    intro p hp _ _
    have htr01 := hp 0 (by omega)
    have htr12 := hp 1 (by omega)
    have hq2 : (p 2).2 = mon.mStep (p 1).1.1.state (p 1).2 (p 2).1.1.state := htr12.2
    change (p 2).2.val
    rw [hq2]
    exact hstep_rel (p 1).1.1.state (p 2).1.1.state (p 1).1.2 (p 2).1.2
      htr12.1.1.1 htr12.1.1.2.1 htr01.1.2.2 htr12.1.2.1
  exact compiled_behavioral_oneStep_kInduction_asserts adsModel adsPool (fun _ => ∅) adsScopes
    adsObs adsConstraints adsEgoCtx adsDecelAssertion adsDecelAssertion_isOneStep
    (ts.obsCongruence_id P) hbase_k hstep_k

/-- Concrete trace-state constructor for the `adsModel` 2-state witnesses:
separate `mrm`, `braking`, and `subsystem`/`subtask` flags, plus optional integer `speed`. -/
def mkAdsState (mrm braking subAlive taskAlive : Bool) (speed : Option Int) :
    TraceState (Fin 8) AdsObject where
  live :=
    {Sum.inl 0, Sum.inl 1} ∪
    (if mrm then {Sum.inl 3} else ∅) ∪
    (if braking then {Sum.inl 4} else ∅) ∪
    (if subAlive then {Sum.inl 5} else ∅) ∪
    (if taskAlive then {Sum.inl 6} else ∅) ∪
    (match speed with | none => ∅ | some v => {Sum.inl 2, Sum.inr v})
  deref d x y :=
    match speed with
    | none => False
    | some v => d = 2 ∧ x = Sum.inl 2 ∧ y = Sum.inr v

private theorem mkAdsState_speed_some (mrm braking subAlive taskAlive : Bool) (v : Int)
    {n : Nat} (ρ : Environment AdsObject n) (hthis : ρ.this = Sum.inl 1) :
    adsEgoSpeedExpr.eval adsModel.toEffectiveCore
      (Structural.observed adsModel (toTrace adsPool (fun _ => mkAdsState mrm braking subAlive taskAlive (some v))))
      ρ 0 = {Sum.inr v} := by
  rw [ads_eval_speed _ ρ hthis]
  ext y
  simp [mkAdsState]
  tauto

private theorem mkAdsState_speed_none (mrm braking subAlive taskAlive : Bool)
    {n : Nat} (ρ : Environment AdsObject n) (hthis : ρ.this = Sum.inl 1) :
    adsEgoSpeedExpr.eval adsModel.toEffectiveCore
      (Structural.observed adsModel (toTrace adsPool (fun _ => mkAdsState mrm braking subAlive taskAlive none)))
      ρ 0 = ∅ := by
  rw [ads_eval_speed _ ρ hthis]
  ext y
  simp [mkAdsState]

-- [utest->req~behavioral-k-induction~1]
/-- Concrete 2-state ADS deceleration and strict-extraction definedness witnesses on
`StateLocalPartialObs.primitives`:
1. Valid braking step `15 → 14` (`mrm = true, braking = true`) satisfies `adsDecelAssertion`.
2. Violating accelerating step `15 → 20` (`mrm = true`) fails `adsDecelAssertion`.
3. Absent `speed` at `t` (even with `mrm = false`!) fails strict `evalOneStepDefined` because
   `IntegerExpr.extract` returns `none` on `∅` (`#434` strict-extraction boundary).
4. Present `speed = 15` at `t` with absent `speed` at `t + 1` (while `Ego`'s parent `Root`
   stays live) fails strict `evalOneStepDefined`. -/
theorem adsDecel_concrete_steps_and_absent_speed :
    let s15 := mkAdsState true true true true (some 15)
    let s14 := mkAdsState true true true true (some 14)
    let s20 := mkAdsState true true true true (some 20)
    let sAbsentQuiet := mkAdsState false false true true none
    SafetyDuality.evalOneStepSatisfies adsPool adsObs adsDecelAssertion adsDecelAssertion_isOneStep
      true (.closed (Sum.inl 1)) s15 s14 ∧
    ¬ SafetyDuality.evalOneStepSatisfies adsPool adsObs adsDecelAssertion adsDecelAssertion_isOneStep
      true (.closed (Sum.inl 1)) s15 s20 ∧
    ¬ SafetyDuality.evalOneStepDefined adsPool adsObs adsDecelAssertion adsDecelAssertion_isOneStep
      (.closed (Sum.inl 1)) sAbsentQuiet s14 ∧
    ¬ SafetyDuality.evalOneStepDefined adsPool adsObs adsDecelAssertion adsDecelAssertion_isOneStep
      (.closed (Sum.inl 1)) s15 sAbsentQuiet := by
  dsimp only
  have hs15 : adsObs.domain (.set adsEgoSpeedExpr) (Environment.closed (Sum.inl 1))
      (mkAdsState true true true true (some 15)) = some {Sum.inr 15} :=
    congrArg some (mkAdsState_speed_some true true true true 15 (Environment.closed (Sum.inl 1)) rfl)
  have hsAbs : adsObs.domain (.set adsEgoSpeedExpr) (Environment.closed (Sum.inl 1))
      (mkAdsState false false true true none) = some ∅ :=
    congrArg some (mkAdsState_speed_none false false true true (Environment.closed (Sum.inl 1)) rfl)
  have hvar15_pos : adsObs.atom (.less (.literal 0) (.extract (.set (.var 0))))
      ((Environment.closed (Sum.inl 1)).push {Sum.inr 15})
      (mkAdsState true true true true (some 15)) = some (0 < (15 : Int)) := by
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      SetExpr.eval, ads_extract_singleton, Constraints.lift₂]
  have h14_lt_15 : adsObs.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 0))))
      ((Environment.closed (Sum.inl 1)).push {Sum.inr 15})
      (mkAdsState true true true true (some 14)) = some ((14 : Int) < 15) := by
    have hsp := mkAdsState_speed_some true true true true 14 ((Environment.closed (Sum.inl 1)).push {Sum.inr 15}) rfl
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      hsp, SetExpr.eval, ads_extract_singleton, Constraints.lift₂]
  have h20_lt_15 : adsObs.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 0))))
      ((Environment.closed (Sum.inl 1)).push {Sum.inr 15})
      (mkAdsState true true true true (some 20)) = some ((20 : Int) < 15) := by
    have hsp := mkAdsState_speed_some true true true true 20 ((Environment.closed (Sum.inl 1)).push {Sum.inr 15}) rfl
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      hsp, SetExpr.eval, ads_extract_singleton, Constraints.lift₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Valid step 15 → 14
    refine ⟨⟨{Sum.inr 15}, hs15, ⟨⟨_, rfl⟩, ⟨_, hvar15_pos⟩⟩, fun _ => ⟨_, h14_lt_15⟩⟩, ?_⟩
    simp only [adsDecelAssertion, SafetyDuality.evalOneStepDenote, polarity, hs15, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte]
    right
    intro _
    rw [h14_lt_15, Option.getD_some]
    omega
  · -- 2. Accelerating step 15 → 20 fails
    rintro ⟨_, htr⟩
    simp only [adsDecelAssertion, SafetyDuality.evalOneStepDenote, polarity, hs15, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte] at htr
    rcases htr with (hmrm | hpos) | hnext
    · exact hmrm ((ads_eval_mrm (mkAdsState true true true true (some 15)) (by simp [mkAdsState]) _ rfl).mpr (by simp [mkAdsState]))
    · rw [hvar15_pos, Option.getD_some] at hpos
      omega
    · have hpar : stateParentPresent adsPool (Sum.inl 1) (mkAdsState true true true true (some 20)) :=
        Or.inr ⟨Sum.inl 0, rfl, by simp [mkAdsState]⟩
      have hlt := hnext hpar
      rw [h20_lt_15, Option.getD_some] at hlt
      omega
  · -- 3. Absent speed at `t` (with `mrm = false`) fails strict `Defined`
    rintro ⟨S, hS, ⟨_, ⟨p, hp⟩⟩, _⟩
    have hSe : S = ∅ := Option.some.inj (hS.symm.trans hsAbs)
    subst hSe
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      SetExpr.eval, Constraints.lift₂] at hp
  · -- 4. Present speed 15 at `t`, absent speed at `t + 1` fails strict `Defined`
    rintro ⟨S, hS, _, hnext⟩
    have hpar : stateParentPresent adsPool (Sum.inl 1) (mkAdsState false false true true none) :=
      Or.inr ⟨Sum.inl 0, rfl, by simp [mkAdsState]⟩
    obtain ⟨p, hp⟩ := hnext hpar
    have hS15 : S = {Sum.inr 15} := Option.some.inj (hS.symm.trans hs15)
    subst hS15
    have hsp := mkAdsState_speed_none false false true true ((Environment.closed (Sum.inl 1)).push {Sum.inr 15}) rfl
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      hsp, Constraints.lift₂] at hp

/-- Real `PrimitiveExpression.Atom` witnesses for T2 parent-lifetime cancellation
at dedicated child `subtask` (`Sum.inl 6`, parent = `subsystem` = `Sum.inl 5`),
with completely separate predicates `p = extent 3` (`mrmActive`) and
`q = extent 4` (`braking`), and strict undefined atom `0 < extract ∅`. -/
def adsPAtom {n : Nat} : PrimitiveExpression.Atom (Fin 8) n := .inhabited (.set (.extent 3))
def adsQAtom {n : Nat} : PrimitiveExpression.Atom (Fin 8) n := .inhabited (.set (.extent 4))
def adsUndefAtom {n : Nat} : PrimitiveExpression.Atom (Fin 8) n :=
  .less (.literal 0) (.extract (.set .empty))

-- [utest->req~behavioral-k-induction~1]
/-- Signed T2 parent-lifetime cancellation for `!(X p)`, `X undef => X undef`,
and `X p => X q` (`gsdlab/chocosolver#186`) at dedicated child `subtask` (`Sum.inl 6`)
whose parent is `subsystem` (`Sum.inl 5`), separate from `mrmActive`/`braking`:
- When `subsystem` dies at `t + 1`, BOTH `!(X p)` and `X undef => X undef` are strictly
  `Defined` and `Satisfies ... true` (unlike classical negation `¬ (X p)`).
- When `subsystem` survives, `X undef => X undef` fails strict `Defined`, and
  `X p => X q` holds iff `p(s') → q(s')`. -/
theorem oneStep_t2_cancellation_and_next_imp :
    let fNegNext : Formula (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) 0 :=
      .not (.next (.atom adsPAtom))
    let fNextImp : Formula (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) 0 :=
      .implies (.next (.atom adsPAtom)) (.next (.atom adsQAtom))
    let fNextUndef : Formula (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) 0 :=
      .implies (.next (.atom adsUndefAtom)) (.next (.atom adsUndefAtom))
    let sParentAlivePQ := mkAdsState true true true true (some 15)
    let sParentDead := mkAdsState true true false false (some 10)
    let sParentAlivePOnly := mkAdsState true false true true (some 12)
    SafetyDuality.evalOneStepSatisfies adsPool adsObs fNegNext trivial true (.closed (Sum.inl 6))
      sParentAlivePQ sParentDead ∧
    SafetyDuality.evalOneStepSatisfies adsPool adsObs fNextUndef ⟨trivial, trivial⟩ true (.closed (Sum.inl 6))
      sParentAlivePQ sParentDead ∧
    ¬ SafetyDuality.evalOneStepDefined adsPool adsObs fNextUndef ⟨trivial, trivial⟩ (.closed (Sum.inl 6))
      sParentAlivePQ sParentAlivePQ ∧
    ¬ SafetyDuality.evalOneStepSatisfies adsPool adsObs fNextImp ⟨trivial, trivial⟩ true (.closed (Sum.inl 6))
      sParentAlivePQ sParentAlivePOnly ∧
    SafetyDuality.evalOneStepSatisfies adsPool adsObs fNextImp ⟨trivial, trivial⟩ true (.closed (Sum.inl 6))
      sParentAlivePQ sParentAlivePQ := by
  let sParentAlivePQ := mkAdsState true true true true (some 15)
  let sParentDead := mkAdsState true true false false (some 10)
  let sParentAlivePOnly := mkAdsState true false true true (some 12)
  have hdead : ¬ stateParentPresent adsPool (Sum.inl 6) sParentDead := by
    rintro (hroot | ⟨p, hp, hlive⟩)
    · cases hroot
    · simp only [adsPool, Option.some.injEq] at hp
      subst hp
      simp [sParentDead, mkAdsState] at hlive
  have halive : stateParentPresent adsPool (Sum.inl 6) sParentAlivePQ :=
    Or.inr ⟨Sum.inl 5, rfl, by simp [sParentAlivePQ, mkAdsState]⟩
  have hponly : stateParentPresent adsPool (Sum.inl 6) sParentAlivePOnly :=
    Or.inr ⟨Sum.inl 5, rfl, by simp [sParentAlivePOnly, mkAdsState]⟩
  refine ⟨⟨fun hp => absurd hp hdead, fun hp => absurd hp hdead⟩,
    ⟨⟨fun hp => absurd hp hdead, fun hp => absurd hp hdead⟩, Or.inl (fun hp => absurd hp hdead)⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨hd, _⟩
    obtain ⟨p, hp⟩ := hd halive
    simp [adsObs, StateLocalPartialObs.primitives, adsUndefAtom, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      SetExpr.eval, Constraints.lift₂] at hp
  · rintro ⟨_, himp⟩
    rcases himp with hnp | hq
    · have hp := hnp hponly
      simp only [SafetyDuality.evalOneStepDenote, polarity, adsObs, StateLocalPartialObs.primitives,
        adsPAtom, PrimitiveExpression.Atom.eval, PrimitiveExpression.collection, SetExpr.eval,
        Option.map_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte] at hp
      exact hp ⟨Sum.inl 3, ⟨by simp [Structural.observed, toTrace, mkAdsState], .refl⟩⟩
    · have hq' := hq hponly
      simp only [SafetyDuality.evalOneStepDenote, polarity, adsObs, StateLocalPartialObs.primitives,
        adsQAtom, PrimitiveExpression.Atom.eval, PrimitiveExpression.collection, SetExpr.eval,
        Option.map_some, Option.getD_some, ↓reduceIte] at hq'
      obtain ⟨x, hx_live, hx_anc⟩ := hq'
      have hx4 : x = Sum.inl 4 := (ads_directType_eq_inl x 4).mp ((ads_ancestor_iff _ _).mp hx_anc)
      subst hx4
      simp [Structural.observed, toTrace, mkAdsState] at hx_live
  · refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, Or.inr (fun _ => ?_)⟩
    simp only [SafetyDuality.evalOneStepDenote, polarity, adsObs, StateLocalPartialObs.primitives,
      adsQAtom, PrimitiveExpression.Atom.eval, PrimitiveExpression.collection, SetExpr.eval,
      Option.map_some, Option.getD_some, ↓reduceIte]
    exact ⟨Sum.inl 4, ⟨by simp [Structural.observed, toTrace, mkAdsState], .refl⟩⟩

/-- Nested 2-element universal quantifier (`{15, 8}`) + nested state-local `let`
(`s = speed.dref`, `lim = 10`) + `ite` over `X (stateLocal)`:
for every `x ∈ {15, 8}`, if `10 < x` then `X (speed < s)` else `X (¬ (10 < speed))`. -/
def adsNestedAllLetIte : Formula (PrimitiveExpression.Atom (Fin 8)) (CollectionExpr (Fin 8)) 0 :=
  .quant .all (.union (.literal 15) (.literal 8))
    (.letSet (.set adsEgoSpeedExpr)
      (.letSet (.literal 10)
        (.ite (.atom (.less (.extract (.set (.var 0))) (.extract (.set (.var 2)))))
          (.next (.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 1))))))
          (.next (.not (.atom (.less (.extract (.set (.var 0))) (.extract (.set adsEgoSpeedExpr)))))))))

theorem adsNestedAllLetIte_isOneStep : SafetyDuality.IsOneStep adsNestedAllLetIte := by
  simp [adsNestedAllLetIte, SafetyDuality.IsOneStep, SafetyDuality.IsStateLocal]

-- [utest->req~behavioral-k-induction~1]
/-- Real 2-element `all` + nested `let` + `ite` over `X (stateLocal)` with strict `extract`:
- Holds on `15 → 9` (exercises BOTH `then` for `x = 15` (`9 < 15`) and `else` for `x = 8` (`¬ (10 < 9)`)).
- Fails on `15 → 12` (the `x = 8` element violates `¬ (10 < 12)`), proving both elements are checked. -/
theorem oneStep_nested_all_let_ite_two_element :
    let s15 := mkAdsState true true true true (some 15)
    let s9 := mkAdsState true true true true (some 9)
    let s12 := mkAdsState true true true true (some 12)
    SafetyDuality.IsOneStep adsNestedAllLetIte ∧
    SafetyDuality.evalOneStepSatisfies adsPool adsObs adsNestedAllLetIte adsNestedAllLetIte_isOneStep
      true (.closed (Sum.inl 1)) s15 s9 ∧
    ¬ SafetyDuality.evalOneStepSatisfies adsPool adsObs adsNestedAllLetIte adsNestedAllLetIte_isOneStep
      true (.closed (Sum.inl 1)) s15 s12 := by
  dsimp only
  have hdom_all : adsObs.domain (.union (.literal 15) (.literal 8)) (Environment.closed (Sum.inl 1))
      (mkAdsState true true true true (some 15)) = some ({Sum.inr 15} ∪ {Sum.inr 8}) := by
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.collection, adsIntegers, Constraints.lift₂]
  have hsp15 : ∀ x : AdsObject, adsObs.domain (.set adsEgoSpeedExpr) ((Environment.closed (Sum.inl 1)).push {x})
      (mkAdsState true true true true (some 15)) = some {Sum.inr 15} :=
    fun x => congrArg some (mkAdsState_speed_some true true true true 15 ((Environment.closed (Sum.inl 1)).push {x}) rfl)
  have hlim : ∀ (x : AdsObject) (S : Set AdsObject),
      adsObs.domain (.literal 10) (((Environment.closed (Sum.inl 1)).push {x}).push S)
      (mkAdsState true true true true (some 15)) = some {Sum.inr 10} :=
    fun _ _ => by simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.collection, adsIntegers]
  have hlt_atom : ∀ (x : AdsObject) (z : Int),
      adsObs.atom (.less (.extract (.set adsEgoSpeedExpr)) (.extract (.set (.var 1))))
        ((((Environment.closed (Sum.inl 1)).push {x}).push {Sum.inr 15}).push {Sum.inr 10})
        (mkAdsState true true true true (some z)) = some (z < 15) := by
    intro x z
    have hsp := mkAdsState_speed_some true true true true z
      ((((Environment.closed (Sum.inl 1)).push {x}).push {Sum.inr 15}).push {Sum.inr 10}) rfl
    have hlk : ((((Environment.closed (Sum.inl 1)).push {x}).push {Sum.inr 15}).push {Sum.inr 10}).lookup 1 =
        {Sum.inr 15} := rfl
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      hsp, SetExpr.eval, hlk, ads_extract_singleton, Constraints.lift₂]
  have hlim_lt_atom : ∀ (x : AdsObject) (z : Int),
      adsObs.atom (.less (.extract (.set (.var 0))) (.extract (.set adsEgoSpeedExpr)))
        ((((Environment.closed (Sum.inl 1)).push {x}).push {Sum.inr 15}).push {Sum.inr 10})
        (mkAdsState true true true true (some z)) = some (10 < z) := by
    intro x z
    have hsp := mkAdsState_speed_some true true true true z
      ((((Environment.closed (Sum.inl 1)).push {x}).push {Sum.inr 15}).push {Sum.inr 10}) rfl
    simp [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      hsp, SetExpr.eval, ads_extract_singleton, Constraints.lift₂]
  have hcond_atom : ∀ (z : Int),
      adsObs.atom (.less (.extract (.set (.var 0))) (.extract (.set (.var 2))))
        ((((Environment.closed (Sum.inl 1)).push {Sum.inr z}).push {Sum.inr 15}).push {Sum.inr 10})
        (mkAdsState true true true true (some 15)) = some (10 < z) := by
    intro z
    simp only [adsObs, StateLocalPartialObs.primitives, PrimitiveExpression.Atom.eval,
      PrimitiveExpression.integer, PrimitiveExpression.integerValue, PrimitiveExpression.collection,
      SetExpr.eval, Environment.push_zero, ads_extract_singleton, Constraints.lift₂,
      Option.bind_some, Option.map_some]
    change Option.map (fun x2 => 10 < x2)
      (Option.map ULift.down (Option.map ULift.up (adsIntegers.extract {Sum.inr z}))) = some (10 < z)
    rw [ads_extract_singleton]
    rfl
  refine ⟨adsNestedAllLetIte_isOneStep, ?_, ?_⟩
  · -- Holds on `15 → 9` for both `x = 15` and `x = 8`.
    constructor
    · refine ⟨{Sum.inr 15} ∪ {Sum.inr 8}, hdom_all, fun x hx => ?_⟩
      refine ⟨{Sum.inr 15}, hsp15 x, {Sum.inr 10}, hlim x _, ?_, ?_, ?_⟩
      · rcases hx with hx15 | hx8
        · have hx' : x = Sum.inr 15 := Set.mem_singleton_iff.mp hx15
          subst hx'
          exact ⟨_, hcond_atom 15⟩
        · have hx' : x = Sum.inr 8 := Set.mem_singleton_iff.mp hx8
          subst hx'
          exact ⟨_, hcond_atom 8⟩
      · intro _
        exact ⟨_, hlt_atom x 9⟩
      · intro _
        exact ⟨_, hlim_lt_atom x 9⟩
    · intro x hx
      rw [hdom_all, Option.getD_some] at hx
      simp only [SafetyDuality.evalOneStepDenote, polarity,
        hsp15 x, hlim x _, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
      rcases hx with hx15 | hx8
      · have hx' : x = Sum.inr 15 := Set.mem_singleton_iff.mp hx15
        subst hx'
        constructor
        · right
          intro _
          rw [hlt_atom (Sum.inr 15) 9, Option.getD_some]
          omega
        · left
          rw [hcond_atom 15, Option.getD_some]
          omega
      · have hx' : x = Sum.inr 8 := Set.mem_singleton_iff.mp hx8
        subst hx'
        constructor
        · left
          rw [hcond_atom 8, Option.getD_some]
          omega
        · right
          intro _
          rw [hlim_lt_atom (Sum.inr 8) 9, Option.getD_some]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          omega
  · -- Fails on `15 → 12` at `x = 8` (`¬ (10 < 12)` fails).
    rintro ⟨_, hall⟩
    have h8_mem : (Sum.inr 8 : AdsObject) ∈ (adsObs.domain (.union (.literal 15) (.literal 8))
        (Environment.closed (Sum.inl 1)) (mkAdsState true true true true (some 15))).getD ∅ := by
      rw [hdom_all, Option.getD_some]
      exact Or.inr rfl
    have h8 := (hall (Sum.inr 8) h8_mem).2
    simp only [SafetyDuality.evalOneStepDenote, polarity,
      hsp15 (Sum.inr 8), hlim (Sum.inr 8) _, Option.getD_some, ↓reduceIte] at h8
    rcases h8 with hcond | helse
    · rw [hcond_atom 8, Option.getD_some] at hcond
      omega
    · have hpar : stateParentPresent adsPool (Sum.inl 1) (mkAdsState true true true true (some 12)) :=
        Or.inr ⟨Sum.inl 0, rfl, by simp [mkAdsState]⟩
      have hbad := helse hpar
      rw [hlim_lt_atom (Sum.inr 8) 12, Option.getD_some] at hbad
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbad
      omega

end OneStepGuardedSafetyExamples

end Clafer.Behavioral.KInductionExamples