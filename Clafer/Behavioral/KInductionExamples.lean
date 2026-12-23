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

/-- Toy atoms for the unbounded-`Int` ADS deceleration model (`#433`):
- `mrmActive`: state-local mode guard at frame `t`
- `varPos i`: captured numeric variable `i` is `> 0`
- `speedLtVar i`: current speed is strictly `<` captured variable `i`
- `undefAtom`: strictly undefined partial atom (`none`) for D3 boundary tests. -/
inductive AdsAtom : Nat → Type where
  | mrmActive : AdsAtom n
  | varPos (i : Fin n) : AdsAtom n
  | speedLtVar (i : Fin n) : AdsAtom n
  | speedLeVar (i : Fin n) : AdsAtom n
  | varGtVar (i j : Fin n) : AdsAtom n
  | pAtom : AdsAtom n
  | qAtom : AdsAtom n
  | undefAtom : AdsAtom n

inductive AdsDomain : Nat → Type where
  | egoSpeed : AdsDomain n
  | egoLimit : AdsDomain n
  | allAgents : AdsDomain n

/-- Identities pool for the ADS deceleration witnesses:
`inl 0` is synthetic root, `inl 1` is `Ego` (parent = root), `inl 2` is `Child`
(parent = `Ego`, allowing T2 parent-death cancellation tests when `Ego` leaves `live`),
`inr z` encodes unbounded mathematical integers `z : Int`. -/
def adsIds : Identities (Fin 3) PrimitiveExpressionExamples.Object where
  root := Sum.inl 0
  directType := fun x => match x with
    | Sum.inl 0 => 0
    | Sum.inl _ => 1
    | Sum.inr _ => 2
  parent := fun x => match x with
    | Sum.inl 0 => none
    | Sum.inl 1 => some (Sum.inl 0)
    | Sum.inl 2 => some (Sum.inl 1)
    | Sum.inr _ => some (Sum.inl 0)

/-- Current integer speed extracted from `s.deref 1 (Sum.inl 1)` (unique target). -/
noncomputable def adsSpeedSet (s : TraceState (Fin 3) PrimitiveExpressionExamples.Object) :
    Set PrimitiveExpressionExamples.Object :=
  {y | s.deref 1 (Sum.inl 1) y}

/-- State-local partial observation for the unbounded-`Int` ADS deceleration model. -/
noncomputable def adsObs :
    StateLocalPartialObs AdsAtom AdsDomain (Fin 3) PrimitiveExpressionExamples.Object where
  atom := fun {n} a ρ s => by
    classical
    exact match a with
      | .mrmActive => some (Sum.inl 2 ∈ s.live)
      | .varPos i => some (∃ z : Int, ρ.lookup i = {Sum.inr z} ∧ 0 < z)
      | .speedLtVar i => some (∀ y ∈ adsSpeedSet s, ∀ z : Int, ρ.lookup i = {Sum.inr z} →
          ∃ v : Int, y = Sum.inr v ∧ v < z)
      | .speedLeVar i => some (∀ y ∈ adsSpeedSet s, ∀ z : Int, ρ.lookup i = {Sum.inr z} →
          ∃ v : Int, y = Sum.inr v ∧ v ≤ z)
      | .varGtVar i j => some (∃ z w : Int, ρ.lookup i = {Sum.inr z} ∧ ρ.lookup j = {Sum.inr w} ∧ w < z)
      | .pAtom => some (Sum.inl 1 ∈ s.live)
      | .qAtom => some (Sum.inl 2 ∈ s.live)
      | .undefAtom => none
  domain := fun {n} d _ s =>
    match d with
    | .egoSpeed => some (adsSpeedSet s)
    | .egoLimit => some {Sum.inr 10}
    | .allAgents => some {Sum.inl 1}

/-- The ADS TOR/deceleration assertion from #433:
`let s = Ego.speed.dref in ((Ego.mode.mrmActive && s > 0) => X (Ego.speed < s))`. -/
def adsDecelAssertion : Formula AdsAtom AdsDomain 0 :=
  .letSet .egoSpeed
    (.implies (.and (.atom .mrmActive) (.atom (.varPos 0)))
      (.next (.atom (.speedLtVar 0))))

theorem adsDecelAssertion_isOneStep : SafetyDuality.IsOneStep adsDecelAssertion :=
  ⟨⟨trivial, trivial⟩, trivial⟩

/-- Unbounded-`Int` ADS transition system: `speed : Int` can take any nonnegative value
(infinite state space), and whenever `mrmActive` holds (`Sum.inl 2 ∈ s.live`) with
`speed > 0`, the next state strictly decelerates (`v' < v`). -/
def adsDecelSystem : System (TraceState (Fin 3) PrimitiveExpressionExamples.Object) where
  init s :=
    Sum.inl 0 ∈ s.live ∧ Sum.inl 1 ∈ s.live ∧
    ∃ v : Int, 0 ≤ v ∧ adsSpeedSet s = {Sum.inr v}
  trans s s' :=
    Sum.inl 0 ∈ s.live ∧ Sum.inl 0 ∈ s'.live ∧
    Sum.inl 1 ∈ s.live ∧ Sum.inl 1 ∈ s'.live ∧
    ∃ v v' : Int,
      adsSpeedSet s = {Sum.inr v} ∧ adsSpeedSet s' = {Sum.inr v'} ∧
      (Sum.inl 2 ∈ s.live → 0 < v → v' < v)

-- [utest->req~behavioral-k-induction~1]
/-- Unbounded-`Int` ADS deceleration safety proved at `k = 1` via deterministic
`SafetySpec.ofOneStep` (no finite-state `l2s` fallback needed even though `speed : Int`
is unbounded). -/
theorem adsDecel_oneStep_kInduction_proves :
    let ctx : TraceState (Fin 3) PrimitiveExpressionExamples.Object →
        Set PrimitiveExpressionExamples.Object := fun _ => {Sum.inl 1}
    let spec := SafetySpec.ofOneStep adsIds adsObs ctx adsDecelAssertion adsDecelAssertion_isOneStep
    let mon := spec.compile adsIds adsObs.checked
    let ts := adsDecelSystem.extendDet mon.m0 mon.mStep
    let P := fun p => mon.out p.1 p.2
    ts.BaseHolds P 1 ∧ ts.SimpleStepObs id P 1 ∧
    (∀ σ, adsDecelSystem.IsRun σ →
      (⟨fun τ' t => ctx (ofTrace τ' t), adsDecelAssertion⟩ :
        Properties.Constraint (Fin 3) AdsAtom AdsDomain PrimitiveExpressionExamples.Object).Holds
        (toTrace adsIds σ) (adsObs.toPartial (toTrace adsIds σ))) := by
  let ctx : TraceState (Fin 3) PrimitiveExpressionExamples.Object →
      Set PrimitiveExpressionExamples.Object := fun _ => {Sum.inl 1}
  let spec := SafetySpec.ofOneStep adsIds adsObs ctx adsDecelAssertion adsDecelAssertion_isOneStep
  let mon := spec.compile adsIds adsObs.checked
  let ts := adsDecelSystem.extendDet mon.m0 mon.mStep
  let P := fun p : TraceState (Fin 3) PrimitiveExpressionExamples.Object × mon.Aux => mon.out p.1 p.2
  have hbase : ts.BaseHolds P 1 := by
    intro p k hk hpath
    have hk0 : k = 0 := by omega
    subst hk0
    have hq0 : (p 0).2 = PropBox.mk True := hpath.1.2
    change (p 0).2.val
    rw [hq0]
    trivial
  have hstep : ts.SimpleStepObs id P 1 := by
    intro p hp _ _
    have htr := hp 0 (by omega)
    have hq1 : (p 1).2 = mon.mStep (p 0).1 (p 0).2 (p 1).1 := htr.2
    change (p 1).2.val
    rw [hq1]
    intro x hx _
    have hx1 : x = Sum.inl 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    obtain ⟨_, _, _, _, v, v', hs0, hs1, hdec⟩ := htr.1
    constructor
    · refine ⟨adsSpeedSet (p 0).1, rfl, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, fun _ => ⟨_, rfl⟩⟩
    · by_cases hmrm : Sum.inl 2 ∈ (p 0).1.live
      · by_cases hpos : 0 < v
        · right
          intro _ y hy z hz
          have hzv : z = v := by
            have heq : ({Sum.inr v} : Set PrimitiveExpressionExamples.Object) = {Sum.inr z} :=
              hs0.symm.trans hz
            have hmem : (Sum.inr v : PrimitiveExpressionExamples.Object) ∈ ({Sum.inr z} : Set PrimitiveExpressionExamples.Object) :=
              heq ▸ Set.mem_singleton _
            exact (Sum.inr.inj (Set.mem_singleton_iff.mp hmem)).symm
          subst hzv
          have hyv : y = Sum.inr v' := Set.mem_singleton_iff.mp (hs1 ▸ hy)
          exact ⟨v', hyv, hdec hmrm hpos⟩
        · left
          right
          rintro ⟨z, hz, hzpos⟩
          have heq : ({Sum.inr v} : Set PrimitiveExpressionExamples.Object) = {Sum.inr z} :=
            hs0.symm.trans hz
          have hmem : (Sum.inr v : PrimitiveExpressionExamples.Object) ∈ ({Sum.inr z} : Set PrimitiveExpressionExamples.Object) :=
            heq ▸ Set.mem_singleton _
          have hzv : v = z := Sum.inr.inj (Set.mem_singleton_iff.mp hmem)
          omega
      · left
        left
        exact hmrm
  refine ⟨hbase, hstep, fun σ hσ => ?_⟩
  have hreach : ts.ReachInvariant P :=
    ts.kInduction_obs_sound (ts.obsCongruence_id P) hbase hstep
  have hrun : ts.IsRun (fun t => (σ t, System.detSeq mon.m0 mon.mStep σ t)) :=
    adsDecelSystem.extendDet_lift hσ
  have hholds : spec.Holds adsIds adsObs.checked σ :=
    (SafetySpec.compile_exact adsIds adsObs.checked σ spec).mp
      (fun t => hreach _ ⟨t, _, ⟨hrun.1, fun i _ => hrun.2 i⟩, rfl⟩)
  exact (SafetySpec.ofOneStep_holds_iff adsIds adsObs ctx adsDecelAssertion
    adsDecelAssertion_isOneStep (toTrace adsIds σ) rfl).mp hholds

-- [utest->req~behavioral-k-induction~1]
/-- Signed T2 parent-lifetime cancellation for `X p => X q` (`gsdlab/chocosolver#186`)
and `!(X p)` under `SafetySpec.ofOneStep`:
- When `Child` (`Sum.inl 2`)'s parent `Ego` (`Sum.inl 1`) dies at `t + 1`, BOTH
  `!(X p)` and `X p => X q` (and even `X undef => X undef`) are strictly `Defined`
  and `Satisfies ... true` (unlike classical negation `¬ (X p)`, which would fail!).
- When parent survives (`Sum.inl 1 ∈ s'.live`), `X p => X q` holds iff `p(s') → q(s')`. -/
theorem oneStep_t2_cancellation_and_next_imp :
    let fNegNext : Formula AdsAtom AdsDomain 0 := .not (.next (.atom .pAtom))
    let fNextImp : Formula AdsAtom AdsDomain 0 := .implies (.next (.atom .pAtom)) (.next (.atom .qAtom))
    let fNextUndef : Formula AdsAtom AdsDomain 0 := .implies (.next (.atom .undefAtom)) (.next (.atom .undefAtom))
    let sParentAlive : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, fun _ _ _ => False⟩
    let sParentDead : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨{Sum.inl 0}, fun _ _ _ => False⟩
    let sOnlyEgo : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨{Sum.inl 0, Sum.inl 1}, fun _ _ _ => False⟩
    SafetyDuality.evalOneStepSatisfies adsIds adsObs fNegNext trivial true (.closed (Sum.inl 2))
      sParentAlive sParentDead ∧
    SafetyDuality.evalOneStepSatisfies adsIds adsObs fNextUndef ⟨trivial, trivial⟩ true (.closed (Sum.inl 2))
      sParentAlive sParentDead ∧
    ¬ SafetyDuality.evalOneStepDefined adsIds adsObs fNextUndef ⟨trivial, trivial⟩ (.closed (Sum.inl 2))
      sParentAlive sParentAlive ∧
    ¬ SafetyDuality.evalOneStepSatisfies adsIds adsObs fNextImp ⟨trivial, trivial⟩ true (.closed (Sum.inl 2))
      sParentAlive sOnlyEgo ∧
    SafetyDuality.evalOneStepSatisfies adsIds adsObs fNextImp ⟨trivial, trivial⟩ true (.closed (Sum.inl 2))
      sParentAlive sParentAlive := by
  let sParentAlive : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨{Sum.inl 0, Sum.inl 1, Sum.inl 2}, fun _ _ _ => False⟩
  let sParentDead : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨{Sum.inl 0}, fun _ _ _ => False⟩
  let sOnlyEgo : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨{Sum.inl 0, Sum.inl 1}, fun _ _ _ => False⟩
  have hdead : ¬ stateParentPresent adsIds (Sum.inl 2) sParentDead := by
    rintro (hroot | ⟨p, hp, hlive⟩)
    · cases hroot
    · simp only [adsIds, Option.some.injEq] at hp
      subst hp
      simp [sParentDead] at hlive
  have halive : stateParentPresent adsIds (Sum.inl 2) sParentAlive :=
    Or.inr ⟨Sum.inl 1, rfl, by simp [sParentAlive]⟩
  have honly : stateParentPresent adsIds (Sum.inl 2) sOnlyEgo :=
    Or.inr ⟨Sum.inl 1, rfl, by simp [sOnlyEgo]⟩
  refine ⟨⟨fun hp => absurd hp hdead, fun hp => absurd hp hdead⟩,
    ⟨⟨fun hp => absurd hp hdead, fun hp => absurd hp hdead⟩, Or.inl (fun hp => absurd hp hdead)⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨hd, _⟩
    obtain ⟨p, hp⟩ := hd halive
    simp [adsObs] at hp
  · rintro ⟨_, himp⟩
    rcases himp with hnp | hq
    · have hp := hnp honly
      simp only [SafetyDuality.evalStateLocalDenote, polarity, adsObs, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte] at hp
      exact hp (by simp)
    · have hq' := hq honly
      simp only [SafetyDuality.evalStateLocalDenote, polarity, adsObs, Option.getD_some,
        ↓reduceIte] at hq'
      simp at hq'
  · refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, Or.inr (fun _ => ?_)⟩
    simp [SafetyDuality.evalStateLocalDenote, polarity, adsObs]

-- [utest->req~behavioral-k-induction~1]
/-- Nested `all` + nested state-local `let` + `ite` over `X (stateLocal)` is in
`IsOneStep` and compiles via `SafetySpec.ofOneStep` with exact agreement, while
an undefined state-local guard (`undefAtom => X p`) is rejected by strict `Defined`. -/
theorem oneStep_nested_all_let_ite_and_undef_guard :
    let fNested : Formula AdsAtom AdsDomain 0 :=
      .quant .all .allAgents
        (.letSet .egoSpeed
          (.letSet .egoLimit
            (.ite (.atom (.varGtVar 1 0))
              (.next (.atom (.speedLtVar 1)))
              (.next (.atom (.speedLeVar 0))))))
    let fUndefGuard : Formula AdsAtom AdsDomain 0 :=
      .letSet .egoSpeed (.implies (.atom .undefAtom) (.next (.atom .pAtom)))
    let s0 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨{Sum.inl 0, Sum.inl 1}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 15⟩
    let s1 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
      ⟨{Sum.inl 0, Sum.inl 1}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 12⟩
    SafetyDuality.IsOneStep fNested ∧
    SafetyDuality.evalOneStepSatisfies adsIds adsObs fNested ⟨trivial, trivial, trivial⟩ true
      (.closed (Sum.inl 0)) s0 s1 ∧
    ¬ SafetyDuality.evalOneStepDefined adsIds adsObs fUndefGuard ⟨trivial, trivial⟩
      (.closed (Sum.inl 0)) s0 s1 := by
  let s0 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨{Sum.inl 0, Sum.inl 1}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 15⟩
  let s1 : TraceState (Fin 3) PrimitiveExpressionExamples.Object :=
    ⟨{Sum.inl 0, Sum.inl 1}, fun d x y => d = 1 ∧ x = Sum.inl 1 ∧ y = Sum.inr 12⟩
  have hs0 : adsSpeedSet s0 = {Sum.inr 15} := by
    ext y; simp [adsSpeedSet, s0]
  have hs1 : adsSpeedSet s1 = {Sum.inr 12} := by
    ext y; simp [adsSpeedSet, s1]
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · constructor
    · refine ⟨{Sum.inl 1}, rfl, fun _ _ => ⟨adsSpeedSet s0, rfl, {Sum.inr 10}, rfl,
        ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩⟩
    · intro x _
      constructor
      · right
        intro _ y hy z hz
        have h15 : z = 15 := by
          have heq : ({Sum.inr 15} : Set PrimitiveExpressionExamples.Object) = {Sum.inr z} :=
            hs0.symm.trans hz
          exact (Sum.inr.inj (Set.mem_singleton_iff.mp (heq ▸ Set.mem_singleton _))).symm
        subst h15
        have h12 : y = Sum.inr 12 := Set.mem_singleton_iff.mp (hs1 ▸ hy)
        exact ⟨12, h12, by omega⟩
      · left
        refine ⟨15, 10, hs0, rfl, by omega⟩
  · rintro ⟨_, _, ⟨⟨p, hp⟩, _⟩⟩
    simp [adsObs] at hp

end OneStepGuardedSafetyExamples

end Clafer.Behavioral.KInductionExamples