module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Find

/-!
# Symbolic transition systems and k-induction

Unbounded verification primitives over arbitrary (possibly infinite) state spaces:
runs, reachability, bounded model checking (BMC), k-induction with plain and
observationally-quotiented simple paths, over-approximation monotonicity,
finite-state completeness, and certified infinite-trace counterexamples via
left-totality or lasso suffixes.

References:
- Sheeran, Singh, Stålmarck, *Checking Safety Properties Using Induction and a
  SAT-Solver*, FMCAD 2000.
- de Moura, Rueß, Sorea, *Bounded Model Checking and Induction: From Refutation
  to Verification*, CAV 2003.
- Biere, Artho, Schuppan, *Liveness Checking as Safety Checking*, FMICS 2002
  (finite-state lasso soundness boundary).
-/

@[expose] public section
namespace Clafer.Behavioral.TransitionSystem

universe u v

-- [impl->req~behavioral-k-induction~1]
/-- A symbolic transition system over an arbitrary (possibly infinite) state space. -/
structure System (S : Type u) where
  init : S → Prop
  trans : S → S → Prop

namespace System
variable {S : Type u} {O : Type v} (ts : System S)

/-- A finite valid path of `k` transitions (`k + 1` states, indices `0 .. k`). -/
def IsPath (k : Nat) (p : Nat → S) : Prop :=
  ∀ i, i < k → ts.trans (p i) (p (i + 1))

/-- A finite path of `k` transitions starting in an initial state. -/
def IsInitPath (k : Nat) (p : Nat → S) : Prop :=
  ts.init (p 0) ∧ ts.IsPath k p

/-- An infinite valid execution starting in an initial state. -/
def IsRun (σ : Nat → S) : Prop :=
  ts.init (σ 0) ∧ ∀ t, ts.trans (σ t) (σ (t + 1))

/-- Reachable in exactly `n` transitions from an initial state. -/
def ReachableAt (n : Nat) (s : S) : Prop :=
  ∃ p : Nat → S, ts.IsInitPath n p ∧ p n = s

/-- Reachable in finitely many transitions from an initial state. -/
def Reachable (s : S) : Prop :=
  ∃ n, ts.ReachableAt n s

/-- Safety invariance over all infinite runs of `ts`. -/
def Invariant (P : S → Prop) : Prop :=
  ∀ σ, ts.IsRun σ → ∀ t, P (σ t)

/-- Safety invariance over all finitely reachable states (including dead ends). -/
def ReachInvariant (P : S → Prop) : Prop :=
  ∀ s, ts.Reachable s → P s

-- [proof->req~behavioral-k-induction~1]
theorem IsRun.isInitPath {ts : System S} {σ : Nat → S} (h : ts.IsRun σ) (k : Nat) : ts.IsInitPath k σ :=
  ⟨h.1, fun i _ => h.2 i⟩

theorem IsRun.reachable {ts : System S} {σ : Nat → S} (h : ts.IsRun σ) (t : Nat) : ts.Reachable (σ t) :=
  ⟨t, σ, h.isInitPath t, rfl⟩

theorem invariant_of_reachInvariant {P : S → Prop} (h : ts.ReachInvariant P) :
    ts.Invariant P :=
  fun _ hσ t => h _ (hσ.reachable t)

-- [impl->req~behavioral-k-induction~1]
/-- Observational equivalence congruence on `ts` and `P`.
Allows `SimplePath` to canonicalize unobservable state components (such as
absent-slot references in SMT encodings) without losing soundness or finite
completeness over the observable quotient `O`. -/
structure ObsCongruence (P : S → Prop) (obs : S → O) : Prop where
  pred : ∀ s₁ s₂, obs s₁ = obs s₂ → (P s₁ ↔ P s₂)
  trans : ∀ s₁ s₂ s', obs s₁ = obs s₂ → (ts.trans s₁ s' ↔ ts.trans s₂ s')

theorem obsCongruence_id (P : S → Prop) : ts.ObsCongruence P _root_.id where
  pred _ _ h := by subst h; rfl
  trans _ _ _ h := by subst h; rfl

/-- Loop-freeness over `0 .. k` up to an observational projection `obs`. -/
def SimplePathObs (obs : S → O) (k : Nat) (p : Nat → S) : Prop :=
  ∀ i j, i < j → j ≤ k → obs (p i) ≠ obs (p j)

/-- Ordinary loop-free path over `0 .. k`. -/
abbrev SimplePath (k : Nat) (p : Nat → S) : Prop :=
  SimplePathObs _root_.id k p

/-- BMC base obligation: no initial path of length `< k` violates `P`. -/
def BaseHolds (P : S → Prop) (k : Nat) : Prop :=
  ∀ p m, m < k → ts.IsInitPath m p → P (p m)

/-- Plain k-induction step without simple-path restriction. -/
def StepHolds (P : S → Prop) (k : Nat) : Prop :=
  ∀ p, ts.IsPath k p → (∀ i, i < k → P (p i)) → P (p k)

/-- k-induction step with observationally loop-free simple paths. -/
def SimpleStepObs (obs : S → O) (P : S → Prop) (k : Nat) : Prop :=
  ∀ p, ts.IsPath k p → SimplePathObs obs k p → (∀ i, i < k → P (p i)) → P (p k)

/-- Standard k-induction step with exact-state simple paths. -/
abbrev SimpleStepHolds (P : S → Prop) (k : Nat) : Prop :=
  ts.SimpleStepObs _root_.id P k

-- [proof->req~behavioral-k-induction~1]
/-- Any shortest reachable violation of `P` is observationally loop-free and
satisfies `P` on every strictly earlier position. Works on arbitrary
(possibly infinite) state spaces. -/
theorem shortest_violation_simple {P : S → Prop} {obs : S → O}
    (hcong : ts.ObsCongruence P obs)
    (hfail : ¬ ts.ReachInvariant P) :
    ∃ n p, ts.IsInitPath n p ∧ SimplePathObs obs n p ∧
      (∀ i, i < n → P (p i)) ∧ ¬ P (p n) := by
  classical
  have hex : ∃ n, ∃ p, ts.IsInitPath n p ∧ ¬ P (p n) := by
    simp only [ReachInvariant, Reachable, ReachableAt, not_forall] at hfail
    obtain ⟨s, ⟨n, p, hp, rfl⟩, hnp⟩ := hfail
    exact ⟨n, p, hp, hnp⟩
  let n := Nat.find hex
  obtain ⟨p, hp, hnp⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < n → ∀ q, ts.IsInitPath m q → P (q m) := by
    intro m hm q hq
    by_contra hnq
    exact Nat.find_min hex hm ⟨q, hq, hnq⟩
  have hprev : ∀ i, i < n → P (p i) := by
    intro i hi
    exact hmin i hi p ⟨hp.1, fun t ht => hp.2 t (Nat.lt_trans ht hi)⟩
  refine ⟨n, p, hp, ?_, hprev, hnp⟩
  intro i j hij hjn heq
  rcases Nat.eq_or_lt_of_le hjn with rfl | hjlt
  · exact hnp ((hcong.pred (p i) (p n) heq).mp (hprev i hij))
  · -- Splice out the cycle `i .. j - 1` to obtain a strictly shorter init path to `p n`.
    let d := j - i
    let m := n - d
    let q : Nat → S := fun t => if t ≤ i then p t else p (t + d)
    have hmn : m < n := by omega
    have hq_init : ts.init (q 0) := by
      simpa [q] using hp.1
    have hq_path : ts.IsPath m q := by
      intro t ht
      by_cases hti : t < i
      · have h1 : t ≤ i := Nat.le_of_lt hti
        have h2 : t + 1 ≤ i := hti
        simpa [q, h1, h2] using hp.2 t (by omega)
      · by_cases hteq : t = i
        · have h1 : t ≤ i := by omega
          have h2 : ¬ (t + 1 ≤ i) := by omega
          have hstep : ts.trans (p j) (p (j + 1)) := hp.2 j hjlt
          have hshift : t + 1 + d = j + 1 := by omega
          have hpi : p t = p i := congrArg p hteq
          simpa [q, h1, h2, hshift, hpi] using (hcong.trans (p i) (p j) (p (j + 1)) heq).mpr hstep
        · have h1 : ¬ (t ≤ i) := by omega
          have h2 : ¬ (t + 1 ≤ i) := by omega
          have hshift : t + 1 + d = (t + d) + 1 := by omega
          simpa [q, h1, h2, hshift] using hp.2 (t + d) (by omega)
    have hqm : q m = p n := by
      have hmi : ¬ (m ≤ i) := by omega
      have hmn_eq : m + d = n := by omega
      simp [q, hmi, hmn_eq]
    exact hnp (hqm ▸ hmin m hmn q ⟨hq_init, hq_path⟩)

/-- Soundness of observationally loop-free k-induction over arbitrary state spaces. -/
theorem kInduction_obs_sound {P : S → Prop} {obs : S → O} {k : Nat}
    (hcong : ts.ObsCongruence P obs)
    (hbase : ts.BaseHolds P k)
    (hstep : ts.SimpleStepObs obs P k) :
    ts.ReachInvariant P := by
  by_contra hfail
  obtain ⟨n, p, hp, hsimple, hprev, hnp⟩ := ts.shortest_violation_simple hcong hfail
  by_cases hnk : n < k
  · exact hnp (hbase p n hnk hp)
  · let offset := n - k
    let q : Nat → S := fun i => p (offset + i)
    have hq_path : ts.IsPath k q := by
      intro i hi
      have hidx : offset + i + 1 = offset + (i + 1) := by omega
      simpa [q, hidx] using hp.2 (offset + i) (by omega)
    have hq_simple : SimplePathObs obs k q := by
      intro i j hij hjk
      exact hsimple (offset + i) (offset + j) (by omega) (by omega)
    have hq_prev : ∀ i, i < k → P (q i) := by
      intro i hi
      exact hprev (offset + i) (by omega)
    have hqk : q k = p n := by
      have : offset + k = n := by omega
      simp [q, this]
    exact hnp (hqk ▸ hstep q hq_path hq_simple hq_prev)

theorem kInduction_obs_invariant {P : S → Prop} {obs : S → O} {k : Nat}
    (hcong : ts.ObsCongruence P obs)
    (hbase : ts.BaseHolds P k)
    (hstep : ts.SimpleStepObs obs P k) :
    ts.Invariant P :=
  ts.invariant_of_reachInvariant (ts.kInduction_obs_sound hcong hbase hstep)

theorem kInduction_simple_sound {P : S → Prop} {k : Nat}
    (hbase : ts.BaseHolds P k)
    (hstep : ts.SimpleStepHolds P k) :
    ts.ReachInvariant P :=
  ts.kInduction_obs_sound (ts.obsCongruence_id P) hbase hstep

theorem kInduction_sound {P : S → Prop} {k : Nat}
    (hbase : ts.BaseHolds P k)
    (hstep : ts.StepHolds P k) :
    ts.ReachInvariant P :=
  ts.kInduction_simple_sound hbase (fun p hp _ hprev => hstep p hp hprev)

/-- Simultaneous / auxiliary-lemma strengthening of k-induction. -/
theorem kInduction_strengthened {P L : S → Prop} {k : Nat}
    (hbase : ts.BaseHolds (fun s => P s ∧ L s) k)
    (hstep : ts.SimpleStepHolds (fun s => P s ∧ L s) k) :
    ts.Invariant P := by
  have h := ts.invariant_of_reachInvariant (ts.kInduction_simple_sound hbase hstep)
  exact fun σ hσ t => (h σ hσ t).1

/-- Completeness of simple-path k-induction whenever the observable quotient `O`
is finite: `SimpleStepObs` holds vacuously at `k = Fintype.card O` by pigeonhole. -/
theorem kInduction_obs_complete [Fintype O] {P : S → Prop} {obs : S → O}
    (hinv : ts.ReachInvariant P) :
    ∃ k, k ≤ Fintype.card O ∧ ts.BaseHolds P k ∧ ts.SimpleStepObs obs P k := by
  refine ⟨Fintype.card O, le_rfl, ?_, ?_⟩
  · intro p m _ hp
    exact hinv (p m) ⟨m, p, hp, rfl⟩
  · intro p _ hsimple _
    exfalso
    have hinj : Function.Injective (fun i : Fin (Fintype.card O + 1) => obs (p i.val)) := by
      intro a b hab
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsimple a.val b.val hlt (Nat.le_of_lt_succ b.isLt) hab
      · exact hsimple b.val a.val hgt (Nat.le_of_lt_succ a.isLt) hab.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
    omega

theorem kInduction_complete [Fintype S] {P : S → Prop}
    (hinv : ts.ReachInvariant P) :
    ∃ k, k ≤ Fintype.card S ∧ ts.BaseHolds P k ∧ ts.SimpleStepHolds P k :=
  ts.kInduction_obs_complete (obs := _root_.id) hinv

-- [impl->req~behavioral-k-induction~1]
/-- Over-approximation relation on the same state space. -/
structure Refines (ts₁ ts₂ : System S) : Prop where
  init : ∀ s, ts₁.init s → ts₂.init s
  trans : ∀ s s', ts₁.trans s s' → ts₂.trans s s'

-- [proof->req~behavioral-k-induction~1]
theorem Refines.isRun {ts₁ ts₂ : System S} (h : Refines ts₁ ts₂) {σ : Nat → S}
    (hσ : ts₁.IsRun σ) : ts₂.IsRun σ :=
  ⟨h.init _ hσ.1, fun t => h.trans _ _ (hσ.2 t)⟩

theorem Refines.invariant {ts₁ ts₂ : System S} (h : Refines ts₁ ts₂) {P : S → Prop}
    (hP : ts₂.Invariant P) : ts₁.Invariant P :=
  fun σ hσ t => hP σ (h.isRun hσ) t

-- [impl->req~behavioral-k-induction~1]
/-- Infinite-suffix extendability, required to certify a finite BMC prefix as an
actual infinite-run counterexample when `ts` may contain declarative dead ends. -/
def HasSuffix (s : S) : Prop :=
  ∃ τ : Nat → S, τ 0 = s ∧ ∀ t, ts.trans (τ t) (τ (t + 1))

def LeftTotal : Prop :=
  ∀ s, ∃ s', ts.trans s s'

def ReachLeftTotal : Prop :=
  ∀ s, ts.Reachable s → ∃ s', ts.trans s s'

/-- A finite lasso suffix starting at `s` and looping back to `states loop`. -/
structure LassoSuffix (s : S) where
  len : Nat
  loop : Nat
  loop_le : loop ≤ len
  states : Nat → S
  start : states 0 = s
  path : ts.IsPath len states
  edge : ts.trans (states len) (states loop)

namespace LassoSuffix
variable {ts} {s : S} (L : ts.LassoSuffix s)

def pos (t : Nat) : Nat :=
  if t ≤ L.len then t else L.loop + (t - L.len - 1) % (L.len - L.loop + 1)

def unfold (t : Nat) : S := L.states (L.pos t)

-- [proof->req~behavioral-k-induction~1]
theorem pos_zero : L.pos 0 = 0 := by simp [pos]

theorem trans_unfold (t : Nat) : ts.trans (L.unfold t) (L.unfold (t + 1)) := by
  unfold unfold pos
  by_cases h1 : t < L.len
  · have hle : t ≤ L.len := Nat.le_of_lt h1
    have hle' : t + 1 ≤ L.len := h1
    simpa [hle, hle'] using L.path t h1
  · by_cases h2 : t = L.len
    · subst h2
      have hgt : ¬ (L.len + 1 ≤ L.len) := by omega
      have hmod : (L.len + 1 - L.len - 1) % (L.len - L.loop + 1) = 0 := by simp
      simpa [le_rfl, hgt, hmod] using L.edge
    · have hgt1 : ¬ (t ≤ L.len) := by omega
      have hgt2 : ¬ (t + 1 ≤ L.len) := by omega
      have hloop : L.loop ≤ L.len := L.loop_le
      let cycle := L.len - L.loop + 1
      have hpos : 0 < cycle := by omega
      let r := (t - L.len - 1) % cycle
      have hr : r < cycle := Nat.mod_lt _ hpos
      have hsucc : t + 1 - L.len - 1 = (t - L.len - 1) + 1 := by omega
      have hmod_step : (t - L.len - 1 + 1) % cycle = (r + 1) % cycle := by
        rw [Nat.add_mod, Nat.add_mod r 1, Nat.mod_mod]
      simp only [hgt1, hgt2, ↓reduceIte, hsucc]
      by_cases hlast : r + 1 = cycle
      · have hmod' : (t - L.len - 1 + 1) % cycle = 0 := by
          rw [hmod_step, hlast, Nat.mod_self]
        have hcur : L.loop + r = L.len := by omega
        simpa [cycle, r, hmod', hcur] using L.edge
      · have hlt : r + 1 < cycle := by omega
        have hmod' : (t - L.len - 1 + 1) % cycle = r + 1 := by
          rw [hmod_step, Nat.mod_eq_of_lt hlt]
        have hidx : L.loop + r < L.len := by omega
        have hidx' : L.loop + (r + 1) = L.loop + r + 1 := by omega
        simpa [cycle, r, hmod', hidx'] using L.path (L.loop + r) hidx

end LassoSuffix

-- [proof->req~behavioral-k-induction~1]
theorem hasSuffix_of_lassoSuffix {s : S} (L : ts.LassoSuffix s) : ts.HasSuffix s :=
  ⟨L.unfold, by simp [LassoSuffix.unfold, LassoSuffix.pos_zero, L.start], L.trans_unfold⟩

theorem hasSuffix_of_reachLeftTotal (hlt : ts.ReachLeftTotal) {s : S} (hr : ts.Reachable s) :
    ts.HasSuffix s := by
  classical
  let step : {x : S // ts.Reachable x} → {x : S // ts.Reachable x} := fun x =>
    let y := Classical.choose (hlt x.val x.property)
    have hxy : ts.trans x.val y := Classical.choose_spec (hlt x.val x.property)
    have hy : ts.Reachable y := by
      obtain ⟨n, p, hp, hpn⟩ := x.property
      refine ⟨n + 1, fun t => if t ≤ n then p t else y, ⟨by simpa using hp.1, ?_⟩, by simp⟩
      intro i hi
      by_cases hin : i < n
      · have h1 : i ≤ n := Nat.le_of_lt hin
        have h2 : i + 1 ≤ n := hin
        simpa [h1, h2] using hp.2 i hin
      · have hieq : i = n := by omega
        subst hieq
        have h2 : ¬ (i + 1 ≤ i) := by omega
        simpa [h2, hpn] using hxy
    ⟨y, hy⟩
  let seq : Nat → {x : S // ts.Reachable x} := Nat.rec ⟨s, hr⟩ (fun _ cur => step cur)
  refine ⟨fun t => (seq t).val, rfl, fun t => ?_⟩
  exact Classical.choose_spec (hlt (seq t).val (seq t).property)

theorem hasSuffix_of_leftTotal (hlt : ts.LeftTotal) (s : S) : ts.HasSuffix s := by
  classical
  let seq : Nat → S := Nat.rec s (fun _ cur => Classical.choose (hlt cur))
  exact ⟨seq, rfl, fun t => Classical.choose_spec (hlt (seq t))⟩

/-- A finite BMC counterexample plus any infinite suffix certifies an actual
infinite-run counterexample to `ts.Invariant P`. -/
theorem bmc_counterexample_of_suffix {P : S → Prop} {k : Nat} {p : Nat → S}
    (hp : ts.IsInitPath k p) (hbad : ¬ P (p k)) (hsuf : ts.HasSuffix (p k)) :
    ∃ σ, ts.IsRun σ ∧ ¬ P (σ k) := by
  obtain ⟨τ, hτ0, hτ⟩ := hsuf
  let σ : Nat → S := fun t => if t ≤ k then p t else τ (t - k)
  refine ⟨σ, ⟨by simpa [σ] using hp.1, ?_⟩, by simp [σ, hbad]⟩
  intro t
  by_cases htk : t < k
  · have h1 : t ≤ k := Nat.le_of_lt htk
    have h2 : t + 1 ≤ k := htk
    simpa [σ, h1, h2] using hp.2 t htk
  · by_cases hteq : t = k
    · subst hteq
      have h2 : ¬ (t + 1 ≤ t) := by omega
      have hsub : t + 1 - t = 1 := by omega
      simpa [σ, h2, hsub, hτ0] using hτ 0
    · have h1 : ¬ (t ≤ k) := by omega
      have h2 : ¬ (t + 1 ≤ k) := by omega
      have hsub : t + 1 - k = (t - k) + 1 := by omega
      simpa [σ, h1, h2, hsub] using hτ (t - k)

theorem bmc_refutes_of_reachLeftTotal {P : S → Prop} {k : Nat} {p : Nat → S}
    (hlt : ts.ReachLeftTotal) (hp : ts.IsInitPath k p) (hbad : ¬ P (p k)) :
    ∃ σ, ts.IsRun σ ∧ ¬ P (σ k) :=
  ts.bmc_counterexample_of_suffix hp hbad (ts.hasSuffix_of_reachLeftTotal hlt ⟨k, p, hp, rfl⟩)

theorem bmc_refutes_of_lassoSuffix {P : S → Prop} {k : Nat} {p : Nat → S}
    (hp : ts.IsInitPath k p) (hbad : ¬ P (p k)) (L : ts.LassoSuffix (p k)) :
    ∃ σ, ts.IsRun σ ∧ ¬ P (σ k) :=
  ts.bmc_counterexample_of_suffix hp hbad (ts.hasSuffix_of_lassoSuffix L)

-- [impl->req~behavioral-k-induction~1]
/-- Lasso-based refutation witness for a liveness property `F (¬ bad)`:
an initial path reaching `loop` followed by a nonempty cycle in `bad`. -/
def HasBadLasso (bad : S → Prop) : Prop :=
  ∃ (prefixLen cycleLen : Nat) (p : Nat → S),
    ts.IsInitPath (prefixLen + cycleLen + 1) p ∧
    p (prefixLen + cycleLen + 1) = p prefixLen ∧
    ∀ t, t ≤ prefixLen + cycleLen → bad (p t)

-- [proof->req~behavioral-k-induction~1]
/-- Finite-state liveness-to-safety (`l2s`) soundness boundary: on a finite state
space, every infinite run staying inside `bad` must revisit a state and hence
admits a bad lasso. Consequently, proving `¬ HasBadLasso ts bad` soundly proves
`∀ σ, ts.IsRun σ → ∃ t, ¬ bad (σ t)`. (See `KInductionExamples` for a countermodel
showing this fails on infinite state spaces such as unbounded integers.) -/
theorem finite_l2s_sound [Fintype S] {bad : S → Prop}
    (hno : ¬ ts.HasBadLasso bad) :
    ∀ σ, ts.IsRun σ → ∃ t, ¬ bad (σ t) := by
  classical
  intro σ hσ
  by_contra hall
  have hbad : ∀ t, bad (σ t) := by
    intro t
    by_contra hnb
    exact hall ⟨t, hnb⟩
  have hnot_inj : ¬ Function.Injective (fun i : Fin (Fintype.card S + 1) => σ i.val) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab, hne⟩ := hnot_inj
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · refine hno ⟨a.val, b.val - a.val - 1, σ, ?_, ?_, fun t _ => hbad t⟩
    · have : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
      rw [this]
      exact hσ.isInitPath b.val
    · have : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
      rw [this]
      exact hab.symm
  · refine hno ⟨b.val, a.val - b.val - 1, σ, ?_, ?_, fun t _ => hbad t⟩
    · have : b.val + (a.val - b.val - 1) + 1 = a.val := by omega
      rw [this]
      exact hσ.isInitPath a.val
    · have : b.val + (a.val - b.val - 1) + 1 = a.val := by omega
      rw [this]
      exact hab

-- [impl->req~behavioral-k-induction~1]
/-- Conservative deterministic extension of `ts` with monitor/latch state `M`
(e.g., `everAlive`, `Previous`, `Since`, or T2-bounded safety-duality monitors). -/
def extendDet {M : Type v} (m0 : S → M) (mStep : S → M → S → M) : System (S × M) where
  init p := ts.init p.1 ∧ p.2 = m0 p.1
  trans p q := ts.trans p.1 q.1 ∧ q.2 = mStep p.1 p.2 q.1

def detSeq {M : Type v} (m0 : S → M) (mStep : S → M → S → M) (σ : Nat → S) : Nat → M :=
  Nat.rec (m0 (σ 0)) (fun t prev => mStep (σ t) prev (σ (t + 1)))

@[simp] theorem detSeq_zero {M : Type v} (m0 : S → M) (mStep : S → M → S → M) (σ : Nat → S) :
    detSeq m0 mStep σ 0 = m0 (σ 0) := rfl

@[simp] theorem detSeq_succ {M : Type v} (m0 : S → M) (mStep : S → M → S → M) (σ : Nat → S) (t : Nat) :
    detSeq m0 mStep σ (t + 1) = mStep (σ t) (detSeq m0 mStep σ t) (σ (t + 1)) := rfl

-- [proof->req~behavioral-k-induction~1]
theorem extendDet_isRun_fst {M : Type v} {m0 : S → M} {mStep : S → M → S → M}
    {ρ : Nat → S × M} (hρ : (ts.extendDet m0 mStep).IsRun ρ) :
    ts.IsRun (fun t => (ρ t).1) :=
  ⟨hρ.1.1, fun t => (hρ.2 t).1⟩

theorem extendDet_isRun_snd {M : Type v} {m0 : S → M} {mStep : S → M → S → M}
    {ρ : Nat → S × M} (hρ : (ts.extendDet m0 mStep).IsRun ρ) (t : Nat) :
    (ρ t).2 = detSeq m0 mStep (fun j => (ρ j).1) t := by
  induction t with
  | zero => exact hρ.1.2
  | succ t ih =>
    simpa [detSeq, ih] using (hρ.2 t).2

theorem extendDet_lift {M : Type v} {m0 : S → M} {mStep : S → M → S → M}
    {σ : Nat → S} (hσ : ts.IsRun σ) :
    (ts.extendDet m0 mStep).IsRun (fun t => (σ t, detSeq m0 mStep σ t)) :=
  ⟨⟨hσ.1, rfl⟩, fun t => ⟨hσ.2 t, rfl⟩⟩

theorem extendDet_hasSuffix {M : Type v} {m0 : S → M} {mStep : S → M → S → M}
    {p : S × M} (hs : ts.HasSuffix p.1) :
    (ts.extendDet m0 mStep).HasSuffix p := by
  obtain ⟨τ, hτ0, hτ⟩ := hs
  let seq : Nat → M := Nat.rec p.2 (fun t m => mStep (τ t) m (τ (t + 1)))
  refine ⟨fun t => (τ t, seq t), ?_, fun t => ⟨hτ t, rfl⟩⟩
  ext <;> simp [seq, hτ0]

theorem extendDet_leftTotal {M : Type v} {m0 : S → M} {mStep : S → M → S → M}
    (hlt : ts.LeftTotal) : (ts.extendDet m0 mStep).LeftTotal := by
  intro p
  obtain ⟨s', hs'⟩ := hlt p.1
  exact ⟨(s', mStep p.1 p.2 s'), hs', rfl⟩

-- [impl->req~behavioral-k-induction~1]
/-- Bounded-horizon absence of initial paths of length `k`: succeeds whenever
every candidate trace contradicts within `k` transitions, even if `init` and
shorter prefixes `< k` are satisfiable. -/
def NoInitPath (k : Nat) : Prop :=
  ∀ p, ¬ ts.IsInitPath k p

-- [proof->req~behavioral-k-induction~1]
theorem noRun_of_noInitPath {k : Nat} (h : ts.NoInitPath k) :
    ∀ σ, ¬ ts.IsRun σ :=
  fun σ hσ => h σ (hσ.isInitPath k)

/-- On a finite state space, absence of infinite runs is equivalent to
`NoInitPath k` for some `k ≤ Fintype.card S`: any initial path of length
`Fintype.card S` must repeat a state and thus yields a lasso infinite run. -/
theorem finite_noRun_iff_noInitPath [Fintype S] :
    (∀ σ, ¬ ts.IsRun σ) ↔ ∃ k, k ≤ Fintype.card S ∧ ts.NoInitPath k := by
  classical
  constructor
  · intro hno
    refine ⟨Fintype.card S, le_rfl, fun p hp => ?_⟩
    have hnot_inj : ¬ Function.Injective (fun i : Fin (Fintype.card S + 1) => p i.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    have mkRun : ∀ i j, i < j → j ≤ Fintype.card S → p i = p j → False := by
      intro i j hij hj heq
      let prefPath : ts.IsInitPath i p := ⟨hp.1, fun t ht => hp.2 t (by omega)⟩
      let L : ts.LassoSuffix (p i) := {
        len := j - i - 1
        loop := 0
        loop_le := Nat.zero_le _
        states := fun t => p (i + t)
        start := by simp
        path := fun t ht => by
          have h1 : i + t + 1 = i + (t + 1) := by omega
          simpa [h1] using hp.2 (i + t) (by omega)
        edge := by
          have h1 : i + (j - i - 1) + 1 = j := by omega
          have hstep := hp.2 (i + (j - i - 1)) (by omega)
          rw [h1, ← heq] at hstep
          simpa using hstep
      }
      obtain ⟨σ, hrun, _⟩ := ts.bmc_refutes_of_lassoSuffix (P := fun _ => False) prefPath (fun h => h) L
      exact hno σ hrun
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact mkRun a.val b.val hlt (Nat.le_of_lt_succ b.isLt) hab
    · exact mkRun b.val a.val hgt (Nat.le_of_lt_succ a.isLt) hab.symm
  · rintro ⟨k, _, hk⟩
    exact ts.noRun_of_noInitPath hk

end System
end Clafer.Behavioral.TransitionSystem
