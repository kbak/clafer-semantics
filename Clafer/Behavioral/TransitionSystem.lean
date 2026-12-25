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

/-! ## Generalized Büchi `l2s` (liveness-to-safety) product -/

-- [impl->req~behavioral-k-induction~1]
/-- An infinite run satisfying every Büchi fairness condition `GF (fair r)` in a finite family. -/
def IsFairRun {m : Nat} (fair : Fin m → S → Prop) (σ : Nat → S) : Prop :=
  ts.IsRun σ ∧ ∀ r : Fin m, ∀ t, ∃ j, t ≤ j ∧ fair r (σ j)

/-- Observational congruence respecting transitions, violation predicate, and all Büchi
fairness obligations. -/
structure FairObsCongruence (obs : S → O) {m : Nat}
    (fair : Fin m → S → Prop) (viol : S → Prop) : Prop where
  trans : ∀ s₁ s₂ s', obs s₁ = obs s₂ → (ts.trans s₁ s' ↔ ts.trans s₂ s')
  viol : ∀ s₁ s₂, obs s₁ = obs s₂ → (viol s₁ ↔ viol s₂)
  fair : ∀ r s₁ s₂, obs s₁ = obs s₂ → (fair r s₁ ↔ fair r s₂)

/-- A finite generalized-Büchi violating lasso up to observational congruence `obs`:
an initial path closing `obs (p (prefixLen + cycleLen + 1)) = obs (p prefixLen)`,
witnessing `viol` somewhere along `0 .. prefixLen + cycleLen`, and visiting every
fairness predicate `fair r` at least once inside the cycle `prefixLen .. prefixLen + cycleLen`. -/
def HasFairViolatingLasso (obs : S → O) {m : Nat}
    (fair : Fin m → S → Prop) (viol : S → Prop) : Prop :=
  ∃ (prefixLen cycleLen : Nat) (p : Nat → S),
    ts.IsInitPath (prefixLen + cycleLen + 1) p ∧
    obs (p (prefixLen + cycleLen + 1)) = obs (p prefixLen) ∧
    (∃ t, t ≤ prefixLen + cycleLen ∧ viol (p t)) ∧
    ∀ r : Fin m, ∃ t, prefixLen ≤ t ∧ t ≤ prefixLen + cycleLen ∧ fair r (p t)

-- [proof->req~behavioral-k-induction~1]
/-- Fair-lasso certification soundness (valid on arbitrary, possibly infinite state spaces):
any observationally closed fair violating lasso unrolls into a genuine fair infinite
counterexample run of `ts`. -/
theorem fair_lasso_certifies_fair_counterexample {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    (hlasso : ts.HasFairViolatingLasso obs fair viol) :
    ∃ σ, ts.IsFairRun fair σ ∧ ∃ t, viol (σ t) := by
  obtain ⟨prefixLen, cycleLen, p, hpath, hclose, ⟨tv, htv, hviol⟩, hfair⟩ := hlasso
  let c := cycleLen + 1
  have hcpos : 0 < c := Nat.succ_pos cycleLen
  -- Use `p (prefixLen + 1) .. p (prefixLen + cycleLen + 1)` as the periodic body so
  -- the back-edge `(prefixLen + cycleLen + 1) → (prefixLen + 1)` needs only left congruence.
  let σ : Nat → S := fun t =>
    if t ≤ prefixLen then p t else p (prefixLen + 1 + (t - (prefixLen + 1)) % c)
  have hσ_init : ts.init (σ 0) := by
    have h0 : 0 ≤ prefixLen := Nat.zero_le _
    simpa [σ, h0] using hpath.1
  have hσ_step : ∀ t, ts.trans (σ t) (σ (t + 1)) := by
    intro t
    by_cases hlt : t < prefixLen
    · have h1 : t ≤ prefixLen := Nat.le_of_lt hlt
      have h2 : t + 1 ≤ prefixLen := hlt
      simpa [σ, h1, h2] using hpath.2 t (by omega)
    · by_cases heq : t = prefixLen
      · subst heq
        have h1 : t ≤ t := le_rfl
        have h2 : ¬ (t + 1 ≤ t) := by omega
        have hmod : (t + 1 - (t + 1)) % c = 0 := by simp
        simpa [σ, h1, h2, hmod] using hpath.2 t (by omega)
      · have h1 : ¬ (t ≤ prefixLen) := by omega
        have h2 : ¬ (t + 1 ≤ prefixLen) := by omega
        let r := (t - (prefixLen + 1)) % c
        have hr_lt : r < c := Nat.mod_lt _ hcpos
        have hsucc_eq : t + 1 - (prefixLen + 1) = (t - (prefixLen + 1)) + 1 := by omega
        by_cases hwrap : r + 1 < c
        · have h1c : 1 < c := by omega
          have hsucc_eq' : t - prefixLen = (t - (prefixLen + 1)) + 1 := by omega
          have hmod_next : (t - prefixLen) % c = r + 1 := by
            rw [hsucc_eq', Nat.add_mod, Nat.mod_eq_of_lt h1c]
            exact Nat.mod_eq_of_lt hwrap
          have hidx : prefixLen + 1 + (r + 1) = (prefixLen + 1 + r) + 1 := by omega
          simpa [σ, h1, h2, r, hmod_next, hidx] using hpath.2 (prefixLen + 1 + r) (by omega)
        · have hreq : r = cycleLen := by omega
          have hsucc_eq' : t - prefixLen = (t - (prefixLen + 1)) + 1 := by omega
          have hmod_next : (t - prefixLen) % c = 0 := by
            have hdiv : c ∣ (t - (prefixLen + 1)) + 1 := by
              have hq := Nat.div_add_mod (t - (prefixLen + 1)) c
              refine ⟨(t - (prefixLen + 1)) / c + 1, ?_⟩
              rw [Nat.mul_add, Nat.mul_one]
              have hr_eq : (t - (prefixLen + 1)) % c = cycleLen := hreq
              omega
            rw [hsucc_eq']
            exact Nat.mod_eq_zero_of_dvd hdiv
          have hstep0 : ts.trans (p prefixLen) (p (prefixLen + 1)) := hpath.2 prefixLen (by omega)
          have hstep_wrap : ts.trans (p (prefixLen + cycleLen + 1)) (p (prefixLen + 1)) :=
            (hcong.trans (p (prefixLen + cycleLen + 1)) (p prefixLen) (p (prefixLen + 1)) hclose).mpr hstep0
          have hidx1 : prefixLen + 1 + r = prefixLen + cycleLen + 1 := by omega
          simpa [σ, h1, h2, r, hmod_next, hidx1] using hstep_wrap
  have hσ_prefix : ∀ t, t ≤ prefixLen + cycleLen + 1 → σ t = p t := by
    intro t ht
    by_cases hle : t ≤ prefixLen
    · simp [σ, hle]
    · have hlt : t - (prefixLen + 1) < c := by omega
      have hmod : (t - (prefixLen + 1)) % c = t - (prefixLen + 1) := Nat.mod_eq_of_lt hlt
      have hback : prefixLen + 1 + (t - (prefixLen + 1)) = t := by omega
      simp [σ, hle, hmod, hback]
  have hσ_fair : ∀ r : Fin m, ∀ t, ∃ j, t ≤ j ∧ fair r (σ j) := by
    intro r t
    obtain ⟨tf, htf_lo, htf_hi, htf⟩ := hfair r
    -- Map `tf ∈ [prefixLen .. prefixLen + cycleLen]` to a representative in `[prefixLen + 1 .. prefixLen + cycleLen + 1]`.
    let rep : Nat := if tf = prefixLen then prefixLen + cycleLen + 1 else tf
    have hrep_lo : prefixLen + 1 ≤ rep := by
      dsimp [rep]; split_ifs <;> omega
    have hrep_hi : rep ≤ prefixLen + cycleLen + 1 := by
      dsimp [rep]; split_ifs <;> omega
    have hrep_fair : fair r (p rep) := by
      dsimp [rep]
      split_ifs with heq
      · rw [heq] at htf
        exact (hcong.fair r (p (prefixLen + cycleLen + 1)) (p prefixLen) hclose).mpr htf
      · exact htf
    let offset := rep - (prefixLen + 1)
    have hoff_lt : offset < c := by omega
    let q := (t / c) + 1
    let j := prefixLen + 1 + offset + q * c
    have hj_ge : t ≤ j := by
      have hq : t < q * c := by
        have hdm := Nat.div_add_mod t c
        have hlt := Nat.mod_lt t hcpos
        change t < (t / c + 1) * c
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / c) c]
        omega
      omega
    have hj_gt : ¬ (j ≤ prefixLen) := by omega
    have hj_sub : j - (prefixLen + 1) = offset + q * c := by omega
    have hj_mod : (j - (prefixLen + 1)) % c = offset := by
      rw [hj_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
    have hj_val : σ j = p rep := by
      have hback : prefixLen + 1 + offset = rep := by omega
      simp [σ, hj_gt, hj_mod, hback]
    exact ⟨j, hj_ge, hj_val ▸ hrep_fair⟩
  refine ⟨σ, ⟨⟨hσ_init, hσ_step⟩, hσ_fair⟩, ⟨tv, ?_⟩⟩
  rw [hσ_prefix tv (by omega)]
  exact hviol

private theorem exists_fintype_upperBound {α : Type*} [Fintype α] (f : α → Nat) :
    ∃ M, ∀ a : α, f a ≤ M := by
  classical
  have h : ∀ s : Finset α, ∃ M, ∀ a ∈ s, f a ≤ M := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x s _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max (f x) M, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_max_left _ _
      · exact le_trans (hM a has) (le_max_right _ _)
  obtain ⟨M, hM⟩ := h Finset.univ
  exact ⟨M, fun a => hM a (Finset.mem_univ a)⟩

/-- Finite-state generalized Büchi `l2s` soundness: when the observable quotient `O`
is finite, ruling out all fair violating lassos proves that NO fair infinite run ever
visits `viol`. Generalizes `finite_l2s_sound` to arbitrary Büchi fairness families
and observational quotients. -/
theorem finite_buchi_l2s_sound [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hno : ¬ ts.HasFairViolatingLasso obs fair viol) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) := by
  classical
  intro σ hσ tv hviol
  -- Pigeonhole over finite `O`: some observable state `o*` appears infinitely often in `σ`.
  have hinf : ∃ o : O, ∀ N, ∃ j, N ≤ j ∧ obs (σ j) = o := by
    by_contra hnone
    push Not at hnone
    let bound : O → Nat := fun o => Classical.choose (hnone o)
    have hbound : ∀ o j, bound o ≤ j → obs (σ j) ≠ o := fun o => Classical.choose_spec (hnone o)
    obtain ⟨M, hM⟩ := exists_fintype_upperBound bound
    exact hbound (obs (σ M)) M (hM (obs (σ M))) rfl
  obtain ⟨oStar, hoStar⟩ := hinf
  obtain ⟨prefixLen, hpref_ge, hpref_obs⟩ := hoStar tv
  -- Collect one witness `t_r ≥ prefixLen` for every fairness obligation `r : Fin m`.
  let witness : Fin m → Nat := fun r => Classical.choose (hσ.2 r prefixLen)
  have hwitness : ∀ r : Fin m, prefixLen ≤ witness r ∧ fair r (σ (witness r)) :=
    fun r => Classical.choose_spec (hσ.2 r prefixLen)
  obtain ⟨W, hW⟩ := exists_fintype_upperBound witness
  let M := max prefixLen W
  obtain ⟨endIdx, hend_ge, hend_obs⟩ := hoStar (M + 1)
  have hprefix_lt : prefixLen < endIdx := by
    have : prefixLen ≤ M := le_max_left _ _
    omega
  let cycleLen := endIdx - prefixLen - 1
  have hsum : prefixLen + cycleLen + 1 = endIdx := by omega
  refine hno ⟨prefixLen, cycleLen, σ, ?_, ?_, ?_, ?_⟩
  · rw [hsum]
    exact hσ.1.isInitPath endIdx
  · rw [hsum, hend_obs, hpref_obs]
  · exact ⟨tv, by omega, hviol⟩
  · intro r
    have hr_le : witness r ≤ M := le_trans (hW r) (le_max_right _ _)
    exact ⟨witness r, (hwitness r).1, by omega, (hwitness r).2⟩

/-- State of Biere's generalized-Büchi liveness-to-safety (`l2s`) product machine
(matching `L2SChecker.L2SProduct`): base state `cur`, loop-snapshot trigger `saved`,
frozen loop-entry observation `savedObs`, cumulative violation latch `seenViol`, and
per-fairness cycle accumulators `seenFair`. -/
structure L2SState (S : Type u) (O : Type v) (m : Nat) where
  cur : S
  saved : Bool
  savedObs : Option O
  seenViol : Bool
  seenFair : Fin m → Bool

/-- Biere `l2s` product transition system over `ts` with observational projection `obs`,
Büchi fairness family `fair`, and violation predicate `viol`. -/
def l2sSystem (obs : S → O) {m : Nat} (fair : Fin m → S → Prop) (viol : S → Prop) :
    System (L2SState S O m) where
  init st :=
    ts.init st.cur ∧
    st.saved = false ∧
    st.savedObs = none ∧
    st.seenViol = false ∧
    ∀ r, st.seenFair r = false
  trans st st' :=
    ts.trans st.cur st'.cur ∧
    (st.saved = true → st'.saved = true) ∧
    (st'.seenViol = true ↔ (st.seenViol = true ∨ viol st.cur)) ∧
    -- Before saving (`saved' = false`): shadow state stays canonical (`none`, all `false`).
    (st'.saved = false → st'.savedObs = none ∧ ∀ r, st'.seenFair r = false) ∧
    -- Loop snapshot (`saved = false ∧ saved' = true`): freeze `obs cur` and seed `seenFair`.
    (st.saved = false → st'.saved = true →
      st'.savedObs = some (obs st.cur) ∧ ∀ r, st'.seenFair r = true ↔ fair r st.cur) ∧
    -- Inside cycle (`saved = true`): keep `savedObs` constant and accumulate `seenFair`.
    (st.saved = true →
      st'.savedObs = st.savedObs ∧ ∀ r, st'.seenFair r = true ↔ (st.seenFair r = true ∨ fair r st.cur))

/-- The safety bad-lasso state predicate of Biere `l2s`: loop closed back to `savedObs`,
violation already witnessed, and every Büchi fairness condition seen inside the cycle. -/
def l2sBad (obs : S → O) {m : Nat} (st : L2SState S O m) : Prop :=
  st.saved = true ∧
  st.savedObs = some (obs st.cur) ∧
  st.seenViol = true ∧
  ∀ r : Fin m, st.seenFair r = true

/-- Exact characterization of Biere `l2s`: `l2sBad` is reachable in `l2sSystem` if and
only if `ts` admits a fair violating lasso (`HasFairViolatingLasso`). -/
theorem l2sSystem_reachable_bad_iff_fairLasso {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop} :
    (∃ st, (ts.l2sSystem obs fair viol).Reachable st ∧ l2sBad obs st) ↔
    ts.HasFairViolatingLasso obs fair viol := by
  classical
  constructor
  · rintro ⟨st, ⟨n, q, hq, hqn⟩, hbad⟩
    -- Extract the underlying base path `p t := (q t).cur`.
    let p : Nat → S := fun t => (q t).cur
    have hp_init : ts.init (p 0) := hq.1.1
    have hp_path : ts.IsPath n p := fun i hi => (hq.2 i hi).1
    -- Monotone `saved` starts `false` at `0` and is `true` at `n`: locate first `true` index.
    have hsaved0 : (q 0).saved = false := hq.1.2.1
    have hsavedn : (q n).saved = true := hqn ▸ hbad.1
    have hex_saved : ∃ k, k ≤ n ∧ (q k).saved = true := ⟨n, le_rfl, hsavedn⟩
    let firstSaved := Nat.find hex_saved
    have hfs_spec : firstSaved ≤ n ∧ (q firstSaved).saved = true := Nat.find_spec hex_saved
    have hfs_pos : 0 < firstSaved := by
      by_contra h0
      have heq0 : firstSaved = 0 := by omega
      rw [heq0, hsaved0] at hfs_spec
      cases hfs_spec.2
    let prefixLen := firstSaved - 1
    have hfs_eq : firstSaved = prefixLen + 1 := by omega
    have hpref_false : (q prefixLen).saved = false := by
      have hlt : prefixLen < firstSaved := by omega
      have hnot := Nat.find_min hex_saved hlt
      push Not at hnot
      have hne : (q prefixLen).saved ≠ true := hnot (by omega)
      cases h : (q prefixLen).saved
      · rfl
      · exact (hne h).elim
    -- For every `t` in `[firstSaved .. n]`, `saved` stays `true`, `savedObs = some (obs (p prefixLen))`,
    -- and `seenFair r = true ↔ ∃ j ∈ [prefixLen .. t - 1], fair r (p j)`.
    have hcycle_inv : ∀ d, firstSaved + d ≤ n →
        (q (firstSaved + d)).saved = true ∧
        (q (firstSaved + d)).savedObs = some (obs (p prefixLen)) ∧
        ∀ r, (q (firstSaved + d)).seenFair r = true ↔
          ∃ j, prefixLen ≤ j ∧ j < firstSaved + d ∧ fair r (p j) := by
      intro d
      induction d with
      | zero =>
        intro hle
        have hstep := hq.2 prefixLen (by omega)
        have hsnap := hstep.2.2.2.2.1 hpref_false (by simpa [hfs_eq] using hfs_spec.2)
        refine ⟨by simpa using hfs_spec.2, by simpa [hfs_eq] using hsnap.1, fun r => ?_⟩
        constructor
        · intro hr
          have hf := (hsnap.2 r).mp (by simpa [hfs_eq] using hr)
          exact ⟨prefixLen, le_rfl, by omega, hf⟩
        · rintro ⟨j, hj1, hj2, hfj⟩
          have hjeq : j = prefixLen := by omega
          subst hjeq
          simpa [hfs_eq] using (hsnap.2 r).mpr hfj
      | succ d ih =>
        intro hle
        obtain ⟨hs, hobs, hsf⟩ := ih (by omega)
        have hstep := hq.2 (firstSaved + d) (by omega)
        have hs' : (q (firstSaved + d + 1)).saved = true := hstep.2.1 hs
        have hhold := hstep.2.2.2.2.2 hs
        refine ⟨hs', by simpa [Nat.add_assoc, hobs] using hhold.1, fun r => ?_⟩
        rw [show firstSaved + (d + 1) = firstSaved + d + 1 by omega, hhold.2 r, hsf r]
        constructor
        · rintro (⟨j, hj1, hj2, hfj⟩ | hcur)
          · exact ⟨j, hj1, by omega, hfj⟩
          · exact ⟨firstSaved + d, by omega, by omega, hcur⟩
        · rintro ⟨j, hj1, hj2, hfj⟩
          by_cases hlt : j < firstSaved + d
          · exact Or.inl ⟨j, hj1, hlt, hfj⟩
          · have hjeq : j = firstSaved + d := by omega
            subst hjeq
            exact Or.inr hfj
    -- `seenViol` invariant on `0 .. n`: `seenViol (q k) = true ↔ ∃ t < k, viol (p t)`.
    have hviol_inv : ∀ k, k ≤ n →
        ((q k).seenViol = true ↔ ∃ t, t < k ∧ viol (p t)) := by
      intro k
      induction k with
      | zero =>
        intro _
        constructor
        · intro h; rw [hq.1.2.2.2.1] at h; cases h
        · rintro ⟨t, ht, _⟩; omega
      | succ k ih =>
        intro hle
        have hstep := hq.2 k (by omega)
        rw [hstep.2.2.1, ih (by omega)]
        constructor
        · rintro (⟨t, ht, hv⟩ | hcur)
          · exact ⟨t, by omega, hv⟩
          · exact ⟨k, by omega, hcur⟩
        · rintro ⟨t, ht, hv⟩
          by_cases hlt : t < k
          · exact Or.inl ⟨t, hlt, hv⟩
          · have hteq : t = k := by omega
            subst hteq
            exact Or.inr hv
    let cycleLen := n - firstSaved
    have hn_eq : prefixLen + cycleLen + 1 = n := by omega
    have hfin := hcycle_inv cycleLen (by omega)
    have hfin_idx : firstSaved + cycleLen = n := by omega
    rw [hfin_idx, hqn] at hfin
    have hclose_some : some (obs (p n)) = some (obs (p prefixLen)) := by
      have h1 : st.savedObs = some (obs (p n)) := by simpa [p, hqn] using hbad.2.1
      exact h1.symm.trans hfin.2.1
    have hclose : obs (p (prefixLen + cycleLen + 1)) = obs (p prefixLen) := by
      rw [hn_eq]
      exact Option.some.inj hclose_some
    obtain ⟨tv, htv, hv⟩ := (hviol_inv n le_rfl).mp (hqn ▸ hbad.2.2.1)
    refine ⟨prefixLen, cycleLen, p, ?_, hclose, ⟨tv, by omega, hv⟩, fun r => ?_⟩
    · rw [hn_eq]; exact ⟨hp_init, hp_path⟩
    · obtain ⟨j, hj1, hj2, hfj⟩ := (hfin.2.2 r).mp (hbad.2.2.2 r)
      exact ⟨j, hj1, by omega, hfj⟩
  · rintro ⟨prefixLen, cycleLen, p, hpath, hclose, ⟨tv, htv, hviol⟩, hfair⟩
    let n := prefixLen + cycleLen + 1
    -- Construct the witnessing path `q` in `l2sSystem` that snaps at `t = prefixLen`.
    let q : Nat → L2SState S O m := fun t =>
      { cur := p t
        saved := decide (prefixLen < t)
        savedObs := if prefixLen < t then some (obs (p prefixLen)) else none
        seenViol := decide (∃ j, j < t ∧ viol (p j))
        seenFair := fun r => decide (prefixLen < t ∧ ∃ j, prefixLen ≤ j ∧ j < t ∧ fair r (p j)) }
    have hq_init : (ts.l2sSystem obs fair viol).init (q 0) := by
      refine ⟨hpath.1, ?_, ?_, ?_, fun r => ?_⟩ <;> simp [q]
    have hq_path : (ts.l2sSystem obs fair viol).IsPath n q := by
      intro i hi
      refine ⟨hpath.2 i hi, ?_, ?_, ?_, ?_, ?_⟩
      · intro hs
        have hlt : prefixLen < i := of_decide_eq_true hs
        exact decide_eq_true (by omega)
      · simp only [q, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hv⟩
          by_cases hlt : j < i
          · exact Or.inl ⟨j, hlt, hv⟩
          · have : j = i := by omega
            subst this; exact Or.inr hv
        · rintro (⟨j, hj, hv⟩ | hv)
          · exact ⟨j, by omega, hv⟩
          · exact ⟨i, by omega, hv⟩
      · intro hnot
        have hle : ¬ (prefixLen < i + 1) := by simpa [q] using hnot
        refine ⟨by simp [q, hle], fun r => by simp [q, hle]⟩
      · intro h0 h1
        have hle : ¬ (prefixLen < i) := by simpa [q] using h0
        have hgt : prefixLen < i + 1 := by simpa [q] using h1
        have hieq : i = prefixLen := by omega
        subst hieq
        refine ⟨by simp [q], fun r => ?_⟩
        simp only [q, decide_eq_true_eq]
        constructor
        · rintro ⟨_, j, hj1, hj2, hfj⟩
          have : j = i := by omega
          subst this; exact hfj
        · intro hfj
          exact ⟨by omega, i, le_rfl, by omega, hfj⟩
      · intro hs
        have hlt : prefixLen < i := by simpa [q] using hs
        have hlt' : prefixLen < i + 1 := by omega
        refine ⟨by simp [q, hlt, hlt'], fun r => ?_⟩
        simp only [q, decide_eq_true_eq]
        constructor
        · rintro ⟨_, j, hj1, hj2, hfj⟩
          by_cases hji : j < i
          · exact Or.inl ⟨hlt, j, hj1, hji, hfj⟩
          · have : j = i := by omega
            subst this; exact Or.inr hfj
        · rintro (⟨_, j, hj1, hj2, hfj⟩ | hfj)
          · exact ⟨hlt', j, hj1, by omega, hfj⟩
          · exact ⟨hlt', i, by omega, by omega, hfj⟩
    have hbadn : l2sBad obs (q n) := by
      have hgt : prefixLen < n := by omega
      refine ⟨by simp [q, hgt], ?_, ?_, fun r => ?_⟩
      · simp [q, hgt, n, hclose]
      · simp only [q, decide_eq_true_eq]
        exact ⟨tv, by omega, hviol⟩
      · simp only [q, decide_eq_true_eq]
        obtain ⟨j, hj1, hj2, hfj⟩ := hfair r
        exact ⟨hgt, j, hj1, by omega, hfj⟩
    exact ⟨q n, ⟨n, q, ⟨hq_init, hq_path⟩, rfl⟩, hbadn⟩

/-- Biere `l2s` refutation soundness (valid on arbitrary, possibly infinite state spaces):
reaching `l2sBad` in `l2sSystem` certifies a genuine fair infinite counterexample run. -/
theorem l2sSystem_bad_certifies_fair_counterexample {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    {st : L2SState S O m}
    (hreach : (ts.l2sSystem obs fair viol).Reachable st)
    (hbad : l2sBad obs st) :
    ∃ σ, ts.IsFairRun fair σ ∧ ∃ t, viol (σ t) :=
  ts.fair_lasso_certifies_fair_counterexample hcong
    (ts.l2sSystem_reachable_bad_iff_fairLasso.mp ⟨st, hreach, hbad⟩)

/-- Observational projection for `L2SState`, collapsing the underlying base state via `obs`
while keeping the Biere `l2s` shadow latches (`saved`, `savedObs`, `seenViol`, `seenFair`). -/
def l2sObs (obs : S → O) {m : Nat} (st : L2SState S O m) :
    O × Bool × Option O × Bool × (Fin m → Bool) :=
  (obs st.cur, st.saved, st.savedObs, st.seenViol, st.seenFair)

/-- Observational congruence on `l2sSystem`: whenever `ts` satisfies `FairObsCongruence`,
`l2sObs` is an observational congruence for `¬ l2sBad`, justifying `SimpleStepObs` pruning
inside `L2SChecker` k-induction. -/
theorem l2sSystem_obsCongruence {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol) :
    (ts.l2sSystem obs fair viol).ObsCongruence (fun st => ¬ l2sBad obs st) (l2sObs obs) where
  trans st₁ st₂ st' heq := by
    change (obs st₁.cur, st₁.saved, st₁.savedObs, st₁.seenViol, st₁.seenFair) =
      (obs st₂.cur, st₂.saved, st₂.savedObs, st₂.seenViol, st₂.seenFair) at heq
    rcases Prod.mk.inj heq with ⟨hobs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsaved, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsavedObs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hseenViol, hseenFair⟩
    have htr := hcong.trans st₁.cur st₂.cur st'.cur hobs
    have hv := hcong.viol st₁.cur st₂.cur hobs
    have hf := fun r => hcong.fair r st₁.cur st₂.cur hobs
    simp [l2sSystem, htr, hobs, hsaved, hsavedObs, hseenViol, hseenFair, hv, hf]
  pred st₁ st₂ heq := by
    change (obs st₁.cur, st₁.saved, st₁.savedObs, st₁.seenViol, st₁.seenFair) =
      (obs st₂.cur, st₂.saved, st₂.savedObs, st₂.seenViol, st₂.seenFair) at heq
    rcases Prod.mk.inj heq with ⟨hobs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsaved, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsavedObs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hseenViol, hseenFair⟩
    simp [l2sBad, hobs, hsaved, hsavedObs, hseenViol, hseenFair]

/-- Biere `l2s` finite-state proof soundness: when `O` is finite, proving `¬ l2sBad`
reach-invariant on `l2sSystem` (via k-induction `kInduction_obs_sound` or CHC/Spacer)
soundly proves that NO fair infinite run of `ts` ever violates the property. -/
theorem finite_l2sSystem_proves_fair_safety [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hinv : (ts.l2sSystem obs fair viol).ReachInvariant (fun st => ¬ l2sBad obs st)) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) := by
  apply ts.finite_buchi_l2s_sound (obs := obs)
  intro hlasso
  obtain ⟨st, hreach, hbad⟩ := ts.l2sSystem_reachable_bad_iff_fairLasso.mpr hlasso
  exact hinv st hreach hbad

/-- Direct k-induction soundness on `l2sSystem`: passing `BaseHolds` and `SimpleStepObs`
for `¬ l2sBad` on `l2sSystem` over a finite observable quotient `O` proves that no fair
infinite run of `ts` visits `viol`. -/
theorem finite_l2sSystem_kInduction_proves_fair_safety [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol) {k : Nat}
    (hbase : (ts.l2sSystem obs fair viol).BaseHolds (fun st => ¬ l2sBad obs st) k)
    (hstep : (ts.l2sSystem obs fair viol).SimpleStepObs (l2sObs obs) (fun st => ¬ l2sBad obs st) k) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_proves_fair_safety
    ((ts.l2sSystem obs fair viol).kInduction_obs_sound (ts.l2sSystem_obsCongruence hcong) hbase hstep)

/-! ## Invariant and lemma strengthening for generalized Büchi `l2s` -/

-- [impl->req~behavioral-k-induction~1]
/-- Restrict a transition system `ts` to states satisfying an invariant or lemma `L`
(for example, a Houdini 1-inductive invariant, CHC/Spacer invariant, or previously proved
state-local safety assertion). -/
def restrict (L : S → Prop) : System S where
  init s := ts.init s ∧ L s
  trans s s' := ts.trans s s' ∧ L s ∧ L s'

/-- Fair-run invariance: `L` holds on every state of every fair infinite run of `ts`.
Subsumes `ReachInvariant L`, `Invariant L`, and previously proved fair-safety assertions. -/
def FairInvariant {m : Nat} (fair : Fin m → S → Prop) (L : S → Prop) : Prop :=
  ∀ σ, ts.IsFairRun fair σ → ∀ t, L (σ t)

/-- Saved-state strengthening invariant for `L2SState`: whenever a loop-entry snapshot
`savedObs = some o` is frozen, `o` is the observation of a state satisfying `L`.
When `L` respects `obs`, this constrains both current states (via `ts.restrict L`) and
saved loop-entry states throughout k-induction steps (`l2sSavedOk_imp_of_obs`). -/
def l2sSavedOk (obs : S → O) (L : S → Prop) {m : Nat} (st : L2SState S O m) : Prop :=
  ∀ o, st.savedObs = some o → ∃ s, obs s = o ∧ L s

/-- Lemma-strengthened Biere `l2s` product: restricts base states via `ts.restrict L`
and constrains frozen loop-entry snapshots via `l2sSavedOk obs L`. -/
def l2sSystemStrengthened (obs : S → O) {m : Nat}
    (fair : Fin m → S → Prop) (viol : S → Prop) (L : S → Prop) :
    System (L2SState S O m) :=
  ((ts.restrict L).l2sSystem obs fair viol).restrict (l2sSavedOk obs L)

-- [proof->req~behavioral-k-induction~1]
theorem fairInvariant_of_invariant {m : Nat} {fair : Fin m → S → Prop} {L : S → Prop}
    (h : ts.Invariant L) : ts.FairInvariant fair L :=
  fun σ hσ t => h σ hσ.1 t

theorem fairInvariant_of_reachInvariant {m : Nat} {fair : Fin m → S → Prop} {L : S → Prop}
    (h : ts.ReachInvariant L) : ts.FairInvariant fair L :=
  ts.fairInvariant_of_invariant (ts.invariant_of_reachInvariant h)

theorem fairInvariant_conj {m : Nat} {fair : Fin m → S → Prop} {L₁ L₂ : S → Prop}
    (h₁ : ts.FairInvariant fair L₁) (h₂ : ts.FairInvariant fair L₂) :
    ts.FairInvariant fair (fun s => L₁ s ∧ L₂ s) :=
  fun σ hσ t => ⟨h₁ σ hσ t, h₂ σ hσ t⟩

/-- Compositional chaining: any previously proved finite-quotient `l2s` fair-safety
property immediately yields a `FairInvariant` lemma for strengthening subsequent checks. -/
theorem fairInvariant_of_finite_l2s [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol₁ : S → Prop}
    (hinv : (ts.l2sSystem obs fair viol₁).ReachInvariant (fun st => ¬ l2sBad obs st)) :
    ts.FairInvariant fair (fun s => ¬ viol₁ s) :=
  ts.finite_l2sSystem_proves_fair_safety hinv

theorem restrict_refines (L : S → Prop) : Refines (ts.restrict L) ts :=
  ⟨fun _ h => h.1, fun _ _ h => h.1⟩

theorem restrict_isInitPath_imp {L : S → Prop} {k : Nat} {p : Nat → S}
    (hp : (ts.restrict L).IsInitPath k p) :
    ts.IsInitPath k p ∧ ∀ i, i ≤ k → L (p i) :=
  ⟨⟨hp.1.1, fun i hi => (hp.2 i hi).1⟩, fun i hi => by
    cases i with
    | zero => exact hp.1.2
    | succ j => exact (hp.2 j (by omega)).2.2⟩

theorem restrict_reachable_iff_of_reachInvariant {L : S → Prop}
    (hL : ts.ReachInvariant L) {s : S} :
    (ts.restrict L).Reachable s ↔ ts.Reachable s := by
  constructor
  · rintro ⟨n, p, hp, rfl⟩
    exact ⟨n, p, (ts.restrict_isInitPath_imp hp).1, rfl⟩
  · rintro ⟨n, p, hp, rfl⟩
    refine ⟨n, p, ⟨⟨hp.1, hL _ ⟨0, p, ⟨hp.1, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, rfl⟩⟩,
      fun i hi => ⟨hp.2 i hi,
        hL _ ⟨i, p, ⟨hp.1, fun j hj => hp.2 j (by omega)⟩, rfl⟩,
        hL _ ⟨i + 1, p, ⟨hp.1, fun j hj => hp.2 j (by omega)⟩, rfl⟩⟩⟩, rfl⟩

theorem restrict_isRun_iff {L : S → Prop} (hL : ts.Invariant L) {σ : Nat → S} :
    (ts.restrict L).IsRun σ ↔ ts.IsRun σ :=
  ⟨(ts.restrict_refines L).isRun,
    fun hσ => ⟨⟨hσ.1, hL σ hσ 0⟩, fun t => ⟨hσ.2 t, hL σ hσ t, hL σ hσ (t + 1)⟩⟩⟩

/-- Restricting `ts` by any fair-run invariant `L` (including `ReachInvariant L`,
`Invariant L`, or a previously proved fair-safety assertion) preserves fair runs exactly. -/
theorem restrict_isFairRun_iff {m : Nat} {fair : Fin m → S → Prop} {L : S → Prop}
    (hL : ts.FairInvariant fair L) {σ : Nat → S} :
    (ts.restrict L).IsFairRun fair σ ↔ ts.IsFairRun fair σ :=
  ⟨fun h => ⟨(ts.restrict_refines L).isRun h.1, h.2⟩,
    fun h => ⟨⟨⟨h.1.1, hL σ h 0⟩, fun t => ⟨h.1.2 t, hL σ h t, hL σ h (t + 1)⟩⟩, h.2⟩⟩

theorem restrict_obsCongruence {P L : S → Prop} {obs : S → O}
    (hcong : ts.ObsCongruence P obs)
    (hL : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂)) :
    (ts.restrict L).ObsCongruence P obs where
  pred := hcong.pred
  trans s₁ s₂ s' heq :=
    and_congr (hcong.trans s₁ s₂ s' heq) (and_congr (hL s₁ s₂ heq) Iff.rfl)

/-- When `L` respects the observational quotient `obs`, restricting `ts` by `L`
preserves `FairObsCongruence`. (See `L2SStrengtheningExamples` for a countermodel
showing this fails when `L` depends on hidden unobservable state.) -/
theorem restrict_fairObsCongruence {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    (hL : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂)) :
    (ts.restrict L).FairObsCongruence obs fair viol where
  trans s₁ s₂ s' heq :=
    and_congr (hcong.trans s₁ s₂ s' heq) (and_congr (hL s₁ s₂ heq) Iff.rfl)
  viol := hcong.viol
  fair := hcong.fair

theorem l2sSavedOk_imp_of_obs {obs : S → O} {L : S → Prop} {m : Nat}
    (hL : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂))
    {st : L2SState S O m} (hok : l2sSavedOk obs L st)
    {s : S} (hs : st.savedObs = some (obs s)) : L s := by
  obtain ⟨s', heq, hL'⟩ := hok (obs s) hs
  exact (hL s' s heq).mp hL'

/-- `l2sSavedOk obs L` is a 1-inductive reachability invariant of `(ts.restrict L).l2sSystem`. -/
theorem l2sSavedOk_reachInvariant {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop} :
    ((ts.restrict L).l2sSystem obs fair viol).ReachInvariant (l2sSavedOk obs L) := by
  refine ((ts.restrict L).l2sSystem obs fair viol).kInduction_sound (k := 1) ?_ ?_
  · intro p k hk hp
    have hk0 : k = 0 := by omega
    subst hk0
    intro o ho
    rw [hp.1.2.2.1] at ho
    cases ho
  · intro p hp hprev o ho
    have hstep := hp 0 (by omega)
    have hprev0 : l2sSavedOk obs L (p 0) := hprev 0 (by omega)
    cases hs0 : (p 0).saved
    · cases hs1 : (p 1).saved
      · have hnone := (hstep.2.2.2.1 hs1).1
        rw [hnone] at ho
        cases ho
      · have hsnap := (hstep.2.2.2.2.1 hs0 hs1).1
        rw [hsnap] at ho
        exact ⟨(p 0).cur, Option.some.inj ho, hstep.1.2.1⟩
    · have hhold := (hstep.2.2.2.2.2 hs0).1
      rw [hhold] at ho
      exact hprev0 o ho

/-- Adding `l2sSavedOk obs L` preserves the exact reachable set of `(ts.restrict L).l2sSystem`. -/
theorem l2sSystemStrengthened_reachable_iff {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop} {st : L2SState S O m} :
    (ts.l2sSystemStrengthened obs fair viol L).Reachable st ↔
    ((ts.restrict L).l2sSystem obs fair viol).Reachable st :=
  ((ts.restrict L).l2sSystem obs fair viol).restrict_reachable_iff_of_reachInvariant
    (ts.l2sSavedOk_reachInvariant)

/-- Observational congruence on `l2sSystemStrengthened` when `ts` satisfies
`FairObsCongruence` and `L` respects `obs`, justifying `SimpleStepObs` pruning in
strengthened `l2s` k-induction. -/
theorem l2sSystemStrengthened_obsCongruence {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    (hL : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂)) :
    (ts.l2sSystemStrengthened obs fair viol L).ObsCongruence
      (fun st => ¬ l2sBad obs st) (l2sObs obs) :=
  ((ts.restrict L).l2sSystem obs fair viol).restrict_obsCongruence
    ((ts.restrict L).l2sSystem_obsCongruence (ts.restrict_fairObsCongruence hcong hL))
    (fun st₁ st₂ heq => by
      change (obs st₁.cur, st₁.saved, st₁.savedObs, st₁.seenViol, st₁.seenFair) =
        (obs st₂.cur, st₂.saved, st₂.savedObs, st₂.seenViol, st₂.seenFair) at heq
      have hso : st₁.savedObs = st₂.savedObs :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      simp [l2sSavedOk, hso])

/-- Finite-quotient proof soundness for restricted `l2s`: if `L` holds on all fair runs
of `ts` and `¬ l2sBad` is reach-invariant on `(ts.restrict L).l2sSystem`, then no fair
run of `ts` visits `viol`. -/
theorem finite_l2sSystem_restrict_proves_fair_safety [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hL : ts.FairInvariant fair L)
    (hinv : ((ts.restrict L).l2sSystem obs fair viol).ReachInvariant (fun st => ¬ l2sBad obs st)) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  fun σ hσ t => (ts.restrict L).finite_l2sSystem_proves_fair_safety hinv σ
    ((ts.restrict_isFairRun_iff hL).mpr hσ) t

/-- Finite-quotient proof soundness for lemma-strengthened `l2s` (`l2sSystemStrengthened`,
constraining both current states via `ts.restrict L` and saved snapshots via `l2sSavedOk`). -/
theorem finite_l2sSystem_strengthened_proves_fair_safety [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hL : ts.FairInvariant fair L)
    (hinv : (ts.l2sSystemStrengthened obs fair viol L).ReachInvariant (fun st => ¬ l2sBad obs st)) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_restrict_proves_fair_safety hL
    (fun st hreach => hinv st ((ts.l2sSystemStrengthened_reachable_iff).mpr hreach))

/-- Direct k-induction soundness on `l2sSystemStrengthened` over a finite observable quotient `O`. -/
theorem finite_l2sSystem_strengthened_kInduction_proves_fair_safety [Fintype O]
    {obs : S → O} {m : Nat} {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    (hL_obs : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂))
    (hL : ts.FairInvariant fair L) {k : Nat}
    (hbase : (ts.l2sSystemStrengthened obs fair viol L).BaseHolds (fun st => ¬ l2sBad obs st) k)
    (hstep : (ts.l2sSystemStrengthened obs fair viol L).SimpleStepObs (l2sObs obs)
      (fun st => ¬ l2sBad obs st) k) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_strengthened_proves_fair_safety hL
    ((ts.l2sSystemStrengthened obs fair viol L).kInduction_obs_sound
      (ts.l2sSystemStrengthened_obsCongruence hcong hL_obs) hbase hstep)

theorem restrict_hasFairViolatingLasso_mono {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hlasso : (ts.restrict L).HasFairViolatingLasso obs fair viol) :
    ts.HasFairViolatingLasso obs fair viol := by
  obtain ⟨pref, cyc, p, hpath, hclose, hviol, hfair⟩ := hlasso
  exact ⟨pref, cyc, p, (ts.restrict_isInitPath_imp hpath).1, hclose, hviol, hfair⟩

/-- Refutation soundness on restricted `l2s` (arbitrary, possibly infinite state spaces,
without assuming `L` is an invariant): restricting transitions only shrinks paths, so any
reachable `l2sBad` still certifies a genuine fair counterexample of `ts`. -/
theorem l2sSystem_restrict_bad_certifies_fair_counterexample {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    {st : L2SState S O m}
    (hreach : ((ts.restrict L).l2sSystem obs fair viol).Reachable st)
    (hbad : l2sBad obs st) :
    ∃ σ, ts.IsFairRun fair σ ∧ ∃ t, viol (σ t) :=
  ts.fair_lasso_certifies_fair_counterexample hcong
    (ts.restrict_hasFairViolatingLasso_mono
      (((ts.restrict L).l2sSystem_reachable_bad_iff_fairLasso).mp ⟨st, hreach, hbad⟩))

/-- Refutation soundness on `l2sSystemStrengthened` (arbitrary, possibly infinite state
spaces, without assuming `L` is an invariant): any reachable `l2sBad` certifies a genuine
fair counterexample of `ts`. -/
theorem l2sSystem_strengthened_bad_certifies_fair_counterexample {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    {st : L2SState S O m}
    (hreach : (ts.l2sSystemStrengthened obs fair viol L).Reachable st)
    (hbad : l2sBad obs st) :
    ∃ σ, ts.IsFairRun fair σ ∧ ∃ t, viol (σ t) :=
  ts.l2sSystem_restrict_bad_certifies_fair_counterexample hcong
    ((ts.l2sSystemStrengthened_reachable_iff).mp hreach) hbad

/-- When `L` additionally respects `obs`, any reachable `l2sBad` in `l2sSystemStrengthened`
unrolls into a fair counterexample whose loop-closure back-edge remains inside `ts.restrict L`,
certifying `∀ t, L (σ t)` along the entire counterexample run. -/
theorem l2sSystem_strengthened_bad_certifies_restricted_fair_counterexample {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol)
    (hL_obs : ∀ s₁ s₂, obs s₁ = obs s₂ → (L s₁ ↔ L s₂))
    {st : L2SState S O m}
    (hreach : (ts.l2sSystemStrengthened obs fair viol L).Reachable st)
    (hbad : l2sBad obs st) :
    ∃ σ, (ts.restrict L).IsFairRun fair σ ∧ ts.IsFairRun fair σ ∧ (∀ t, L (σ t)) ∧ ∃ t, viol (σ t) := by
  have hreach' := (ts.l2sSystemStrengthened_reachable_iff).mp hreach
  obtain ⟨σ, hfair, hviol⟩ :=
    (ts.restrict L).l2sSystem_bad_certifies_fair_counterexample
      (ts.restrict_fairObsCongruence hcong hL_obs) hreach' hbad
  refine ⟨σ, hfair, ⟨(ts.restrict_refines L).isRun hfair.1, hfair.2⟩, fun t => ?_, hviol⟩
  cases t with
  | zero => exact hfair.1.1.2
  | succ t => exact (hfair.1.2 t).2.2

/-! ## Unbounded fair-run feasibility and `l2s` emptiness -/

-- [impl->req~behavioral-k-induction~1]
/-- Existence of at least one fair infinite run satisfying every Büchi fairness condition `fair r`. -/
def HasFairRun {m : Nat} (fair : Fin m → S → Prop) : Prop :=
  ∃ σ, ts.IsFairRun fair σ

/-- Existence of an observationally closed fair lasso (emptiness / feasibility witness). -/
def HasFairLasso (obs : S → O) {m : Nat} (fair : Fin m → S → Prop) : Prop :=
  ∃ (prefixLen cycleLen : Nat) (p : Nat → S),
    ts.IsInitPath (prefixLen + cycleLen + 1) p ∧
    obs (p (prefixLen + cycleLen + 1)) = obs (p prefixLen) ∧
    ∀ r : Fin m, ∃ t, prefixLen ≤ t ∧ t ≤ prefixLen + cycleLen ∧ fair r (p t)

-- [proof->req~behavioral-k-induction~1]
theorem hasFairLasso_iff_hasFairViolatingLasso_true {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} :
    ts.HasFairLasso obs fair ↔ ts.HasFairViolatingLasso obs fair (fun _ => True) := by
  constructor
  · rintro ⟨pref, cyc, p, hpath, hclose, hfair⟩
    exact ⟨pref, cyc, p, hpath, hclose, ⟨0, Nat.zero_le _, trivial⟩, hfair⟩
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    exact ⟨pref, cyc, p, hpath, hclose, hfair⟩

theorem fairObsCongruence_true {obs : S → O} {m : Nat} {fair : Fin m → S → Prop}
    (htrans : ∀ s₁ s₂ s', obs s₁ = obs s₂ → (ts.trans s₁ s' ↔ ts.trans s₂ s'))
    (hfair : ∀ r s₁ s₂, obs s₁ = obs s₂ → (fair r s₁ ↔ fair r s₂)) :
    ts.FairObsCongruence obs fair (fun _ => True) where
  trans := htrans
  viol _ _ _ := Iff.rfl
  fair := hfair

/-- Exact characterization of `l2s` emptiness (`viol := fun _ => True`, matching
`assertion == null` / `assert [ 1 = 0 ]`): `l2sBad` is reachable iff `ts` admits a
fair violating lasso with `viol = True`. -/
theorem l2sSystem_emptiness_reachable_bad_iff {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} :
    (∃ st, (ts.l2sSystem obs fair (fun _ => True)).Reachable st ∧ l2sBad obs st) ↔
    ts.HasFairViolatingLasso obs fair (fun _ => True) :=
  ts.l2sSystem_reachable_bad_iff_fairLasso

theorem l2sSystem_emptiness_reachable_bad_iff_hasFairLasso {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} :
    (∃ st, (ts.l2sSystem obs fair (fun _ => True)).Reachable st ∧ l2sBad obs st) ↔
    ts.HasFairLasso obs fair :=
  ts.l2sSystem_emptiness_reachable_bad_iff.trans ts.hasFairLasso_iff_hasFairViolatingLasso_true.symm

/-- Whenever `viol` holds on every reachable state (for example, `assert [ !true ]` or
`assert [ 1 = 0 ]` on a model where root is always live), `l2sBad` reachability is
equivalent to `l2s` emptiness (`viol := fun _ => True`). -/
theorem l2sSystem_reachable_bad_iff_emptiness_of_always_viol {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hviol : ts.ReachInvariant viol) :
    (∃ st, (ts.l2sSystem obs fair viol).Reachable st ∧ l2sBad obs st) ↔
    (∃ st, (ts.l2sSystem obs fair (fun _ => True)).Reachable st ∧ l2sBad obs st) := by
  rw [ts.l2sSystem_reachable_bad_iff_fairLasso, ts.l2sSystem_emptiness_reachable_bad_iff]
  constructor
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    exact ⟨pref, cyc, p, hpath, hclose, ⟨0, Nat.zero_le _, trivial⟩, hfair⟩
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    refine ⟨pref, cyc, p, hpath, hclose, ⟨0, Nat.zero_le _, ?_⟩, hfair⟩
    exact hviol (p 0) ⟨0, p, ⟨hpath.1, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, rfl⟩

/-- `HAS_RUN` certification soundness (valid on arbitrary, possibly infinite state spaces):
any reachable `l2sBad` on `l2sSystem obs fair (fun _ => True)` certifies `ts.HasFairRun fair`. -/
theorem l2sSystem_emptiness_certifies_hasFairRun {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop}
    (hcong : ts.FairObsCongruence obs fair (fun _ => True))
    {st : L2SState S O m}
    (hreach : (ts.l2sSystem obs fair (fun _ => True)).Reachable st)
    (hbad : l2sBad obs st) :
    ts.HasFairRun fair := by
  obtain ⟨σ, hfair, _⟩ := ts.l2sSystem_bad_certifies_fair_counterexample hcong hreach hbad
  exact ⟨σ, hfair⟩

/-- Strengthened `HAS_RUN` certification (valid on arbitrary state spaces without assuming
`L` is an invariant): any reachable `l2sBad` on `l2sSystemStrengthened obs fair (fun _ => True) L`
certifies `ts.HasFairRun fair`. -/
theorem l2sSystem_strengthened_emptiness_certifies_hasFairRun {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {L : S → Prop}
    (hcong : ts.FairObsCongruence obs fair (fun _ => True))
    {st : L2SState S O m}
    (hreach : (ts.l2sSystemStrengthened obs fair (fun _ => True) L).Reachable st)
    (hbad : l2sBad obs st) :
    ts.HasFairRun fair := by
  obtain ⟨σ, hfair, _⟩ :=
    ts.l2sSystem_strengthened_bad_certifies_fair_counterexample hcong hreach hbad
  exact ⟨σ, hfair⟩

/-- `NO_RUN` finite-state emptiness soundness: on a finite observable quotient `[Fintype O]`,
proving `ReachInvariant (fun st => ¬ l2sBad obs st)` on `l2sSystem obs fair (fun _ => True)`
proves `¬ ts.HasFairRun fair`. (Unsound on infinite state spaces: see `counterTS` in
`L2SStrengtheningExamples`.) -/
theorem finite_l2sSystem_emptiness_proves_noFairRun [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop}
    (hinv : (ts.l2sSystem obs fair (fun _ => True)).ReachInvariant (fun st => ¬ l2sBad obs st)) :
    ¬ ts.HasFairRun fair := by
  rintro ⟨σ, hfair⟩
  exact ts.finite_l2sSystem_proves_fair_safety hinv σ hfair 0 trivial

/-- Direct k-induction emptiness proof (`NO_RUN`) on a finite observable quotient `O`. -/
theorem finite_l2sSystem_emptiness_kInduction_proves_noFairRun [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop}
    (hcong : ts.FairObsCongruence obs fair (fun _ => True)) {k : Nat}
    (hbase : (ts.l2sSystem obs fair (fun _ => True)).BaseHolds (fun st => ¬ l2sBad obs st) k)
    (hstep : (ts.l2sSystem obs fair (fun _ => True)).SimpleStepObs (l2sObs obs)
      (fun st => ¬ l2sBad obs st) k) :
    ¬ ts.HasFairRun fair :=
  ts.finite_l2sSystem_emptiness_proves_noFairRun
    ((ts.l2sSystem obs fair (fun _ => True)).kInduction_obs_sound
      (ts.l2sSystem_obsCongruence hcong) hbase hstep)

/-- Strengthened finite-state `NO_RUN` emptiness proof using a fair-run invariant `L`. -/
theorem finite_l2sSystem_strengthened_emptiness_proves_noFairRun [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop} {L : S → Prop}
    (hL : ts.FairInvariant fair L)
    (hinv : (ts.l2sSystemStrengthened obs fair (fun _ => True) L).ReachInvariant
      (fun st => ¬ l2sBad obs st)) :
    ¬ ts.HasFairRun fair := by
  rintro ⟨σ, hfair⟩
  exact ts.finite_l2sSystem_strengthened_proves_fair_safety hL hinv σ hfair 0 trivial

/-- Exact equivalence on finite observable quotients `[Fintype O]` with `FairObsCongruence`:
`l2s` emptiness (`ReachInvariant (¬ l2sBad obs)` with `viol = True`) holds if and only if
`¬ ts.HasFairRun fair`. -/
theorem finite_l2sSystem_emptiness_iff_noFairRun [Fintype O] {obs : S → O} {m : Nat}
    {fair : Fin m → S → Prop}
    (hcong : ts.FairObsCongruence obs fair (fun _ => True)) :
    (ts.l2sSystem obs fair (fun _ => True)).ReachInvariant (fun st => ¬ l2sBad obs st) ↔
    ¬ ts.HasFairRun fair :=
  ⟨ts.finite_l2sSystem_emptiness_proves_noFairRun,
    fun hno _ hreach hbad => hno (ts.l2sSystem_emptiness_certifies_hasFairRun hcong hreach hbad)⟩

/-! ## Captured-`previous` 1-step Markov history extension -/

-- [impl->req~behavioral-k-induction~1]
/-- 1-step observable predecessor history state `(hasPrev, prevObs, cur)` represented via
`Option O × S`, matching `TemporalTester.sameObservableState` when
`usesCapturedPrevious = true` (comparing `hasPrev` and live observable predecessor slots
while ignoring unobservable dead-slot reference values). -/
structure PrevState (O : Type v) (S : Type u) where
  prev : Option O
  cur : S

/-- Observational projection for `PrevState` recording both `hasPrev`/predecessor observation
and current observation. -/
def prevObs (obs : S → O) (st : PrevState O S) : Option O × O :=
  (st.prev, obs st.cur)

/-- 1-step history transition system over an initial predicate `init0` and history-dependent
transition relation `R prevObs cur next` (e.g., captured `previous` in a Clafer constraint). -/
def prevHistorySystem (obs : S → O) (init0 : S → Prop) (R : Option O → S → S → Prop) :
    System (PrevState O S) where
  init st := st.prev = none ∧ init0 st.cur
  trans st st' := st'.prev = some (obs st.cur) ∧ R st.prev st.cur st'.cur

/-- Trace-level observable predecessor lookup (`none` at `t = 0`, `some (obs (τ (t - 1)))` at `t ≥ 1`). -/
def tracePrevObs (obs : S → O) (τ : Nat → S) : Nat → Option O
  | 0 => none
  | t + 1 => some (obs (τ t))

-- [proof->req~behavioral-k-induction~1]
/-- Exact run equivalence between `prevHistorySystem` and infinite traces satisfying
`init0` and the 1-step observable-history relation `R`. -/
theorem prevHistorySystem_isRun_iff {obs : S → O} {init0 : S → Prop}
    {R : Option O → S → S → Prop} {τ : Nat → S} :
    (init0 (τ 0) ∧ ∀ t, R (tracePrevObs obs τ t) (τ t) (τ (t + 1))) ↔
    (prevHistorySystem obs init0 R).IsRun (fun t => ⟨tracePrevObs obs τ t, τ t⟩) := by
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨⟨rfl, h0⟩, fun t => ⟨rfl, hstep t⟩⟩
  · rintro ⟨⟨_, h0⟩, hstep⟩
    exact ⟨h0, fun t => (hstep t).2⟩

/-- On any run of `prevHistorySystem`, the `prev` component is uniquely determined by
`tracePrevObs` of the `cur` sequence. -/
theorem prevHistorySystem_run_prev_eq {obs : S → O} {init0 : S → Prop}
    {R : Option O → S → S → Prop} {ρ : Nat → PrevState O S}
    (hρ : (prevHistorySystem obs init0 R).IsRun ρ) (t : Nat) :
    (ρ t).prev = tracePrevObs obs (fun j => (ρ j).cur) t := by
  cases t with
  | zero => exact hρ.1.1
  | succ t => exact (hρ.2 t).1

/-- Observational congruence of `prevObs`: whenever `R` depends on `cur` only through `obs`
and `P` respects `prevObs`, `prevObs obs` satisfies `ObsCongruence` on `prevHistorySystem`,
justifying `SimpleStepObs` pruning in `TemporalTester.sameObservableState`. -/
theorem prevHistorySystem_obsCongruence {obs : S → O} {init0 : S → Prop}
    {R : Option O → S → S → Prop} {P : PrevState O S → Prop}
    (hR : ∀ po c₁ c₂ n, obs c₁ = obs c₂ → (R po c₁ n ↔ R po c₂ n))
    (hP : ∀ st₁ st₂, prevObs obs st₁ = prevObs obs st₂ → (P st₁ ↔ P st₂)) :
    (prevHistorySystem obs init0 R).ObsCongruence P (prevObs obs) where
  trans st₁ st₂ st' heq := by
    have hp : st₁.prev = st₂.prev := congrArg Prod.fst heq
    have hc : obs st₁.cur = obs st₂.cur := congrArg Prod.snd heq
    constructor
    · rintro ⟨hprev', hrel⟩
      exact ⟨hc ▸ hprev', hp ▸ (hR st₁.prev st₁.cur st₂.cur st'.cur hc).mp hrel⟩
    · rintro ⟨hprev', hrel⟩
      exact ⟨hc.symm ▸ hprev', hp.symm ▸ (hR st₂.prev st₂.cur st₁.cur st'.cur hc.symm).mp hrel⟩
  pred st₁ st₂ heq := hP st₁ st₂ heq

/-- Fair observational congruence of `prevObs` for generalized Büchi `l2s` certification
under captured `previous`. -/
theorem prevHistorySystem_fairObsCongruence {obs : S → O} {init0 : S → Prop}
    {R : Option O → S → S → Prop} {m : Nat}
    {fair : Fin m → PrevState O S → Prop} {viol : PrevState O S → Prop}
    (hR : ∀ po c₁ c₂ n, obs c₁ = obs c₂ → (R po c₁ n ↔ R po c₂ n))
    (hviol : ∀ st₁ st₂, prevObs obs st₁ = prevObs obs st₂ → (viol st₁ ↔ viol st₂))
    (hfair : ∀ r st₁ st₂, prevObs obs st₁ = prevObs obs st₂ → (fair r st₁ ↔ fair r st₂)) :
    (prevHistorySystem obs init0 R).FairObsCongruence (prevObs obs) fair viol where
  trans st₁ st₂ st' heq :=
    (prevHistorySystem_obsCongruence (P := fun _ => True) hR (fun _ _ _ => Iff.rfl)).trans st₁ st₂ st' heq
  viol := hviol
  fair := hfair

/-- On any init-anchored lasso in `prevHistorySystem`, closing `prevObs` at `L + 1` back to
`loop` forces `loop ≥ 1` (since `hasPrev(0) = none ≠ some _ = hasPrev(L + 1)`) and enforces
predecessor equality `obs (p (loop + cycleLen)).cur = obs (p (loop - 1)).cur`. -/
theorem prevHistorySystem_lasso_loop_ge_one {obs : S → O} {init0 : S → Prop}
    {R : Option O → S → S → Prop} {loop cycleLen : Nat} {p : Nat → PrevState O S}
    (hpath : (prevHistorySystem obs init0 R).IsInitPath (loop + cycleLen + 1) p)
    (hclose : prevObs obs (p (loop + cycleLen + 1)) = prevObs obs (p loop)) :
    1 ≤ loop ∧ obs (p (loop + cycleLen)).cur = obs (p (loop - 1)).cur := by
  have hprev_eq : (p (loop + cycleLen + 1)).prev = (p loop).prev := congrArg Prod.fst hclose
  have hprev_end : (p (loop + cycleLen + 1)).prev = some (obs (p (loop + cycleLen)).cur) :=
    (hpath.2 (loop + cycleLen) (by omega)).1
  cases loop with
  | zero =>
    have hprev0 : (p 0).prev = none := hpath.1.1
    rw [hprev_end, hprev0] at hprev_eq
    cases hprev_eq
  | succ k =>
    have hprev_loop : (p (k + 1)).prev = some (obs (p k).cur) :=
      (hpath.2 k (by omega)).1
    rw [hprev_end, hprev_loop] at hprev_eq
    exact ⟨Nat.succ_le_succ (Nat.zero_le k), Option.some.inj hprev_eq⟩

/-! ## Captured-`next` registered 1-step edge latch -/

-- [impl->req~behavioral-k-induction~1]
/-- Registered 1-step edge latch extension (`compileStepLatch`): adds a Boolean latch `v`
constrained by `v = true ↔ edge s s'` on every transition, with zero Büchi fairness. -/
def edgeLatchSystem (edge : S → S → Prop) : System (S × Bool) where
  init p := ts.init p.1
  trans p q := ts.trans p.1 q.1 ∧ (p.2 = true ↔ edge p.1 q.1)

/-- Observational projection including the registered 1-step edge latch `v`
(matching `TemporalTester.allLatches`). -/
def edgeLatchObs (obs : S → O) (p : S × Bool) : O × Bool :=
  (obs p.1, p.2)

-- [proof->req~behavioral-k-induction~1]
/-- Every infinite run of `edgeLatchSystem` uniquely sets `v t ↔ edge (σ t) (σ (t + 1))`
with zero Büchi fairness, and every run of `ts` lifts canonically. -/
theorem edgeLatchSystem_isRun_iff {edge : S → S → Prop} {σ : Nat → S} {v : Nat → Bool} :
    (ts.edgeLatchSystem edge).IsRun (fun t => (σ t, v t)) ↔
    ts.IsRun σ ∧ ∀ t, v t = true ↔ edge (σ t) (σ (t + 1)) := by
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨⟨h0, fun t => (hstep t).1⟩, fun t => (hstep t).2⟩
  · rintro ⟨⟨h0, hstep⟩, hv⟩
    exact ⟨h0, fun t => ⟨hstep t, hv t⟩⟩

/-- Canonical lifting of any run of `ts` into `edgeLatchSystem`. -/
theorem edgeLatchSystem_lift {edge : S → S → Prop} {σ : Nat → S} (hσ : ts.IsRun σ) :
    ∃ v : Nat → Bool, (ts.edgeLatchSystem edge).IsRun (fun t => (σ t, v t)) ∧
      ∀ t, v t = true ↔ edge (σ t) (σ (t + 1)) := by
  classical
  let v : Nat → Bool := fun t => decide (edge (σ t) (σ (t + 1)))
  have hv : ∀ t, v t = true ↔ edge (σ t) (σ (t + 1)) := fun t => by simp [v]
  exact ⟨v, (ts.edgeLatchSystem_isRun_iff).mpr ⟨hσ, hv⟩, hv⟩

/-- Observational congruence of `edgeLatchObs`: including the registered latch `v` in the
observable state preserves `ObsCongruence` for any `obs`-respecting `edge`. -/
theorem edgeLatchSystem_obsCongruence {obs : S → O} {edge : S → S → Prop} {P : S × Bool → Prop}
    (hcong : ts.ObsCongruence (fun _ => True) obs)
    (hedge : ∀ s₁ s₂ s', obs s₁ = obs s₂ → (edge s₁ s' ↔ edge s₂ s'))
    (hP : ∀ p₁ p₂, edgeLatchObs obs p₁ = edgeLatchObs obs p₂ → (P p₁ ↔ P p₂)) :
    (ts.edgeLatchSystem edge).ObsCongruence P (edgeLatchObs obs) where
  trans p₁ p₂ q heq := by
    change (obs p₁.1, p₁.2) = (obs p₂.1, p₂.2) at heq
    rcases Prod.mk.inj heq with ⟨hs, hv⟩
    constructor
    · rintro ⟨ht, he⟩
      exact ⟨(hcong.trans p₁.1 p₂.1 q.1 hs).mp ht, hv ▸ he.trans (hedge p₁.1 p₂.1 q.1 hs)⟩
    · rintro ⟨ht, he⟩
      exact ⟨(hcong.trans p₁.1 p₂.1 q.1 hs).mpr ht, hv.symm ▸ he.trans (hedge p₁.1 p₂.1 q.1 hs).symm⟩
  pred p₁ p₂ heq := hP p₁ p₂ heq

/-- Fair observational congruence of `edgeLatchObs` for generalized Büchi `l2s`
over systems extended with a registered 1-step edge latch. -/
theorem edgeLatchSystem_fairObsCongruence {obs : S → O} {edge : S → S → Prop} {m : Nat}
    {fair : Fin m → S × Bool → Prop} {viol : S × Bool → Prop}
    (hcong : ts.ObsCongruence (fun _ => True) obs)
    (hedge : ∀ s₁ s₂ s', obs s₁ = obs s₂ → (edge s₁ s' ↔ edge s₂ s'))
    (hviol : ∀ p₁ p₂, edgeLatchObs obs p₁ = edgeLatchObs obs p₂ → (viol p₁ ↔ viol p₂))
    (hfair : ∀ r p₁ p₂, edgeLatchObs obs p₁ = edgeLatchObs obs p₂ → (fair r p₁ ↔ fair r p₂)) :
    (ts.edgeLatchSystem edge).FairObsCongruence (edgeLatchObs obs) fair viol where
  trans p₁ p₂ q heq :=
    (ts.edgeLatchSystem_obsCongruence (P := fun _ => True) hcong hedge (fun _ _ _ => Iff.rfl)).trans p₁ p₂ q heq
  viol := hviol
  fair := hfair

/-- Loop-boundary consistency of the registered captured-`next` latch:
on any init path of `edgeLatchSystem` closing `edgeLatchObs obs (p (L + 1)) = edgeLatchObs obs (p loop)`,
the terminal latch value `(p (L + 1)).2` is fixed to `edge (p loop).1 (p (loop + 1)).1`,
preventing unconstrained terminal boundary values when composed under outer `X` / `F` / `G` / `historically`. -/
theorem edgeLatchSystem_lasso_boundary {obs : S → O} {edge : S → S → Prop}
    {loop cycleLen : Nat} {p : Nat → S × Bool}
    (hpath : (ts.edgeLatchSystem edge).IsInitPath (loop + cycleLen + 1) p)
    (hclose : edgeLatchObs obs (p (loop + cycleLen + 1)) = edgeLatchObs obs (p loop)) :
    (p (loop + cycleLen + 1)).2 = true ↔ edge (p loop).1 (p (loop + 1)).1 := by
  change (obs (p (loop + cycleLen + 1)).1, (p (loop + cycleLen + 1)).2) =
    (obs (p loop).1, (p loop).2) at hclose
  have hv_eq : (p (loop + cycleLen + 1)).2 = (p loop).2 := (Prod.mk.inj hclose).2
  rw [hv_eq]
  exact (hpath.2 loop (by omega)).2

/-- Nested-`X` loop-boundary consistency for captured-`next` expressions
(such as `X (let old = x.dref in X (...))`): stacking an outer `Next` latch `w`
(`w = true ↔ v' = true`) on top of `edgeLatchSystem edge` fixes the outer latch at the
last cycle state `loop + cycleLen` to `edge (p loop).1.1 (p (loop + 1)).1.1` across the
loop back-edge. -/
theorem edgeLatchSystem_nestedNext_lasso_boundary {obs : S → O} {edge : S → S → Prop}
    {loop cycleLen : Nat} {p : Nat → (S × Bool) × Bool}
    (hpath : ((ts.edgeLatchSystem edge).edgeLatchSystem (fun _ q => q.2 = true)).IsInitPath
      (loop + cycleLen + 1) p)
    (hclose : edgeLatchObs (edgeLatchObs obs) (p (loop + cycleLen + 1)) =
      edgeLatchObs (edgeLatchObs obs) (p loop)) :
    (p (loop + cycleLen)).2 = true ↔ edge (p loop).1.1 (p (loop + 1)).1.1 := by
  have houter_last : (p (loop + cycleLen)).2 = true ↔ (p (loop + cycleLen + 1)).1.2 = true :=
    (hpath.2 (loop + cycleLen) (by omega)).2
  have hinner_path : (ts.edgeLatchSystem edge).IsInitPath (loop + cycleLen + 1) (fun t => (p t).1) :=
    ⟨hpath.1, fun i hi => (hpath.2 i hi).1⟩
  have hinner_close : edgeLatchObs obs (p (loop + cycleLen + 1)).1 = edgeLatchObs obs (p loop).1 := by
    change (edgeLatchObs obs (p (loop + cycleLen + 1)).1, (p (loop + cycleLen + 1)).2) =
      (edgeLatchObs obs (p loop).1, (p loop).2) at hclose
    exact congrArg Prod.fst hclose
  exact houter_last.trans (ts.edgeLatchSystem_lasso_boundary hinner_path hinner_close)

end System
end Clafer.Behavioral.TransitionSystem
