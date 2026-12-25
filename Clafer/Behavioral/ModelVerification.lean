module

public import Clafer.Behavioral.TemporalTester

/-!
# Deterministic safety monitors and end-to-end model verification

Builds on `TemporalTester` and `TraceSystem` to provide:

1. **Deterministic past and safety assertion monitors** (`DetMonitor`,
   `compilePastDet`, `SafetySpec`, and surface bridges for past/`next`/
   `always`/`weakUntil`/`finally` covering strict `Defined` and signed truth).
2. **Model compilation and concrete base bridges** (`compileModelSystem`,
   `compileFairProduct`, `structuralSystem_exactBase`, `scopedSystem_exactBase`,
   and `behavioralSystem_exactBase`).
3. **End-to-end verification theorems** for safety k-induction, certified BMC
   counterexamples, multi-step `NoInitPath` scenario impossibility, and
   generalized Büchi `l2s` verification, together with fixed-pool
   `Properties.Model.Asserts`, `Counterexample`, and `¬ Possible` corollaries
   over `scopedBehavioralModel`.
-/

@[expose] public section
namespace Clafer.Behavioral.ModelVerification

open Clafer.Behavioral
open Clafer.Behavioral.TransitionSystem
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.TemporalTester

universe u v w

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

/-- Deterministic 1-step relational monitor: outputs `True` at `t = 0` and
`rel (σ t) (σ (t + 1))` at `t + 1` (zero nondeterministic prophecy). -/
def ofStep (rel : S → S → Prop) : DetMonitor S where
  Aux := PropBox.{u}
  m0 _ := PropBox.mk True
  mStep s _ s' := PropBox.mk (rel s s')
  out _ q := q.val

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

-- [proof->req~behavioral-k-induction~1]
theorem eval_ofStep (rel : S → S → Prop) (σ : Nat → S) (t : Nat) :
    (ofStep rel).eval σ t ↔ match t with | 0 => True | t + 1 => rel (σ t) (σ (t + 1)) := by
  cases t <;> rfl

theorem forall_eval_ofStep (rel : S → S → Prop) (σ : Nat → S) :
    (∀ t, (ofStep rel).eval σ t) ↔ ∀ t, rel (σ t) (σ (t + 1)) :=
  (forall_congr' (eval_ofStep rel σ)).trans (SafetyDuality.forall_oneStep_iff_delayed rel σ).symm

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
  | oneStep (contexts : TraceState C U → Set U) (body : Core A D 0) (hb : CoreFragments.IsOneStep body)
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
  | .oneStep ctx body _ =>
      ∀ t x, x ∈ ctx (σ t) → x ∈ (σ t).live →
        body.eval (toTrace ids σ) (O.toObservation (toTrace ids σ)) (.closed x) t
  | .conj s₁ s₂ => s₁.Holds ids O σ ∧ s₂.Holds ids O σ

/-- Compile a `SafetySpec` into a deterministic `DetMonitor` whose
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
  | .oneStep ctx body hb =>
      DetMonitor.ofStep (fun s s' => ∀ x, x ∈ ctx s → x ∈ s.live →
        SafetyDuality.evalCoreOneStep ids O body hb (.closed x) s s')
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
  | oneStep ctx body hb =>
    refine (DetMonitor.forall_eval_ofStep
      (fun s s' => ∀ x, x ∈ ctx s → x ∈ s.live →
        SafetyDuality.evalCoreOneStep ids O body hb (.closed x) s s') σ).trans ?_
    exact forall_congr' fun t => forall_congr' fun x =>
      imp_congr Iff.rfl (imp_congr Iff.rfl
        (SafetyDuality.evalCoreOneStep_iff ids O σ body hb (.closed x) t))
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

-- [impl->req~behavioral-k-induction~1]
/-- Syntactic `SafetySpec` compiled from any `IsOneStep` surface assertion
(arbitrary Boolean connectives, nested state-local `let`, and quantifiers over
state-local subformulas at `t` and `X (stateLocal)` subformulas across `(t, t + 1)`),
lowering strict `Defined` and signed T2 parent-lifetime truth via `Formula.checkedCore`. -/
noncomputable def ofOneStep (ctx : TraceState C U → Set U) (body : Formula A D 0)
    (hb : SafetyDuality.IsOneStep body) :
    SafetySpec (CheckedAtom A D) D C U :=
  .oneStep ctx (body.checkedCore true) (SafetyDuality.checkedCore_isOneStep body true hb)

-- [proof->req~behavioral-k-induction~1]
/-- Exact bridge from any `IsOneStep` surface assertion (including `let`-captured
1-step guarded assertions like `let s = x.dref in ((g && s > 0) => X (x < s))`
and `X p => X q`) to `SafetySpec.ofOneStep`. -/
theorem ofOneStep_holds_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (ctx : TraceState C U → Set U) (body : Formula A D 0) (hb : SafetyDuality.IsOneStep body)
    (τ : Trace C U) (hids : τ.identities = ids) :
    (SafetySpec.ofOneStep ctx body hb).Holds ids obs.checked (ofTrace τ) ↔
      (⟨fun τ' t => ctx (ofTrace τ' t), body⟩ : Properties.Constraint C A D U).Holds τ (obs.toPartial τ) := by
  rw [← Properties.Constraint.core_iff, ofOneStep, Holds, toTrace_ofTrace_eq ids τ hids, obs.checked_toObservation]
  rfl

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
/-- Compositional soundness of `compileModelSystem`: for arbitrary Clafer model
constraints, dropping Büchi fairness while keeping all 1-step tester equations
yields a `SoundAbstraction`. -/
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
models: every unfair 1-step run projects back to a satisfying infinite trace of
`m` without Büchi fairness. -/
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

/-! ## 6b. Strengthened `l2s`, unbounded feasibility, and vacuity contracts -/

private theorem toTrace_ofTrace_eq' (ids : Identities C U) (τ : Trace C U)
    (hids : τ.identities = ids) : toTrace ids (ofTrace τ) = τ := by
  cases τ with
  | mk tids tlive tderef =>
    have h : tids = ids := hids
    subst h
    rfl

-- [impl->req~behavioral-k-induction~1]
/-- Single-state strict satisfaction predicate (`Defined ∧ denote`) for an `IsStateLocal`
Clafer constraint, converting a previously proved state-local assertion into a state-level
lemma `L` for strengthening `l2sSystemStrengthened`. -/
noncomputable def stateLocalPred (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (c : StateLocalConstraint C A D U) (hc : SafetyDuality.IsStateLocal c.body)
    (s : TraceState C U) : Prop :=
  ∀ x, x ∈ c.contexts s → x ∈ s.live →
    SafetyDuality.evalStateLocalDefined ids obs c.body hc (.closed x) s ∧
    SafetyDuality.evalStateLocalDenote ids obs c.body hc true (.closed x) s

-- [proof->req~behavioral-k-induction~1]
theorem stateLocalPred_iff (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (c : StateLocalConstraint C A D U) (hc : SafetyDuality.IsStateLocal c.body)
    (τ : Trace C U) (hids : τ.identities = ids) :
    (∀ t, stateLocalPred ids obs c hc (ofTrace τ t)) ↔
      c.toConstraint.Holds τ (obs.toPartial τ) := by
  have htr : toTrace ids (ofTrace τ) = τ := toTrace_ofTrace_eq' ids τ hids
  refine forall_congr' fun t => forall_congr' fun x =>
    imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  have hd := SafetyDuality.evalStateLocalDefined_iff ids obs (ofTrace τ) c.body hc (.closed x) t
  have ht := SafetyDuality.evalStateLocalDenote_iff ids obs (ofTrace τ) c.body hc true (.closed x) t
  rw [htr] at hd ht
  exact and_congr hd ht

/-- Canonical fair lifting helper for `compileFairProduct`: every satisfying trace `τ`
lifts to a fair run `ρ` of `compileFairProduct` whose projection agrees pointwise with
`ofTrace τ` and whose violation-freedom entails `a.toConstraint.Holds τ`. -/
private theorem compileFairProduct_canonical_lift {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U)
    {nFair : Nat}
    (fair : Fin nFair → ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1.1) r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f (proj r.1.1) r.2 → fair idx r))
    {τ : Trace C U} (hdom : τ ∈ Domain)
    (hsat : (⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩ :
      Properties.Model C A D U).Satisfies τ) :
    ∃ ρ, (compileFairProduct ids obs base proj cs a).IsFairRun fair ρ ∧
      (∀ t, proj (ρ t).1.1 = ofTrace τ t) ∧
      ((∀ t, ¬ compileFairProduct_viol ids obs proj cs a (ρ t)) →
        a.toConstraint.Holds τ (obs.toPartial τ)) := by
  classical
  obtain ⟨hadm, hcs⟩ := hsat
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
  have hrun : (compileFairProduct ids obs base proj cs a).IsRun ρ :=
    ⟨⟨⟨hβ.1, fun ix => (hspecM ix).1.1.1, houtM 0⟩, fun x => (hspecA x).1.1.1⟩,
     fun t => ⟨⟨hβ.2 t, fun ix => (hspecM ix).1.1.2 t, houtM (t + 1)⟩, fun x => (hspecA x).1.1.2 t⟩⟩
  have hfair : (compileFairProduct ids obs base proj cs a).IsFairRun fair ρ := by
    refine ⟨hrun, fun idx t => ?_⟩
    rcases hfair_sub idx with ⟨f, ⟨ix, g, hg, rfl⟩, himp⟩ | ⟨f, ⟨x, g, hg, rfl⟩, himp⟩
    · obtain ⟨j, hj, hgj⟩ := (hspecM ix).1.2 g hg t
      exact ⟨j, hj, himp (ρ j) hgj⟩
    · obtain ⟨j, hj, hgj⟩ := (hspecA x).1.2 g hg t
      exact ⟨j, hj, himp (ρ j) hgj⟩
  refine ⟨ρ, hfair, hproj, fun hno_viol => ?_⟩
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

/-- End-to-end strengthened finite-quotient generalized Büchi `l2s` proof soundness:
strengthens `compileFairProduct` with any fair-run invariant `L` (e.g., Houdini / Spacer /
k-induction invariant or previously proved fair-safety property) via `l2sSystemStrengthened`. -/
theorem compiled_l2s_strengthened_proves_assertion {I : Type u} [Fintype O] (ids : Identities C U)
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
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f (proj r.1.1) r.2 → fair idx r))
    (L : ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop) :
    let ts := compileFairProduct ids obs base proj cs a
    let viol := compileFairProduct_viol ids obs proj cs a
    ts.FairInvariant fair L →
    (ts.l2sSystemStrengthened obsProj fair viol L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.toConstraint.Holds τ (m.observations τ) := by
  intro ts viol hL hinv m τ hdom hsat
  obtain ⟨ρ, hfair, _, hholds⟩ :=
    compileFairProduct_canonical_lift ids obs admissible Domain hids_dom base proj hbase cs a
      fair hfair_sub hdom hsat
  exact hholds (ts.finite_l2sSystem_strengthened_proves_fair_safety hL hinv ρ hfair)

/-- End-to-end strengthened finite-quotient `l2s` proof using a previously proved
state-local assertion `lemmaA`: valid even when `fair` retains only a subset of model
fairness obligations (over-approximation), because every genuine satisfying trace `τ`
already satisfies `lemmaA` at every step. -/
theorem compiled_l2s_strengthened_by_stateLocal_proves_assertion {I : Type u} [Fintype O]
    (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    (a : StateLocalConstraint C A D U)
    (lemmaA : StateLocalConstraint C A D U)
    (hloc : SafetyDuality.IsStateLocal lemmaA.body)
    {nFair : Nat}
    (obsProj : ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1.1) r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f (proj r.1.1) r.2 → fair idx r)) :
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    let ts := compileFairProduct ids obs base proj cs a
    let viol := compileFairProduct_viol ids obs proj cs a
    let L := fun r : (B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux =>
      stateLocalPred ids obs lemmaA hloc (proj r.1.1)
    (∀ τ, τ ∈ Domain → m.Satisfies τ → lemmaA.toConstraint.Holds τ (m.observations τ)) →
    (ts.l2sSystemStrengthened obsProj fair viol L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    ∀ τ, τ ∈ Domain → m.Satisfies τ → a.toConstraint.Holds τ (m.observations τ) := by
  intro m ts viol L hlemma hinv τ hdom hsat
  obtain ⟨ρ, hfair, hproj, hholds⟩ :=
    compileFairProduct_canonical_lift ids obs admissible Domain hids_dom base proj hbase cs a
      fair hfair_sub hdom hsat
  have hL_along : ∀ t, L (ρ t) := by
    have hall := (stateLocalPred_iff ids obs lemmaA hloc τ (hids_dom τ hdom)).mpr (hlemma τ hdom hsat)
    intro t
    change stateLocalPred ids obs lemmaA hloc (proj (ρ t).1.1)
    rw [hproj t]
    exact hall t
  have hfair_res : (ts.restrict L).IsFairRun fair ρ :=
    ⟨⟨⟨hfair.1.1, hL_along 0⟩, fun t => ⟨hfair.1.2 t, hL_along t, hL_along (t + 1)⟩⟩, hfair.2⟩
  have hinv_res : ((ts.restrict L).l2sSystem obsProj fair viol).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) :=
    fun st hreach => hinv st ((ts.l2sSystemStrengthened_reachable_iff).mpr hreach)
  exact hholds ((ts.restrict L).finite_l2sSystem_proves_fair_safety hinv_res ρ hfair_res)

/-- End-to-end strengthened `l2s` counterexample certification (arbitrary state spaces,
without assuming `L` is an invariant): any reachable `l2sBad` in `l2sSystemStrengthened`
certifies a genuine infinite-trace `Counterexample` of the unrestricted model. -/
theorem compiled_l2s_strengthened_certifies_counterexample {I : Type u} (ids : Identities C U)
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
      ∃ idx : Fin nFair, ∀ r, fair idx r → f (proj r.1.1) r.2)
    (L : ((B × (compileConstraints ids obs cs).Aux) × (compileAssertionTester ids obs a).Aux) → Prop) :
    let ts := compileFairProduct ids obs base proj cs a
    let viol := compileFairProduct_viol ids obs proj cs a
    ts.FairObsCongruence obsProj fair viol →
    ∀ st, (ts.l2sSystemStrengthened obsProj fair viol L).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    let m : Properties.Model C A D U := ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∃ τ, τ ∈ Domain ∧ m.Counterexample a.toConstraint τ := by
  intro ts viol hcong st hreach hbad m
  have hreach_res := (ts.l2sSystemStrengthened_reachable_iff).mp hreach
  have hlasso_res := ((ts.restrict L).l2sSystem_reachable_bad_iff_fairLasso).mp ⟨st, hreach_res, hbad⟩
  obtain ⟨st', hreach', hbad'⟩ :=
    (ts.l2sSystem_reachable_bad_iff_fairLasso).mpr (ts.restrict_hasFairViolatingLasso_mono hlasso_res)
  exact compiled_l2s_certifies_counterexample ids obs admissible Domain base proj hbase cs a
    obsProj fair hfair_covM hfair_covA hcong st' hreach' hbad'

/-- Vacuity transfer: an unsatisfiable Clafer model (`¬ m.Possible ∅`) vacuously asserts
every assertion `a` (including any previously unconfirmed or inconclusive assertions). -/
theorem vacuous_asserts_all (m : Properties.Model C A D U) (hvac : ¬ m.Possible ∅) :
    ∀ a, m.Asserts a :=
  fun _ τ hsat => (hvac ⟨τ, hsat, fun _ hc => hc.elim⟩).elim

theorem possible_empty_iff (m : Properties.Model C A D U) :
    m.Possible ∅ ↔ ∃ τ, m.Satisfies τ := by
  simp [Properties.Model.Possible]

/-- Equivalence between model vacuity (`¬ m.Possible ∅`) and asserting any universally
false assertion `a` (such as `assert [ !true ]` or `assert [ 1 = 0 ]`). -/
theorem not_possible_empty_iff_asserts_false (m : Properties.Model C A D U)
    (a : Properties.Constraint C A D U)
    (hfalse : ∀ τ, m.Satisfies τ → ¬ a.Holds τ (m.observations τ)) :
    ¬ m.Possible ∅ ↔ m.Asserts a :=
  ⟨fun hvac => vacuous_asserts_all m hvac a,
   fun hasserts ⟨τ, hsat, _⟩ => hfalse τ hsat (hasserts τ hsat)⟩

-- [impl->req~behavioral-k-induction~1]
/-- Root-attached syntactic contradiction `assert [ !true ]`. -/
def falseAssertion (ids : Identities C U) : StateLocalConstraint C A D U where
  contexts _ := {ids.root}
  body := .not .truth

-- [proof->req~behavioral-k-induction~1]
theorem falseAssertion_not_holds (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (τ : Trace C U) (hroot : ids.root ∈ τ.live 0) :
    ¬ (falseAssertion ids).toConstraint.Holds τ (obs.toPartial τ) :=
  fun h => (h 0 ids.root rfl hroot).2 trivial

/-- Canonical fair lifting helper for `compileModelSystem` (no assertion tester attached). -/
private theorem compileModelSystem_canonical_lift {I : Type u} (ids : Identities C U)
    (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    {nFair : Nat}
    (fair : Fin nFair → (B × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      ∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1) r.2 → fair idx r)
    {τ : Trace C U} (hdom : τ ∈ Domain)
    (hsat : (⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩ :
      Properties.Model C A D U).Satisfies τ) :
    ∃ ρ, (compileModelSystem ids obs base proj cs).IsFairRun fair ρ ∧
      ∀ t, proj (ρ t).1 = ofTrace τ t := by
  classical
  obtain ⟨hadm, hcs⟩ := hsat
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
  let ρ : Nat → B × (compileConstraints ids obs cs).Aux :=
    fun t => (β t, fun ix => chosenM ix t)
  have hrun : (compileModelSystem ids obs base proj cs).IsRun ρ :=
    ⟨⟨hβ.1, fun ix => (hspecM ix).1.1.1, houtM 0⟩,
     fun t => ⟨hβ.2 t, fun ix => (hspecM ix).1.1.2 t, houtM (t + 1)⟩⟩
  refine ⟨ρ, ⟨hrun, fun idx t => ?_⟩, hproj⟩
  obtain ⟨f, ⟨ix, g, hg, rfl⟩, himp⟩ := hfair_sub idx
  obtain ⟨j, hj, hgj⟩ := (hspecM ix).1.2 g hg t
  exact ⟨j, hj, himp (ρ j) hgj⟩

/-- End-to-end finite-quotient `l2s` emptiness proof (`NO_RUN`): proving
`ReachInvariant (¬ l2sBad obsProj)` on `compileModelSystem`'s `l2sSystem obsProj fair (fun _ => True)`
proves no satisfying trace exists in `Domain`. -/
theorem compiled_l2s_emptiness_proves_not_possible {I : Type u} [Fintype O]
    (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : (B × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (B × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      ∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1) r.2 → fair idx r) :
    let ts := compileModelSystem ids obs base proj cs
    (ts.l2sSystem obsProj fair (fun _ => True)).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    let m : Properties.Model C A D U :=
      ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ¬ ∃ τ, τ ∈ Domain ∧ m.Satisfies τ := by
  intro ts hinv m
  rintro ⟨τ, hdom, hsat⟩
  obtain ⟨ρ, hfair, _⟩ :=
    compileModelSystem_canonical_lift ids obs admissible Domain hids_dom base proj hbase cs
      fair hfair_sub hdom hsat
  exact ts.finite_l2sSystem_emptiness_proves_noFairRun hinv ⟨ρ, hfair⟩

/-- Strengthened finite-quotient `l2s` emptiness proof (`NO_RUN`) using a fair-run invariant `L`. -/
theorem compiled_l2s_strengthened_emptiness_proves_not_possible {I : Type u} [Fintype O]
    (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (hids_dom : ∀ τ, τ ∈ Domain → τ.identities = ids)
    (base : System B) (proj : B → TraceState C U)
    (hbase : SoundBase admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : (B × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (B × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      ∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f (proj r.1) r.2 → fair idx r)
    (L : (B × (compileConstraints ids obs cs).Aux) → Prop) :
    let ts := compileModelSystem ids obs base proj cs
    ts.FairInvariant fair L →
    (ts.l2sSystemStrengthened obsProj fair (fun _ => True) L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    let m : Properties.Model C A D U :=
      ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ¬ ∃ τ, τ ∈ Domain ∧ m.Satisfies τ := by
  intro ts hL hinv m
  rintro ⟨τ, hdom, hsat⟩
  obtain ⟨ρ, hfair, _⟩ :=
    compileModelSystem_canonical_lift ids obs admissible Domain hids_dom base proj hbase cs
      fair hfair_sub hdom hsat
  exact ts.finite_l2sSystem_strengthened_emptiness_proves_noFairRun hL hinv ⟨ρ, hfair⟩

/-- End-to-end `l2s` feasibility certification (`HAS_RUN`, valid on arbitrary, possibly
infinite state spaces): any reachable `l2sBad` on `compileModelSystem`'s emptiness product
(`viol := fun _ => True`) certifies a genuine satisfying infinite trace `τ ∈ Domain`. -/
theorem compiled_l2s_feasibility_certifies_possible {I : Type u}
    (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (admissible : Set (Trace C U)) (Domain : Set (Trace C U))
    (base : System B) (proj : B → TraceState C U)
    (hbase : ExactBase ids admissible Domain base proj)
    (cs : I → StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : (B × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (B × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_covM : ∀ f ∈ (compileConstraints ids obs cs).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f (proj r.1) r.2) :
    let ts := compileModelSystem ids obs base proj cs
    ts.FairObsCongruence obsProj fair (fun _ => True) →
    ∀ st, (ts.l2sSystem obsProj fair (fun _ => True)).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    let m : Properties.Model C A D U :=
      ⟨admissible, obs.toPartial, Set.range (fun i => (cs i).toConstraint)⟩
    ∃ τ, τ ∈ Domain ∧ m.Satisfies τ := by
  intro ts hcong st hreach hbad m
  obtain ⟨ρ, hfair⟩ := ts.l2sSystem_emptiness_certifies_hasFairRun hcong hreach hbad
  have hβ : base.IsRun (fun t => (ρ t).1) := ⟨hfair.1.1.1, fun t => (hfair.1.2 t).1⟩
  obtain ⟨hdom, hadm⟩ := hbase.sound (fun t => (ρ t).1) hβ
  let τ := toTrace ids (fun t => proj (ρ t).1)
  refine ⟨τ, hdom, hadm, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [← Properties.Constraint.core_iff]
  intro t x hctx hlive
  have hfair_ix : (compileCore ids obs.checked ((cs i).body.checkedCore true) (.closed x)).IsFairRun
      (fun j => proj (ρ j).1) (fun j => (ρ j).2 (i, x)) := by
    refine ⟨⟨hfair.1.1.2.1 (i, x), fun j => (hfair.1.2 j).2.1 (i, x)⟩, fun g hg t0 => ?_⟩
    obtain ⟨idx, hidx⟩ := hfair_covM (fun s f => g s (f (i, x))) ⟨(i, x), g, hg, rfl⟩
    obtain ⟨j, hj, hfj⟩ := hfair.2 idx t0
    exact ⟨j, hj, hidx (ρ j) hfj⟩
  have hout_t : (compileConstraints ids obs cs).out (proj (ρ t).1) (ρ t).2 := by
    cases t with
    | zero => exact hfair.1.1.2.2
    | succ t => exact (hfair.1.2 t).2.2
  have hctx' : x ∈ (cs i).contexts (proj (ρ t).1) := hctx
  have hlive' : x ∈ (proj (ρ t).1).live := hlive
  have heval := (compileCore_exact_fair ids obs.checked (fun j => proj (ρ j).1)
    ((cs i).body.checkedCore true) (.closed x) hfair_ix t).mp (hout_t (i, x) ⟨hctx', hlive'⟩)
  simpa [m, τ, StateLocalConstraint.toConstraint, obs.checked_toObservation] using heval

/-- Exact `l2s` reachability equivalence between compiling `assert [ !true ]`
(`falseAssertion ids`) via `compileFairProduct` and checking `l2s` emptiness
(`viol := fun _ => True`) directly on `compileModelSystem`, whenever root is live at
initial states. -/
theorem compileFairProduct_falseAssertion_reachable_bad_iff_emptiness {I : Type u}
    (ids : Identities C U) (obs : StateLocalPartialObs A D C U)
    (base : System B) (proj : B → TraceState C U)
    (hroot0 : ∀ b, base.init b → ids.root ∈ (proj b).live)
    (cs : I → StateLocalConstraint C A D U)
    {nFair : Nat}
    (obsProj : (B × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (B × (compileConstraints ids obs cs).Aux) → Prop) :
    let tsM := compileModelSystem ids obs base proj cs
    let tsF := compileFairProduct ids obs base proj cs (falseAssertion ids)
    let violF := compileFairProduct_viol ids obs proj cs (falseAssertion ids)
    (∃ st, (tsF.l2sSystem (fun r => obsProj r.1) (fun idx r => fair idx r.1) violF).Reachable st ∧
      TransitionSystem.System.l2sBad (fun r => obsProj r.1) st) ↔
    (∃ st, (tsM.l2sSystem obsProj fair (fun _ => True)).Reachable st ∧
      TransitionSystem.System.l2sBad obsProj st) := by
  intro tsM tsF violF
  rw [tsF.l2sSystem_reachable_bad_iff_fairLasso, tsM.l2sSystem_emptiness_reachable_bad_iff]
  constructor
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    exact ⟨pref, cyc, fun t => (p t).1,
      ⟨hpath.1.1, fun i hi => (hpath.2 i hi).1⟩, hclose, ⟨0, Nat.zero_le _, trivial⟩, hfair⟩
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    let qA : (compileAssertionTester ids obs (falseAssertion ids)).Aux :=
      fun _ => (PUnit.unit, PUnit.unit)
    refine ⟨pref, cyc, fun t => (p t, qA),
      ⟨⟨hpath.1, fun _ => ⟨trivial, trivial⟩⟩,
       fun i hi => ⟨hpath.2 i hi, fun _ => ⟨trivial, trivial⟩⟩⟩,
      hclose, ⟨0, Nat.zero_le _, ?_⟩, hfair⟩
    intro hout
    exact (hout ids.root ⟨rfl, hroot0 (p 0).1 hpath.1.1⟩).2 trivial

end ModelVerification

/-! ## 7. Concrete structural, scoped, and behavioral base bridges -/

section ConcreteBases
variable {k : Nat} {A D : Nat → Type} {U : Type u} {O : Type w}

-- [proof->req~behavioral-k-induction~1]
/-- Concrete `ExactBase` bridge from `TraceSystem.structuralSystem` to
`Structural.Valid` over a fixed identity pool `ids`. -/
theorem structuralSystem_exactBase (m : Structural.Core k) (hwf : m.WellFormed)
    (ids : Identities (Fin k) U) :
    ExactBase ids
      {τ | m.WellFormed ∧ Structural.Valid m τ}
      {τ | τ.identities = ids}
      (structuralSystem m ids) id where
  lift τ hids hvalid := by
    refine ⟨ofTrace τ, ?_, fun _ => rfl⟩
    have hrun := (structuralSystem_isRun_iff m τ.identities (ofTrace τ)).mpr hvalid.2
    have hids' : τ.identities = ids := hids
    rw [← hids']
    exact hrun
  sound β hβ :=
    ⟨rfl, hwf, (structuralSystem_isRun_iff m ids β).mp hβ⟩

/-- Concrete `ExactBase` bridge from `TraceSystem.scopedSystem` to
`Structural.Valid ∧ WithinScope` over a fixed identity pool `ids` and scope map `scopes`. -/
theorem scopedSystem_exactBase (m : Structural.Core k) (hwf : m.WellFormed)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat) :
    ExactBase ids
      {τ | m.WellFormed ∧ Structural.Valid m τ ∧ WithinScope m.toEffectiveCore τ scopes}
      {τ | τ.identities = ids}
      (scopedSystem m ids scopes) ScopedState.state where
  lift τ hids hadm :=
    ⟨liftScoped τ, scopedSystem_lift m ids scopes hids hadm.2.1 hadm.2.2, fun _ => rfl⟩
  sound β hβ := by
    obtain ⟨hv, hsc⟩ := scopedSystem_projects m ids scopes hβ
    exact ⟨rfl, hwf, hv, hsc⟩

/-- Concrete `ExactBase` bridge from `TraceSystem.behavioralSystem` to
`Structural.Valid ∧ Modifiers.Holds ∧ WithinScope` over a fixed identity pool `ids`. -/
theorem behavioralSystem_exactBase (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat) :
    ExactBase ids
      {τ | m.WellFormed ∧ Structural.Valid m τ ∧ Modifiers.Holds m τ declared ∧
        WithinScope m.toEffectiveCore τ scopes}
      {τ | τ.identities = ids}
      (behavioralSystem m ids declared scopes) BehavioralState.state where
  lift τ hids hadm :=
    ⟨liftBehavioral τ, behavioralSystem_lift m ids declared scopes hids hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2,
      fun t => by cases t <;> rfl⟩
  sound β hβ := by
    obtain ⟨hwf, hv, hmod, hsc⟩ := behavioralSystem_projects m ids declared scopes hβ
    exact ⟨rfl, hwf, hv, hmod, hsc⟩

-- [impl->req~behavioral-k-induction~1]
/-- Fixed-pool, scoped behavioral `Properties.Model`: restricts `Properties.Model.behavioral`
to a fixed identity pool `ids` and T1 scope map `scopes` (`WithinScope`), with state-local
partial observations and attached constraints. -/
def scopedBehavioralModel {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U) :
    Properties.Model (Fin k) A D U where
  admissible := {τ | τ.identities = ids ∧ m.WellFormed ∧ Structural.Valid m τ ∧
    Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
  observations := obs.toPartial
  constraints := Set.range (fun i => (cs i).toConstraint)

private theorem behavioralSystem_exactBase_fixedPool (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat) :
    ExactBase ids
      {τ | τ.identities = ids ∧ m.WellFormed ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
      {τ | τ.identities = ids}
      (behavioralSystem m ids declared scopes) BehavioralState.state where
  lift τ hids hadm :=
    ⟨liftBehavioral τ, behavioralSystem_lift m ids declared scopes hids hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2,
      fun t => by cases t <;> rfl⟩
  sound β hβ := by
    obtain ⟨hwf, hv, hmod, hsc⟩ := behavioralSystem_projects m ids declared scopes hβ
    exact ⟨rfl, rfl, hwf, hv, hmod, hsc⟩

-- [proof->req~behavioral-k-induction~1]
/-- End-to-end k-induction yielding `Properties.Model.Asserts` directly on
`scopedBehavioralModel` (instantiating `base` with `behavioralSystem`, with no
caller-supplied `SoundBase` or `SoundAbstraction` hypothesis). -/
theorem compiled_behavioral_kInduction_asserts {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : Properties.Constraint (Fin k) A D U)
    (spec : SafetySpec (CheckedAtom A D) D (Fin k) U)
    (hspec_imp : ∀ τ, τ.identities = ids → spec.Holds ids obs.checked (ofTrace τ) →
      a.Holds τ (obs.toPartial τ))
    {obsProj : _ → O} {depth : Nat} :
    let base := behavioralSystem m ids declared scopes
    let tsModel := compileModelSystem ids obs base BehavioralState.state cs
    let mon := spec.compile ids obs.checked
    let ts := tsModel.extendDet (fun p => mon.m0 p.1.state) (fun p q p' => mon.mStep p.1.state q p'.1.state)
    let P := fun r => mon.out r.1.1.state r.2
    ts.ObsCongruence P obsProj →
    ts.BaseHolds P depth →
    ts.SimpleStepObs obsProj P depth →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts a := by
  intro base tsModel mon ts P hcong hbase_k hstep_k τ hsat
  have hdom : τ.identities = ids := hsat.1.1
  exact compiled_kInduction_proves_safety ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
    cs a spec hspec_imp hcong hbase_k hstep_k τ hdom hsat

-- [proof->req~behavioral-k-induction~1]
/-- End-to-end deterministic k-induction yielding `Properties.Model.Asserts`
directly on `scopedBehavioralModel` for any `IsOneStep` surface assertion
(`let`-captured guarded `X`, `X p => X q`, nested `let`, quantifiers, and
arbitrary Boolean connectives), compiling into `DetMonitor.ofStep` over
arbitrary (possibly infinite) state spaces with no `[Fintype]` requirement. -/
theorem compiled_behavioral_oneStep_kInduction_asserts {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (ctx : TraceState (Fin k) U → Set U) (body : Formula A D 0)
    (hb : SafetyDuality.IsOneStep body)
    {obsProj : _ → O} {depth : Nat} :
    let base := behavioralSystem m ids declared scopes
    let tsModel := compileModelSystem ids obs base BehavioralState.state cs
    let spec := SafetySpec.ofOneStep ctx body hb
    let mon := spec.compile ids obs.checked
    let ts := tsModel.extendDet (fun p => mon.m0 p.1.state) (fun p q p' => mon.mStep p.1.state q p'.1.state)
    let P := fun r => mon.out r.1.1.state r.2
    ts.ObsCongruence P obsProj →
    ts.BaseHolds P depth →
    ts.SimpleStepObs obsProj P depth →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts
      ⟨fun τ' t => ctx (ofTrace τ' t), body⟩ :=
  compiled_behavioral_kInduction_asserts m ids declared scopes obs cs
    ⟨fun τ' t => ctx (ofTrace τ' t), body⟩
    (SafetySpec.ofOneStep ctx body hb)
    (fun τ hids hspec => (SafetySpec.ofOneStep_holds_iff ids obs ctx body hb τ hids).mp hspec)

/-- End-to-end BMC counterexample certification yielding `Properties.Model.Counterexample`
directly on `scopedBehavioralModel` for `IsPositiveSafety` constraints. -/
theorem compiled_behavioral_bmc_counterexample {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (hsafe : ∀ i, CoreFragments.IsPositiveSafety ((cs i).body.checkedCore true))
    (a : Properties.Constraint (Fin k) A D U)
    (spec : SafetySpec (CheckedAtom A D) D (Fin k) U)
    (hspec_only : ∀ τ, τ.identities = ids → a.Holds τ (obs.toPartial τ) →
      spec.Holds ids obs.checked (ofTrace τ))
    {depth : Nat} :
    let base := behavioralSystem m ids declared scopes
    let tsModel := compileModelSystem ids obs base BehavioralState.state cs
    let mon := spec.compile ids obs.checked
    let ts := tsModel.extendDet (fun p => mon.m0 p.1.state) (fun p q p' => mon.mStep p.1.state q p'.1.state)
    let P := fun r => mon.out r.1.1.state r.2
    ∀ p, ts.IsInitPath depth p → ¬ P (p depth) → ts.HasSuffix (p depth) →
    ∃ τ, (scopedBehavioralModel m ids declared scopes obs cs).Counterexample a τ := by
  intro base tsModel mon ts P p hp hbad hsuf
  obtain ⟨τ, _, hcex⟩ := compiled_bmc_certifies_counterexample ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes)
    cs hsafe a spec hspec_only p hp hbad hsuf
  exact ⟨τ, hcex⟩

/-- End-to-end scenario impossibility yielding `¬ Properties.Model.Possible` directly on
`scopedBehavioralModel` from `NoInitPath depth`. -/
theorem compiled_behavioral_scenario_not_possible {I J : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (sc : J → StateLocalConstraint (Fin k) A D U) {depth : Nat}
    (hno : (compileModelSystem ids obs (behavioralSystem m ids declared scopes)
      BehavioralState.state (Sum.elim cs sc)).NoInitPath depth) :
    ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible
        (Set.range (fun j => (sc j).toConstraint)) := by
  rintro ⟨τ, hsat, hsc⟩
  exact compiled_scenario_impossible ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    (behavioralSystem m ids declared scopes) BehavioralState.state
    (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
    cs sc hno ⟨τ, hsat.1.1, hsat, hsc⟩

/-- End-to-end finite-quotient generalized Büchi `l2s` proof yielding
`Properties.Model.Asserts` directly on `scopedBehavioralModel` for arbitrary Clafer LTL
assertions. -/
theorem compiled_behavioral_l2s_asserts {I : Type u} [Fintype O] (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.1.state r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f r.1.1.state r.2 → fair idx r)) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs BehavioralState.state cs a
    (ts.l2sSystem obsProj fair viol).ReachInvariant (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts a.toConstraint := by
  intro base ts viol hinv τ hsat
  exact compiled_l2s_proves_assertion ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
    cs a obsProj fair hfair_sub hinv τ hsat.1.1 hsat

/-- End-to-end generalized Büchi `l2s` counterexample certification yielding
`Properties.Model.Counterexample` directly on `scopedBehavioralModel`. -/
theorem compiled_behavioral_l2s_counterexample {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_covM : ∀ f ∈ (compileConstraints ids obs cs).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f r.1.1.state r.1.2)
    (hfair_covA : ∀ f ∈ (compileAssertionTester ids obs a).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f r.1.1.state r.2) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs BehavioralState.state cs a
    ts.FairObsCongruence obsProj fair viol →
    ∀ st, (ts.l2sSystem obsProj fair viol).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    ∃ τ, (scopedBehavioralModel m ids declared scopes obs cs).Counterexample a.toConstraint τ := by
  intro base ts viol hcong st hreach hbad
  obtain ⟨τ, _, hcex⟩ := compiled_l2s_certifies_counterexample ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids}
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes)
    cs a obsProj fair hfair_covM hfair_covA hcong st hreach hbad
  exact ⟨τ, hcex⟩

/-- End-to-end strengthened finite-quotient generalized Büchi `l2s` proof yielding
`Properties.Model.Asserts` directly on `scopedBehavioralModel`, taking any fair-run
invariant `L` (e.g., Houdini 1-inductive invariant, Spacer invariant, or previously proved
fair-safety property). -/
theorem compiled_behavioral_l2s_strengthened_asserts {I : Type u} [Fintype O] (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.1.state r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f r.1.1.state r.2 → fair idx r))
    (L : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs BehavioralState.state cs a
    ts.FairInvariant fair L →
    (ts.l2sSystemStrengthened obsProj fair viol L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts a.toConstraint := by
  intro base ts viol hL hinv τ hsat
  exact compiled_l2s_strengthened_proves_assertion ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
    cs a obsProj fair hfair_sub L hL hinv τ hsat.1.1 hsat

/-- End-to-end strengthened finite-quotient `l2s` proof directly on `scopedBehavioralModel`
taking a previously proved state-local assertion `lemmaA` (`IsStateLocal lemmaA.body`). -/
theorem compiled_behavioral_l2s_strengthened_by_assertion_asserts {I : Type u} [Fintype O]
    (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    (lemmaA : StateLocalConstraint (Fin k) A D U)
    (hloc : SafetyDuality.IsStateLocal lemmaA.body)
    {nFair : Nat}
    (obsProj : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.1.state r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f r.1.1.state r.2 → fair idx r)) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs BehavioralState.state cs a
    let L := fun r : (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
        (compileAssertionTester ids obs a).Aux =>
      stateLocalPred ids obs lemmaA hloc r.1.1.state
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts lemmaA.toConstraint →
    (ts.l2sSystemStrengthened obsProj fair viol L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts a.toConstraint := by
  intro base ts viol L hlemma hinv τ hsat
  exact compiled_l2s_strengthened_by_stateLocal_proves_assertion ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids} (fun _ h => h)
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
    cs a lemmaA hloc obsProj fair hfair_sub (fun τ' _ hsat' => hlemma τ' hsat') hinv τ hsat.1.1 hsat

/-- End-to-end strengthened `l2s` counterexample certification directly on `scopedBehavioralModel`
(valid on arbitrary state spaces, without assuming `L` is an invariant). -/
theorem compiled_behavioral_l2s_strengthened_counterexample {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → O)
    (fair : Fin nFair → ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_covM : ∀ f ∈ (compileConstraints ids obs cs).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f r.1.1.state r.1.2)
    (hfair_covA : ∀ f ∈ (compileAssertionTester ids obs a).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f r.1.1.state r.2)
    (L : ((BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs BehavioralState.state cs a
    ts.FairObsCongruence obsProj fair viol →
    ∀ st, (ts.l2sSystemStrengthened obsProj fair viol L).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    ∃ τ, (scopedBehavioralModel m ids declared scopes obs cs).Counterexample a.toConstraint τ := by
  intro base ts viol hcong st hreach hbad
  obtain ⟨τ, _, hcex⟩ := compiled_l2s_strengthened_certifies_counterexample ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids}
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes)
    cs a obsProj fair hfair_covM hfair_covA L hcong st hreach hbad
  exact ⟨τ, hcex⟩

/-- End-to-end finite-quotient `l2s` emptiness proof (`NO_RUN`) directly on
`scopedBehavioralModel`: proves `¬ Possible ∅` and hence vacuous assertion of EVERY
assertion `a` (backing `#218` item 1 and `#215`). -/
theorem compiled_behavioral_l2s_emptiness_proves_not_possible {I : Type u} [Fintype O]
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      ∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.state r.2 → fair idx r) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileModelSystem ids obs base BehavioralState.state cs
    (ts.l2sSystem obsProj fair (fun _ => True)).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ ∧
    ∀ a, (scopedBehavioralModel m ids declared scopes obs cs).Asserts a := by
  intro base ts hinv
  have hnot : ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ := by
    rintro ⟨τ, hsat, _⟩
    exact compiled_l2s_emptiness_proves_not_possible ids obs
      (scopedBehavioralModel m ids declared scopes obs cs).admissible
      {τ | τ.identities = ids} (fun _ h => h)
      base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
      cs obsProj fair hfair_sub hinv ⟨τ, hsat.1.1, hsat⟩
  exact ⟨hnot, vacuous_asserts_all _ hnot⟩

/-- Strengthened finite-quotient `l2s` emptiness proof (`NO_RUN`) directly on
`scopedBehavioralModel`, combining invariant strengthening (`#218` item 4) and vacuity
transfer (`#218` item 1 / `#215`). -/
theorem compiled_behavioral_l2s_strengthened_emptiness_proves_not_possible {I : Type u} [Fintype O]
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      ∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.state r.2 → fair idx r)
    (L : (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → Prop) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileModelSystem ids obs base BehavioralState.state cs
    ts.FairInvariant fair L →
    (ts.l2sSystemStrengthened obsProj fair (fun _ => True) L).ReachInvariant
      (fun st => ¬ TransitionSystem.System.l2sBad obsProj st) →
    ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ ∧
    ∀ a, (scopedBehavioralModel m ids declared scopes obs cs).Asserts a := by
  intro base ts hL hinv
  have hnot : ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ := by
    rintro ⟨τ, hsat, _⟩
    exact compiled_l2s_strengthened_emptiness_proves_not_possible ids obs
      (scopedBehavioralModel m ids declared scopes obs cs).admissible
      {τ | τ.identities = ids} (fun _ h => h)
      base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes).toSoundBase
      cs obsProj fair hfair_sub L hL hinv ⟨τ, hsat.1.1, hsat⟩
  exact ⟨hnot, vacuous_asserts_all _ hnot⟩

/-- End-to-end `l2s` feasibility certification (`HAS_RUN`, valid on arbitrary, possibly
infinite state spaces — backing `#185` and `#217`): a certified fair lasso of
`l2sSystem obsProj fair (fun _ => True)` certifies `(scopedBehavioralModel ...).Possible ∅`. -/
theorem compiled_behavioral_l2s_feasibility_certifies_possible {I : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → O)
    (fair : Fin nFair → (BehavioralState (Fin k) U × (compileConstraints ids obs cs).Aux) → Prop)
    (hfair_covM : ∀ f ∈ (compileConstraints ids obs cs).fair,
      ∃ idx : Fin nFair, ∀ r, fair idx r → f r.1.state r.2) :
    let base := behavioralSystem m ids declared scopes
    let ts := compileModelSystem ids obs base BehavioralState.state cs
    ts.FairObsCongruence obsProj fair (fun _ => True) →
    ∀ st, (ts.l2sSystem obsProj fair (fun _ => True)).Reachable st →
      TransitionSystem.System.l2sBad obsProj st →
    (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ := by
  intro base ts hcong st hreach hbad
  obtain ⟨τ, _, hsat⟩ := compiled_l2s_feasibility_certifies_possible ids obs
    (scopedBehavioralModel m ids declared scopes obs cs).admissible
    {τ | τ.identities = ids}
    base BehavioralState.state (behavioralSystem_exactBase_fixedPool m ids declared scopes)
    cs obsProj fair hfair_covM hcong st hreach hbad
  exact ⟨τ, hsat, fun _ hc => hc.elim⟩

-- [impl->req~behavioral-k-induction~1]
/-- Root-attached arithmetic contradiction `assert [ 1 = 0 ]` over `PrimitiveExpression.Atom`. -/
def falseIntAssertion (ids : Identities (Fin k) U) :
    StateLocalConstraint (Fin k) (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U where
  contexts _ := {ids.root}
  body := .atom (.integerEqual (.literal 1) (.literal 0))

-- [proof->req~behavioral-k-induction~1]
/-- Equivalence between model vacuity (`¬ Possible ∅`) and asserting `assert [ !true ]`
directly on `scopedBehavioralModel`. -/
theorem scopedBehavioralModel_not_possible_iff_asserts_false {I : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U) :
    ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ ↔
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts (falseAssertion ids).toConstraint := by
  refine not_possible_empty_iff_asserts_false _ _ fun τ hsat => ?_
  have hroot : ids.root ∈ τ.live 0 := by
    have hids := hsat.1.1
    have hv := hsat.1.2.2.1.root_live 0
    rw [hids] at hv
    exact hv
  exact falseAssertion_not_holds ids obs τ hroot

/-- Equivalence between model vacuity (`¬ Possible ∅`) and asserting `assert [ 1 = 0 ]`
directly on `scopedBehavioralModel` under `StateLocalPartialObs.primitives`. -/
theorem scopedBehavioralModel_not_possible_iff_asserts_one_eq_zero {I : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (ints : Constraints.IntegerRealization U)
    (cs : I → StateLocalConstraint (Fin k) (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U) :
    let obs := StateLocalPartialObs.primitives m ids ints
    ¬ (scopedBehavioralModel m ids declared scopes obs cs).Possible ∅ ↔
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts (falseIntAssertion ids).toConstraint := by
  intro obs
  refine not_possible_empty_iff_asserts_false _ _ fun τ hsat hholds => ?_
  have hroot : ids.root ∈ τ.live 0 := by
    have hids := hsat.1.1
    have hv := hsat.1.2.2.1.root_live 0
    rw [hids] at hv
    exact hv
  have h0 := hholds 0 ids.root rfl hroot
  have htr : ((1 : Int) = 0) := by
    simpa [scopedBehavioralModel, falseIntAssertion, StateLocalConstraint.toConstraint, obs,
      StateLocalPartialObs.primitives, StateLocalPartialObs.toPartial,
      PartialObservation.canonical, PartialObservation.complete,
      Formula.Satisfies, Formula.denote, polarity,
      PrimitiveExpression.Atom.eval, PrimitiveExpression.integer,
      PrimitiveExpression.integerValue, Constraints.lift₂] using h0.2
  omega

/-- Exact `l2s` reachability equivalence between compiling `assert [ 1 = 0 ]`
(`falseIntAssertion ids`) via `compileFairProduct` and checking `l2s` emptiness
(`viol := fun _ => True`) directly on `compileModelSystem` over `behavioralSystem`. -/
theorem compileFairProduct_falseIntAssertion_reachable_bad_iff_emptiness {I : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (ints : Constraints.IntegerRealization U)
    (cs : I → StateLocalConstraint (Fin k) (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U)
    {nFair : Nat}
    (obsProj : (BehavioralState (Fin k) U ×
      (compileConstraints ids (StateLocalPartialObs.primitives m ids ints) cs).Aux) → O)
    (fair : Fin nFair → (BehavioralState (Fin k) U ×
      (compileConstraints ids (StateLocalPartialObs.primitives m ids ints) cs).Aux) → Prop) :
    let obs := StateLocalPartialObs.primitives m ids ints
    let base := behavioralSystem m ids declared scopes
    let tsM := compileModelSystem ids obs base BehavioralState.state cs
    let tsF := compileFairProduct ids obs base BehavioralState.state cs (falseIntAssertion ids)
    let violF := compileFairProduct_viol ids obs BehavioralState.state cs (falseIntAssertion ids)
    (∃ st, (tsF.l2sSystem (fun r => obsProj r.1) (fun idx r => fair idx r.1) violF).Reachable st ∧
      TransitionSystem.System.l2sBad (fun r => obsProj r.1) st) ↔
    (∃ st, (tsM.l2sSystem obsProj fair (fun _ => True)).Reachable st ∧
      TransitionSystem.System.l2sBad obsProj st) := by
  intro obs base tsM tsF violF
  rw [tsF.l2sSystem_reachable_bad_iff_fairLasso, tsM.l2sSystem_emptiness_reachable_bad_iff]
  constructor
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    exact ⟨pref, cyc, fun t => (p t).1,
      ⟨hpath.1.1, fun i hi => (hpath.2 i hi).1⟩, hclose, ⟨0, Nat.zero_le _, trivial⟩, hfair⟩
  · rintro ⟨pref, cyc, p, hpath, hclose, _, hfair⟩
    let qA : (compileAssertionTester ids obs (falseIntAssertion ids)).Aux :=
      fun _ => (PUnit.unit, PUnit.unit)
    refine ⟨pref, cyc, fun t => (p t, qA),
      ⟨⟨hpath.1, fun _ => ⟨trivial, trivial⟩⟩,
       fun i hi => ⟨hpath.2 i hi, fun _ => ⟨trivial, trivial⟩⟩⟩,
      hclose, ⟨0, Nat.zero_le _, ?_⟩, hfair⟩
    intro hout
    have hroot : ids.root ∈ (p 0).1.state.live := hpath.1.1.2.2.1.1
    have h0 := hout ids.root ⟨rfl, hroot⟩
    have heq : ((1 : Int) = 0) := by
      simpa [falseIntAssertion, compileAssertionTester, compileCore, CoreTester.forallFamily,
        CoreTester.and, CoreTester.ofPred, Formula.checkedCore, Formula.domainFormula,
        Formula.normalize, Formula.lower, Core.mapAtoms, obs,
        StateLocalPartialObs.primitives, StateLocalPartialObs.checked,
        PrimitiveExpression.Atom.eval, PrimitiveExpression.integer,
        PrimitiveExpression.integerValue, Constraints.lift₂] using h0.2
    omega

end ConcreteBases

end Clafer.Behavioral.ModelVerification
