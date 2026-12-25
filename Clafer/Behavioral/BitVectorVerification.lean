module

public import Clafer.Behavioral.BitVector
public import Clafer.Behavioral.TransitionSystem
public import Clafer.Behavioral.ModelVerification
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Finite-state `l2s` and bounded-prefix verification for fixed-width bitvectors

Lifts `BitVector.instFintypeBitVec` (`BitVec w ≃ Fin (2 ^ w)`) to observable
projections combining finite structural/Boolean slots with finite indexed
families of fixed-width bitvector registers (total or optionally present).
Because every `BitVec w` carrier is intrinsically finite of cardinality `2 ^ w`,
Biere's generalized-Büchi liveness-to-safety (`l2s`) reduction, `k`-induction
completeness, and finite-state `NoInitPath` scenario completeness apply soundly
WITHOUT requiring explicit `--minint`/`--maxint` integer bounds.

This module sits on the verification side alongside `TransitionSystem` and
`ModelVerification`, keeping the pure source entry point `Clafer.Behavioral`
free of verification dependencies.
-/

@[expose] public section
namespace Clafer.Behavioral.BitVectorVerification

open Clafer.Behavioral
open Clafer.Behavioral.BitVector
open Clafer.Behavioral.TransitionSystem
open Clafer.Behavioral.ModelVerification
open scoped BigOperators

universe u v w

-- [impl->req~behavioral-k-induction~1]
/-- Finite indexed family of optionally-present fixed-width bitvector registers
(modeling optional/absent `bv<w>` reference slots in an SMT state encoding). -/
abbrev BitVecRegisters {I : Type v} (widths : I → Nat) :=
  (i : I) → Option (BitVec (widths i))

/-- Finite indexed family of always-present fixed-width bitvector registers. -/
abbrev TotalBitVecRegisters {I : Type v} (widths : I → Nat) :=
  (i : I) → BitVec (widths i)

/-- Observable state combining a finite structural/Boolean component `Slot` with
optionally-present fixed-width bitvector registers. -/
abbrev BitVecObsState (Slot : Type u) {I : Type v} (widths : I → Nat) :=
  Slot × BitVecRegisters widths

/-- Observable state combining a finite structural/Boolean component `Slot` with
total fixed-width bitvector registers. -/
abbrev TotalBitVecObsState (Slot : Type u) {I : Type v} (widths : I → Nat) :=
  Slot × TotalBitVecRegisters widths

-- [proof->req~behavioral-k-induction~1]
/-- Explicit finite-type instance for `BitVecObsState` (no integer bounds needed). -/
@[instance_reducible] noncomputable def fintypeBitVecObsState (Slot : Type u) {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] (widths : I → Nat) :
    Fintype (BitVecObsState Slot widths) :=
  inferInstance

/-- Explicit finite-type instance for `TotalBitVecObsState`. -/
@[instance_reducible] noncomputable def fintypeTotalBitVecObsState (Slot : Type u) {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] (widths : I → Nat) :
    Fintype (TotalBitVecObsState Slot widths) :=
  inferInstance

theorem card_totalBitVecObsState (Slot : Type u) {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] (widths : I → Nat) :
    Fintype.card (TotalBitVecObsState Slot widths) =
      Fintype.card Slot * ∏ i : I, 2 ^ widths i := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp [BitVector.card_bitVec]

theorem card_bitVecObsState (Slot : Type u) {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] (widths : I → Nat) :
    Fintype.card (BitVecObsState Slot widths) =
      Fintype.card Slot * ∏ i : I, (2 ^ widths i + 1) := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp [BitVector.card_bitVec]

/-- Generalized Büchi `l2s` proof soundness for ANY symbolic transition system
whose observable quotient consists of finite structural/Boolean slots and
fixed-width bitvector registers — applying `finite_l2sSystem_proves_fair_safety`
without requiring explicit integer bounds (`--minint`/`--maxint`). -/
theorem bitVecObs_l2sSystem_proves_fair_safety {S : Type w} {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System S) (obs : S → BitVecObsState Slot widths) {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hinv : (ts.l2sSystem obs fair viol).ReachInvariant (fun st => ¬ System.l2sBad obs st)) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_proves_fair_safety (obs := obs) hinv

/-- Total-register variant of `bitVecObs_l2sSystem_proves_fair_safety`. -/
theorem totalBitVecObs_l2sSystem_proves_fair_safety {S : Type w} {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System S) (obs : S → TotalBitVecObsState Slot widths) {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hinv : (ts.l2sSystem obs fair viol).ReachInvariant (fun st => ¬ System.l2sBad obs st)) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_proves_fair_safety (obs := obs) hinv

/-- Direct k-induction `l2s` soundness over `BitVecObsState`. -/
theorem bitVecObs_l2sSystem_kInduction_proves_fair_safety {S : Type w} {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System S) (obs : S → BitVecObsState Slot widths) {m : Nat}
    {fair : Fin m → S → Prop} {viol : S → Prop}
    (hcong : ts.FairObsCongruence obs fair viol) {k : Nat}
    (hbase : (ts.l2sSystem obs fair viol).BaseHolds (fun st => ¬ System.l2sBad obs st) k)
    (hstep : (ts.l2sSystem obs fair viol).SimpleStepObs (System.l2sObs obs)
      (fun st => ¬ System.l2sBad obs st) k) :
    ∀ σ, ts.IsFairRun fair σ → ∀ t, ¬ viol (σ t) :=
  ts.finite_l2sSystem_kInduction_proves_fair_safety hcong hbase hstep

/-- Simple-path k-induction completeness over a `BitVecObsState` observable quotient. -/
theorem bitVecObs_kInduction_complete {S : Type w} {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System S) (obs : S → BitVecObsState Slot widths) {P : S → Prop}
    (hinv : ts.ReachInvariant P) :
    ∃ k, k ≤ Fintype.card Slot * ∏ i : I, (2 ^ widths i + 1) ∧
      ts.BaseHolds P k ∧ ts.SimpleStepObs obs P k := by
  obtain ⟨k, hle, hbase, hstep⟩ := ts.kInduction_obs_complete (obs := obs) hinv
  rw [card_bitVecObsState] at hle
  exact ⟨k, hle, hbase, hstep⟩

/-- Finite-state `NoInitPath` completeness for systems directly over `BitVecObsState`:
absence of infinite runs is equivalent to `NoInitPath k` for a bounded horizon `k`,
with no explicit integer-bound assumptions. -/
theorem bitVecState_noRun_iff_noInitPath {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System (BitVecObsState Slot widths)) :
    (∀ σ, ¬ ts.IsRun σ) ↔
      ∃ k, k ≤ Fintype.card Slot * ∏ i : I, (2 ^ widths i + 1) ∧ ts.NoInitPath k := by
  simpa [card_bitVecObsState, BitVector.card_bitVec] using ts.finite_noRun_iff_noInitPath

/-- Total-register variant of `bitVecState_noRun_iff_noInitPath`. -/
theorem totalBitVecState_noRun_iff_noInitPath {Slot : Type u} {I : Type v}
    [Fintype Slot] [Fintype I] [DecidableEq I] {widths : I → Nat}
    (ts : System (TotalBitVecObsState Slot widths)) :
    (∀ σ, ¬ ts.IsRun σ) ↔
      ∃ k, k ≤ Fintype.card Slot * ∏ i : I, 2 ^ widths i ∧ ts.NoInitPath k := by
  simpa [card_totalBitVecObsState, BitVector.card_bitVec] using ts.finite_noRun_iff_noInitPath

/-- End-to-end `scopedBehavioralModel` `l2s` verification theorem when the
compiled model + assertion observable projection maps into finite slots plus
fixed-width bitvector registers (discharging `[Fintype O]` automatically without
requiring `--minint`/`--maxint` bounds). -/
theorem bitVecObs_compiled_behavioral_l2s_asserts {k : Nat} {A D : Nat → Type}
    {U : Type u} {I : Type u} {Slot : Type v} {J : Type w}
    [Fintype Slot] [Fintype J] [DecidableEq J] {widths : J → Nat}
    (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (obs : TemporalTester.StateLocalPartialObs A D (Fin k) U)
    (cs : I → StateLocalConstraint (Fin k) A D U)
    (a : StateLocalConstraint (Fin k) A D U)
    {nFair : Nat}
    (obsProj : ((TraceSystem.BehavioralState (Fin k) U ×
      (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → BitVecObsState Slot widths)
    (fair : Fin nFair → ((TraceSystem.BehavioralState (Fin k) U ×
      (compileConstraints ids obs cs).Aux) ×
      (compileAssertionTester ids obs a).Aux) → Prop)
    (hfair_sub : ∀ idx : Fin nFair,
      (∃ f ∈ (compileConstraints ids obs cs).fair, ∀ r, f r.1.1.state r.1.2 → fair idx r) ∨
      (∃ f ∈ (compileAssertionTester ids obs a).fair, ∀ r, f r.1.1.state r.2 → fair idx r)) :
    let base := TraceSystem.behavioralSystem m ids declared scopes
    let ts := compileFairProduct ids obs base TraceSystem.BehavioralState.state cs a
    let viol := compileFairProduct_viol ids obs TraceSystem.BehavioralState.state cs a
    (ts.l2sSystem obsProj fair viol).ReachInvariant (fun st => ¬ System.l2sBad obsProj st) →
    (scopedBehavioralModel m ids declared scopes obs cs).Asserts a.toConstraint :=
  compiled_behavioral_l2s_asserts m ids declared scopes obs cs a obsProj fair hfair_sub

end Clafer.Behavioral.BitVectorVerification
