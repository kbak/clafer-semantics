module

public import Clafer.Behavioral.TransitionSystem
public import Clafer.Behavioral.Structural
public import Clafer.Behavioral.Modifiers
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Clafer traces, T1 identity scopes, and shallow modifiers as symbolic transition systems

Bridges Clafer's infinite-trace semantics (`Trace.Valid`, `Structural.Valid`,
and `Modifiers.Holds`) to `TransitionSystem.System` without changing existing
behavioral meanings. Proves the exact equivalence between T1 trace-wide
identity scopes (`|{x ∈ Extent(d) | ∃ t, x ∈ live t}| ≤ scopes d`) and a
1-step monotone `everAlive` history latch invariant, and encodes effective
modifiers (`initial`, `final`, `finalref`, `finaltarget`) as 1-step adjacent
constraints using `Modifiers.stable_iff_adjacent` and a 1-step predecessor
`live` latch.
-/

@[expose] public section
namespace Clafer.Behavioral.TraceSystem

open Clafer.Behavioral
open Clafer.Behavioral.TransitionSystem
open Clafer.Semantics

universe u

-- [impl->req~behavioral-k-induction~1]
/-- The time-varying state of a Clafer trace under a fixed `Identities` pool. -/
structure TraceState (C : Type) (U : Type u) where
  live : Set U
  deref : C → U → U → Prop

def toTrace {C : Type} {U : Type u} (ids : Identities C U)
    (σ : Nat → TraceState C U) : Trace C U where
  identities := ids
  live t := (σ t).live
  deref t := (σ t).deref

def ofTrace {C : Type} {U : Type u} (τ : Trace C U) : Nat → TraceState C U :=
  fun t => ⟨τ.live t, τ.deref t⟩

-- [proof->req~behavioral-k-induction~1]
@[simp] theorem toTrace_ofTrace {C : Type} {U : Type u} (τ : Trace C U) :
    toTrace τ.identities (ofTrace τ) = τ := rfl

@[simp] theorem ofTrace_toTrace {C : Type} {U : Type u} (ids : Identities C U)
    (σ : Nat → TraceState C U) :
    ofTrace (toTrace ids σ) = σ := rfl

private theorem raw_pointwise {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) (σ : Nat → TraceState (Fin k) U) (t : Nat) :
    (toTrace ids σ).raw m t = (toTrace ids (fun _ => σ t)).raw m 0 := rfl

-- [impl->req~behavioral-k-induction~1]
/-- Single-state structural validity for the guarded `EffectiveCore` fragment. -/
def StateOk {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) (s : TraceState (Fin k) U) : Prop :=
  ids.root ∈ s.live ∧
  (∀ x p, x ∈ s.live → ids.parent x = some p → p ∈ s.live) ∧
  (toTrace ids (fun _ => s)).StateValid m 0

/-- Transition system whose infinite runs are exactly `Trace.Valid m` traces
with static inventory `ids`. -/
def traceSystem {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) : System (TraceState (Fin k) U) where
  init s := ids.Valid m ∧ StateOk m ids s
  trans s s' := StateOk m ids s ∧ StateOk m ids s'

/-- Single-state structural validity for the full behavioral `Structural.Core`. -/
def StructuralStateOk {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (s : TraceState (Fin k) U) : Prop :=
  ids.root ∈ s.live ∧
  (∀ x p, x ∈ s.live → ids.parent x = some p → p ∈ s.live) ∧
  Structural.StateValid m (toTrace ids (fun _ => s)) 0

/-- Transition system whose infinite runs are exactly `Structural.Valid m` traces
with static inventory `ids`. -/
def structuralSystem {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) : System (TraceState (Fin k) U) where
  init s := Structural.IdentitiesValid m (toTrace ids (fun _ => s)) ∧ StructuralStateOk m ids s
  trans s s' := StructuralStateOk m ids s ∧ StructuralStateOk m ids s'

private theorem stateValid_pointwise {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) (σ : Nat → TraceState (Fin k) U) (t : Nat) :
    (toTrace ids σ).StateValid m t ↔ (toTrace ids (fun _ => σ t)).StateValid m 0 := by
  constructor <;> intro h <;> exact
    ⟨h.typed, h.root_head, h.root_separate, h.inherits, h.abstracts, h.parents,
      h.references, h.keys, h.multiplicities, h.groups, h.disjoint⟩

private theorem structuralStateValid_pointwise {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (σ : Nat → TraceState (Fin k) U) (t : Nat) :
    Structural.StateValid m (toTrace ids σ) t ↔
      Structural.StateValid m (toTrace ids (fun _ => σ t)) 0 := by
  constructor <;> intro h <;> exact
    ⟨h.typed, h.root_head, h.root_separate, h.inherits, h.abstracts, h.parents,
      h.references, h.coherent, h.keys, h.multiplicities, h.groups, h.disjoint, h.reachable⟩

-- [proof->req~behavioral-k-induction~1]
theorem traceSystem_isRun_iff {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) (σ : Nat → TraceState (Fin k) U) :
    (traceSystem m ids).IsRun σ ↔ (toTrace ids σ).Valid m := by
  constructor
  · rintro ⟨⟨hids, h0⟩, htr⟩
    have hall : ∀ t, StateOk m ids (σ t) := fun t => by
      cases t with
      | zero => exact h0
      | succ t => exact (htr t).2
    exact ⟨hids, fun t => (hall t).1, fun t x p hx hp => (hall t).2.1 x p hx hp,
      fun t => (stateValid_pointwise m ids σ t).mpr (hall t).2.2⟩
  · intro hv
    have hall : ∀ t, StateOk m ids (σ t) := fun t =>
      ⟨hv.root_live t, fun x p hx hp => hv.parent_live t x p hx hp,
        (stateValid_pointwise m ids σ t).mp (hv.states t)⟩
    exact ⟨⟨hv.identities, hall 0⟩, fun t => ⟨hall t, hall (t + 1)⟩⟩

theorem structuralSystem_isRun_iff {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (σ : Nat → TraceState (Fin k) U) :
    (structuralSystem m ids).IsRun σ ↔ Structural.Valid m (toTrace ids σ) := by
  constructor
  · rintro ⟨⟨hids, h0⟩, htr⟩
    have hall : ∀ t, StructuralStateOk m ids (σ t) := fun t => by
      cases t with
      | zero => exact h0
      | succ t => exact (htr t).2
    exact ⟨⟨hids.root_type, hids.root_only, hids.concrete, hids.root_parent,
        hids.parent_exists, hids.parent_typed⟩,
      fun t => (hall t).1,
      fun t x p hx hp => (hall t).2.1 x p hx hp,
      fun t => (structuralStateValid_pointwise m ids σ t).mpr (hall t).2.2⟩
  · intro hv
    have hall : ∀ t, StructuralStateOk m ids (σ t) := fun t =>
      ⟨hv.root_live t, fun x p hx hp => hv.parent_live t x p hx hp,
        (structuralStateValid_pointwise m ids σ t).mp (hv.states t)⟩
    exact ⟨⟨⟨hv.identities.root_type, hv.identities.root_only, hv.identities.concrete,
        hv.identities.root_parent, hv.identities.parent_exists, hv.identities.parent_typed⟩,
      hall 0⟩, fun t => ⟨hall t, hall (t + 1)⟩⟩

-- [impl->req~behavioral-k-induction~1]
/-- T1 trace-wide extent: identities of declaration `d` that appear in at least
one state of the infinite trace `τ`. -/
def EverLive {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (d : Fin k) : Set U :=
  {x | (∃ t, x ∈ τ.live t) ∧ m.Ancestor (τ.identities.directType x) d}

/-- T1 trace-wide identity scope bound across all states of an infinite trace.
`none` leaves a declaration unbounded (required for infinite primitive extents
such as mathematical integers); `some n` bounds its trace-wide extent by `n`. -/
def WithinScope {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat) : Prop :=
  ∀ d n, scopes d = some n → (EverLive m τ d).encard ≤ n

/-- Scope policy leaving every primitive declaration (`.primitive p`) unbounded
so infinite primitive domains (such as mathematical `Int`) are never vacuously
excluded by identity scopes. -/
def PrimitiveUnbounded {k : Nat} (m : EffectiveCore k)
    (scopes : Fin k → Option Nat) : Prop :=
  ∀ d p, m.family.origin d = .primitive p → scopes d = none

/-- Construct a `PrimitiveUnbounded` scope map from finite bounds on non-primitive
declarations, automatically leaving every `.primitive p` declaration unbounded. -/
def userScopes {k : Nat} (m : EffectiveCore k) (bound : Fin k → Nat) : Fin k → Option Nat :=
  fun d => match m.family.origin d with
    | .primitive _ => none
    | _ => some (bound d)

-- [proof->req~behavioral-k-induction~1]
theorem userScopes_primitiveUnbounded {k : Nat} (m : EffectiveCore k)
    (bound : Fin k → Nat) : PrimitiveUnbounded m (userScopes m bound) := by
  intro d p hp
  simp [userScopes, hp]

-- [impl->req~behavioral-k-induction~1]
/-- State augmented with a monotone `everAlive` latch tracking all identities
observed from time `0` up to the current state. -/
structure ScopedState (C : Type) (U : Type u) where
  state : TraceState C U
  everAlive : Set U

/-- 1-step invariant enforcing T1 trace-wide scopes on the `everAlive` latch
for all finitely scoped declarations (`scopes d = some n`). -/
def ScopeOk {k : Nat} {U : Type u} (m : EffectiveCore k)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat) (ever : Set U) : Prop :=
  ∀ d n, scopes d = some n → ({x | x ∈ ever ∧ m.Ancestor (ids.directType x) d}).encard ≤ n

/-- Symbolic transition system for `Structural.Valid` plus T1 trace-wide
identity scopes via the monotone `everAlive` latch. -/
def scopedSystem {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat) :
    System (ScopedState (Fin k) U) where
  init s :=
    Structural.IdentitiesValid m (toTrace ids (fun _ => s.state)) ∧
    StructuralStateOk m ids s.state ∧
    s.everAlive = s.state.live ∧
    ScopeOk m.toEffectiveCore ids scopes s.everAlive
  trans s s' :=
    StructuralStateOk m ids s.state ∧
    StructuralStateOk m ids s'.state ∧
    s'.everAlive = s.everAlive ∪ s'.state.live ∧
    ScopeOk m.toEffectiveCore ids scopes s'.everAlive

-- [proof->req~behavioral-k-induction~1]
private theorem monotone_prefix_le {U : Type u} {A : Nat → Set U}
    (hmono : ∀ t, A t ⊆ A (t + 1)) {i j : Nat} (hij : i ≤ j) : A i ⊆ A j := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans ih (hmono _)

/-- Key infinitary monotonicity lemma: an increasing chain of sets each of
cardinality at most `n` has a countable union of cardinality at most `n`. -/
theorem encard_iUnion_le_of_monotone {U : Type u} {A : Nat → Set U}
    (hmono : ∀ t, A t ⊆ A (t + 1)) {n : Nat}
    (hb : ∀ t, (A t).encard ≤ n) :
    (⋃ t, A t).encard ≤ n := by
  classical
  have hfin : ∀ (S : Finset U), (S : Set U) ⊆ ⋃ t, A t → S.card ≤ n := by
    intro S hS
    have hex : ∀ x : S, ∃ t, x.val ∈ A t := fun x =>
      Set.mem_iUnion.mp (hS (Finset.mem_coe.mpr x.property))
    let T := Finset.univ.sup (fun x : S => Classical.choose (hex x))
    have hsub : (S : Set U) ⊆ A T := by
      intro x hx
      let sx : S := ⟨x, Finset.mem_coe.mp hx⟩
      have htx : x ∈ A (Classical.choose (hex sx)) := Classical.choose_spec (hex sx)
      have hle : Classical.choose (hex sx) ≤ T :=
        Finset.le_sup (f := fun y : S => Classical.choose (hex y)) (Finset.mem_univ sx)
      exact monotone_prefix_le hmono hle htx
    have hcard : (S.card : ENat) ≤ n := by
      calc (S.card : ENat) = (S : Set U).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
        _ ≤ (A T).encard := Set.encard_le_encard hsub
        _ ≤ n := hb T
    exact Nat.cast_le.mp hcard
  by_contra hgt
  have hlt : (n : ENat) < (⋃ t, A t).encard := lt_of_not_ge hgt
  have hle : ((n + 1 : Nat) : ENat) ≤ (⋃ t, A t).encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_encard_eq hle
  have hs_fin : s.Finite := Set.finite_of_encard_eq_coe hs_card
  let S : Finset U := hs_fin.toFinset
  have hS_sub : (S : Set U) ⊆ ⋃ t, A t := by
    simpa [S, hs_fin.coe_toFinset] using hs_sub
  have hS_card : S.card = n + 1 := by
    have : (S.card : ENat) = (n + 1 : Nat) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, show (S : Set U) = s from hs_fin.coe_toFinset]
      exact hs_card
    exact Nat.cast_injective this
  have := hfin S hS_sub
  omega

/-- On any run of `scopedSystem`, the `everAlive` latch at step `t` is the exact
prefix union of live sets from `0` through `t`. -/
theorem scopedSystem_everAlive_eq {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat)
    {ρ : Nat → ScopedState (Fin k) U} (hρ : (scopedSystem m ids scopes).IsRun ρ) (t : Nat) :
    (ρ t).everAlive = {x | ∃ j, j ≤ t ∧ x ∈ (ρ j).state.live} := by
  induction t with
  | zero =>
    ext x
    simp [hρ.1.2.2.1]
  | succ t ih =>
    ext x
    rw [(hρ.2 t).2.2.1]
    simp only [Set.mem_union, ih, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, Nat.le_succ_of_le hj, hx⟩
      · exact ⟨t + 1, le_rfl, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inr hx
      · exact Or.inl ⟨j, Nat.le_of_lt_succ hlt, hx⟩

/-- Exact correspondence: runs of `scopedSystem` project to `Structural.Valid`
infinite traces satisfying T1 trace-wide `WithinScope`, and conversely every
such trace lifts uniquely to a run of `scopedSystem`. -/
theorem scopedSystem_projects {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat)
    {ρ : Nat → ScopedState (Fin k) U} (hρ : (scopedSystem m ids scopes).IsRun ρ) :
    let τ := toTrace ids (fun t => (ρ t).state)
    Structural.Valid m τ ∧ WithinScope m.toEffectiveCore τ scopes := by
  intro τ
  have hstruct : (structuralSystem m ids).IsRun (fun t => (ρ t).state) :=
    ⟨⟨hρ.1.1, hρ.1.2.1⟩, fun t => ⟨(hρ.2 t).1, (hρ.2 t).2.1⟩⟩
  refine ⟨(structuralSystem_isRun_iff m ids _).mp hstruct, fun d n hdn => ?_⟩
  let A : Nat → Set U := fun t => {x | x ∈ (ρ t).everAlive ∧ m.toEffectiveCore.Ancestor (ids.directType x) d}
  have hmono : ∀ t, A t ⊆ A (t + 1) := by
    intro t x hx
    refine ⟨?_, hx.2⟩
    rw [(hρ.2 t).2.2.1]
    exact Or.inl hx.1
  have hb : ∀ t, (A t).encard ≤ n := fun t => by
    cases t with
    | zero => exact hρ.1.2.2.2 d n hdn
    | succ t => exact (hρ.2 t).2.2.2 d n hdn
  have heq : EverLive m.toEffectiveCore τ d = ⋃ t, A t := by
    ext x
    simp only [EverLive, τ, toTrace, Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨⟨t, hxt⟩, hanc⟩
      refine ⟨t, ?_, hanc⟩
      rw [scopedSystem_everAlive_eq m ids scopes hρ t]
      exact ⟨t, le_rfl, hxt⟩
    · rintro ⟨t, hxe, hanc⟩
      rw [scopedSystem_everAlive_eq m ids scopes hρ t] at hxe
      obtain ⟨j, _, hxj⟩ := hxe
      exact ⟨⟨j, hxj⟩, hanc⟩
  rw [heq]
  exact encard_iUnion_le_of_monotone hmono hb

/-- Canonical lift of any trace `τ` to its `ScopedState` sequence. -/
def liftScoped {C : Type} {U : Type u} (τ : Trace C U) : Nat → ScopedState C U :=
  fun t => ⟨ofTrace τ t, {x | ∃ j, j ≤ t ∧ x ∈ τ.live j}⟩

theorem scopedSystem_lift {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (scopes : Fin k → Option Nat)
    {τ : Trace (Fin k) U} (hids : τ.identities = ids)
    (hv : Structural.Valid m τ) (hs : WithinScope m.toEffectiveCore τ scopes) :
    (scopedSystem m ids scopes).IsRun (liftScoped τ) := by
  subst hids
  have hstruct : (structuralSystem m τ.identities).IsRun (ofTrace τ) :=
    (structuralSystem_isRun_iff m τ.identities (ofTrace τ)).mpr hv
  have hscope : ∀ t, ScopeOk m.toEffectiveCore τ.identities scopes (liftScoped τ t).everAlive := by
    intro t d n hdn
    refine le_trans (Set.encard_le_encard ?_) (hs d n hdn)
    rintro x ⟨⟨j, _, hxj⟩, hanc⟩
    exact ⟨⟨j, hxj⟩, hanc⟩
  refine ⟨⟨hstruct.1.1, hstruct.1.2, ?_, hscope 0⟩, fun t => ⟨(hstruct.2 t).1, (hstruct.2 t).2, ?_, hscope (t + 1)⟩⟩
  · ext x
    simp [liftScoped, ofTrace]
  · ext x
    simp only [liftScoped, ofTrace, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, hxj⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inr hxj
      · exact Or.inl ⟨j, Nat.le_of_lt_succ hlt, hxj⟩
    · rintro (⟨j, hj, hxj⟩ | hxt)
      · exact ⟨j, Nat.le_succ_of_le hj, hxj⟩
      · exact ⟨t + 1, le_rfl, hxt⟩

/-! ## Shallow behavioral modifiers (`initial`, `final`, `finalref`, `finaltarget`) -/

-- [impl->req~behavioral-k-induction~1]
/-- Single-state behavioral configuration augmented with the T1 `everAlive` latch
and a 1-step predecessor `live` set (`none` at `t = 0`, `some (live (t - 1))` at `t ≥ 1`)
used to check `initial` at birth transitions. -/
structure BehavioralState (C : Type) (U : Type u) where
  state : TraceState C U
  everAlive : Set U
  prevLive : Option (Set U)

/-- Single-state evaluation of `initial` modifiers given the optional predecessor
`live` set `prev`. -/
def InitialStateOk {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (prev : Option (Set U)) (s : TraceState (Fin k) U) : Prop :=
  let τs := toTrace ids (fun _ => s)
  ∀ d, Modifiers.Effective m.family declared d .initial →
    ∀ p, p ∈ Modifiers.parents m τs d 0 →
      (p ∈ s.live ∧ match prev with | none => True | some pl => p ∉ pl) →
      (ReferenceObservation.heads (Structural.current m τs 0) d p).Nonempty

/-- 1-step adjacent transition check for `final`, `finalref`, and `finaltarget`
modifiers (equivalent to `Modifiers.Final*` by `Modifiers.stable_iff_adjacent`). -/
def FinalStepOk {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (s s' : TraceState (Fin k) U) : Prop :=
  let c := Structural.current m (toTrace ids (fun _ => s)) 0
  let c' := Structural.current m (toTrace ids (fun _ => s')) 0
  ∀ d,
    (Modifiers.Effective m.family declared d .final →
      (∀ p, p ∈ s.live → p ∈ s'.live →
        ReferenceObservation.heads c d p = ReferenceObservation.heads c' d p) ∧
      (∀ x, m.toEffectiveCore.Ancestor (ids.directType x) d → x ∈ s.live → x ∈ s'.live →
        {y | c.deref d x y} = {y | c'.deref d x y})) ∧
    (Modifiers.Effective m.family declared d .finalref →
      ∀ x, m.toEffectiveCore.Ancestor (ids.directType x) d → x ∈ s.live → x ∈ s'.live →
        {y | c.deref d x y} = {y | c'.deref d x y}) ∧
    (Modifiers.Effective m.family declared d .finaltarget →
      ∀ p, p ∈ s.live → p ∈ s'.live →
        ReferenceObservation.targets c d p = ReferenceObservation.targets c' d p)

/-- Symbolic transition system for `Structural.Valid`, effective shallow modifiers
(`Modifiers.Holds`), and T1 trace-wide identity scopes (`WithinScope`) over a fixed
identity pool `ids`. -/
def behavioralSystem {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat) :
    System (BehavioralState (Fin k) U) where
  init s :=
    m.WellFormed ∧
    Structural.IdentitiesValid m (toTrace ids (fun _ => s.state)) ∧
    StructuralStateOk m ids s.state ∧
    s.everAlive = s.state.live ∧
    ScopeOk m.toEffectiveCore ids scopes s.everAlive ∧
    s.prevLive = none ∧
    InitialStateOk m ids declared none s.state
  trans s s' :=
    StructuralStateOk m ids s.state ∧
    StructuralStateOk m ids s'.state ∧
    s'.everAlive = s.everAlive ∪ s'.state.live ∧
    ScopeOk m.toEffectiveCore ids scopes s'.everAlive ∧
    s'.prevLive = some s.state.live ∧
    InitialStateOk m ids declared (some s.state.live) s'.state ∧
    FinalStepOk m ids declared s.state s'.state

/-- Canonical lift of a trace `τ` to its `BehavioralState` sequence. -/
def liftBehavioral {C : Type} {U : Type u} (τ : Trace C U) : Nat → BehavioralState C U
  | 0 => ⟨ofTrace τ 0, τ.live 0, none⟩
  | t + 1 => ⟨ofTrace τ (t + 1), {x | ∃ j, j ≤ t + 1 ∧ x ∈ τ.live j}, some (τ.live t)⟩

-- [proof->req~behavioral-k-induction~1]
/-- Every run of `behavioralSystem` projects to a trace satisfying `m.WellFormed`,
`Structural.Valid`, `Modifiers.Holds`, and T1 `WithinScope`. -/
theorem behavioralSystem_projects {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    {ρ : Nat → BehavioralState (Fin k) U}
    (hρ : (behavioralSystem m ids declared scopes).IsRun ρ) :
    let τ := toTrace ids (fun t => (ρ t).state)
    m.WellFormed ∧ Structural.Valid m τ ∧ Modifiers.Holds m τ declared ∧
      WithinScope m.toEffectiveCore τ scopes := by
  intro τ
  have hscoped : (scopedSystem m ids scopes).IsRun (fun t => ⟨(ρ t).state, (ρ t).everAlive⟩) :=
    ⟨⟨hρ.1.2.1, hρ.1.2.2.1, hρ.1.2.2.2.1, hρ.1.2.2.2.2.1⟩,
     fun t => ⟨(hρ.2 t).1, (hρ.2 t).2.1, (hρ.2 t).2.2.1, (hρ.2 t).2.2.2.1⟩⟩
  obtain ⟨hv, hsc⟩ := scopedSystem_projects m ids scopes hscoped
  have hmod : Modifiers.Holds m τ declared := by
    intro d
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hinit t p hp hstarts
      cases t with
      | zero =>
        exact hρ.1.2.2.2.2.2.2 d hinit p hp ⟨hstarts.1, trivial⟩
      | succ t =>
        have hnp : p ∉ (ρ t).state.live := by
          rcases hstarts.2 with habs | ⟨k, hk, hnp⟩
          · cases habs
          · cases hk
            exact hnp
        exact (hρ.2 t).2.2.2.2.2.1 d hinit p hp ⟨hstarts.1, hnp⟩
    · intro hfin
      refine ⟨fun p => (Modifiers.stable_iff_adjacent _ _).mpr fun t ht ht' =>
                (((hρ.2 t).2.2.2.2.2.2 d).1 hfin).1 p ht ht',
              fun x hanc => (Modifiers.stable_iff_adjacent _ _).mpr fun t ht ht' =>
                (((hρ.2 t).2.2.2.2.2.2 d).1 hfin).2 x hanc ht ht'⟩
    · intro hfr x hanc
      exact (Modifiers.stable_iff_adjacent _ _).mpr fun t ht ht' =>
        ((hρ.2 t).2.2.2.2.2.2 d).2.1 hfr x hanc ht ht'
    · intro hft p
      exact (Modifiers.stable_iff_adjacent _ _).mpr fun t ht ht' =>
        ((hρ.2 t).2.2.2.2.2.2 d).2.2 hft p ht ht'
  exact ⟨hρ.1.1, hv, hmod, hsc⟩

/-- Conversely, every trace with identity pool `ids` satisfying `m.WellFormed`,
`Structural.Valid`, `Modifiers.Holds`, and T1 `WithinScope` lifts canonically to a
run of `behavioralSystem`. -/
theorem behavioralSystem_lift {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    {τ : Trace (Fin k) U} (hids : τ.identities = ids)
    (hwf : m.WellFormed) (hv : Structural.Valid m τ)
    (hmod : Modifiers.Holds m τ declared) (hs : WithinScope m.toEffectiveCore τ scopes) :
    (behavioralSystem m ids declared scopes).IsRun (liftBehavioral τ) := by
  subst hids
  have hsc := scopedSystem_lift m τ.identities scopes rfl hv hs
  have hstate : ∀ t, (liftBehavioral τ t).state = (liftScoped τ t).state := fun t => by
    cases t <;> rfl
  have hever : ∀ t, (liftBehavioral τ t).everAlive = (liftScoped τ t).everAlive := fun t => by
    cases t with
    | zero =>
      ext x
      simp [liftBehavioral, liftScoped, ofTrace]
    | succ t => rfl
  refine ⟨⟨hwf, hsc.1.1, hsc.1.2.1, rfl, ?_, rfl, ?_⟩, fun t => ?_⟩
  · simpa [hever 0] using hsc.1.2.2.2
  · intro d hinit p hp ⟨hlive, _⟩
    exact (hmod d).1 hinit 0 p hp ⟨hlive, Or.inl rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hstate t] using (hsc.2 t).1
    · simpa [hstate (t + 1)] using (hsc.2 t).2.1
    · simpa [hever t, hever (t + 1), hstate (t + 1)] using (hsc.2 t).2.2.1
    · simpa [hever (t + 1)] using (hsc.2 t).2.2.2
    · cases t <;> rfl
    · intro d hinit p hp ⟨hlive, hnotprev⟩
      have hprev_eq : (liftBehavioral τ t).state.live = τ.live t := by cases t <;> rfl
      rw [hprev_eq] at hnotprev
      exact (hmod d).1 hinit (t + 1) p hp ⟨hlive, Or.inr ⟨t, rfl, hnotprev⟩⟩
    · intro d
      have ht_eq : (liftBehavioral τ t).state = ofTrace τ t := by cases t <;> rfl
      rw [ht_eq]
      refine ⟨fun hfin => ⟨fun p ht ht' => ?_, fun x hanc ht ht' => ?_⟩,
              fun hfr x hanc ht ht' => ?_,
              fun hft p ht ht' => ?_⟩
      · exact ((Modifiers.stable_iff_adjacent _ _).mp (((hmod d).2.1 hfin).1 p)) t ht ht'
      · exact ((Modifiers.stable_iff_adjacent _ _).mp (((hmod d).2.1 hfin).2 x hanc)) t ht ht'
      · exact ((Modifiers.stable_iff_adjacent _ _).mp ((hmod d).2.2.1 hfr x hanc)) t ht ht'
      · exact ((Modifiers.stable_iff_adjacent _ _).mp ((hmod d).2.2.2 hft p)) t ht ht'

end Clafer.Behavioral.TraceSystem
