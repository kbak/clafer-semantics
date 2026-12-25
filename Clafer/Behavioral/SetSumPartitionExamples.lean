module

public import Clafer.Behavioral.SetSumPartition
public import DPGraph.Predicates.Finite
public import Mathlib.Tactic.FinCases

/-!
# Concrete admitted witnesses for set-reference sums, functional partitions, and optional-parent guarding

Provides kernel-checked `Structural.Admissible` models, traces, and counterexamples
exercising `Clafer.Behavioral.SetSumPartition` (issue #446):

1. `binModel true` (`r -> Item`): set-reference `sum this.r.w` equals weighted
   target-membership indicator sum (`some 8`), unselected `none` attributes do not
   invalidate the fold, `one` total partition (`8 + 7 = 15`) and `lone` partial
   partition with `Unused` bin (`3 + 5 = 8`, `8 + 7 = 15`).
2. `binModel false` (`r ->> Item`): bag-reference duplicate-head counterexample
   where occurrence-indexed `sum this.r.w = some 10` strictly exceeds the unweighted
   target-indicator sum `some 5`, while multiplicity weighting (`2 * 5 = 10`) agrees,
   and `Structural.Keys` rejects the same trace under `binModel true`.
3. Shared-item non-partition counterexample violating `lone` and breaking global
   bin-packing load conservation (`20 > 15`).
4. `optModel` (`Opt 0..1`, mandatory `Item 1..1`, `r -> Item` under `Opt`):
   guarded `Constraint.nested` is satisfiable with `Opt` absent (and `r` empty),
   whereas unguarded root-level `¬ member` produces false UNSAT across all valid traces.
-/

@[expose] public section
namespace Clafer.Behavioral.SetSumPartitionExamples
open SetSumPartition Semantics Constraints DPGraph.Predicates
open scoped BigOperators Classical

/-! ## Part 1: Set-reference vs. bag-reference bin-packing model (`Fin 12 ⊕ Int`) -/

/-- Declarations: `0 = root`, `1 = Bin`, `2 = r` (ref to `Item`), `3 = Item`,
`4 = w` (set-ref to `int`), `5 = int`. -/
def binModel (isSet : Bool) : Structural.Core 6 where
  family := {
    root := 0
    parent := fun d =>
      if d = 0 then none
      else if d = 2 then some 1
      else if d = 4 then some 3
      else some 0
    reference := fun d =>
      if d = 2 then (if isSet then .set 3 else .bag 3)
      else if d = 4 then .set 5
      else .basic
    super := fun _ => none
    origin := fun d =>
      if d = 0 then .syntheticRoot
      else if d = 5 then .primitive .int
      else .user
    isAbstract := fun _ => false
    name := fun _ => ""
    multiplicity := fun _ => unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false

abbrev BinObj := Fin 12 ⊕ Int

def binRoot : BinObj := .inl 0
def bin0 : BinObj := .inl 1
def bin1 : BinObj := .inl 2
def item0 : BinObj := .inl 3
def item1 : BinObj := .inl 4
def item2 : BinObj := .inl 5
def wHead0 : BinObj := .inl 6
def wHead1 : BinObj := .inl 7
def wHead2 : BinObj := .inl 8
def refHead0 : BinObj := .inl 9
def refHead1 : BinObj := .inl 10
def refHead2 : BinObj := .inl 11

def binIntegers : IntegerRealization BinObj where
  encode := ⟨Sum.inr, Sum.inr_injective⟩
  decode := fun x => match x with | .inr i => i | .inl _ => 0
  decode_encode _ := rfl

def binPool : Identities (Fin 6) BinObj where
  root := binRoot
  directType := fun x => match x with
    | .inl i =>
      if i = 0 then 0
      else if i = 1 ∨ i = 2 then 1
      else if i = 3 ∨ i = 4 ∨ i = 5 then 3
      else if i = 6 ∨ i = 7 ∨ i = 8 then 4
      else 2
    | .inr _ => 5
  parent := fun x => match x with
    | .inl i =>
      if i = 0 then none
      else if i = 6 then some item0
      else if i = 7 then some item1
      else if i = 8 then some item2
      else if i = 9 ∨ i = 10 then some bin0
      else if i = 11 then some bin1
      else some binRoot
    | .inr _ => some binRoot

/-- Weight dereference relation for `w`: `item0 ↦ 3`, `item1 ↦ 5`, `item2 ↦ 7`. -/
def weightDeref (x y : BinObj) : Prop :=
  (x = wHead0 ∧ y = .inr 3) ∨ (x = wHead1 ∧ y = .inr 5) ∨ (x = wHead2 ∧ y = .inr 7)

def itemWeightInt (x : BinObj) : Int :=
  if x = item0 then 3 else if x = item1 then 5 else if x = item2 then 7 else 0

def itemWeightOpt (x : BinObj) : Option Int :=
  if x = item0 then some 3 else if x = item1 then some 5 else if x = item2 then some 7 else none

/-- Partial attribute where unselected `item2` is `none`. -/
def itemWeightPartial (x : BinObj) : Option Int :=
  if x = item0 then some 3 else if x = item1 then some 5 else none

/-- Total set-ref partition trace: `bin0 ↦ {item0, item1}`, `bin1 ↦ {item2}`. -/
def totalSetTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := Set.univ
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item0) ∨ (x = refHead1 ∧ y = item1) ∨
              (x = refHead2 ∧ y = item2))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Partial (`lone`) set-ref partition trace: `refHead1` absent; `bin0 ↦ {item0}`,
`bin1 ↦ {item1}`, `item2` unassigned (`Unused` bin). -/
def partialSetTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := {x | x ≠ refHead1}
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item0) ∨ (x = refHead2 ∧ y = item1))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Bag-ref duplicate-head trace: `refHead0 ≠ refHead1` under `bin0` BOTH target `item1` (weight 5),
while `refHead2` under `bin1` targets `item2`. -/
def bagDupTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := Set.univ
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item1) ∨ (x = refHead1 ∧ y = item1) ∨
              (x = refHead2 ∧ y = item2))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Resolved Clafer `PrimitiveExpression` for `this.r.w` on a captured head `var 0`. -/
def headTargetWeightExpr : IntegerExpr (Fin 6) 1 :=
  .coerce (.set (.step (.deref 4) (.step (.child 4) (.step (.deref 2) (.var 0)))))

/-- Resolved Clafer `PrimitiveExpression` for `sum this.r.w`. -/
def sumBinRefWeightExpr : IntegerExpr (Fin 6) 0 :=
  .fold .sum (.cons (.set (.step (.child 2) .this)) .nil) headTargetWeightExpr

private theorem bin_ancestry (isSet : Bool) (a b : Fin 6) :
    (binModel isSet).toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ edge _ => cases edge
  · rintro rfl; exact .refl

private def binParentRank (d : Fin 6) : Nat :=
  if d = 0 then 0 else if d = 1 ∨ d = 3 ∨ d = 5 then 1 else 2

-- [utest->req~behavioral-structural-compatibility~1]
theorem binModel_wellFormed (isSet : Bool) : (binModel isSet).WellFormed := by
  constructor
  · intro d; cases isSet <;> fin_cases d <;> simp [binModel]
  · cases isSet <;> simp [binModel]
  · intro d p hp; cases isSet <;> fin_cases d <;> simp [binModel] at hp ⊢
  · intro d e p hd he; cases isSet <;> fin_cases d <;> fin_cases e <;> simp [binModel] at hd he ⊢
  · intro d; cases isSet <;> fin_cases d <;> simp [binModel]
  · intro d; cases isSet <;> fin_cases d <;> simp [binModel]
  · intro d s p hs; cases hs
  · intro d s o a b hs; cases hs
  · exact ⟨binParentRank, by
      intro d p hp
      cases isSet <;> fin_cases d <;> fin_cases p <;> simp [binModel, binParentRank] at hp ⊢⟩
  · exact ⟨fun _ => 0, by intro d s hs; cases hs⟩
  · intro a b he; exact Fin.ext (congrArg DeclId.value he)
  · intro d; trivial
  · intro d; trivial
  · intro d; rfl

private theorem unrestricted_range (A : Type) : InRange unrestricted A :=
  ⟨⟨{ toFun := Fin.elim0, inj' := fun i => Fin.elim0 i }⟩, trivial⟩

private theorem binPool_identitiesValid (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) : Structural.IdentitiesValid (binModel isSet) τ := by
  constructor
  · rw [hid]; rfl
  · intro x hx
    rw [hid] at hx ⊢
    cases x with
    | inl i => fin_cases i <;> simp [binModel, binPool, binRoot] at hx ⊢
    | inr z => simp [binModel, binPool] at hx
  · intro x; rfl
  · rw [hid]; rfl
  · intro x hx
    rw [hid] at hx ⊢
    cases x with
    | inl i => fin_cases i <;> simp [binPool, binRoot] at hx ⊢
    | inr z => exact ⟨binRoot, rfl⟩
  · intro x p hp
    rw [hid] at hp ⊢
    cases x with
    | inl i =>
      fin_cases i
      · simp [binPool] at hp
      · simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨3, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨3, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨3, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨1, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨1, by simp [binModel, binPool], .refl⟩
      · simp [binPool] at hp; subst hp; exact ⟨1, by simp [binModel, binPool], .refl⟩
    | inr z =>
      simp [binPool] at hp; subst hp; exact ⟨0, by simp [binModel, binPool], .refl⟩

private theorem bin_raw_head_iff (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat) (d : Fin 6) (x : BinObj) :
    x ∈ (τ.raw (binModel isSet).toEffectiveCore t).head d ↔
      x ∈ τ.live t ∧ binPool.directType x = d := by
  simp [Trace.raw, hid, bin_ancestry]

private theorem bin_raw_contains_iff (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat) (d : Fin 6) (p x : BinObj) :
    (τ.raw (binModel isSet).toEffectiveCore t).contains d p x ↔
      p ∈ τ.live t ∧ x ∈ τ.live t ∧ binPool.parent x = some p ∧
      binPool.directType x = d ∧ d ≠ 0 := by
  change (p ∈ τ.live t ∧ x ∈ τ.live t ∧ τ.identities.parent x = some p) ∧
    (binModel isSet).toEffectiveCore.Ancestor (τ.identities.directType x) d ∧
    (binModel isSet).family.parent d ≠ none ↔ _
  rw [hid, bin_ancestry]
  have hpar : (binModel isSet).family.parent d ≠ none ↔ d ≠ 0 := by
    fin_cases d <;> simp [binModel]
  simp only [hpar, and_assoc]

private theorem bin_reaches_common (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat)
    (hroot : binRoot ∈ τ.live t) (hbin0 : bin0 ∈ τ.live t) (hbin1 : bin1 ∈ τ.live t)
    (hi0 : item0 ∈ τ.live t) (hi1 : item1 ∈ τ.live t) (hi2 : item2 ∈ τ.live t)
    (x : BinObj) (hx : x ∈ τ.live t) :
    (τ.raw (binModel isSet).toEffectiveCore t).Reaches x := by
  have step : ∀ p y d, p ∈ τ.live t → y ∈ τ.live t →
      binPool.parent y = some p → binPool.directType y = d → d ≠ 0 →
      (τ.raw (binModel isSet).toEffectiveCore t).contains d p y := fun p y d hp hy hpar hty hne =>
    (bin_raw_contains_iff isSet τ hid t d p y).mpr ⟨hp, hy, hpar, hty, hne⟩
  have r0 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches binRoot := by
    change Relation.ReflTransGen _ τ.identities.root binRoot
    rw [hid]; exact .refl
  have rb0 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches bin0 :=
    r0.tail ⟨1, step binRoot bin0 1 hroot hbin0 rfl rfl (by decide)⟩
  have rb1 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches bin1 :=
    r0.tail ⟨1, step binRoot bin1 1 hroot hbin1 rfl rfl (by decide)⟩
  have ri0 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches item0 :=
    r0.tail ⟨3, step binRoot item0 3 hroot hi0 rfl rfl (by decide)⟩
  have ri1 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches item1 :=
    r0.tail ⟨3, step binRoot item1 3 hroot hi1 rfl rfl (by decide)⟩
  have ri2 : (τ.raw (binModel isSet).toEffectiveCore t).Reaches item2 :=
    r0.tail ⟨3, step binRoot item2 3 hroot hi2 rfl rfl (by decide)⟩
  cases x with
  | inl i =>
    fin_cases i
    · exact r0
    · exact rb0
    · exact rb1
    · exact ri0
    · exact ri1
    · exact ri2
    · exact ri0.tail ⟨4, step item0 wHead0 4 hi0 hx rfl rfl (by decide)⟩
    · exact ri1.tail ⟨4, step item1 wHead1 4 hi1 hx rfl rfl (by decide)⟩
    · exact ri2.tail ⟨4, step item2 wHead2 4 hi2 hx rfl rfl (by decide)⟩
    · exact rb0.tail ⟨2, step bin0 refHead0 2 hbin0 hx rfl rfl (by decide)⟩
    · exact rb0.tail ⟨2, step bin0 refHead1 2 hbin0 hx rfl rfl (by decide)⟩
    · exact rb1.tail ⟨2, step bin1 refHead2 2 hbin1 hx rfl rfl (by decide)⟩
  | inr z =>
    exact r0.tail ⟨5, step binRoot (.inr z) 5 hroot hx rfl rfl (by decide)⟩

private theorem bin_directType_cases (x : BinObj) :
    (binPool.directType x = 0 ↔ x = binRoot) ∧
    (binPool.directType x = 1 ↔ x = bin0 ∨ x = bin1) ∧
    (binPool.directType x = 2 ↔ x = refHead0 ∨ x = refHead1 ∨ x = refHead2) ∧
    (binPool.directType x = 3 ↔ x = item0 ∨ x = item1 ∨ x = item2) ∧
    (binPool.directType x = 4 ↔ x = wHead0 ∨ x = wHead1 ∨ x = wHead2) ∧
    (binPool.directType x = 5 ↔ ∃ z : Int, x = .inr z) := by
  cases x with
  | inl i =>
    fin_cases i <;>
      simp [binPool, binRoot, bin0, bin1, item0, item1, item2, wHead0, wHead1, wHead2,
        refHead0, refHead1, refHead2]
  | inr z =>
    simp [binPool, binRoot, bin0, bin1, item0, item1, item2, wHead0, wHead1, wHead2,
      refHead0, refHead1, refHead2]

private theorem bin_parents_valid (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat)
    (hpl : ∀ x p, x ∈ τ.live t → binPool.parent x = some p → p ∈ τ.live t) :
    (τ.raw (binModel isSet).toEffectiveCore t).Parents (binModel isSet).toEffectiveCore := by
  intro d p hd x hx
  rw [bin_raw_head_iff isSet τ hid] at hx
  have hne : d ≠ 0 := by intro h0; subst h0; simp [binModel] at hd
  have hxne : x ≠ binRoot := by intro hr; subst hr; exact hne hx.2.symm
  cases x with
  | inl i =>
    fin_cases i
    · exact (hxne rfl).elim
    · refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot bin0).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y bin0).mp hy).2.2.1).symm
    · refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot bin1).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y bin1).mp hy).2.2.1).symm
    · refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot item0).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y item0).mp hy).2.2.1).symm
    · refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot item1).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y item1).mp hy).2.2.1).symm
    · refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot item2).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y item2).mp hy).2.2.1).symm
    · refine ⟨item0, (bin_raw_contains_iff isSet τ hid t d item0 wHead0).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y wHead0).mp hy).2.2.1).symm
    · refine ⟨item1, (bin_raw_contains_iff isSet τ hid t d item1 wHead1).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y wHead1).mp hy).2.2.1).symm
    · refine ⟨item2, (bin_raw_contains_iff isSet τ hid t d item2 wHead2).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y wHead2).mp hy).2.2.1).symm
    · refine ⟨bin0, (bin_raw_contains_iff isSet τ hid t d bin0 refHead0).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y refHead0).mp hy).2.2.1).symm
    · refine ⟨bin0, (bin_raw_contains_iff isSet τ hid t d bin0 refHead1).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y refHead1).mp hy).2.2.1).symm
    · refine ⟨bin1, (bin_raw_contains_iff isSet τ hid t d bin1 refHead2).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y refHead2).mp hy).2.2.1).symm
  | inr z =>
    refine ⟨binRoot, (bin_raw_contains_iff isSet τ hid t d binRoot (.inr z)).mpr
      ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
    have hpar := ((bin_raw_contains_iff isSet τ hid t d y (.inr z)).mp hy).2.2.1
    simpa [binPool] using hpar.symm

private theorem bin_typed_contains (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat) :
    ∀ d p x, (τ.raw (binModel isSet).toEffectiveCore t).contains d p x →
      x ∈ (τ.raw (binModel isSet).toEffectiveCore t).head d ∧
      ∃ c, (binModel isSet).family.parent d = some c ∧
        p ∈ (τ.raw (binModel isSet).toEffectiveCore t).head c := by
  intro d p x h
  rw [bin_raw_contains_iff isSet τ hid] at h
  rcases h with ⟨hpLive, hxLive, hpar, hty, hne⟩
  refine ⟨(bin_raw_head_iff isSet τ hid t d x).mpr ⟨hxLive, hty⟩, ?_⟩
  cases x with
  | inl i =>
    fin_cases i
    · simp [binPool] at hpar
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨3, rfl, (bin_raw_head_iff isSet τ hid t 3 item0).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨3, rfl, (bin_raw_head_iff isSet τ hid t 3 item1).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨3, rfl, (bin_raw_head_iff isSet τ hid t 3 item2).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨1, rfl, (bin_raw_head_iff isSet τ hid t 1 bin0).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨1, rfl, (bin_raw_head_iff isSet τ hid t 1 bin0).mpr ⟨hpLive, rfl⟩⟩
    · simp [binPool] at hpar hty; subst hpar; subst hty
      exact ⟨1, rfl, (bin_raw_head_iff isSet τ hid t 1 bin1).mpr ⟨hpLive, rfl⟩⟩
  | inr z =>
    simp [binPool] at hpar hty; subst hpar; subst hty
    exact ⟨0, rfl, (bin_raw_head_iff isSet τ hid t 0 binRoot).mpr ⟨hpLive, rfl⟩⟩

private theorem bin_owner_eq (isSet : Bool) {d o : Fin 6}
    (ho : InheritedReference.Owner (binModel isSet).family d o) : d = o := by
  cases ho with
  | declared _ => rfl
  | inherited _ hedge _ => cases hedge

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-reference-atoms~1]
theorem totalSetTrace_admissible : Structural.Admissible (binModel true) totalSetTrace := by
  refine ⟨binModel_wellFormed true, ?_⟩
  constructor
  · exact binPool_identitiesValid true totalSetTrace rfl
  · intro _; trivial
  · intro _ _ _ _ _; trivial
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains true totalSetTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true totalSetTrace rfl t 2 _).mpr ⟨trivial, rfl⟩,
              3, rfl, (bin_raw_head_iff true totalSetTrace rfl t 3 _).mpr ⟨trivial, rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true totalSetTrace rfl t 4 _).mpr ⟨trivial, rfl⟩,
              5, rfl, (bin_raw_head_iff true totalSetTrace rfl t 5 _).mpr ⟨trivial, rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff true totalSetTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2, fun h => ⟨trivial, (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff true totalSetTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid true totalSetTrace rfl t (fun _ _ _ _ => trivial)
    · intro d c hd x hx
      rw [bin_raw_head_iff true totalSetTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨item0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
          · cases hbad
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨item2, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨.inr 3, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨.inr 5, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
        · refine ⟨.inr 7, Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩
          · cases hbad
          · cases hbad
          · cases hbad
          · rfl
      · simp [binModel, MCS.ReferenceTo.target] at hd
    · intro d e x y z hy hz
      rcases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy4⟩ <;> rcases hz with ⟨rfl, hz2⟩ | ⟨rfl, hz4⟩
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
    · intro d o ho _ p y x z _ hxy _ hzy
      have hdo := bin_owner_eq true ho
      subst hdo
      have hraw1 := ((InheritedReference.deref_owner ho x y).mp hxy).2
      have hraw2 := ((InheritedReference.deref_owner ho z y).mp hzy).2
      rcases hraw1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rcases hraw2 with ⟨_, h2⟩ | ⟨hbad, _⟩
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
        · cases hbad
      · rcases hraw2 with ⟨hbad, _⟩ | ⟨_, h2⟩
        · cases hbad
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
    · intro _ _ _ _ _; exact unrestricted_range _
    · intro _ _ _; exact unrestricted_range _
    · intro d e x hd he
      rw [bin_raw_head_iff true totalSetTrace rfl] at hd he
      exact Or.inl ((bin_ancestry true d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      exact bin_reaches_common true totalSetTrace rfl t trivial trivial trivial trivial trivial trivial x hx

-- [utest->req~behavioral-structural-compatibility~1]
theorem partialSetTrace_admissible : Structural.Admissible (binModel true) partialSetTrace := by
  refine ⟨binModel_wellFormed true, ?_⟩
  have hpl : ∀ x p, x ∈ partialSetTrace.live 0 → binPool.parent x = some p → p ∈ partialSetTrace.live 0 := by
    intro x p _ hp
    cases x with
    | inl i => fin_cases i <;> simp [binPool, partialSetTrace, binRoot, bin0, bin1, item0, item1, item2, refHead1] at hp ⊢ <;> subst hp <;> decide
    | inr z => simp [binPool] at hp; subst hp; simp [partialSetTrace, binRoot, refHead1]
  constructor
  · exact binPool_identitiesValid true partialSetTrace rfl
  · intro _; simp [partialSetTrace, binPool, binRoot, refHead1]
  · intro _ x p hx hp; exact hpl x p hx hp
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains true partialSetTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true partialSetTrace rfl t 2 _).mpr ⟨by simp [partialSetTrace, refHead0, refHead1, refHead2], rfl⟩,
              3, rfl, (bin_raw_head_iff true partialSetTrace rfl t 3 _).mpr ⟨by simp [partialSetTrace, item0, item1, refHead1], rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true partialSetTrace rfl t 4 _).mpr ⟨by simp [partialSetTrace, wHead0, wHead1, wHead2, refHead1], rfl⟩,
              5, rfl, (bin_raw_head_iff true partialSetTrace rfl t 5 _).mpr ⟨by simp [partialSetTrace, refHead1], rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff true partialSetTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2,
        fun h => ⟨by subst h; simp [partialSetTrace, binPool, binRoot, refHead1], (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff true partialSetTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid true partialSetTrace rfl t hpl
    · intro d c hd x hx
      rw [bin_raw_head_iff true partialSetTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨item0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
        · exact (hx.1 rfl).elim
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨.inr 3, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨.inr 5, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
        · refine ⟨.inr 7, Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩
          · cases hbad
          · cases hbad
          · cases hbad
          · rfl
      · simp [binModel, MCS.ReferenceTo.target] at hd
    · intro d e x y z hy hz
      rcases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy4⟩ <;> rcases hz with ⟨rfl, hz2⟩ | ⟨rfl, hz4⟩
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
    · intro d o ho _ p y x z _ hxy _ hzy
      have hdo := bin_owner_eq true ho
      subst hdo
      have hraw1 := ((InheritedReference.deref_owner ho x y).mp hxy).2
      have hraw2 := ((InheritedReference.deref_owner ho z y).mp hzy).2
      rcases hraw1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rcases hraw2 with ⟨_, h2⟩ | ⟨hbad, _⟩
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
        · cases hbad
      · rcases hraw2 with ⟨hbad, _⟩ | ⟨_, h2⟩
        · cases hbad
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
    · intro _ _ _ _ _; exact unrestricted_range _
    · intro _ _ _; exact unrestricted_range _
    · intro d e x hd he
      rw [bin_raw_head_iff true partialSetTrace rfl] at hd he
      exact Or.inl ((bin_ancestry true d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      exact bin_reaches_common true partialSetTrace rfl t
        (by simp [partialSetTrace, binRoot, refHead1])
        (by simp [partialSetTrace, bin0, refHead1])
        (by simp [partialSetTrace, bin1, refHead1])
        (by simp [partialSetTrace, item0, refHead1])
        (by simp [partialSetTrace, item1, refHead1])
        (by simp [partialSetTrace, item2, refHead1]) x hx

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-reference-atoms~1]
theorem bagDupTrace_admissible : Structural.Admissible (binModel false) bagDupTrace := by
  refine ⟨binModel_wellFormed false, ?_⟩
  constructor
  · exact binPool_identitiesValid false bagDupTrace rfl
  · intro _; trivial
  · intro _ _ _ _ _; trivial
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains false bagDupTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff false bagDupTrace rfl t 2 _).mpr ⟨trivial, rfl⟩,
              3, rfl, (bin_raw_head_iff false bagDupTrace rfl t 3 _).mpr ⟨trivial, rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff false bagDupTrace rfl t 4 _).mpr ⟨trivial, rfl⟩,
              5, rfl, (bin_raw_head_iff false bagDupTrace rfl t 5 _).mpr ⟨trivial, rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff false bagDupTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2, fun h => ⟨trivial, (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff false bagDupTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid false bagDupTrace rfl t (fun _ _ _ _ => trivial)
    · intro d c hd x hx
      rw [bin_raw_head_iff false bagDupTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨item1, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
          · cases hbad
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨item2, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl
        · refine ⟨.inr 3, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨.inr 5, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
        · refine ⟨.inr 7, Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨hbad, _⟩ | ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩
          · cases hbad
          · cases hbad
          · cases hbad
          · rfl
      · simp [binModel, MCS.ReferenceTo.target] at hd
    · intro d e x y z hy hz
      rcases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy4⟩ <;> rcases hz with ⟨rfl, hz2⟩ | ⟨rfl, hz4⟩
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
    · intro d o ho hset p y x z _ hxy _ hzy
      have hdo := bin_owner_eq false ho
      subst hdo
      have hd4 : d = 4 := by
        fin_cases d <;> simp [binModel, MCS.ReferenceTo.kind] at hset ⊢
      subst hd4
      have hraw1 := ((InheritedReference.deref_owner ho x y).mp hxy).2
      have hraw2 := ((InheritedReference.deref_owner ho z y).mp hzy).2
      rcases hraw1 with ⟨hbad, _⟩ | ⟨_, h1⟩
      · cases hbad
      · rcases hraw2 with ⟨hbad, _⟩ | ⟨_, h2⟩
        · cases hbad
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
    · intro _ _ _ _ _; exact unrestricted_range _
    · intro _ _ _; exact unrestricted_range _
    · intro d e x hd he
      rw [bin_raw_head_iff false bagDupTrace rfl] at hd he
      exact Or.inl ((bin_ancestry false d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      exact bin_reaches_common false bagDupTrace rfl t trivial trivial trivial trivial trivial trivial x hx

-- [utest->req~behavioral-reference-atoms~1]
/-- `Structural.Keys` rejects `bagDupTrace` under the set-reference model `binModel true`. -/
theorem setModel_rejects_bagDupTrace : ¬ Structural.Valid (binModel true) bagDupTrace := by
  intro hvalid
  have owner2 : InheritedReference.Owner (binModel true).family 2 2 := .declared (by simp [binModel])
  have hc0 : (bagDupTrace.raw (binModel true).toEffectiveCore 0).contains 2 bin0 refHead0 :=
    (bin_raw_contains_iff true bagDupTrace rfl 0 2 bin0 refHead0).mpr
      ⟨trivial, trivial, rfl, rfl, by decide⟩
  have hc1 : (bagDupTrace.raw (binModel true).toEffectiveCore 0).contains 2 bin0 refHead1 :=
    (bin_raw_contains_iff true bagDupTrace rfl 0 2 bin0 refHead1).mpr
      ⟨trivial, trivial, rfl, rfl, by decide⟩
  have hd0 : InheritedReference.deref (binModel true).family
      (bagDupTrace.raw (binModel true).toEffectiveCore 0) 2 refHead0 item1 :=
    (InheritedReference.deref_owner owner2 refHead0 item1).mpr
      ⟨(bin_raw_head_iff true bagDupTrace rfl 0 2 refHead0).mpr ⟨trivial, rfl⟩,
       Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hd1 : InheritedReference.deref (binModel true).family
      (bagDupTrace.raw (binModel true).toEffectiveCore 0) 2 refHead1 item1 :=
    (InheritedReference.deref_owner owner2 refHead1 item1).mpr
      ⟨(bin_raw_head_iff true bagDupTrace rfl 0 2 refHead1).mpr ⟨trivial, rfl⟩,
       Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  have heq := (hvalid.states 0).keys 2 2 owner2 rfl bin0 item1 refHead0 refHead1 hc0 hd0 hc1 hd1
  cases heq

private theorem bin0_heads_total :
    ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0 =
      {refHead0, refHead1} := by
  ext x
  simp only [ReferenceObservation.heads, Set.mem_ofPred_eq,
    bin_raw_contains_iff true totalSetTrace rfl, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | inl i => fin_cases i <;> simp [totalSetTrace, binPool, bin0, bin1, refHead0, refHead1]
  | inr z => simp [binPool, refHead0, refHead1]

private theorem bin0_heads_bag :
    ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0 =
      {refHead0, refHead1} := by
  ext x
  simp only [ReferenceObservation.heads, Set.mem_ofPred_eq,
    bin_raw_contains_iff false bagDupTrace rfl, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | inl i => fin_cases i <;> simp [bagDupTrace, binPool, bin0, bin1, refHead0, refHead1]
  | inr z => simp [binPool, refHead0, refHead1]

private theorem eval_headTargetWeightExpr_gen (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hvalid : Structural.Valid (binModel isSet) τ) (hid : τ.identities = binPool)
    (hliveAll : ∀ x, x ∈ τ.live 0)
    (hw : ∀ x y, τ.deref 0 4 x y ↔ weightDeref x y)
    {h y : BinObj}
    (hlink : InheritedReference.deref (binModel isSet).family
      (τ.raw (binModel isSet).toEffectiveCore 0) 2 h y)
    (ρ : Environment BinObj 0) :
    PrimitiveExpression.integer (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ)
      binIntegers (ρ.push {h}) 0 headTargetWeightExpr = itemWeightOpt y := by
  have owner2 : InheritedReference.Owner (binModel isSet).family 2 2 :=
    .declared (by cases isSet <;> simp [binModel])
  have owner4 : InheritedReference.Owner (binModel isSet).family 4 4 :=
    .declared (by simp [binModel])
  have htargetHead : y ∈ (τ.raw (binModel isSet).toEffectiveCore 0).head 3 :=
    hvalid.target_typed owner2 (by cases isSet <;> rfl) hlink
  have hyCases := (bin_directType_cases y).2.2.2.1.mp ((bin_raw_head_iff isSet τ hid 0 3 y).mp htargetHead).2
  have hstep1 :
      (SetExpr.step (.deref 2) (.var 0)).eval (binModel isSet).toEffectiveCore
        (Structural.observed (binModel isSet) τ) (ρ.push {h}) 0 = {y} := by
    ext z
    change z ∈ Structural.eval (binModel isSet) τ (.step (.deref 2) (.var 0)) (ρ.push {h}) 0 ↔ _
    rw [Structural.captured_deref (binModel isSet) τ hvalid, Set.mem_singleton_iff]
    exact ⟨fun hz => hvalid.refined_reference_agrees hz hlink, fun hz => hz ▸ hlink⟩
  have hEvalCoerce :
      PrimitiveExpression.integer (binModel isSet).toEffectiveCore
        (Structural.observed (binModel isSet) τ) binIntegers (ρ.push {h}) 0 headTargetWeightExpr =
      IntegerObservation.coerce binIntegers
        ((SetExpr.step (.deref 4) (.step (.child 4) (.step (.deref 2) (.var 0)))).eval
          (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ) (ρ.push {h}) 0) := by
    rw [headTargetWeightExpr, PrimitiveExpression.coerce_eval]
    rfl
  rw [hEvalCoerce]
  have hSetEq : ∀ (wH : BinObj) (zInt : Int),
      (∀ u, (τ.raw (binModel isSet).toEffectiveCore 0).contains 4 y u ↔ u = wH) →
      (∀ v, InheritedReference.deref (binModel isSet).family
        (τ.raw (binModel isSet).toEffectiveCore 0) 4 wH v ↔ v = .inr zInt) →
      (SetExpr.step (.deref 4) (.step (.child 4) (.step (.deref 2) (.var 0)))).eval
        (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ) (ρ.push {h}) 0 =
        {binIntegers.encode zInt} := by
    intro wH zInt hch hder
    ext v
    change v ∈ Step.image (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ)
      0 (.deref 4) (Step.image (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ)
        0 (.child 4) ((SetExpr.step (.deref 2) (.var 0)).eval (binModel isSet).toEffectiveCore
          (Structural.observed (binModel isSet) τ) (ρ.push {h}) 0)) ↔ v ∈ {binIntegers.encode zInt}
    rw [hstep1]
    simp only [Step.image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨y', rfl, hcont⟩, hrel⟩
      have hu : u = wH := (hch u).mp hcont
      subst u
      exact (hder v).mp ((Structural.observed_deref (binModel isSet) τ hvalid 0 4 wH v).mp hrel)
    · rintro rfl
      refine ⟨wH, ⟨y, rfl, (hch wH).mpr rfl⟩,
        (Structural.observed_deref (binModel isSet) τ hvalid 0 4 wH (.inr zInt)).mpr ((hder _).mpr rfl)⟩
  rcases hyCases with rfl | rfl | rfl
  · rw [hSetEq wHead0 3 (fun u => by
        rw [bin_raw_contains_iff isSet τ hid]
        cases u with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead0, hliveAll]
        | inr z => simp [binPool, item0, wHead0])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead0 ∈ τ.live 0 ∧ binPool.directType wHead0 = 4) ∧ τ.deref 0 4 wHead0 v ↔ _
        rw [hw]
        simp [weightDeref, hliveAll, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0]
  · rw [hSetEq wHead1 5 (fun u => by
        rw [bin_raw_contains_iff isSet τ hid]
        cases u with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead1, hliveAll]
        | inr z => simp [binPool, item1, wHead1])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead1 ∈ τ.live 0 ∧ binPool.directType wHead1 = 4) ∧ τ.deref 0 4 wHead1 v ↔ _
        rw [hw]
        simp [weightDeref, hliveAll, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0, item1]
  · rw [hSetEq wHead2 7 (fun u => by
        rw [bin_raw_contains_iff isSet τ hid]
        cases u with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead2, hliveAll]
        | inr z => simp [binPool, item2, wHead2])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead2 ∈ τ.live 0 ∧ binPool.directType wHead2 = 4) ∧ τ.deref 0 4 wHead2 v ↔ _
        rw [hw]
        simp [weightDeref, hliveAll, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0, item1, item2]

private theorem bin0_targets_total :
    inheritedTargets (binModel true) totalSetTrace 0 2 bin0 = {item0, item1} := by
  have owner2 : InheritedReference.Owner (binModel true).family 2 2 := .declared (by simp [binModel])
  ext y
  simp only [inheritedTargets, bin0_heads_total, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, hlink⟩
    · have hraw := ((InheritedReference.deref_owner owner2 refHead0 y).mp hlink).2
      rcases hraw with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · exact Or.inl rfl
      · cases hbad
      · cases hbad
      · cases hbad
    · have hraw := ((InheritedReference.deref_owner owner2 refHead1 y).mp hlink).2
      rcases hraw with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · cases hbad
      · exact Or.inr rfl
      · cases hbad
      · cases hbad
  · rintro (rfl | rfl)
    · exact ⟨refHead0, Or.inl rfl, (InheritedReference.deref_owner owner2 refHead0 item0).mpr
        ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead0).mpr ⟨trivial, rfl⟩,
         Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · exact ⟨refHead1, Or.inr rfl, (InheritedReference.deref_owner owner2 refHead1 item1).mpr
        ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead1).mpr ⟨trivial, rfl⟩,
         Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩

private theorem bin0_targets_bag :
    inheritedTargets (binModel false) bagDupTrace 0 2 bin0 = {item1} := by
  have owner2 : InheritedReference.Owner (binModel false).family 2 2 := .declared (by simp [binModel])
  ext y
  simp only [inheritedTargets, bin0_heads_bag, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, hlink⟩
    · have hraw := ((InheritedReference.deref_owner owner2 refHead0 y).mp hlink).2
      rcases hraw with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · rfl
      · cases hbad
      · cases hbad
      · cases hbad
    · have hraw := ((InheritedReference.deref_owner owner2 refHead1 y).mp hlink).2
      rcases hraw with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · cases hbad
      · rfl
      · cases hbad
      · cases hbad
  · rintro rfl
    exact ⟨refHead0, Or.inl rfl, (InheritedReference.deref_owner owner2 refHead0 item1).mpr
      ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr ⟨trivial, rfl⟩,
       Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩

def allItems : Set BinObj := {item0, item1, item2}
def allBins : Set BinObj := {bin0, bin1}

theorem allItems_finite : allItems.Finite :=
  ((Set.finite_singleton item2).insert item1).insert item0

theorem allBins_finite : allBins.Finite :=
  (Set.finite_singleton bin1).insert bin0

-- [utest->req~behavioral-integer-aggregates~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Set-reference `sum this.r.w` under `bin0` equals `weightedIndicatorSum` (`some 8`),
via `structural_set_ref_primitive_fold_eq_weightedIndicatorSum`. -/
theorem set_ref_sum_agrees_with_indicator :
    PrimitiveExpression.integer (binModel true).toEffectiveCore
      (Structural.observed (binModel true) totalSetTrace) binIntegers
      (Environment.closed bin0) 0 sumBinRefWeightExpr = some 8 ∧
    weightedIndicatorSum allItems (inheritedTargets (binModel true) totalSetTrace 0 2 bin0)
      itemWeightOpt = some 8 := by
  have owner2 : InheritedReference.Owner (binModel true).family 2 2 := .declared (by simp [binModel])
  have hHeads : (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0)
      2 bin0).Finite := by
    rw [bin0_heads_total]; exact (Set.finite_singleton _).insert _
  have hsub : inheritedTargets (binModel true) totalSetTrace 0 2 bin0 ⊆ allItems := by
    rw [bin0_targets_total]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have heq := structural_set_ref_primitive_fold_eq_weightedIndicatorSum
    totalSetTrace_admissible.2 binIntegers owner2 rfl (Environment.closed bin0) 0
    hHeads allItems_finite hsub headTargetWeightExpr itemWeightOpt
    (fun h _ y hlink => eval_headTargetWeightExpr_gen true totalSetTrace totalSetTrace_admissible.2
      rfl (fun _ => trivial) (fun x y => by simp [totalSetTrace]) hlink (Environment.closed bin0))
  have hind : weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightOpt = some 8 := by
    rw [bin0_targets_total, weightedIndicatorSum_finite allItems_finite _ _ (by
      intro t _ ht; rcases ht with rfl | rfl <;> simp [itemWeightOpt, item0, item1])]
    have hfin : allItems_finite.toFinset = {item0, item1, item2} := by
      ext x; simp [allItems, item0, item1, item2]
    rw [hfin]
    have h01 : item0 ≠ item1 := by decide
    have h02 : item0 ≠ item2 := by decide
    have h12 : item1 ≠ item2 := by decide
    simp [itemWeightOpt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  exact ⟨heq.trans hind, hind⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Unselected `none` attribute (`itemWeightPartial item2 = none`) does NOT invalidate
either `Fold.sum.eval` or `weightedIndicatorSum` for `bin0` (`{item0, item1}`). -/
theorem unselected_none_preserves_set_ref_sum :
    Aggregate.Fold.sum.eval ({refHead0, refHead1} : Set BinObj)
      (fun h => itemWeightPartial (if h = refHead0 then item0 else item1)) = some 8 ∧
    weightedIndicatorSum allItems {item0, item1} itemWeightPartial = some 8 := by
  have hH : ({refHead0, refHead1} : Set BinObj).Finite := (Set.finite_singleton _).insert _
  let tgt : BinObj → BinObj := fun h => if h = refHead0 then item0 else item1
  have hinj : Set.InjOn tgt {refHead0, refHead1} := by
    intro a ha b hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [tgt, refHead0, refHead1, item0, item1] at hab ⊢
  have himg : tgt '' {refHead0, refHead1} = {item0, item1} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl (by simp [tgt])
      · exact Or.inr (by simp [tgt, refHead0, refHead1])
    · rintro (rfl | rfl)
      · exact ⟨refHead0, Or.inl rfl, by simp [tgt]⟩
      · exact ⟨refHead1, Or.inr rfl, by simp [tgt, refHead0, refHead1]⟩
  have hsub : tgt '' {refHead0, refHead1} ⊆ allItems := by
    rw [himg]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have hEq := set_ref_fold_sum_eq_weightedIndicatorSum hH allItems_finite tgt hinj hsub itemWeightPartial
  rw [himg] at hEq
  have hInd : weightedIndicatorSum allItems {item0, item1} itemWeightPartial = some 8 := by
    rw [weightedIndicatorSum_congr_on_selected allItems {item0, item1} itemWeightPartial itemWeightOpt
      (fun t _ ht => by rcases ht with rfl | rfl <;> simp [itemWeightPartial, itemWeightOpt, item0, item1])]
    simpa [bin0_targets_total] using set_ref_sum_agrees_with_indicator.2
  exact ⟨hEq.trans hInd, hInd⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Bag-reference (`->>`) duplicate-head counterexample: two distinct heads `refHead0 ≠ refHead1`
under `bin0` both point to `item1` (weight 5), so occurrence-indexed `sum this.r.w` is `some 10`,
unweighted `weightedIndicatorSum` is `some 5` (`some 10 ≠ some 5`), and multiplicity-weighted sum
(`fiberCard = 2`) recovers `some 10`. -/
theorem bag_ref_double_counts_vs_indicator :
    PrimitiveExpression.integer (binModel false).toEffectiveCore
      (Structural.observed (binModel false) bagDupTrace) binIntegers
      (Environment.closed bin0) 0 sumBinRefWeightExpr = some 10 ∧
    weightedIndicatorSum allItems (inheritedTargets (binModel false) bagDupTrace 0 2 bin0)
      itemWeightOpt = some 5 ∧
    (some (10 : Int) ≠ some 5) ∧
    fiberCard ({refHead0, refHead1} : Set BinObj) (fun _ => item1) item1 = 2 ∧
    (∑ t ∈ allItems_finite.toFinset,
      (fiberCard ({refHead0, refHead1} : Set BinObj) (fun _ => item1) t : Int) *
        (itemWeightOpt t).getD 0) = 10 := by
  have owner2 : InheritedReference.Owner (binModel false).family 2 2 := .declared (by simp [binModel])
  have hOcc : PrimitiveExpression.integer (binModel false).toEffectiveCore
      (Structural.observed (binModel false) bagDupTrace) binIntegers
      (Environment.closed bin0) 0 sumBinRefWeightExpr = some 10 := by
    rw [sumBinRefWeightExpr, PrimitiveExpression.fold_eval]
    simp only [PrimitiveExpression.collections, PrimitiveExpression.collection,
      child_this_eval_eq_heads, lift₂, Option.bind_some, Option.map_some]
    change Aggregate.Fold.sum.eval
      (PrimitiveExpression.occurrences
        [ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0])
      (fun ix => PrimitiveExpression.integer (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) binIntegers
        ((Environment.closed bin0).push {ix.2}) 0 headTargetWeightExpr) = some 10
    rw [bin0_heads_bag]
    have hOccSet : PrimitiveExpression.occurrences ([{refHead0, refHead1}] : List (Set BinObj)) =
        {((0 : Fin 1), refHead0), ((0 : Fin 1), refHead1)} := by
      ext ⟨i, x⟩
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      simp [PrimitiveExpression.occurrences]
    rw [hOccSet]
    have hVal : ∀ h ∈ ({refHead0, refHead1} : Set BinObj),
        PrimitiveExpression.integer (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace) binIntegers
          ((Environment.closed bin0).push {h}) 0 headTargetWeightExpr = some 5 := by
      intro h hh
      rcases hh with rfl | rfl
      · have hlink : InheritedReference.deref (binModel false).family
            (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 refHead0 item1 :=
          (InheritedReference.deref_owner owner2 refHead0 item1).mpr
            ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr ⟨trivial, rfl⟩,
             Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        rw [eval_headTargetWeightExpr_gen false bagDupTrace bagDupTrace_admissible.2 rfl
          (fun _ => trivial) (fun x y => by simp [bagDupTrace]) hlink]
        simp [itemWeightOpt, item0, item1]
      · have hlink : InheritedReference.deref (binModel false).family
            (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 refHead1 item1 :=
          (InheritedReference.deref_owner owner2 refHead1 item1).mpr
            ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead1).mpr ⟨trivial, rfl⟩,
             Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        rw [eval_headTargetWeightExpr_gen false bagDupTrace bagDupTrace_admissible.2 rfl
          (fun _ => trivial) (fun x y => by simp [bagDupTrace]) hlink]
        simp [itemWeightOpt, item0, item1]
    have hFin : ({((0 : Fin 1), refHead0), ((0 : Fin 1), refHead1)} : Set (Fin 1 × BinObj)).Finite :=
      (Set.finite_singleton _).insert _
    rw [Aggregate.fold_finite .sum hFin _ (by
      intro p hp
      rcases hp with rfl | rfl
      · rw [hVal refHead0 (Or.inl rfl)]; rfl
      · rw [hVal refHead1 (Or.inr rfl)]; rfl)]
    have hFinEq : hFin.toFinset = {((0 : Fin 1), refHead0), ((0 : Fin 1), refHead1)} := by
      ext x; simp
    rw [hFinEq]
    have hne : ((0 : Fin 1), refHead0) ≠ ((0 : Fin 1), refHead1) := by decide
    simp [hne, hVal refHead0 (Or.inl rfl), hVal refHead1 (Or.inr rfl)]
  have hInd : weightedIndicatorSum allItems
      (inheritedTargets (binModel false) bagDupTrace 0 2 bin0) itemWeightOpt = some 5 := by
    rw [bin0_targets_bag, weightedIndicatorSum_finite allItems_finite _ _ (by
      intro t _ ht; rw [Set.mem_singleton_iff.mp ht]; simp [itemWeightOpt, item0, item1])]
    have hfin : allItems_finite.toFinset = {item0, item1, item2} := by
      ext x; simp [allItems, item0, item1, item2]
    rw [hfin]
    have h01 : item0 ≠ item1 := by decide
    have h12 : item1 ≠ item2 := by decide
    simp [itemWeightOpt, h01.symm, h12]
  have hFiber : fiberCard ({refHead0, refHead1} : Set BinObj) (fun _ => item1) item1 = 2 := by
    unfold fiberCard
    have hEq : {h : BinObj | h ∈ ({refHead0, refHead1} : Set BinObj) ∧ item1 = item1} =
        {refHead0, refHead1} := by ext h; simp
    rw [hEq, Set.ncard_pair (by decide : refHead0 ≠ refHead1)]
  have hMult : (∑ t ∈ allItems_finite.toFinset,
      (fiberCard ({refHead0, refHead1} : Set BinObj) (fun _ => item1) t : Int) *
        (itemWeightOpt t).getD 0) = 10 := by
    have hH : ({refHead0, refHead1} : Set BinObj).Finite := (Set.finite_singleton _).insert _
    have hsub : (fun _ : BinObj => item1) '' {refHead0, refHead1} ⊆ allItems := by
      rintro y ⟨_, _, rfl⟩; simp [allItems]
    rw [← sum_heads_eq_multiplicity_weighted hH allItems_finite (fun _ => item1) hsub
      (fun t => (itemWeightOpt t).getD 0)]
    have hHfin : hH.toFinset = {refHead0, refHead1} := by ext x; simp
    rw [hHfin]
    have hne : refHead0 ≠ refHead1 := by decide
    simp [hne, itemWeightOpt, item0, item1]
  exact ⟨hOcc, hInd, by decide, hFiber, hMult⟩

/-! ## Part 2: Functional-partition (`one`/`lone`) and shared-item counterexample -/

def totalOwner (v : BinObj) : Option BinObj :=
  if v = item0 ∨ v = item1 then some bin0
  else if v = item2 then some bin1
  else none

def partialOwner (v : BinObj) : Option BinObj :=
  if v = item0 then some bin0
  else if v = item1 then some bin1
  else none

def sharedRel (s v : BinObj) : Prop :=
  (s = bin0 ∧ (v = item0 ∨ v = item1)) ∨ (s = bin1 ∧ (v = item1 ∨ v = item2))

-- [utest->req~behavioral-integer-aggregates~1]
/-- Total (`one`) functional partition witness: `bin0 ↦ {item0, item1}` (load 8),
`bin1 ↦ {item2}` (load 7), `unusedLoad = 0`, global conservation `8 + 7 = 15`. -/
theorem functional_partition_total_one_witness :
    FunctionalPartitionTotal allBins allItems (fun s v => totalOwner v = some s) ∧
    OwnerTotal allBins allItems totalOwner ∧
    binLoad allItems_finite totalOwner itemWeightInt bin0 = 8 ∧
    binLoad allItems_finite totalOwner itemWeightInt bin1 = 7 ∧
    unusedLoad allItems_finite totalOwner itemWeightInt = 0 ∧
    (∑ s ∈ allBins_finite.toFinset, binLoad allItems_finite totalOwner itemWeightInt s) =
      ∑ v ∈ allItems_finite.toFinset, itemWeightInt v ∧
    (∑ v ∈ allItems_finite.toFinset, itemWeightInt v) = 15 := by
  have hOwnerTotal : OwnerTotal allBins allItems totalOwner := by
    constructor
    · intro v s hs
      by_cases h01 : v = item0 ∨ v = item1
      · simp only [totalOwner, ite_eq_left h01, Option.some.injEq] at hs
        subst hs
        exact ⟨Or.inl rfl, h01.elim (fun h => h ▸ Or.inl rfl) (fun h => h ▸ Or.inr (Or.inl rfl))⟩
      · by_cases h2 : v = item2
        · simp only [totalOwner, ite_eq_right h01, ite_eq_left h2, Option.some.injEq] at hs
          subst hs
          exact ⟨Or.inr rfl, h2 ▸ Or.inr (Or.inr rfl)⟩
        · simp [totalOwner, h01, h2] at hs
    · intro v hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨bin0, Or.inl rfl, by simp [totalOwner]⟩
      · exact ⟨bin0, Or.inl rfl, by simp [totalOwner]⟩
      · exact ⟨bin1, Or.inr rfl, by simp [totalOwner, item0, item1, item2]⟩
  have hPartTotal : FunctionalPartitionTotal allBins allItems (fun s v => totalOwner v = some s) :=
    ((scopedTotalPartitionEquiv allBins allItems).symm ⟨totalOwner, hOwnerTotal⟩).property.2
  have hItemsFin : allItems_finite.toFinset = {item0, item1, item2} := by
    ext x; simp [allItems]
  have h01 : item0 ≠ item1 := by decide
  have h02 : item0 ≠ item2 := by decide
  have h12 : item1 ≠ item2 := by decide
  have hb01 : bin0 ≠ bin1 := by decide
  have hL0 : binLoad allItems_finite totalOwner itemWeightInt bin0 = 8 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [totalOwner, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01.symm]
  have hL1 : binLoad allItems_finite totalOwner itemWeightInt bin1 = 7 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [totalOwner, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01]
  have hCons := binPacking_total_load_conservation allBins_finite allItems_finite hOwnerTotal itemWeightInt
  have hTot : (∑ v ∈ allItems_finite.toFinset, itemWeightInt v) = 15 := by
    rw [hItemsFin]
    simp [itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  exact ⟨hPartTotal, hOwnerTotal, hL0, hL1, hCons.1, hCons.2, hTot⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Partial (`lone`) functional partition witness with `Unused` bin (`item2 ↦ none`):
`bin0 ↦ {item0}` (load 3), `bin1 ↦ {item1}` (load 5), `assignedLoad = 8`, `unusedLoad = 7`,
`8 + 7 = 15`, and NOT a total (`one`) partition. -/
theorem functional_partition_partial_lone_witness :
    FunctionalPartitionPartial allBins allItems (fun s v => partialOwner v = some s) ∧
    ¬ FunctionalPartitionTotal allBins allItems (fun s v => partialOwner v = some s) ∧
    OwnerScoped allBins allItems partialOwner ∧
    binLoad allItems_finite partialOwner itemWeightInt bin0 = 3 ∧
    binLoad allItems_finite partialOwner itemWeightInt bin1 = 5 ∧
    assignedLoad allItems_finite partialOwner itemWeightInt = 8 ∧
    unusedLoad allItems_finite partialOwner itemWeightInt = 7 ∧
    (∑ s ∈ allBins_finite.toFinset, binLoad allItems_finite partialOwner itemWeightInt s) +
      unusedLoad allItems_finite partialOwner itemWeightInt = 15 := by
  have hScoped : OwnerScoped allBins allItems partialOwner := by
    intro v s hs
    by_cases h0 : v = item0
    · simp only [partialOwner, ite_eq_left h0, Option.some.injEq] at hs
      subst hs; exact ⟨Or.inl rfl, h0 ▸ Or.inl rfl⟩
    · by_cases h1 : v = item1
      · simp only [partialOwner, ite_eq_right h0, ite_eq_left h1, Option.some.injEq] at hs
        subst hs; exact ⟨Or.inr rfl, h1 ▸ Or.inr (Or.inl rfl)⟩
      · simp [partialOwner, h0, h1] at hs
  have hPart : FunctionalPartitionPartial allBins allItems (fun s v => partialOwner v = some s) :=
    ((scopedPartialPartitionEquiv allBins allItems).symm ⟨partialOwner, hScoped⟩).property.2
  have hNotTotal : ¬ FunctionalPartitionTotal allBins allItems (fun s v => partialOwner v = some s) := by
    intro htot
    obtain ⟨s, ⟨_, hs⟩, _⟩ := htot item2 (Or.inr (Or.inr rfl))
    simp [partialOwner, item0, item1, item2] at hs
  have hItemsFin : allItems_finite.toFinset = {item0, item1, item2} := by ext x; simp [allItems]
  have h01 : item0 ≠ item1 := by decide
  have h02 : item0 ≠ item2 := by decide
  have h12 : item1 ≠ item2 := by decide
  have hb01 : bin0 ≠ bin1 := by decide
  have hL0 : binLoad allItems_finite partialOwner itemWeightInt bin0 = 3 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [partialOwner, itemWeightInt, h01, h02, hb01.symm]
  have hL1 : binLoad allItems_finite partialOwner itemWeightInt bin1 = 5 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [partialOwner, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01]
  have hAss : assignedLoad allItems_finite partialOwner itemWeightInt = 8 := by
    unfold assignedLoad; rw [hItemsFin, Finset.sum_filter]
    simp [partialOwner, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hUn : unusedLoad allItems_finite partialOwner itemWeightInt = 7 := by
    unfold unusedLoad; rw [hItemsFin, Finset.sum_filter]
    simp [partialOwner, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hCons := binPacking_partial_load_conservation allBins_finite allItems_finite hScoped itemWeightInt
  have hTot : (∑ v ∈ allItems_finite.toFinset, itemWeightInt v) = 15 := by
    rw [hItemsFin]; simp [itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  exact ⟨hPart, hNotTotal, hScoped, hL0, hL1, hAss, hUn, hCons.2.trans hTot⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Shared-item counterexample: when `item1` (weight 5) belongs to both `bin0` and `bin1`,
`FunctionalPartitionPartial` (`lone`) fails and per-bin load sum (`20`) strictly exceeds
total item weight (`15`), breaking bin-packing conservation. -/
theorem shared_item_non_partition_counterexample :
    ¬ FunctionalPartitionPartial allBins allItems sharedRel ∧
    (∑ v ∈ allItems_finite.toFinset.filter (fun v => ∃ s ∈ allBins, sharedRel s v),
      itemWeightInt v) = 15 ∧
    (∑ s ∈ allBins_finite.toFinset,
      ∑ v ∈ allItems_finite.toFinset.filter (fun v => sharedRel s v), itemWeightInt v) = 20 ∧
    (∑ v ∈ allItems_finite.toFinset.filter (fun v => ∃ s ∈ allBins, sharedRel s v),
      itemWeightInt v) <
      ∑ s ∈ allBins_finite.toFinset,
        ∑ v ∈ allItems_finite.toFinset.filter (fun v => sharedRel s v), itemWeightInt v := by
  have hNotLone : ¬ FunctionalPartitionPartial allBins allItems sharedRel := by
    intro hlone
    have heq := hlone item1 (Or.inr (Or.inl rfl)) bin0 (Or.inl rfl) bin1 (Or.inr rfl)
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
    cases heq
  have hLt := nonPartition_shared_item_breaks_conservation allBins_finite allItems_finite
    sharedRel itemWeightInt
    (fun v hv => by rcases hv with rfl | rfl | rfl <;> simp [itemWeightInt, item0, item1, item2])
    (Or.inl rfl) (Or.inr rfl) (by decide : bin0 ≠ bin1) (Or.inr (Or.inl rfl))
    (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
    (by simp [itemWeightInt, item0, item1])
  have hItemsFin : allItems_finite.toFinset = {item0, item1, item2} := by ext x; simp [allItems]
  have hBinsFin : allBins_finite.toFinset = {bin0, bin1} := by ext x; simp [allBins]
  have h01 : item0 ≠ item1 := by decide
  have h02 : item0 ≠ item2 := by decide
  have h12 : item1 ≠ item2 := by decide
  have hb01 : bin0 ≠ bin1 := by decide
  have hAss : (∑ v ∈ allItems_finite.toFinset.filter (fun v => ∃ s ∈ allBins, sharedRel s v),
      itemWeightInt v) = 15 := by
    have hAll : allItems_finite.toFinset.filter (fun v => ∃ s ∈ allBins, sharedRel s v) =
        allItems_finite.toFinset := by
      apply Finset.filter_true_of_mem
      intro v hv
      have hvMem : v ∈ allItems := allItems_finite.mem_toFinset.mp hv
      rcases hvMem with rfl | rfl | rfl
      · exact ⟨bin0, Or.inl rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨bin0, Or.inl rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · exact ⟨bin1, Or.inr rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    rw [hAll, hItemsFin]
    simp [itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hSum : (∑ s ∈ allBins_finite.toFinset,
      ∑ v ∈ allItems_finite.toFinset.filter (fun v => sharedRel s v), itemWeightInt v) = 20 := by
    rw [hBinsFin, hItemsFin]
    simp only [Finset.sum_pair hb01, Finset.sum_filter]
    simp [sharedRel, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01, hb01.symm]
  exact ⟨hNotLone, hAss, hSum, hLt⟩

/-! ## Part 3: Optional-parent guarding boundary (`Opt ?`, PR #223 `concatRefs` false-UNSAT witness) -/

/-- Declarations: `0 = root`, `1 = Opt` (`0..1`), `2 = Item` (`1..1` mandatory),
`3 = r` (`-> Item` under `Opt`). -/
def optModel : Structural.Core 4 where
  family := {
    root := 0
    parent := fun d =>
      if d = 0 then none
      else if d = 3 then some 1
      else some 0
    reference := fun d => if d = 3 then .set 2 else .basic
    super := fun _ => none
    origin := fun d => if d = 0 then .syntheticRoot else .user
    isAbstract := fun _ => false
    name := fun _ => ""
    multiplicity := fun d =>
      if d = 1 then optional
      else if d = 2 then one
      else unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false

def optPool : Identities (Fin 4) (Fin 4) where
  root := 0
  directType x := x
  parent x := if x = 0 then none else if x = 3 then some 1 else some 0

/-- Admissible trace where `Opt` (`1`) and its child `r` (`3`) are absent, while mandatory
`Item` (`2`) is live. -/
def optAbsentTrace : Trace (Fin 4) (Fin 4) where
  identities := optPool
  live _ := {0, 2}
  deref _ _ _ _ := False

/-- Admissible trace where `Opt` (`1`) and `Item` (`2`) are both live, with empty `r`. -/
def optPresentTrace : Trace (Fin 4) (Fin 4) where
  identities := optPool
  live _ := {0, 1, 2}
  deref _ _ _ _ := False

private theorem opt_ancestry (a b : Fin 4) :
    optModel.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h; induction h with | refl => rfl | tail _ edge _ => cases edge
  · rintro rfl; exact .refl

-- [utest->req~behavioral-structural-compatibility~1]
theorem optModel_wellFormed : optModel.WellFormed := by
  constructor
  · decide
  · simp [optModel]
  · intro d p hp; fin_cases d <;> simp [optModel] at hp
  · intro d e p hd; fin_cases d <;> simp [optModel] at hd
  · decide
  · decide
  · intro d s p hs; cases hs
  · intro d s o a b hs; cases hs
  · exact ⟨fun d => if d = 0 then 0 else if d = 3 then 2 else 1, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro a b he; exact Fin.ext (congrArg DeclId.value he)
  · intro d; fin_cases d <;> simp [optModel, ValidRange, optional, one, unrestricted]
  · intro d; trivial
  · intro d; rfl

private theorem opt_head_iff (τ : Trace (Fin 4) (Fin 4)) (hid : τ.identities = optPool)
    (t : Nat) (d x : Fin 4) :
    x ∈ (τ.raw optModel.toEffectiveCore t).head d ↔ x ∈ τ.live t ∧ x = d := by
  simp [Trace.raw, hid, optPool, opt_ancestry]

private theorem opt_contains_iff (τ : Trace (Fin 4) (Fin 4)) (hid : τ.identities = optPool)
    (t : Nat) (d p x : Fin 4) :
    (τ.raw optModel.toEffectiveCore t).contains d p x ↔
      p ∈ τ.live t ∧ x ∈ τ.live t ∧ optPool.parent x = some p ∧ x = d ∧ d ≠ 0 := by
  change (p ∈ τ.live t ∧ x ∈ τ.live t ∧ τ.identities.parent x = some p) ∧
    optModel.toEffectiveCore.Ancestor (τ.identities.directType x) d ∧
    optModel.family.parent d ≠ none ↔ _
  rw [hid, opt_ancestry]
  have hpar : optModel.family.parent d ≠ none ↔ d ≠ 0 := by fin_cases d <;> simp [optModel]
  simp only [optPool, hpar, and_assoc]

private theorem opt_valid_of_live (τ : Trace (Fin 4) (Fin 4))
    (hid : τ.identities = optPool)
    (hderef : ∀ t d x y, ¬ τ.deref t d x y)
    (h0 : ∀ t, (0 : Fin 4) ∈ τ.live t)
    (h2 : ∀ t, (2 : Fin 4) ∈ τ.live t)
    (h3 : ∀ t, (3 : Fin 4) ∉ τ.live t) :
    Structural.Valid optModel τ := by
  constructor
  · constructor
    · rw [hid]; rfl
    · intro x hx; rw [hid] at hx ⊢; exact hx
    · intro x; rfl
    · rw [hid]; rfl
    · intro x hx; rw [hid] at hx ⊢; fin_cases x <;> simp [optPool] at hx ⊢
    · intro x p hp; rw [hid] at hp ⊢
      fin_cases x <;> simp [optPool] at hp <;> subst hp <;>
        exact ⟨_, by simp [optModel, optPool], .refl⟩
  · intro t; rw [hid]; exact h0 t
  · intro t x p hx hp; rw [hid] at hp
    fin_cases x
    · simp [optPool] at hp
    · simp [optPool] at hp; subst hp; exact h0 t
    · simp [optPool] at hp; subst hp; exact h0 t
    · exact (h3 t hx).elim
  · intro t
    constructor
    · constructor
      · intro d p x h
        rw [opt_contains_iff τ hid] at h
        rcases h with ⟨hp, hx, hpar, rfl, hne⟩
        refine ⟨(opt_head_iff τ hid t x x).mpr ⟨hx, rfl⟩, ?_⟩
        fin_cases x
        · exact (hne rfl).elim
        · simp [optPool] at hpar; subst hpar; exact ⟨0, rfl, (opt_head_iff τ hid t 0 0).mpr ⟨hp, rfl⟩⟩
        · simp [optPool] at hpar; subst hpar; exact ⟨0, rfl, (opt_head_iff τ hid t 0 0).mpr ⟨hp, rfl⟩⟩
        · exact (h3 t hx).elim
      · intro d x y h; exact (hderef t d x y h).elim
    · intro x
      rw [opt_head_iff τ hid, hid]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ h0 t, h⟩⟩
    · intro d hd hx
      rw [opt_head_iff τ hid, hid] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · intro d p hd x hx
      rw [opt_head_iff τ hid] at hx
      rcases hx with ⟨hxLive, rfl⟩
      fin_cases x
      · simp [optModel] at hd
      · refine ⟨0, (opt_contains_iff τ hid t 1 0 1).mpr ⟨h0 t, hxLive, rfl, rfl, by decide⟩, fun y hy => ?_⟩
        have hpar := ((opt_contains_iff τ hid t 1 y 1).mp hy).2.2.1
        simpa [optPool] using hpar.symm
      · refine ⟨0, (opt_contains_iff τ hid t 2 0 2).mpr ⟨h0 t, hxLive, rfl, rfl, by decide⟩, fun y hy => ?_⟩
        have hpar := ((opt_contains_iff τ hid t 2 y 2).mp hy).2.2.1
        simpa [optPool] using hpar.symm
      · exact (h3 t hxLive).elim
    · intro d c hd x hx
      rw [opt_head_iff τ hid] at hx
      fin_cases d
      · simp [optModel, MCS.ReferenceTo.target] at hd
      · simp [optModel, MCS.ReferenceTo.target] at hd
      · simp [optModel, MCS.ReferenceTo.target] at hd
      · have hx3 : x = 3 := hx.2
        subst hx3
        exact (h3 t hx.1).elim
    · intro d e x y z hy; exact (hderef t d x y hy).elim
    · intro d o ho _ _ y x _ _ hxy
      exact (hderef t o x y ((InheritedReference.deref_owner ho x y).mp hxy).2).elim
    · intro d c hc p hp
      rw [opt_head_iff τ hid] at hp
      rcases hp with ⟨hpLive, rfl⟩
      fin_cases d
      · simp [optModel] at hc
      · simp only [optModel] at hc ⊢
        have hp0 : p = 0 := Option.some.inj hc.symm
        subst hp0
        constructor
        · exact ⟨{ toFun := Fin.elim0, inj' := fun i => Fin.elim0 i }⟩
        · refine ⟨{ toFun := fun _ => ⟨0, Nat.zero_lt_one⟩, inj' := fun a b _ => ?_ }⟩
          apply Subtype.ext
          have ha := ((opt_contains_iff τ hid t 1 0 a.val).mp a.property).2.2.2.1
          have hb := ((opt_contains_iff τ hid t 1 0 b.val).mp b.property).2.2.2.1
          exact ha.trans hb.symm
      · simp only [optModel] at hc ⊢
        have hp0 : p = 0 := Option.some.inj hc.symm
        subst hp0
        have hmem2 : (τ.raw optModel.toEffectiveCore t).contains 2 0 2 :=
          (opt_contains_iff τ hid t 2 0 2).mpr ⟨h0 t, h2 t, rfl, rfl, by decide⟩
        constructor
        · refine ⟨{ toFun := fun _ => ⟨2, hmem2⟩, inj' := fun i j _ => ?_ }⟩
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          exact Fin.ext (by omega)
        · refine ⟨{ toFun := fun _ => ⟨0, Nat.zero_lt_one⟩, inj' := fun a b _ => ?_ }⟩
          apply Subtype.ext
          have ha := ((opt_contains_iff τ hid t 2 0 a.val).mp a.property).2.2.2.1
          have hb := ((opt_contains_iff τ hid t 2 0 b.val).mp b.property).2.2.2.1
          exact ha.trans hb.symm
      · exact unrestricted_range _
    · intro _ _ _; exact unrestricted_range _
    · intro d e x hd he
      rw [opt_head_iff τ hid] at hd he
      exact Or.inl ((opt_ancestry d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      have r0 : (τ.raw optModel.toEffectiveCore t).Reaches 0 := by
        change Relation.ReflTransGen _ τ.identities.root 0
        rw [hid]; exact .refl
      fin_cases x
      · exact r0
      · exact r0.tail ⟨1, (opt_contains_iff τ hid t 1 0 1).mpr ⟨h0 t, hx, rfl, rfl, by decide⟩⟩
      · exact r0.tail ⟨2, (opt_contains_iff τ hid t 2 0 2).mpr ⟨h0 t, hx, rfl, rfl, by decide⟩⟩
      · exact (h3 t hx).elim

-- [utest->req~behavioral-structural-compatibility~1]
theorem optAbsentTrace_admissible : Structural.Admissible optModel optAbsentTrace :=
  ⟨optModel_wellFormed, opt_valid_of_live optAbsentTrace rfl (fun _ _ _ _ h => h)
    (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
    (fun _ h => by rcases h with h | h <;> cases h)⟩

theorem optPresentTrace_admissible : Structural.Admissible optModel optPresentTrace :=
  ⟨optModel_wellFormed, opt_valid_of_live optPresentTrace rfl (fun _ _ _ _ h => h)
    (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inr rfl))
    (fun _ h => by rcases h with h | h | h <;> cases h)⟩

/-- Constraint body asserting `¬ member(Item)` (unconditionally excluding `Item`). -/
def notMemberItemBody : Formula (SetAtom (Fin 4)) (SetExpr (Fin 4)) 0 :=
  .not (.atom (.inhabited (.extent 2)))

def optObs (τ : Trace (Fin 4) (Fin 4)) :
    PartialObservation (SetAtom (Fin 4)) (SetExpr (Fin 4)) (Fin 4) :=
  PartialObservation.ofTotal (Observation.sets optModel.toEffectiveCore (Structural.observed optModel τ))

def guardedOptModel : Properties.Model (Fin 4) (SetAtom (Fin 4)) (SetExpr (Fin 4)) (Fin 4) :=
  Properties.Model.structural optModel optObs {Properties.Constraint.nested optModel 1 notMemberItemBody}

def unguardedOptModel : Properties.Model (Fin 4) (SetAtom (Fin 4)) (SetExpr (Fin 4)) (Fin 4) :=
  Properties.Model.structural optModel optObs {Properties.Constraint.root notMemberItemBody}

-- [utest->req~behavioral-properties~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- Optional-parent guarding boundary witness (PR #223 `concatRefs`):
1. Under `optAbsentTrace`, `Opt` is absent (`head 1 = ∅`) and `r` has empty live domain (`heads = ∅`).
2. `guardedOptModel` (`Constraint.nested optModel 1 notMemberItemBody`) is SAT (`Possible ∅`),
   while `optPresentTrace` fails `Constraint.nested`.
3. `unguardedOptModel` (dropping the `Opt ∈ live` guard and asserting `¬ member` at root)
   turns the satisfiable model into FALSE UNSAT (`¬ unguardedOptModel.Possible ∅`)! -/
theorem optional_parent_guarded_sat_unguarded_false_unsat :
    (∀ t, (optAbsentTrace.raw optModel.toEffectiveCore t).head 1 = ∅) ∧
    ReferenceObservation.heads (optAbsentTrace.raw optModel.toEffectiveCore 0) 3 1 = ∅ ∧
    guardedOptModel.Possible ∅ ∧
    ¬ (Properties.Constraint.nested optModel 1 notMemberItemBody).Holds
        optPresentTrace (optObs optPresentTrace) ∧
    ¬ unguardedOptModel.Possible ∅ := by
  have hAbsent : ∀ t, (optAbsentTrace.raw optModel.toEffectiveCore t).head 1 = ∅ := by
    intro t; ext x
    rw [opt_head_iff optAbsentTrace rfl]
    simp only [optAbsentTrace, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) h <;> cases h
  have hHeadsEmpty :
      ReferenceObservation.heads (optAbsentTrace.raw optModel.toEffectiveCore 0) 3 1 = ∅ :=
    ReferenceObservation.absent_parent_heads (m := optModel.toEffectiveCore) optAbsentTrace 0 3 1
      (by intro h; rcases h with h | h <;> cases h)
  have hGlobalFails : ∀ τ ∈ {τ | optModel.WellFormed ∧ Structural.Valid optModel τ},
      ¬ (Properties.Constraint.root notMemberItemBody).Holds τ (optObs τ) := by
    intro τ ⟨_, hvalid⟩ hholds
    have hrootLive : τ.identities.root ∈ (τ.raw optModel.toEffectiveCore 0).head 0 :=
      ((hvalid.states 0).root_head _).mpr rfl
    have hmult := (hvalid.states 0).multiplicities 2 0 rfl τ.identities.root hrootLive
    obtain ⟨emb⟩ := hmult.1
    let itemInst := emb ⟨0, Nat.zero_lt_one⟩
    have hItemHead : itemInst.val ∈ (τ.raw optModel.toEffectiveCore 0).head 2 :=
      ((hvalid.states 0).typed.1 2 τ.identities.root itemInst.val itemInst.property).1
    have hat0 := (Properties.Constraint.root_holds notMemberItemBody τ (optObs τ)
      hvalid.root_live).mp hholds 0
    simp only [optObs, Formula.total_agrees] at hat0
    exact hat0 ⟨itemInst.val, hItemHead⟩
  have ⟨hSat, hUnsat⟩ := optional_parent_guarded_sat_vs_unguarded_unsat optModel 1 notMemberItemBody
    {τ | optModel.WellFormed ∧ Structural.Valid optModel τ} optObs
    optAbsentTrace optAbsentTrace_admissible hAbsent hGlobalFails
  have hPresentFails :
      ¬ (Properties.Constraint.nested optModel 1 notMemberItemBody).Holds
          optPresentTrace (optObs optPresentTrace) := by
    intro hholds
    have hoptHead : (1 : Fin 4) ∈ (optPresentTrace.raw optModel.toEffectiveCore 0).head 1 :=
      (opt_head_iff optPresentTrace rfl 0 1 1).mpr ⟨Or.inr (Or.inl rfl), rfl⟩
    have hsat := (Properties.Constraint.nested_holds optModel 1 notMemberItemBody
      optPresentTrace (optObs optPresentTrace)).mp hholds 0 1 hoptHead
    simp only [optObs, Formula.total_agrees] at hsat
    have hitemHead : (2 : Fin 4) ∈ (optPresentTrace.raw optModel.toEffectiveCore 0).head 2 :=
      (opt_head_iff optPresentTrace rfl 0 2 2).mpr ⟨Or.inr (Or.inr rfl), rfl⟩
    exact hsat ⟨2, hitemHead⟩
  exact ⟨hAbsent, hHeadsEmpty, hSat, hPresentFails, hUnsat⟩

end Clafer.Behavioral.SetSumPartitionExamples
