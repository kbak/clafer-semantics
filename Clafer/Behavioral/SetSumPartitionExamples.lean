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
   invalidate the fold, selected-target `none` yields `none`, negative weights
   conserve signed sums (`-3 + 5 = 2`, `2 + (-7) = -5`), `one` total partition on
   `totalSetTrace` (`8 + 7 = 15`) and `lone` partial partition on `partialSetTrace`
   with `Unused` bin (`3 + 5 = 8`, `8 + 7 = 15`), tied directly to `inheritedTargets`
   and `Formula.denote`.
2. `binModel false` (`r ->> Item`): bag-reference duplicate-head counterexample
   where occurrence-indexed `sum this.r.w = some 10` strictly exceeds the unweighted
   target-indicator sum `some 5`, while multiplicity weighting (`2 * 5 = 10`, via
   `targetOf`) agrees, and `Structural.Keys` rejects the same trace under `binModel true`.
3. `sharedSetTrace` (`Structural.Admissible (binModel true)`): shared-item
   non-partition counterexample where `bin0` and `bin1` each satisfy `.referenceSet`
   `Structural.Keys` yet share `item1`, violating `lone` (`Formula.denote`) and
   breaking global bin-packing load conservation (`20 > 15`).
4. `optModel` (`Opt 0..1`, mandatory `Item 1..1`, `r -> Item` under `Opt`):
   guarded `Constraint.nested` is satisfiable with `Opt` absent (and `r` empty),
   whereas unguarded root-level `¬ member` produces false UNSAT across all valid traces.
-/

@[expose] public section
namespace Clafer.Behavioral.SetSumPartitionExamples
open SetSumPartition Semantics Constraints DPGraph.Predicates
open scoped BigOperators Classical

/-! ## Part 1: Set-reference vs. bag-reference bin-packing model (`Fin 13 ⊕ Int`) -/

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

abbrev BinObj := Fin 13 ⊕ Int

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
def refHead3 : BinObj := .inl 12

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
      else if i = 11 ∨ i = 12 then some bin1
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

/-- Partial attribute where selected `item1` is `none`. -/
def itemWeightMissingSelected (x : BinObj) : Option Int :=
  if x = item0 then some 3 else if x = item2 then some 7 else none

/-- Signed integer weights with negative values (`item0 ↦ -3`, `item1 ↦ 5`, `item2 ↦ -7`). -/
def itemWeightSignedInt (x : BinObj) : Int :=
  if x = item0 then -3 else if x = item1 then 5 else if x = item2 then -7 else 0

def itemWeightSignedOpt (x : BinObj) : Option Int :=
  if x = item0 then some (-3) else if x = item1 then some 5 else if x = item2 then some (-7) else none

/-- Total set-ref partition trace: `refHead3` absent; `bin0 ↦ {item0, item1}`, `bin1 ↦ {item2}`. -/
def totalSetTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := {x | x ≠ refHead3}
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item0) ∨ (x = refHead1 ∧ y = item1) ∨
              (x = refHead2 ∧ y = item2))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Partial (`lone`) set-ref partition trace: `refHead1` and `refHead3` absent; `bin0 ↦ {item0}`,
`bin1 ↦ {item1}`, `item2` unassigned (`Unused` bin). -/
def partialSetTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := {x | x ≠ refHead1 ∧ x ≠ refHead3}
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item0) ∨ (x = refHead2 ∧ y = item1))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Shared-item set-ref trace: `bin0` has `refHead0 ↦ item0`, `refHead1 ↦ item1` and `bin1`
has `refHead2 ↦ item1`, `refHead3 ↦ item2`. Each bin's fiber is injective (`Structural.Keys`
for `.referenceSet` holds), yet `item1` is shared across `bin0` and `bin1`. -/
def sharedSetTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := Set.univ
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item0) ∨ (x = refHead1 ∧ y = item1) ∨
              (x = refHead2 ∧ y = item1) ∨ (x = refHead3 ∧ y = item2))) ∨
    (d = 4 ∧ weightDeref x y)

/-- Bag-ref duplicate-head trace: `refHead0 ≠ refHead1` under `bin0` BOTH target `item1` (weight 5),
while `refHead2` under `bin1` targets `item2` (`refHead3` absent). -/
def bagDupTrace : Trace (Fin 6) BinObj where
  identities := binPool
  live _ := {x | x ≠ refHead3}
  deref _ d x y :=
    (d = 2 ∧ ((x = refHead0 ∧ y = item1) ∨ (x = refHead1 ∧ y = item1) ∨
              (x = refHead2 ∧ y = item2))) ∨
    (d = 4 ∧ weightDeref x y)

theorem binOwner2 (isSet : Bool) : InheritedReference.Owner (binModel isSet).family 2 2 :=
  .declared (by cases isSet <;> simp [binModel])

def binObs (τ : Trace (Fin 6) BinObj) :
    Observation (SetAtom (Fin 6)) (SetExpr (Fin 6)) BinObj :=
  Observation.sets (binModel true).toEffectiveCore (Structural.observed (binModel true) τ)

/-- Resolved formula `all v : Item | one s : Bin | v in s.r.dref`. -/
def allItemOneBinFormula : Formula (SetAtom (Fin 6)) (SetExpr (Fin 6)) 0 :=
  .quant .all (.extent 3)
    (.quant .one (.extent 1)
      (.atom (.subset (.var 1) (.step (.deref 2) (.step (.child 2) (.var 0))))))

/-- Resolved formula `all v : Item | lone s : Bin | v in s.r.dref`. -/
def allItemLoneBinFormula : Formula (SetAtom (Fin 6)) (SetExpr (Fin 6)) 0 :=
  .quant .all (.extent 3)
    (.quant .lone (.extent 1)
      (.atom (.subset (.var 1) (.step (.deref 2) (.step (.child 2) (.var 0))))))

/-- Resolved `PrimitiveExpression` for `h.dref.w` on a captured `r`-head `var 0`. -/
def headTargetWeightExpr : IntegerExpr (Fin 6) 1 :=
  .coerce (.set (.step (.deref 4) (.step (.child 4) (.step (.deref 2) (.var 0)))))

/-- Head-indexed fold `sum h : this.r | h.dref.w` (folding over `r`-heads,
matching direct primitive bag/set references `sum this.r` where each `r`-head
contributes a weight; for set references `->`, this also agrees with chained
`sum this.r.w`). -/
def sumBinRefWeightExpr : IntegerExpr (Fin 6) 0 :=
  .fold .sum (.cons (.set (.step (.child 2) .this)) .nil) headTargetWeightExpr

/-- Chained Clafer `sum this.r.w` (`SUM(this.r.dref.w)`), stripping only the
outermost `.dref` and folding over `w`-heads reached through the deduplicated
relational image `this.r.dref`. -/
def sumChainedRefWeightExpr : IntegerExpr (Fin 6) 0 :=
  .fold .sum
    (.cons (.set (.step (.child 4) (.step (.deref 2) (.step (.child 2) .this)))) .nil)
    (.coerce (.set (.step (.deref 4) (.var 0))))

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
    · exact rb1.tail ⟨2, step bin1 refHead3 2 hbin1 hx rfl rfl (by decide)⟩
  | inr z =>
    exact r0.tail ⟨5, step binRoot (.inr z) 5 hroot hx rfl rfl (by decide)⟩

private theorem bin_directType_cases (x : BinObj) :
    (binPool.directType x = 0 ↔ x = binRoot) ∧
    (binPool.directType x = 1 ↔ x = bin0 ∨ x = bin1) ∧
    (binPool.directType x = 2 ↔ x = refHead0 ∨ x = refHead1 ∨ x = refHead2 ∨ x = refHead3) ∧
    (binPool.directType x = 3 ↔ x = item0 ∨ x = item1 ∨ x = item2) ∧
    (binPool.directType x = 4 ↔ x = wHead0 ∨ x = wHead1 ∨ x = wHead2) ∧
    (binPool.directType x = 5 ↔ ∃ z : Int, x = .inr z) := by
  cases x with
  | inl i =>
    fin_cases i <;>
      simp [binPool, binRoot, bin0, bin1, item0, item1, item2, wHead0, wHead1, wHead2,
        refHead0, refHead1, refHead2, refHead3]
  | inr z =>
    simp [binPool, binRoot, bin0, bin1, item0, item1, item2, wHead0, wHead1, wHead2,
      refHead0, refHead1, refHead2, refHead3]

private theorem bin_core_live_parent (τ : Trace (Fin 6) BinObj) (t : Nat)
    (hcore : ∀ x, binPool.directType x ≠ 2 → x ∈ τ.live t) :
    ∀ x p, x ∈ τ.live t → binPool.parent x = some p → p ∈ τ.live t := by
  intro x p _ hp
  apply hcore p
  cases x with
  | inl i =>
    fin_cases i <;> simp [binPool, binRoot, bin0, bin1, item0, item1, item2] at hp <;>
      subst hp <;> simp [binPool, binRoot, bin0, bin1, item0, item1, item2]
  | inr z =>
    simp [binPool] at hp
    subst hp
    simp [binPool, binRoot]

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
    · refine ⟨bin1, (bin_raw_contains_iff isSet τ hid t d bin1 refHead3).mpr
        ⟨hpl _ _ hx.1 rfl, hx.1, rfl, hx.2, hne⟩, fun y hy => ?_⟩
      exact (Option.some.inj ((bin_raw_contains_iff isSet τ hid t d y refHead3).mp hy).2.2.1).symm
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

private theorem totalSetTrace_core_live (t : Nat) :
    ∀ x, binPool.directType x ≠ 2 → x ∈ totalSetTrace.live t := by
  intro x hx hEq; subst hEq; exact hx rfl

private theorem partialSetTrace_core_live (t : Nat) :
    ∀ x, binPool.directType x ≠ 2 → x ∈ partialSetTrace.live t := by
  intro x hx
  exact ⟨fun h => by subst h; exact hx rfl, fun h => by subst h; exact hx rfl⟩

private theorem sharedSetTrace_core_live (t : Nat) :
    ∀ x, binPool.directType x ≠ 2 → x ∈ sharedSetTrace.live t :=
  fun _ _ => trivial

private theorem bagDupTrace_core_live (t : Nat) :
    ∀ x, binPool.directType x ≠ 2 → x ∈ bagDupTrace.live t := by
  intro x hx hEq; subst hEq; exact hx rfl

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-reference-atoms~1]
theorem totalSetTrace_admissible : Structural.Admissible (binModel true) totalSetTrace := by
  refine ⟨binModel_wellFormed true, ?_⟩
  constructor
  · exact binPool_identitiesValid true totalSetTrace rfl
  · intro t; exact totalSetTrace_core_live t binRoot (by simp [binPool, binRoot])
  · intro t; exact bin_core_live_parent totalSetTrace t (totalSetTrace_core_live t)
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains true totalSetTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true totalSetTrace rfl t 2 _).mpr
                ⟨by simp [totalSetTrace, refHead0, refHead1, refHead2, refHead3], rfl⟩,
              3, rfl, (bin_raw_head_iff true totalSetTrace rfl t 3 _).mpr
                ⟨totalSetTrace_core_live t _ (by simp [binPool, item0, item1, item2]), rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true totalSetTrace rfl t 4 _).mpr
                ⟨totalSetTrace_core_live t _ (by simp [binPool, wHead0, wHead1, wHead2]), rfl⟩,
              5, rfl, (bin_raw_head_iff true totalSetTrace rfl t 5 _).mpr
                ⟨totalSetTrace_core_live t _ (by simp [binPool]), rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff true totalSetTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2,
        fun h => ⟨by subst h; exact totalSetTrace_core_live t binRoot (by simp [binPool, binRoot]),
          (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff true totalSetTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid true totalSetTrace rfl t
        (bin_core_live_parent totalSetTrace t (totalSetTrace_core_live t))
    · intro d c hd x hx
      rw [bin_raw_head_iff true totalSetTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl | rfl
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
        · exact (hx.1 rfl).elim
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
      exact bin_reaches_common true totalSetTrace rfl t
        (totalSetTrace_core_live t binRoot (by simp [binPool, binRoot]))
        (totalSetTrace_core_live t bin0 (by simp [binPool, bin0]))
        (totalSetTrace_core_live t bin1 (by simp [binPool, bin1]))
        (totalSetTrace_core_live t item0 (by simp [binPool, item0]))
        (totalSetTrace_core_live t item1 (by simp [binPool, item1]))
        (totalSetTrace_core_live t item2 (by simp [binPool, item2])) x hx

-- [utest->req~behavioral-structural-compatibility~1]
theorem partialSetTrace_admissible : Structural.Admissible (binModel true) partialSetTrace := by
  refine ⟨binModel_wellFormed true, ?_⟩
  constructor
  · exact binPool_identitiesValid true partialSetTrace rfl
  · intro t; exact partialSetTrace_core_live t binRoot (by simp [binPool, binRoot])
  · intro t; exact bin_core_live_parent partialSetTrace t (partialSetTrace_core_live t)
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains true partialSetTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true partialSetTrace rfl t 2 _).mpr
                ⟨by simp [partialSetTrace, refHead0, refHead1, refHead2, refHead3], rfl⟩,
              3, rfl, (bin_raw_head_iff true partialSetTrace rfl t 3 _).mpr
                ⟨partialSetTrace_core_live t _ (by simp [binPool, item0, item1]), rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true partialSetTrace rfl t 4 _).mpr
                ⟨partialSetTrace_core_live t _ (by simp [binPool, wHead0, wHead1, wHead2]), rfl⟩,
              5, rfl, (bin_raw_head_iff true partialSetTrace rfl t 5 _).mpr
                ⟨partialSetTrace_core_live t _ (by simp [binPool]), rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff true partialSetTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2,
        fun h => ⟨by subst h; exact partialSetTrace_core_live t binRoot (by simp [binPool, binRoot]),
          (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff true partialSetTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid true partialSetTrace rfl t
        (bin_core_live_parent partialSetTrace t (partialSetTrace_core_live t))
    · intro d c hd x hx
      rw [bin_raw_head_iff true partialSetTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl | rfl
        · refine ⟨item0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
        · exact (hx.1.1 rfl).elim
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
        · exact (hx.1.2 rfl).elim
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
        (partialSetTrace_core_live t binRoot (by simp [binPool, binRoot]))
        (partialSetTrace_core_live t bin0 (by simp [binPool, bin0]))
        (partialSetTrace_core_live t bin1 (by simp [binPool, bin1]))
        (partialSetTrace_core_live t item0 (by simp [binPool, item0]))
        (partialSetTrace_core_live t item1 (by simp [binPool, item1]))
        (partialSetTrace_core_live t item2 (by simp [binPool, item2])) x hx

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- `sharedSetTrace` is `Structural.Admissible` under `binModel true`: `Structural.Keys`
for `.referenceSet` checks target uniqueness per parent bin fiber, so distinct heads
under `bin0` (`refHead1 ↦ item1`) and `bin1` (`refHead2 ↦ item1`) are structurally valid. -/
theorem sharedSetTrace_admissible : Structural.Admissible (binModel true) sharedSetTrace := by
  refine ⟨binModel_wellFormed true, ?_⟩
  constructor
  · exact binPool_identitiesValid true sharedSetTrace rfl
  · intro _; trivial
  · intro _ _ _ _ _; trivial
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains true sharedSetTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true sharedSetTrace rfl t 2 _).mpr ⟨trivial, rfl⟩,
              3, rfl, (bin_raw_head_iff true sharedSetTrace rfl t 3 _).mpr ⟨trivial, rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff true sharedSetTrace rfl t 4 _).mpr ⟨trivial, rfl⟩,
              5, rfl, (bin_raw_head_iff true sharedSetTrace rfl t 5 _).mpr ⟨trivial, rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff true sharedSetTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2,
        fun h => ⟨trivial, (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff true sharedSetTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid true sharedSetTrace rfl t (fun _ _ _ _ => trivial)
    · intro d c hd x hx
      rw [bin_raw_head_iff true sharedSetTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl | rfl
        · refine ⟨item0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
          · cases hbad
          · cases hbad
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
          · cases hbad
        · refine ⟨item1, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
        · refine ⟨item2, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, fun y hy => ?_⟩
          rcases hy with ⟨_, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl⟩⟩ | ⟨hbad, _⟩
          · cases hbad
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
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
      · rcases hy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> cases h1
      · rcases hy4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hz4 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | rfl | cases h1
    · intro d o ho _ p y x z hx hxy hz hzy
      have hdo := bin_owner_eq true ho
      subst hdo
      have hpx := ((bin_raw_contains_iff true sharedSetTrace rfl t d p x).mp hx).2.2.1
      have hpz := ((bin_raw_contains_iff true sharedSetTrace rfl t d p z).mp hz).2.2.1
      have hraw1 := ((InheritedReference.deref_owner ho x y).mp hxy).2
      have hraw2 := ((InheritedReference.deref_owner ho z y).mp hzy).2
      rcases hraw1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rcases hraw2 with ⟨_, h2⟩ | ⟨hbad, _⟩
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
            first
            | rfl
            | (cases he; done)
            | (have h := hpx.trans hpz.symm; simp [binPool, refHead1, refHead2, bin0, bin1] at h)
        · cases hbad
      · rcases hraw2 with ⟨hbad, _⟩ | ⟨_, h2⟩
        · cases hbad
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> first | rfl | cases he
    · intro _ _ _ _ _; exact unrestricted_range _
    · intro _ _ _; exact unrestricted_range _
    · intro d e x hd he
      rw [bin_raw_head_iff true sharedSetTrace rfl] at hd he
      exact Or.inl ((bin_ancestry true d e).mpr (hd.2.symm.trans he.2))
    · intro x hx
      exact bin_reaches_common true sharedSetTrace rfl t trivial trivial trivial trivial trivial trivial x hx

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-reference-atoms~1]
theorem bagDupTrace_admissible : Structural.Admissible (binModel false) bagDupTrace := by
  refine ⟨binModel_wellFormed false, ?_⟩
  constructor
  · exact binPool_identitiesValid false bagDupTrace rfl
  · intro t; exact bagDupTrace_core_live t binRoot (by simp [binPool, binRoot])
  · intro t; exact bin_core_live_parent bagDupTrace t (bagDupTrace_core_live t)
  · intro t
    constructor
    · constructor
      · exact bin_typed_contains false bagDupTrace rfl t
      · intro d x y h
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h4⟩
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff false bagDupTrace rfl t 2 _).mpr
                ⟨by simp [bagDupTrace, refHead0, refHead1, refHead2, refHead3], rfl⟩,
              3, rfl, (bin_raw_head_iff false bagDupTrace rfl t 3 _).mpr
                ⟨bagDupTrace_core_live t _ (by simp [binPool, item1, item2]), rfl⟩⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨(bin_raw_head_iff false bagDupTrace rfl t 4 _).mpr
                ⟨bagDupTrace_core_live t _ (by simp [binPool, wHead0, wHead1, wHead2]), rfl⟩,
              5, rfl, (bin_raw_head_iff false bagDupTrace rfl t 5 _).mpr
                ⟨bagDupTrace_core_live t _ (by simp [binPool]), rfl⟩⟩
    · intro x
      rw [bin_raw_head_iff false bagDupTrace rfl]
      exact ⟨fun h => (bin_directType_cases x).1.mp h.2,
        fun h => ⟨by subst h; exact bagDupTrace_core_live t binRoot (by simp [binPool, binRoot]),
          (bin_directType_cases x).1.mpr h⟩⟩
    · intro d hd hx
      rw [bin_raw_head_iff false bagDupTrace rfl] at hx
      exact hd hx.2.symm
    · intro d s hs; cases hs
    · intro d hd; cases hd
    · exact bin_parents_valid false bagDupTrace rfl t
        (bin_core_live_parent bagDupTrace t (bagDupTrace_core_live t))
    · intro d c hd x hx
      rw [bin_raw_head_iff false bagDupTrace rfl] at hx
      fin_cases d
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · simp [binModel, MCS.ReferenceTo.target] at hd
      · have hxs := (bin_directType_cases x).2.2.1.mp hx.2
        rcases hxs with rfl | rfl | rfl | rfl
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
        · exact (hx.1 rfl).elim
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
      exact bin_reaches_common false bagDupTrace rfl t
        (bagDupTrace_core_live t binRoot (by simp [binPool, binRoot]))
        (bagDupTrace_core_live t bin0 (by simp [binPool, bin0]))
        (bagDupTrace_core_live t bin1 (by simp [binPool, bin1]))
        (bagDupTrace_core_live t item0 (by simp [binPool, item0]))
        (bagDupTrace_core_live t item1 (by simp [binPool, item1]))
        (bagDupTrace_core_live t item2 (by simp [binPool, item2])) x hx

-- [utest->req~behavioral-reference-atoms~1]
/-- `Structural.Keys` rejects `bagDupTrace` under the set-reference model `binModel true`. -/
theorem setModel_rejects_bagDupTrace : ¬ Structural.Valid (binModel true) bagDupTrace := by
  intro hvalid
  have hc0 : (bagDupTrace.raw (binModel true).toEffectiveCore 0).contains 2 bin0 refHead0 :=
    (bin_raw_contains_iff true bagDupTrace rfl 0 2 bin0 refHead0).mpr
      ⟨by simp [bagDupTrace, bin0, refHead3], by simp [bagDupTrace, refHead0, refHead3],
       rfl, rfl, by decide⟩
  have hc1 : (bagDupTrace.raw (binModel true).toEffectiveCore 0).contains 2 bin0 refHead1 :=
    (bin_raw_contains_iff true bagDupTrace rfl 0 2 bin0 refHead1).mpr
      ⟨by simp [bagDupTrace, bin0, refHead3], by simp [bagDupTrace, refHead1, refHead3],
       rfl, rfl, by decide⟩
  have hd0 : InheritedReference.deref (binModel true).family
      (bagDupTrace.raw (binModel true).toEffectiveCore 0) 2 refHead0 item1 :=
    (InheritedReference.deref_owner (binOwner2 true) refHead0 item1).mpr
      ⟨(bin_raw_head_iff true bagDupTrace rfl 0 2 refHead0).mpr
        ⟨by simp [bagDupTrace, refHead0, refHead3], rfl⟩,
       Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hd1 : InheritedReference.deref (binModel true).family
      (bagDupTrace.raw (binModel true).toEffectiveCore 0) 2 refHead1 item1 :=
    (InheritedReference.deref_owner (binOwner2 true) refHead1 item1).mpr
      ⟨(bin_raw_head_iff true bagDupTrace rfl 0 2 refHead1).mpr
        ⟨by simp [bagDupTrace, refHead1, refHead3], rfl⟩,
       Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  have heq := (hvalid.states 0).keys 2 2 (binOwner2 true) rfl bin0 item1 refHead0 refHead1
    hc0 hd0 hc1 hd1
  cases heq

private theorem bin0_heads_total :
    ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0 =
      {refHead0, refHead1} := by
  ext x
  simp only [ReferenceObservation.heads, Set.mem_ofPred_eq,
    bin_raw_contains_iff true totalSetTrace rfl, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | inl i => fin_cases i <;> simp [totalSetTrace, binPool, bin0, bin1, refHead0, refHead1, refHead3]
  | inr z => simp [binPool, refHead0, refHead1]

private theorem bin0_heads_bag :
    ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0 =
      {refHead0, refHead1} := by
  ext x
  simp only [ReferenceObservation.heads, Set.mem_ofPred_eq,
    bin_raw_contains_iff false bagDupTrace rfl, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | inl i => fin_cases i <;> simp [bagDupTrace, binPool, bin0, bin1, refHead0, refHead1, refHead3]
  | inr z => simp [binPool, refHead0, refHead1]

private theorem eval_headTargetWeightExpr_gen (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hvalid : Structural.Valid (binModel isSet) τ) (hid : τ.identities = binPool)
    (hliveCore : ∀ x, binPool.directType x ≠ 2 → x ∈ τ.live 0)
    (hw : ∀ x y, τ.deref 0 4 x y ↔ weightDeref x y)
    {h y : BinObj}
    (hlink : InheritedReference.deref (binModel isSet).family
      (τ.raw (binModel isSet).toEffectiveCore 0) 2 h y)
    (ρ : Environment BinObj 0) :
    PrimitiveExpression.integer (binModel isSet).toEffectiveCore (Structural.observed (binModel isSet) τ)
      binIntegers (ρ.push {h}) 0 headTargetWeightExpr = itemWeightOpt y := by
  have owner4 : InheritedReference.Owner (binModel isSet).family 4 4 :=
    .declared (by simp [binModel])
  have hi0 : (Sum.inl 3 : BinObj) ∈ τ.live 0 := hliveCore item0 (by simp [binPool, item0])
  have hi1 : (Sum.inl 4 : BinObj) ∈ τ.live 0 := hliveCore item1 (by simp [binPool, item1])
  have hi2 : (Sum.inl 5 : BinObj) ∈ τ.live 0 := hliveCore item2 (by simp [binPool, item2])
  have hw0 : (Sum.inl 6 : BinObj) ∈ τ.live 0 := hliveCore wHead0 (by simp [binPool, wHead0])
  have hw1 : (Sum.inl 7 : BinObj) ∈ τ.live 0 := hliveCore wHead1 (by simp [binPool, wHead1])
  have hw2 : (Sum.inl 8 : BinObj) ∈ τ.live 0 := hliveCore wHead2 (by simp [binPool, wHead2])
  have htargetHead : y ∈ (τ.raw (binModel isSet).toEffectiveCore 0).head 3 :=
    hvalid.target_typed (binOwner2 isSet) (by cases isSet <;> rfl) hlink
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
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead0, hi0, hw0]
        | inr z => simp [binPool, item0, wHead0])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead0 ∈ τ.live 0 ∧ binPool.directType wHead0 = 4) ∧ τ.deref 0 4 wHead0 v ↔ _
        rw [hw]
        simp [weightDeref, hw0, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0]
  · rw [hSetEq wHead1 5 (fun u => by
        rw [bin_raw_contains_iff isSet τ hid]
        cases u with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead1, hi1, hw1]
        | inr z => simp [binPool, item1, wHead1])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead1 ∈ τ.live 0 ∧ binPool.directType wHead1 = 4) ∧ τ.deref 0 4 wHead1 v ↔ _
        rw [hw]
        simp [weightDeref, hw1, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0, item1]
  · rw [hSetEq wHead2 7 (fun u => by
        rw [bin_raw_contains_iff isSet τ hid]
        cases u with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead2, hi2, hw2]
        | inr z => simp [binPool, item2, wHead2])
      (fun v => by
        rw [InheritedReference.deref_owner owner4, bin_raw_head_iff isSet τ hid]
        change (wHead2 ∈ τ.live 0 ∧ binPool.directType wHead2 = 4) ∧ τ.deref 0 4 wHead2 v ↔ _
        rw [hw]
        simp [weightDeref, hw2, binPool, wHead0, wHead1, wHead2]),
      IntegerObservation.coerce_singleton]
    simp [itemWeightOpt, item0, item1, item2]

private theorem bin0_targets_total :
    inheritedTargets (binModel true) totalSetTrace 0 2 bin0 = {item0, item1} := by
  ext y
  simp only [inheritedTargets, bin0_heads_total, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, hlink⟩
    · have hraw := ((InheritedReference.deref_owner (binOwner2 true) refHead0 y).mp hlink).2
      rcases hraw with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · exact Or.inl rfl
      · cases hbad
      · cases hbad
      · cases hbad
    · have hraw := ((InheritedReference.deref_owner (binOwner2 true) refHead1 y).mp hlink).2
      rcases hraw with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · cases hbad
      · exact Or.inr rfl
      · cases hbad
      · cases hbad
  · rintro (rfl | rfl)
    · exact ⟨refHead0, Or.inl rfl, (InheritedReference.deref_owner (binOwner2 true) refHead0 item0).mpr
        ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead0).mpr
          ⟨by simp [totalSetTrace, refHead0, refHead3], rfl⟩,
         Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · exact ⟨refHead1, Or.inr rfl, (InheritedReference.deref_owner (binOwner2 true) refHead1 item1).mpr
        ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead1).mpr
          ⟨by simp [totalSetTrace, refHead1, refHead3], rfl⟩,
         Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩

private theorem bin0_targets_bag :
    inheritedTargets (binModel false) bagDupTrace 0 2 bin0 = {item1} := by
  ext y
  simp only [inheritedTargets, bin0_heads_bag, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl, hlink⟩
    · have hraw := ((InheritedReference.deref_owner (binOwner2 false) refHead0 y).mp hlink).2
      rcases hraw with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · rfl
      · cases hbad
      · cases hbad
      · cases hbad
    · have hraw := ((InheritedReference.deref_owner (binOwner2 false) refHead1 y).mp hlink).2
      rcases hraw with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
      · cases hbad
      · rfl
      · cases hbad
      · cases hbad
  · rintro rfl
    exact ⟨refHead0, Or.inl rfl, (InheritedReference.deref_owner (binOwner2 false) refHead0 item1).mpr
      ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr
        ⟨by simp [bagDupTrace, refHead0, refHead3], rfl⟩,
       Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩

def allItems : Set BinObj := {item0, item1, item2}
def allBins : Set BinObj := {bin0, bin1}

theorem allItems_finite : allItems.Finite :=
  ((Set.finite_singleton item2).insert item1).insert item0

theorem allBins_finite : allBins.Finite :=
  (Set.finite_singleton bin1).insert bin0

private theorem bin_head1_eq_allBins (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat)
    (hcore : ∀ x, binPool.directType x ≠ 2 → x ∈ τ.live t) :
    (τ.raw (binModel isSet).toEffectiveCore t).head 1 = allBins := by
  ext x
  rw [bin_raw_head_iff isSet τ hid, (bin_directType_cases x).2.1]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl)
    · exact ⟨hcore bin0 (by simp [binPool, bin0]), Or.inl rfl⟩
    · exact ⟨hcore bin1 (by simp [binPool, bin1]), Or.inr rfl⟩

private theorem bin_head3_eq_allItems (isSet : Bool) (τ : Trace (Fin 6) BinObj)
    (hid : τ.identities = binPool) (t : Nat)
    (hcore : ∀ x, binPool.directType x ≠ 2 → x ∈ τ.live t) :
    (τ.raw (binModel isSet).toEffectiveCore t).head 3 = allItems := by
  ext x
  rw [bin_raw_head_iff isSet τ hid, (bin_directType_cases x).2.2.2.1]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl | rfl)
    · exact ⟨hcore item0 (by simp [binPool, item0]), Or.inl rfl⟩
    · exact ⟨hcore item1 (by simp [binPool, item1]), Or.inr (Or.inl rfl)⟩
    · exact ⟨hcore item2 (by simp [binPool, item2]), Or.inr (Or.inr rfl)⟩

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
  have hHeads : (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0)
      2 bin0).Finite := by
    rw [bin0_heads_total]; exact (Set.finite_singleton _).insert _
  have hsub : inheritedTargets (binModel true) totalSetTrace 0 2 bin0 ⊆ allItems := by
    rw [bin0_targets_total]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have heq := structural_set_ref_primitive_fold_eq_weightedIndicatorSum
    totalSetTrace_admissible.2 binIntegers (binOwner2 true) rfl (Environment.closed bin0) 0
    hHeads allItems_finite hsub headTargetWeightExpr itemWeightOpt
    (fun h _ y hlink => eval_headTargetWeightExpr_gen true totalSetTrace totalSetTrace_admissible.2
      rfl (totalSetTrace_core_live 0) (fun x y => by simp [totalSetTrace]) hlink
      (Environment.closed bin0))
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
either occurrence-indexed `Fold.sum.eval` over `bin0`'s live heads or `weightedIndicatorSum`
over `inheritedTargets (binModel true) totalSetTrace 0 2 bin0`. -/
theorem unselected_none_preserves_set_ref_sum :
    Aggregate.Fold.sum.eval
      (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0)
      (fun h => itemWeightPartial (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 h)) =
        some 8 ∧
    weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightPartial = some 8 := by
  have hH : (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0)
      2 bin0).Finite := by
    rw [bin0_heads_total]; exact (Set.finite_singleton _).insert _
  have hinj := structural_keys_injOn_heads totalSetTrace_admissible.2 (binOwner2 true) rfl 0 bin0
  have himg := targetOf_image_heads totalSetTrace_admissible.2 (binOwner2 true) 0 bin0
  have hsub : targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 ''
      ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0 ⊆
      allItems := by
    rw [himg, bin0_targets_total]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have hEq := set_ref_fold_sum_eq_weightedIndicatorSum hH allItems_finite
    (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0) hinj hsub itemWeightPartial
  rw [himg] at hEq
  have hInd : weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightPartial = some 8 := by
    rw [weightedIndicatorSum_congr_on_selected allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightPartial itemWeightOpt
      (fun t _ ht => by
        rw [bin0_targets_total] at ht
        rcases ht with rfl | rfl <;> simp [itemWeightPartial, itemWeightOpt, item0, item1])]
    exact set_ref_sum_agrees_with_indicator.2
  exact ⟨hEq.trans hInd, hInd⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Selected-target `none` regression witness: when a selected target (`item1 ∈ inheritedTargets`)
has `attr item1 = none`, both occurrence-indexed `Fold.sum.eval` and `weightedIndicatorSum`
evaluate to `none`. -/
theorem selected_none_yields_none :
    Aggregate.Fold.sum.eval
      (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0)
      (fun h => itemWeightMissingSelected
        (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 h)) = none ∧
    weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0)
      itemWeightMissingSelected = none := by
  have hH : (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0)
      2 bin0).Finite := by
    rw [bin0_heads_total]; exact (Set.finite_singleton _).insert _
  have hinj := structural_keys_injOn_heads totalSetTrace_admissible.2 (binOwner2 true) rfl 0 bin0
  have himg := targetOf_image_heads totalSetTrace_admissible.2 (binOwner2 true) 0 bin0
  have hsub : targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 ''
      ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0 ⊆
      allItems := by
    rw [himg, bin0_targets_total]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have hEq := set_ref_fold_sum_eq_weightedIndicatorSum hH allItems_finite
    (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0) hinj hsub itemWeightMissingSelected
  rw [himg] at hEq
  have hNone : weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0)
      itemWeightMissingSelected = none :=
    weightedIndicatorSum_missing allItems _ itemWeightMissingSelected
      (Or.inr (Or.inl rfl))
      (by rw [bin0_targets_total]; exact Or.inr rfl)
      (by simp [itemWeightMissingSelected, item0, item1, item2])
  exact ⟨hEq.trans hNone, hNone⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Bag-reference (`->>`) duplicate-head counterexample: two distinct heads `refHead0 ≠ refHead1`
under `bin0` both point to `item1` (weight 5), so the head-indexed fold
`sum h : this.r | h.dref.w` (as in direct bag integer references `sum this.r`)
is `some 10`, unweighted `weightedIndicatorSum` is `some 5` (`some 10 ≠ some 5`),
and multiplicity-weighted sum (`fiberCard = 2` via
`targetOf bagDupTrace_admissible.2 (binOwner2 false) 0`) recovers `some 10`. -/
theorem bag_ref_double_counts_vs_indicator :
    PrimitiveExpression.integer (binModel false).toEffectiveCore
      (Structural.observed (binModel false) bagDupTrace) binIntegers
      (Environment.closed bin0) 0 sumBinRefWeightExpr = some 10 ∧
    weightedIndicatorSum allItems (inheritedTargets (binModel false) bagDupTrace 0 2 bin0)
      itemWeightOpt = some 5 ∧
    (some (10 : Int) ≠ some 5) ∧
    fiberCard
      (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0)
      (targetOf bagDupTrace_admissible.2 (binOwner2 false) 0) item1 = 2 ∧
    (∑ t ∈ allItems_finite.toFinset,
      (fiberCard
        (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0)
        (targetOf bagDupTrace_admissible.2 (binOwner2 false) 0) t : Int) *
        (itemWeightOpt t).getD 0) = 10 := by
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
          (InheritedReference.deref_owner (binOwner2 false) refHead0 item1).mpr
            ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr
              ⟨by simp [bagDupTrace, refHead0, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        rw [eval_headTargetWeightExpr_gen false bagDupTrace bagDupTrace_admissible.2 rfl
          (bagDupTrace_core_live 0) (fun x y => by simp [bagDupTrace]) hlink]
        simp [itemWeightOpt, item0, item1]
      · have hlink : InheritedReference.deref (binModel false).family
            (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 refHead1 item1 :=
          (InheritedReference.deref_owner (binOwner2 false) refHead1 item1).mpr
            ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead1).mpr
              ⟨by simp [bagDupTrace, refHead1, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        rw [eval_headTargetWeightExpr_gen false bagDupTrace bagDupTrace_admissible.2 rfl
          (bagDupTrace_core_live 0) (fun x y => by simp [bagDupTrace]) hlink]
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
  have htarget_bag : ∀ h ∈ ({refHead0, refHead1} : Set BinObj),
      targetOf bagDupTrace_admissible.2 (binOwner2 false) 0 h = item1 := by
    intro h hh
    rcases hh with rfl | rfl
    · exact targetOf_eq_of_deref bagDupTrace_admissible.2 (binOwner2 false)
        ((InheritedReference.deref_owner (binOwner2 false) refHead0 item1).mpr
          ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr
            ⟨by simp [bagDupTrace, refHead0, refHead3], rfl⟩,
           Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · exact targetOf_eq_of_deref bagDupTrace_admissible.2 (binOwner2 false)
        ((InheritedReference.deref_owner (binOwner2 false) refHead1 item1).mpr
          ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead1).mpr
            ⟨by simp [bagDupTrace, refHead1, refHead3], rfl⟩,
           Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩)
  have hFiber : fiberCard
      (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0)
      (targetOf bagDupTrace_admissible.2 (binOwner2 false) 0) item1 = 2 := by
    unfold fiberCard
    rw [bin0_heads_bag]
    have hEq : {h : BinObj | h ∈ ({refHead0, refHead1} : Set BinObj) ∧
        targetOf bagDupTrace_admissible.2 (binOwner2 false) 0 h = item1} =
        {refHead0, refHead1} := by
      ext h
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact htarget_bag h
    rw [hEq, Set.ncard_pair (by decide : refHead0 ≠ refHead1)]
  have hMult : (∑ t ∈ allItems_finite.toFinset,
      (fiberCard
        (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0)
        (targetOf bagDupTrace_admissible.2 (binOwner2 false) 0) t : Int) *
        (itemWeightOpt t).getD 0) = 10 := by
    have hH : (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0)
        2 bin0).Finite := by
      rw [bin0_heads_bag]; exact (Set.finite_singleton _).insert _
    have hsub : targetOf bagDupTrace_admissible.2 (binOwner2 false) 0 ''
        ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0) 2 bin0 ⊆
        allItems := by
      rw [targetOf_image_heads, bin0_targets_bag]
      intro y hy; rw [Set.mem_singleton_iff.mp hy]; simp [allItems]
    rw [← sum_heads_eq_multiplicity_weighted hH allItems_finite
      (targetOf bagDupTrace_admissible.2 (binOwner2 false) 0) hsub
      (fun t => (itemWeightOpt t).getD 0)]
    have hHfin : hH.toFinset = {refHead0, refHead1} := by
      ext x; simp [bin0_heads_bag]
    rw [hHfin]
    have hne : refHead0 ≠ refHead1 := by decide
    rw [Finset.sum_pair hne, htarget_bag refHead0 (Or.inl rfl), htarget_bag refHead1 (Or.inr rfl)]
    simp [itemWeightOpt, item0, item1]
  exact ⟨hOcc, hInd, by decide, hFiber, hMult⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Chained object-attribute sum vs. head-indexed fold on bag references (`->>`):
in Clafer, `sum this.r.w` (`sumChainedRefWeightExpr`, folding over `w`-heads
reached through the deduplicated relational image `this.r.dref`) evaluates to
`some 5` on `bagDupTrace` (agreeing with `weightedIndicatorSum`), in contrast to
the head-indexed fold `sumBinRefWeightExpr` (`some 10`). Even though the chained
sum deduplicates, `bagDupTrace` still violates the 1-head-per-target cardinality
invariant (`#heads = 2 ≠ 1 = |targets|`), disqualifying bag references from
`TargetGroup` / functional-partition encodings. -/
theorem bag_ref_chained_attr_deduplicates_vs_head_fold :
    PrimitiveExpression.integer (binModel false).toEffectiveCore
      (Structural.observed (binModel false) bagDupTrace) binIntegers
      (Environment.closed bin0) 0 sumChainedRefWeightExpr = some 5 ∧
    (ReferenceObservation.heads (bagDupTrace.raw (binModel false).toEffectiveCore 0)
      2 bin0).ncard = 2 ∧
    (inheritedTargets (binModel false) bagDupTrace 0 2 bin0).ncard = 1 := by
  have hvalid := bagDupTrace_admissible.2
  have owner4 : InheritedReference.Owner (binModel false).family 4 4 :=
    .declared (by simp [binModel])
  have hChained : PrimitiveExpression.integer (binModel false).toEffectiveCore
      (Structural.observed (binModel false) bagDupTrace) binIntegers
      (Environment.closed bin0) 0 sumChainedRefWeightExpr = some 5 := by
    rw [sumChainedRefWeightExpr, PrimitiveExpression.fold_eval]
    have hStep2 : SetExpr.eval (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) (Environment.closed bin0) 0
        (.step (.child 2) .this) = {refHead0, refHead1} := by
      rw [child_this_eval_eq_heads]
      exact bin0_heads_bag
    have hDeref2 : SetExpr.eval (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) (Environment.closed bin0) 0
        (.step (.deref 2) (.step (.child 2) .this)) = {item1} := by
      ext y
      change y ∈ Step.image (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) 0 (.deref 2)
        (SetExpr.eval (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace) (Environment.closed bin0) 0
          (.step (.child 2) .this)) ↔ y ∈ ({item1} : Set BinObj)
      rw [hStep2]
      simp only [Step.image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, hrel⟩
        have hlink := (Structural.observed_deref (binModel false) bagDupTrace hvalid 0 2 x y).mp hrel
        have hraw := ((InheritedReference.deref_owner (binOwner2 false) x y).mp hlink).2
        rcases hx with rfl | rfl
        · rcases hraw with ⟨_, ⟨_, rfl⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · rfl
          · cases hbad
          · cases hbad
          · cases hbad
        · rcases hraw with ⟨_, ⟨hbad, _⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ | ⟨hbad, _⟩
          · cases hbad
          · rfl
          · cases hbad
          · cases hbad
      · rintro rfl
        refine ⟨refHead0, Or.inl rfl,
          (Structural.observed_deref (binModel false) bagDupTrace hvalid 0 2 refHead0 item1).mpr ?_⟩
        exact (InheritedReference.deref_owner (binOwner2 false) refHead0 item1).mpr
          ⟨(bin_raw_head_iff false bagDupTrace rfl 0 2 refHead0).mpr
            ⟨by simp [bagDupTrace, refHead0, refHead3], rfl⟩,
           Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hChild4 : SetExpr.eval (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) (Environment.closed bin0) 0
        (.step (.child 4) (.step (.deref 2) (.step (.child 2) .this))) = {wHead1} := by
      ext w
      change w ∈ Step.image (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) 0 (.child 4)
        (SetExpr.eval (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace) (Environment.closed bin0) 0
          (.step (.deref 2) (.step (.child 2) .this))) ↔ w ∈ ({wHead1} : Set BinObj)
      rw [hDeref2]
      simp only [Step.image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, hcont⟩
        change (bagDupTrace.raw (binModel false).toEffectiveCore 0).contains 4 item1 w at hcont
        rw [bin_raw_contains_iff false bagDupTrace rfl] at hcont
        cases w with
        | inl i => fin_cases i <;> simp [binPool, item0, item1, item2, wHead1] at hcont ⊢
        | inr z => simp [binPool] at hcont
      · rintro rfl
        refine ⟨item1, rfl, ?_⟩
        change (bagDupTrace.raw (binModel false).toEffectiveCore 0).contains 4 item1 wHead1
        rw [bin_raw_contains_iff false bagDupTrace rfl]
        exact ⟨bagDupTrace_core_live 0 item1 (by simp [binPool, item1]),
          bagDupTrace_core_live 0 wHead1 (by simp [binPool, wHead1]),
          rfl, rfl, by decide⟩
    simp only [PrimitiveExpression.collections, PrimitiveExpression.collection, hChild4,
      lift₂, Option.bind_some, Option.map_some]
    have hOccSet : PrimitiveExpression.occurrences ([{wHead1}] : List (Set BinObj)) =
        {((0 : Fin 1), wHead1)} := by
      ext ⟨i, x⟩
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      simp [PrimitiveExpression.occurrences]
    rw [hOccSet]
    have hEvalW : PrimitiveExpression.integer (binModel false).toEffectiveCore
        (Structural.observed (binModel false) bagDupTrace) binIntegers
        ((Environment.closed bin0).push {wHead1}) 0
        (.coerce (.set (.step (.deref 4) (.var 0)))) = some 5 := by
      rw [PrimitiveExpression.coerce_eval]
      have hDeref4 : SetExpr.eval (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace)
          ((Environment.closed bin0).push {wHead1}) 0
          (.step (.deref 4) (.var 0)) = {binIntegers.encode 5} := by
        ext v
        change v ∈ Step.image (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace) 0 (.deref 4) {wHead1} ↔
            v ∈ ({binIntegers.encode 5} : Set BinObj)
        simp only [Step.image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, hrel⟩
          have hlink := (Structural.observed_deref (binModel false) bagDupTrace hvalid 0 4 wHead1 v).mp hrel
          have hraw := ((InheritedReference.deref_owner owner4 wHead1 v).mp hlink).2
          rcases hraw with ⟨hbad, _⟩ | ⟨_, hwd⟩
          · cases hbad
          · simp [weightDeref, wHead0, wHead1, wHead2] at hwd
            exact hwd
        · rintro rfl
          refine ⟨wHead1, rfl,
            (Structural.observed_deref (binModel false) bagDupTrace hvalid 0 4 wHead1 (.inr 5)).mpr ?_⟩
          exact (InheritedReference.deref_owner owner4 wHead1 (.inr 5)).mpr
            ⟨(bin_raw_head_iff false bagDupTrace rfl 0 4 wHead1).mpr
              ⟨bagDupTrace_core_live 0 wHead1 (by simp [binPool, wHead1]), rfl⟩,
             Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      change IntegerObservation.coerce binIntegers
        (SetExpr.eval (binModel false).toEffectiveCore
          (Structural.observed (binModel false) bagDupTrace)
          ((Environment.closed bin0).push {wHead1}) 0
          (.step (.deref 4) (.var 0))) = some 5
      rw [hDeref4, IntegerObservation.coerce_singleton]
    have hFin : ({((0 : Fin 1), wHead1)} : Set (Fin 1 × BinObj)).Finite := Set.finite_singleton _
    rw [Aggregate.fold_finite .sum hFin _ (by
      intro p hp; rw [Set.mem_singleton_iff.mp hp]; simp [hEvalW])]
    simp [hEvalW]
  refine ⟨hChained, ?_, ?_⟩
  · rw [bin0_heads_bag, Set.ncard_pair (by decide : refHead0 ≠ refHead1)]
  · rw [bin0_targets_bag, Set.ncard_singleton]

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

private theorem bin_subset_ref_targets_iff (τ : Trace (Fin 6) BinObj)
    (hvalid : Structural.Valid (binModel true) τ) (ρ : Environment BinObj 0)
    (t : Nat) (v s : BinObj) :
    (Formula.atom (.subset (.var 1) (.step (.deref 2) (.step (.child 2) (.var 0))))).raw
      τ (binObs τ) ((ρ.push {v}).push {s}) t ↔
      v ∈ inheritedTargets (binModel true) τ t 2 s := by
  have hlook0 : ((ρ.push {v}).push {s}).lookup 0 = {s} := rfl
  have hlook1 : ((ρ.push {v}).push {s}).lookup 1 = {v} := rfl
  simp only [Formula.raw, binObs, Observation.sets, SetAtom.eval, SetExpr.eval,
    hlook0, hlook1, Set.singleton_subset_iff]
  simp only [Step.image, Step.relation, Structural.observed_contains, Set.mem_ofPred_eq,
    inheritedTargets, ReferenceObservation.heads]
  constructor
  · rintro ⟨x, ⟨p, rfl, hcont⟩, hrel⟩
    exact ⟨x, hcont, (Structural.observed_deref (binModel true) τ hvalid t 2 x v).mp hrel⟩
  · rintro ⟨x, hcont, hlink⟩
    exact ⟨x, ⟨s, rfl, hcont⟩, (Structural.observed_deref (binModel true) τ hvalid t 2 x v).mpr hlink⟩

private theorem bin_all_one_denote_iff (τ : Trace (Fin 6) BinObj)
    (hvalid : Structural.Valid (binModel true) τ)
    (hbins : (τ.raw (binModel true).toEffectiveCore 0).head 1 = allBins)
    (hitems : (τ.raw (binModel true).toEffectiveCore 0).head 3 = allItems) :
    allItemOneBinFormula.denote τ (binObs τ) true (.closed binRoot) 0 ↔
      FunctionalPartitionTotal allBins allItems
        (fun s v => v ∈ inheritedTargets (binModel true) τ 0 2 s) := by
  rw [allItemOneBinFormula,
    formula_all_one_iff_functionalPartitionTotal (liveP := allBins) τ (binObs τ)
      (.closed binRoot) 0 (.extent 3) (.extent 1) _
      (fun _ _ => by simpa [binObs, Observation.sets, SetExpr.eval] using hbins)]
  have hdomT : (binObs τ).domain (.extent 3) (.closed binRoot) 0 = allItems := by
    simpa [binObs, Observation.sets, SetExpr.eval] using hitems
  rw [hdomT]
  simp only [FunctionalPartitionTotal, Quantifier.eval]
  apply forall_congr'; intro v
  apply imp_congr_right; intro _
  apply existsUnique_congr; intro s
  exact and_congr_right (fun _ => bin_subset_ref_targets_iff τ hvalid (.closed binRoot) 0 v s)

private theorem bin_all_lone_denote_iff (τ : Trace (Fin 6) BinObj)
    (hvalid : Structural.Valid (binModel true) τ)
    (hbins : (τ.raw (binModel true).toEffectiveCore 0).head 1 = allBins)
    (hitems : (τ.raw (binModel true).toEffectiveCore 0).head 3 = allItems) :
    allItemLoneBinFormula.denote τ (binObs τ) true (.closed binRoot) 0 ↔
      FunctionalPartitionPartial allBins allItems
        (fun s v => v ∈ inheritedTargets (binModel true) τ 0 2 s) := by
  rw [allItemLoneBinFormula,
    formula_all_lone_iff_functionalPartitionPartial (liveP := allBins) τ (binObs τ)
      (.closed binRoot) 0 (.extent 3) (.extent 1) _
      (fun _ _ => by simpa [binObs, Observation.sets, SetExpr.eval] using hbins)]
  have hdomT : (binObs τ).domain (.extent 3) (.closed binRoot) 0 = allItems := by
    simpa [binObs, Observation.sets, SetExpr.eval] using hitems
  rw [hdomT]
  simp only [FunctionalPartitionPartial, Quantifier.eval]
  apply forall_congr'; intro v
  apply imp_congr_right; intro _
  apply forall_congr'; intro s₁
  apply imp_congr_right; intro _
  apply forall_congr'; intro s₂
  apply imp_congr_right; intro _
  exact imp_congr (bin_subset_ref_targets_iff τ hvalid (.closed binRoot) 0 v s₁)
    (imp_congr_left (bin_subset_ref_targets_iff τ hvalid (.closed binRoot) 0 v s₂))

-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- `totalSetTrace`'s `inheritedTargets` relation coincides pointwise with `totalOwner`. -/
theorem totalSetTrace_inheritedTargets_iff :
    ∀ s v, v ∈ inheritedTargets (binModel true) totalSetTrace 0 2 s ↔ totalOwner v = some s := by
  have hscoped := inheritedTargets_relationScoped totalSetTrace_admissible.2
    (d := 2) (p := 1) (o := 2) (c := 3) rfl (binOwner2 true) rfl 0
  rw [bin_head1_eq_allBins true totalSetTrace rfl 0 (totalSetTrace_core_live 0),
    bin_head3_eq_allItems true totalSetTrace rfl 0 (totalSetTrace_core_live 0)] at hscoped
  intro s v
  constructor
  · intro hv
    have ⟨hs, _⟩ := hscoped s v hv
    obtain ⟨x, hx, hlink⟩ := hv
    have hpar := ((bin_raw_contains_iff true totalSetTrace rfl 0 2 s x).mp hx).2.2.1
    have hraw := ((InheritedReference.deref_owner (binOwner2 true) x v).mp hlink).2
    rcases hs with rfl | rfl <;>
      rcases hraw with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hbad, _⟩
    · simp [totalOwner]
    · simp [totalOwner]
    · simp [binPool, refHead2, bin0, bin1] at hpar
    · cases hbad
    · simp [binPool, refHead0, bin0, bin1] at hpar
    · simp [binPool, refHead1, bin0, bin1] at hpar
    · simp [totalOwner, item0, item1, item2]
    · cases hbad
  · intro hown
    by_cases h01 : v = item0 ∨ v = item1
    · simp only [totalOwner, ite_eq_left h01, Option.some.injEq] at hown
      subst hown
      rcases h01 with rfl | rfl
      · exact ⟨refHead0,
          (bin_raw_contains_iff true totalSetTrace rfl 0 2 bin0 refHead0).mpr
            ⟨by simp [totalSetTrace, bin0, refHead3], by simp [totalSetTrace, refHead0, refHead3],
             rfl, rfl, by decide⟩,
          (InheritedReference.deref_owner (binOwner2 true) refHead0 item0).mpr
            ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead0).mpr
              ⟨by simp [totalSetTrace, refHead0, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
      · exact ⟨refHead1,
          (bin_raw_contains_iff true totalSetTrace rfl 0 2 bin0 refHead1).mpr
            ⟨by simp [totalSetTrace, bin0, refHead3], by simp [totalSetTrace, refHead1, refHead3],
             rfl, rfl, by decide⟩,
          (InheritedReference.deref_owner (binOwner2 true) refHead1 item1).mpr
            ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead1).mpr
              ⟨by simp [totalSetTrace, refHead1, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩
    · by_cases h2 : v = item2
      · simp only [totalOwner, ite_eq_right h01, ite_eq_left h2, Option.some.injEq] at hown
        subst hown; subst h2
        exact ⟨refHead2,
          (bin_raw_contains_iff true totalSetTrace rfl 0 2 bin1 refHead2).mpr
            ⟨by simp [totalSetTrace, bin1, refHead3], by simp [totalSetTrace, refHead2, refHead3],
             rfl, rfl, by decide⟩,
          (InheritedReference.deref_owner (binOwner2 true) refHead2 item2).mpr
            ⟨(bin_raw_head_iff true totalSetTrace rfl 0 2 refHead2).mpr
              ⟨by simp [totalSetTrace, refHead2, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩⟩
      · simp [totalOwner, h01, h2] at hown

-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- `partialSetTrace`'s `inheritedTargets` relation coincides pointwise with `partialOwner`. -/
theorem partialSetTrace_inheritedTargets_iff :
    ∀ s v, v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s ↔ partialOwner v = some s := by
  have hscoped := inheritedTargets_relationScoped partialSetTrace_admissible.2
    (d := 2) (p := 1) (o := 2) (c := 3) rfl (binOwner2 true) rfl 0
  rw [bin_head1_eq_allBins true partialSetTrace rfl 0 (partialSetTrace_core_live 0),
    bin_head3_eq_allItems true partialSetTrace rfl 0 (partialSetTrace_core_live 0)] at hscoped
  intro s v
  constructor
  · intro hv
    have ⟨hs, _⟩ := hscoped s v hv
    obtain ⟨x, hx, hlink⟩ := hv
    have hpar := ((bin_raw_contains_iff true partialSetTrace rfl 0 2 s x).mp hx).2.2.1
    have hraw := ((InheritedReference.deref_owner (binOwner2 true) x v).mp hlink).2
    rcases hs with rfl | rfl <;>
      rcases hraw with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hbad, _⟩
    · simp [partialOwner]
    · simp [binPool, refHead2, bin0, bin1] at hpar
    · cases hbad
    · simp [binPool, refHead0, bin0, bin1] at hpar
    · simp [partialOwner, item0, item1]
    · cases hbad
  · intro hown
    by_cases h0 : v = item0
    · simp only [partialOwner, ite_eq_left h0, Option.some.injEq] at hown
      subst hown; subst h0
      exact ⟨refHead0,
        (bin_raw_contains_iff true partialSetTrace rfl 0 2 bin0 refHead0).mpr
          ⟨by simp [partialSetTrace, bin0, refHead1, refHead3],
           by simp [partialSetTrace, refHead0, refHead1, refHead3], rfl, rfl, by decide⟩,
        (InheritedReference.deref_owner (binOwner2 true) refHead0 item0).mpr
          ⟨(bin_raw_head_iff true partialSetTrace rfl 0 2 refHead0).mpr
            ⟨by simp [partialSetTrace, refHead0, refHead1, refHead3], rfl⟩,
           Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · by_cases h1 : v = item1
      · simp only [partialOwner, ite_eq_right h0, ite_eq_left h1, Option.some.injEq] at hown
        subst hown; subst h1
        exact ⟨refHead2,
          (bin_raw_contains_iff true partialSetTrace rfl 0 2 bin1 refHead2).mpr
            ⟨by simp [partialSetTrace, bin1, refHead1, refHead3],
             by simp [partialSetTrace, refHead2, refHead1, refHead3], rfl, rfl, by decide⟩,
          (InheritedReference.deref_owner (binOwner2 true) refHead2 item1).mpr
            ⟨(bin_raw_head_iff true partialSetTrace rfl 0 2 refHead2).mpr
              ⟨by simp [partialSetTrace, refHead2, refHead1, refHead3], rfl⟩,
             Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
      · simp [partialOwner, h0, h1] at hown

-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- `sharedSetTrace`'s `inheritedTargets` relation coincides pointwise with `sharedRel`. -/
theorem sharedSetTrace_inheritedTargets_iff :
    ∀ s v, v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s ↔ sharedRel s v := by
  have hscoped := inheritedTargets_relationScoped sharedSetTrace_admissible.2
    (d := 2) (p := 1) (o := 2) (c := 3) rfl (binOwner2 true) rfl 0
  rw [bin_head1_eq_allBins true sharedSetTrace rfl 0 (sharedSetTrace_core_live 0),
    bin_head3_eq_allItems true sharedSetTrace rfl 0 (sharedSetTrace_core_live 0)] at hscoped
  intro s v
  constructor
  · intro hv
    have ⟨hs, _⟩ := hscoped s v hv
    obtain ⟨x, hx, hlink⟩ := hv
    have hpar := ((bin_raw_contains_iff true sharedSetTrace rfl 0 2 s x).mp hx).2.2.1
    have hraw := ((InheritedReference.deref_owner (binOwner2 true) x v).mp hlink).2
    rcases hs with rfl | rfl <;>
      rcases hraw with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hbad, _⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · simp [binPool, refHead2, bin0, bin1] at hpar
    · simp [binPool, refHead3, bin0, bin1] at hpar
    · cases hbad
    · simp [binPool, refHead0, bin0, bin1] at hpar
    · simp [binPool, refHead1, bin0, bin1] at hpar
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · cases hbad
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact ⟨refHead0,
        (bin_raw_contains_iff true sharedSetTrace rfl 0 2 bin0 refHead0).mpr
          ⟨trivial, trivial, rfl, rfl, by decide⟩,
        (InheritedReference.deref_owner (binOwner2 true) refHead0 item0).mpr
          ⟨(bin_raw_head_iff true sharedSetTrace rfl 0 2 refHead0).mpr ⟨trivial, rfl⟩,
           Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    · exact ⟨refHead1,
        (bin_raw_contains_iff true sharedSetTrace rfl 0 2 bin0 refHead1).mpr
          ⟨trivial, trivial, rfl, rfl, by decide⟩,
        (InheritedReference.deref_owner (binOwner2 true) refHead1 item1).mpr
          ⟨(bin_raw_head_iff true sharedSetTrace rfl 0 2 refHead1).mpr ⟨trivial, rfl⟩,
           Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩
    · exact ⟨refHead2,
        (bin_raw_contains_iff true sharedSetTrace rfl 0 2 bin1 refHead2).mpr
          ⟨trivial, trivial, rfl, rfl, by decide⟩,
        (InheritedReference.deref_owner (binOwner2 true) refHead2 item1).mpr
          ⟨(bin_raw_head_iff true sharedSetTrace rfl 0 2 refHead2).mpr ⟨trivial, rfl⟩,
           Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩⟩
    · exact ⟨refHead3,
        (bin_raw_contains_iff true sharedSetTrace rfl 0 2 bin1 refHead3).mpr
          ⟨trivial, trivial, rfl, rfl, by decide⟩,
        (InheritedReference.deref_owner (binOwner2 true) refHead3 item2).mpr
          ⟨(bin_raw_head_iff true sharedSetTrace rfl 0 2 refHead3).mpr ⟨trivial, rfl⟩,
           Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Total (`one`) functional partition witness on `Structural.Admissible` `totalSetTrace`:
`all v : Item | one s : Bin | v in s.r.dref` holds via `Formula.denote`, bijects with
`totalOwner` (`bin0 ↦ {item0, item1}` load 8, `bin1 ↦ {item2}` load 7), `unusedLoad = 0`,
and global load conservation `8 + 7 = 15`. -/
theorem functional_partition_total_one_witness :
    allItemOneBinFormula.denote totalSetTrace (binObs totalSetTrace) true (.closed binRoot) 0 ∧
    FunctionalPartitionTotal allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) totalSetTrace 0 2 s) ∧
    (∀ s v, v ∈ inheritedTargets (binModel true) totalSetTrace 0 2 s ↔ totalOwner v = some s) ∧
    OwnerTotal allBins allItems totalOwner ∧
    binLoad allItems_finite totalOwner itemWeightInt bin0 = 8 ∧
    binLoad allItems_finite totalOwner itemWeightInt bin1 = 7 ∧
    unusedLoad allItems_finite totalOwner itemWeightInt = 0 ∧
    (∑ s ∈ allBins_finite.toFinset, binLoad allItems_finite totalOwner itemWeightInt s) =
      ∑ v ∈ allItems_finite.toFinset, itemWeightInt v ∧
    (∑ v ∈ allItems_finite.toFinset, itemWeightInt v) = 15 := by
  have hRelEq : (fun s v => v ∈ inheritedTargets (binModel true) totalSetTrace 0 2 s) =
      (fun s v => totalOwner v = some s) := by
    funext s v; exact propext (totalSetTrace_inheritedTargets_iff s v)
  have hScopedRel := inheritedTargets_relationScoped totalSetTrace_admissible.2
    (d := 2) (p := 1) (o := 2) (c := 3) rfl (binOwner2 true) rfl 0
  have hbins := bin_head1_eq_allBins true totalSetTrace rfl 0 (totalSetTrace_core_live 0)
  have hitems := bin_head3_eq_allItems true totalSetTrace rfl 0 (totalSetTrace_core_live 0)
  rw [hbins, hitems] at hScopedRel
  have hOwnerTotal : OwnerTotal allBins allItems totalOwner := by
    refine ⟨fun v s hs => hScopedRel s v ((totalSetTrace_inheritedTargets_iff s v).mpr hs), ?_⟩
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨bin0, Or.inl rfl, by simp [totalOwner]⟩
    · exact ⟨bin0, Or.inl rfl, by simp [totalOwner]⟩
    · exact ⟨bin1, Or.inr rfl, by simp [totalOwner, item0, item1, item2]⟩
  have hPartTotal : FunctionalPartitionTotal allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) totalSetTrace 0 2 s) := by
    rw [hRelEq]
    exact ((scopedTotalPartitionEquiv allBins allItems).symm ⟨totalOwner, hOwnerTotal⟩).property.2
  have hDenote :
      allItemOneBinFormula.denote totalSetTrace (binObs totalSetTrace) true (.closed binRoot) 0 :=
    (bin_all_one_denote_iff totalSetTrace totalSetTrace_admissible.2 hbins hitems).mpr hPartTotal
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
  exact ⟨hDenote, hPartTotal, totalSetTrace_inheritedTargets_iff, hOwnerTotal,
    hL0, hL1, hCons.1, hCons.2, hTot⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Partial (`lone`) functional partition witness on `Structural.Admissible` `partialSetTrace`:
`all v : Item | lone s : Bin | v in s.r.dref` holds via `Formula.denote` (while `one` fails),
bijects with `partialOwner` (`bin0 ↦ {item0}` load 3, `bin1 ↦ {item1}` load 5, `item2 ↦ none`),
with `assignedLoad = 8`, `unusedLoad = 7`, and `8 + 7 = 15`. -/
theorem functional_partition_partial_lone_witness :
    allItemLoneBinFormula.denote partialSetTrace (binObs partialSetTrace) true (.closed binRoot) 0 ∧
    ¬ allItemOneBinFormula.denote partialSetTrace (binObs partialSetTrace) true (.closed binRoot) 0 ∧
    FunctionalPartitionPartial allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s) ∧
    ¬ FunctionalPartitionTotal allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s) ∧
    (∀ s v, v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s ↔ partialOwner v = some s) ∧
    OwnerScoped allBins allItems partialOwner ∧
    binLoad allItems_finite partialOwner itemWeightInt bin0 = 3 ∧
    binLoad allItems_finite partialOwner itemWeightInt bin1 = 5 ∧
    assignedLoad allItems_finite partialOwner itemWeightInt = 8 ∧
    unusedLoad allItems_finite partialOwner itemWeightInt = 7 ∧
    (∑ s ∈ allBins_finite.toFinset, binLoad allItems_finite partialOwner itemWeightInt s) +
      unusedLoad allItems_finite partialOwner itemWeightInt = 15 := by
  have hRelEq : (fun s v => v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s) =
      (fun s v => partialOwner v = some s) := by
    funext s v; exact propext (partialSetTrace_inheritedTargets_iff s v)
  have hScopedRel := inheritedTargets_relationScoped partialSetTrace_admissible.2
    (d := 2) (p := 1) (o := 2) (c := 3) rfl (binOwner2 true) rfl 0
  have hbins := bin_head1_eq_allBins true partialSetTrace rfl 0 (partialSetTrace_core_live 0)
  have hitems := bin_head3_eq_allItems true partialSetTrace rfl 0 (partialSetTrace_core_live 0)
  rw [hbins, hitems] at hScopedRel
  have hScoped : OwnerScoped allBins allItems partialOwner :=
    fun v s hs => hScopedRel s v ((partialSetTrace_inheritedTargets_iff s v).mpr hs)
  have hPart : FunctionalPartitionPartial allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s) := by
    rw [hRelEq]
    exact ((scopedPartialPartitionEquiv allBins allItems).symm ⟨partialOwner, hScoped⟩).property.2
  have hNotTotal : ¬ FunctionalPartitionTotal allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) partialSetTrace 0 2 s) := by
    rw [hRelEq]
    intro htot
    obtain ⟨s, ⟨_, hs⟩, _⟩ := htot item2 (Or.inr (Or.inr rfl))
    simp [partialOwner, item0, item1, item2] at hs
  have hDenoteLone :
      allItemLoneBinFormula.denote partialSetTrace (binObs partialSetTrace) true (.closed binRoot) 0 :=
    (bin_all_lone_denote_iff partialSetTrace partialSetTrace_admissible.2 hbins hitems).mpr hPart
  have hNotDenoteOne :
      ¬ allItemOneBinFormula.denote partialSetTrace (binObs partialSetTrace) true (.closed binRoot) 0 :=
    mt (bin_all_one_denote_iff partialSetTrace partialSetTrace_admissible.2 hbins hitems).mp hNotTotal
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
  exact ⟨hDenoteLone, hNotDenoteOne, hPart, hNotTotal, partialSetTrace_inheritedTargets_iff,
    hScoped, hL0, hL1, hAss, hUn, hCons.2.trans hTot⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Signed / negative weight regression witness on `totalSetTrace` (`item0 ↦ -3`,
`item1 ↦ 5`, `item2 ↦ -7`): set-reference fold and weighted indicator sum agree at
`some 2` (`-3 + 5 = 2`), and total bin-packing load conservation holds (`2 + (-7) = -5`). -/
theorem negative_weight_set_ref_and_conservation :
    Aggregate.Fold.sum.eval
      (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0)
      (fun h => itemWeightSignedOpt (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 h)) =
        some 2 ∧
    weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightSignedOpt = some 2 ∧
    binLoad allItems_finite totalOwner itemWeightSignedInt bin0 = 2 ∧
    binLoad allItems_finite totalOwner itemWeightSignedInt bin1 = -7 ∧
    (∑ s ∈ allBins_finite.toFinset, binLoad allItems_finite totalOwner itemWeightSignedInt s) =
      ∑ v ∈ allItems_finite.toFinset, itemWeightSignedInt v ∧
    (∑ v ∈ allItems_finite.toFinset, itemWeightSignedInt v) = -5 := by
  have hH : (ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0)
      2 bin0).Finite := by
    rw [bin0_heads_total]; exact (Set.finite_singleton _).insert _
  have hinj := structural_keys_injOn_heads totalSetTrace_admissible.2 (binOwner2 true) rfl 0 bin0
  have himg := targetOf_image_heads totalSetTrace_admissible.2 (binOwner2 true) 0 bin0
  have hsub : targetOf totalSetTrace_admissible.2 (binOwner2 true) 0 ''
      ReferenceObservation.heads (totalSetTrace.raw (binModel true).toEffectiveCore 0) 2 bin0 ⊆
      allItems := by
    rw [himg, bin0_targets_total]; intro x hx; rcases hx with rfl | rfl <;> simp [allItems]
  have hEq := set_ref_fold_sum_eq_weightedIndicatorSum hH allItems_finite
    (targetOf totalSetTrace_admissible.2 (binOwner2 true) 0) hinj hsub itemWeightSignedOpt
  rw [himg] at hEq
  have hItemsFin : allItems_finite.toFinset = {item0, item1, item2} := by ext x; simp [allItems]
  have h01 : item0 ≠ item1 := by decide
  have h02 : item0 ≠ item2 := by decide
  have h12 : item1 ≠ item2 := by decide
  have hb01 : bin0 ≠ bin1 := by decide
  have hInd : weightedIndicatorSum allItems
      (inheritedTargets (binModel true) totalSetTrace 0 2 bin0) itemWeightSignedOpt = some 2 := by
    rw [bin0_targets_total, weightedIndicatorSum_finite allItems_finite _ _ (by
      intro t _ ht; rcases ht with rfl | rfl <;> simp [itemWeightSignedOpt, item0, item1])]
    rw [hItemsFin]
    simp [itemWeightSignedOpt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hL0 : binLoad allItems_finite totalOwner itemWeightSignedInt bin0 = 2 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [totalOwner, itemWeightSignedInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01.symm]
  have hL1 : binLoad allItems_finite totalOwner itemWeightSignedInt bin1 = -7 := by
    unfold binLoad; rw [hItemsFin, Finset.sum_filter]
    simp [totalOwner, itemWeightSignedInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01]
  have hCons := binPacking_total_load_conservation allBins_finite allItems_finite
    functional_partition_total_one_witness.2.2.2.1 itemWeightSignedInt
  have hTot : (∑ v ∈ allItems_finite.toFinset, itemWeightSignedInt v) = -5 := by
    rw [hItemsFin]
    simp [itemWeightSignedInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  exact ⟨hEq.trans hInd, hInd, hL0, hL1, hCons.2, hTot⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Shared-item counterexample on `Structural.Admissible` `sharedSetTrace`: `bin0` and `bin1`
each satisfy `.referenceSet` `Structural.Keys` yet share `item1` (weight 5), so
`FunctionalPartitionPartial` (`lone`) and `allItemLoneBinFormula.denote` fail and per-bin
load sum (`20`) strictly exceeds assigned item weight (`15`). -/
theorem shared_item_non_partition_counterexample :
    ¬ FunctionalPartitionPartial allBins allItems
        (fun s v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) ∧
    ¬ allItemLoneBinFormula.denote sharedSetTrace (binObs sharedSetTrace) true (.closed binRoot) 0 ∧
    (∑ v ∈ allItems_finite.toFinset.filter
        (fun v => ∃ s ∈ allBins, v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
      itemWeightInt v) = 15 ∧
    (∑ s ∈ allBins_finite.toFinset,
      ∑ v ∈ allItems_finite.toFinset.filter
        (fun v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
      itemWeightInt v) = 20 ∧
    (∑ v ∈ allItems_finite.toFinset.filter
        (fun v => ∃ s ∈ allBins, v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
      itemWeightInt v) <
      ∑ s ∈ allBins_finite.toFinset,
        ∑ v ∈ allItems_finite.toFinset.filter
          (fun v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
        itemWeightInt v := by
  have hRelEq : (fun s v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) = sharedRel := by
    funext s v; exact propext (sharedSetTrace_inheritedTargets_iff s v)
  have hbins := bin_head1_eq_allBins true sharedSetTrace rfl 0 (sharedSetTrace_core_live 0)
  have hitems := bin_head3_eq_allItems true sharedSetTrace rfl 0 (sharedSetTrace_core_live 0)
  have hNotLone : ¬ FunctionalPartitionPartial allBins allItems
      (fun s v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) := by
    rw [hRelEq]
    intro hlone
    have heq := hlone item1 (Or.inr (Or.inl rfl)) bin0 (Or.inl rfl) bin1 (Or.inr rfl)
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
    cases heq
  have hNotDenote :
      ¬ allItemLoneBinFormula.denote sharedSetTrace (binObs sharedSetTrace) true (.closed binRoot) 0 :=
    mt (bin_all_lone_denote_iff sharedSetTrace sharedSetTrace_admissible.2 hbins hitems).mp hNotLone
  have hLt := nonPartition_shared_item_breaks_conservation allBins_finite allItems_finite
    (fun s v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) itemWeightInt
    (fun v hv => by rcases hv with rfl | rfl | rfl <;> simp [itemWeightInt, item0, item1, item2])
    (Or.inl rfl) (Or.inr rfl) (by decide : bin0 ≠ bin1) (Or.inr (Or.inl rfl))
    ((sharedSetTrace_inheritedTargets_iff bin0 item1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
    ((sharedSetTrace_inheritedTargets_iff bin1 item1).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    (by simp [itemWeightInt, item0, item1])
  have hItemsFin : allItems_finite.toFinset = {item0, item1, item2} := by ext x; simp [allItems]
  have hBinsFin : allBins_finite.toFinset = {bin0, bin1} := by ext x; simp [allBins]
  have h01 : item0 ≠ item1 := by decide
  have h02 : item0 ≠ item2 := by decide
  have h12 : item1 ≠ item2 := by decide
  have hb01 : bin0 ≠ bin1 := by decide
  have hAss : (∑ v ∈ allItems_finite.toFinset.filter
      (fun v => ∃ s ∈ allBins, v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
      itemWeightInt v) = 15 := by
    have hAll : allItems_finite.toFinset.filter
        (fun v => ∃ s ∈ allBins, v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) =
        allItems_finite.toFinset := by
      apply Finset.filter_true_of_mem
      intro v hv
      have hvMem : v ∈ allItems := allItems_finite.mem_toFinset.mp hv
      rcases hvMem with rfl | rfl | rfl
      · exact ⟨bin0, Or.inl rfl, (sharedSetTrace_inheritedTargets_iff bin0 item0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
      · exact ⟨bin0, Or.inl rfl, (sharedSetTrace_inheritedTargets_iff bin0 item1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
      · exact ⟨bin1, Or.inr rfl, (sharedSetTrace_inheritedTargets_iff bin1 item2).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
    rw [hAll, hItemsFin]
    simp [itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hSum : (∑ s ∈ allBins_finite.toFinset,
      ∑ v ∈ allItems_finite.toFinset.filter
        (fun v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s),
      itemWeightInt v) = 20 := by
    have hEqF : ∀ s, allItems_finite.toFinset.filter
        (fun v => v ∈ inheritedTargets (binModel true) sharedSetTrace 0 2 s) =
        allItems_finite.toFinset.filter (fun v => sharedRel s v) := by
      intro s; ext v; simp [sharedSetTrace_inheritedTargets_iff]
    simp_rw [hEqF]
    rw [hBinsFin, hItemsFin]
    simp only [Finset.sum_pair hb01, Finset.sum_filter]
    simp [sharedRel, itemWeightInt, h01, h02, h12, h01.symm, h02.symm, h12.symm, hb01, hb01.symm]
  exact ⟨hNotLone, hNotDenote, hAss, hSum, hLt⟩

/-! ## Part 3: Optional-parent guarding boundary (`Opt ?`, downstream `concatRefs` optional-parent false-UNSAT witness) -/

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
/-- Optional-parent guarding boundary witness (downstream `concatRefs` optional-parent false-UNSAT boundary):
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
