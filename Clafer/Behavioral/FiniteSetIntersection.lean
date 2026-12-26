module

public import Clafer.Behavioral.PrimitiveExpression
public import Clafer.Behavioral.PartialObservation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite-domain set-intersection PB lowering, exact clique-cover bounds, and monotonic lookup rewrites

Formalizes the three finite-domain optimization and lowering rules arising in
`FiniteSetEncoding` (`gsdlab/chocosolver#194`, PR #222; tracked in
`gsdlab/clafer-semantics#447`):

1. **Finite-domain set-intersection cardinality PB lowering:**
   Given a finite domain `D : Finset U` covering `A ∩ B` (in particular
   `A ⊆ D ∧ B ⊆ D`, `allTermsInDomain`), Boolean membership indicators
   `inA`, `inB`, `both := inA ∧ inB` and their pseudo-Boolean indicator sum
   `pbCount D both := ∑ x ∈ D, if x ∈ A ∧ x ∈ B then 1 else 0` agree exactly
   with `(A ∩ B).ncard`, `(A ∩ B).encard`, `Finset.card`, and
   `Clafer.Constraints.finiteCard (A ∩ B)`. This yields exact equivalences for
   `#(A ∩ B) op k` across all `op ∈ {≤, <, ≥, >, =, ≠}` and arbitrary `k : Int`
   (including `k < 0`, `k = 0`, `k > D.card`), and for `no`, `some`, `lone`,
   and `one` (including 2-SAT clauses `!inA[i] ∨ !inB[i]` for `no`).
   Lifting over `Option (Set U)` preserves D3 strict definedness: undefined
   operands remain `none` (never `some True`), and missing domain coverage
   causes strict undercounting (`pbCount < (A ∩ B).ncard`).
2. **Exact disjoint clique-cover bounds (`finishSearch()`):**
   For pairwise-disjoint finite subsets `S : Fin m → Finset U` all contained
   in `D` with exact sizes `c i` (or lower bounds `lo i ≤ (S i).card`),
   `∑ i, c i ≤ D.card` (so `∑ i, c i > D.card` is unsatisfiable), and exact
   saturation `∑ i, c i = D.card` forces every element of `D` to be covered
   by a unique `S i` (`Finset.univ.biUnion S = D`), and in the lower-bound
   case also pins every `(S i).card = lo i`.
3. **Strictly monotonic lookup comparison rewrites (`recordMonotonicSearchCompare()`):**
   On a linearly ordered key domain `α`, `StrictMonoOn f D` preserves all six
   comparison operators (`<, ≤, =, ≠, >, ≥`) on `D`, while `StrictAntiOn f D`
   flips `< ↔ >` and `≤ ↔ ≥` while preserving `=` and `≠`. On finite index
   tables `Fin n → Int`, strict monotonicity/antitonicity is equivalent to the
   adjacent-entry check. By contrast, any plateau `a < b` with `f a = f b` in
   a merely `MonotoneOn` function breaks all six bi-implications.
-/

@[expose] public section
namespace Clafer.Behavioral.FiniteSetIntersection

open Clafer.Behavioral
open Clafer.Constraints
open scoped BigOperators

universe u v

/-! ## 1. Comparison operators and PB indicator counting -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Integer and linear-order comparison operators for cardinality and lookup constraints. -/
inductive CardOp where
  | le
  | lt
  | ge
  | gt
  | eq
  | ne

namespace CardOp

-- [impl->req~behavioral-reference-atoms~1]
/-- Evaluate a comparison operator on mathematical integers. -/
def eval (op : CardOp) (lhs rhs : Int) : Prop :=
  match op with
  | .le => lhs ≤ rhs
  | .lt => lhs < rhs
  | .ge => lhs ≥ rhs
  | .gt => lhs > rhs
  | .eq => lhs = rhs
  | .ne => lhs ≠ rhs

/-- Evaluate a comparison operator on any linearly ordered carrier. -/
def evalOrder {α : Type u} [LinearOrder α] (op : CardOp) (lhs rhs : α) : Prop :=
  match op with
  | .le => lhs ≤ rhs
  | .lt => lhs < rhs
  | .ge => lhs ≥ rhs
  | .gt => lhs > rhs
  | .eq => lhs = rhs
  | .ne => lhs ≠ rhs

/-- Flip the direction of an order comparison (`StrictAntiOn` dual). -/
def flip : CardOp → CardOp
  | .le => .ge
  | .lt => .gt
  | .ge => .le
  | .gt => .lt
  | .eq => .eq
  | .ne => .ne

@[simp] theorem flip_flip (op : CardOp) : op.flip.flip = op := by
  cases op <;> rfl

@[simp] theorem evalOrder_int (op : CardOp) (lhs rhs : Int) :
    op.evalOrder lhs rhs = op.eval lhs rhs := by
  cases op <;> rfl

theorem evalOrder_flip {α : Type u} [LinearOrder α] (op : CardOp) (lhs rhs : α) :
    op.flip.evalOrder lhs rhs ↔ op.evalOrder rhs lhs := by
  cases op with
  | le => rfl
  | lt => rfl
  | ge => rfl
  | gt => rfl
  | eq => exact eq_comm
  | ne => exact ne_comm

end CardOp

-- [impl->req~behavioral-reference-atoms~1]
/-- Domain coverage for a single set (`S ⊆ D`). -/
def CoveredBy {U : Type u} (D : Finset U) (S : Set U) : Prop :=
  S ⊆ (D : Set U)

-- [impl->req~behavioral-reference-atoms~1]
/-- `allTermsInDomain` coverage precondition: both operand sets lie inside `D`. -/
def BothCoveredBy {U : Type u} (D : Finset U) (A B : Set U) : Prop :=
  CoveredBy D A ∧ CoveredBy D B

-- [impl->req~behavioral-reference-atoms~1]
/-- Membership indicator predicate for a set `S`. -/
def inSet {U : Type u} (S : Set U) (x : U) : Prop := x ∈ S

-- [impl->req~behavioral-reference-atoms~1]
/-- Conjunction indicator predicate for set intersection `A ∩ B`. -/
def inInter {U : Type u} (A B : Set U) (x : U) : Prop := inSet A x ∧ inSet B x

-- [impl->req~behavioral-reference-atoms~1]
/-- Pseudo-Boolean indicator sum over a finite domain `D`. -/
noncomputable def pbCount {U : Type u} (D : Finset U) (P : U → Prop) : Nat := by
  classical
  exact ∑ x ∈ D, if P x then 1 else 0

-- [impl->req~behavioral-reference-atoms~1]
/-- Explicit Boolean channel variables `inA[x]`, `inB[x]`, `both[x]` mirroring
`FiniteSetEncoding`'s Boolean indicator encoding over domain `D`. -/
structure IndicatorModel {U : Type u} (D : Finset U) (A B : Set U) where
  inA : U → Bool
  inB : U → Bool
  both : U → Bool
  inA_spec : ∀ x ∈ D, inA x = true ↔ x ∈ A
  inB_spec : ∀ x ∈ D, inB x = true ↔ x ∈ B
  both_spec : ∀ x ∈ D, both x = (inA x && inB x)

/-- Executable pseudo-Boolean indicator sum of the `both` Boolean channels over `D`. -/
def IndicatorModel.sum {U : Type u} {D : Finset U} {A B : Set U}
    (M : IndicatorModel D A B) : Nat :=
  ∑ x ∈ D, if M.both x then 1 else 0

/-- Canonical classical `IndicatorModel` for any finite domain `D` and sets `A`, `B`. -/
noncomputable def IndicatorModel.canonical {U : Type u} (D : Finset U) (A B : Set U) :
    IndicatorModel D A B := by
  classical
  exact
    { inA := fun x => decide (x ∈ A)
      inB := fun x => decide (x ∈ B)
      both := fun x => decide (x ∈ A) && decide (x ∈ B)
      inA_spec := fun x _ => decide_eq_true_iff
      inB_spec := fun x _ => decide_eq_true_iff
      both_spec := fun _ _ => rfl }

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_eq_card_filter {U : Type u} (D : Finset U) (P : U → Prop)
    [DecidablePred P] :
    pbCount D P = (D.filter P).card := by
  classical
  rw [Finset.card_filter]
  unfold pbCount
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [hx]

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_le_card {U : Type u} (D : Finset U) (P : U → Prop) :
    pbCount D P ≤ D.card := by
  classical
  rw [pbCount_eq_card_filter]
  exact Finset.card_filter_le D P

-- [proof->req~behavioral-reference-atoms~1]
theorem indicatorModel_both_true_iff {U : Type u} {D : Finset U} {A B : Set U}
    (M : IndicatorModel D A B) {x : U} (hx : x ∈ D) :
    M.both x = true ↔ inInter A B x := by
  rw [M.both_spec x hx, Bool.and_eq_true, M.inA_spec x hx, M.inB_spec x hx]
  rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem indicatorModel_sum_eq_pbCount {U : Type u} {D : Finset U} {A B : Set U}
    (M : IndicatorModel D A B) :
    M.sum = pbCount D (inInter A B) := by
  classical
  unfold IndicatorModel.sum pbCount
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : inInter A B x
  · have hb : M.both x = true := (indicatorModel_both_true_iff M hx).mpr h
    simp [h, hb]
  · have hb : M.both x = false := by
      cases hval : M.both x
      · rfl
      · exact absurd ((indicatorModel_both_true_iff M hx).mp hval) h
    simp [h, hb]

theorem BothCoveredBy.inter_covered {U : Type u} {D : Finset U} {A B : Set U}
    (h : BothCoveredBy D A B) : CoveredBy D (A ∩ B) :=
  Set.inter_subset_left.trans h.1

theorem coveredBy_inter_of_left {U : Type u} {D : Finset U} {A B : Set U}
    (h : CoveredBy D A) : CoveredBy D (A ∩ B) :=
  Set.inter_subset_left.trans h

theorem coveredBy_inter_of_right {U : Type u} {D : Finset U} {A B : Set U}
    (h : CoveredBy D B) : CoveredBy D (A ∩ B) :=
  Set.inter_subset_right.trans h

theorem inter_finite_of_covered {U : Type u} {D : Finset U} {A B : Set U}
    (hcov : CoveredBy D (A ∩ B)) : (A ∩ B).Finite :=
  D.finite_toSet.subset hcov

-- [proof->req~behavioral-reference-atoms~1]
/-- `Finset.card` of an intersection covered by `D` equals `pbCount D (inInter A B)`. -/
theorem finsetCard_inter_eq_pbCount {U : Type u} [DecidableEq U]
    (D A B : Finset U) (hcov : A ∩ B ⊆ D) :
    (A ∩ B).card = pbCount D (fun x => x ∈ A ∧ x ∈ B) := by
  classical
  rw [pbCount_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨hcov (Finset.mem_inter.mpr h), h⟩
  · exact And.right

-- [proof->req~behavioral-reference-atoms~1]
/-- Set `ncard` of an intersection covered by `D` equals `pbCount D (inInter A B)`. -/
theorem ncard_inter_eq_pbCount {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (A ∩ B).ncard = pbCount D (inInter A B) := by
  classical
  rw [pbCount_eq_card_filter]
  have heq : (A ∩ B) = ((D.filter (inInter A B) : Finset U) : Set U) := by
    ext x
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff,
      inInter, inSet]
    exact ⟨fun h => ⟨hcov h, h⟩, And.right⟩
  rw [heq, Set.ncard_coe_finset]

/-- `allTermsInDomain` corollary for `ncard_inter_eq_pbCount`. -/
theorem ncard_inter_eq_pbCount_of_both {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : BothCoveredBy D A B) :
    (A ∩ B).ncard = pbCount D (inInter A B) :=
  ncard_inter_eq_pbCount D A B hcov.inter_covered

-- [proof->req~behavioral-reference-atoms~1]
/-- `Set.encard` of an intersection covered by `D` equals `(pbCount D (inInter A B) : ENat)`. -/
theorem encard_inter_eq_pbCount {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (A ∩ B).encard = (pbCount D (inInter A B) : ENat) := by
  rw [← ncard_inter_eq_pbCount D A B hcov]
  exact ((inter_finite_of_covered hcov).cast_ncard_eq).symm

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact bridge to `Clafer.Constraints.finiteCard` used by `PrimitiveExpression`. -/
theorem finiteCard_inter_eq_pbCount {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    finiteCard (A ∩ B) = some ⟨(pbCount D (inInter A B) : Int)⟩ := by
  classical
  unfold finiteCard
  rw [ite_eq_left (inter_finite_of_covered hcov), ncard_inter_eq_pbCount D A B hcov]

-- [proof->req~behavioral-reference-atoms~1]
/-- Cardinality comparison `#(A ∩ B) op k` agrees with `pbCount D (inInter A B) op k`
for every `op ∈ {≤, <, ≥, >, =, ≠}` and every `k : Int` (including `k < 0`, `k = 0`,
and `k > D.card`). -/
theorem cardOp_inter_iff_pbCount {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) (op : CardOp) (k : Int) :
    op.eval ((A ∩ B).ncard : Int) k ↔ op.eval (pbCount D (inInter A B) : Int) k := by
  rw [ncard_inter_eq_pbCount D A B hcov]

/-- Boolean-channel indicator sum version of `cardOp_inter_iff_pbCount`. -/
theorem cardOp_inter_iff_indicatorSum {U : Type u} {D : Finset U} {A B : Set U}
    (M : IndicatorModel D A B) (hcov : CoveredBy D (A ∩ B)) (op : CardOp) (k : Int) :
    op.eval ((A ∩ B).ncard : Int) k ↔ op.eval (M.sum : Int) k := by
  rw [indicatorModel_sum_eq_pbCount M]
  exact cardOp_inter_iff_pbCount D A B hcov op k

/-! ### Extreme `k : Int` boundary simplifications (`k < 0`, `k = 0`, `k > D.card`) -/

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_neg_k_bounds {U : Type u} (D : Finset U) (P : U → Prop)
    {k : Int} (hk : k < 0) :
    ¬ CardOp.le.eval (pbCount D P : Int) k ∧
    ¬ CardOp.lt.eval (pbCount D P : Int) k ∧
    ¬ CardOp.eq.eval (pbCount D P : Int) k ∧
      CardOp.ge.eval (pbCount D P : Int) k ∧
      CardOp.gt.eval (pbCount D P : Int) k ∧
      CardOp.ne.eval (pbCount D P : Int) k := by
  have h0 : (0 : Int) ≤ (pbCount D P : Int) := Int.natCast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [CardOp.eval] <;> omega

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_zero_k_bounds {U : Type u} (D : Finset U) (P : U → Prop) :
    (CardOp.le.eval (pbCount D P : Int) 0 ↔ pbCount D P = 0) ∧
    ¬ CardOp.lt.eval (pbCount D P : Int) 0 ∧
      CardOp.ge.eval (pbCount D P : Int) 0 ∧
    (CardOp.gt.eval (pbCount D P : Int) 0 ↔ 1 ≤ pbCount D P) ∧
    (CardOp.eq.eval (pbCount D P : Int) 0 ↔ pbCount D P = 0) ∧
    (CardOp.ne.eval (pbCount D P : Int) 0 ↔ 1 ≤ pbCount D P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [CardOp.eval] <;> omega

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_gt_card_bounds {U : Type u} (D : Finset U) (P : U → Prop)
    {k : Int} (hk : (D.card : Int) < k) :
      CardOp.le.eval (pbCount D P : Int) k ∧
      CardOp.lt.eval (pbCount D P : Int) k ∧
      CardOp.ne.eval (pbCount D P : Int) k ∧
    ¬ CardOp.ge.eval (pbCount D P : Int) k ∧
    ¬ CardOp.gt.eval (pbCount D P : Int) k ∧
    ¬ CardOp.eq.eval (pbCount D P : Int) k := by
  have hle : (pbCount D P : Int) ≤ (D.card : Int) := Int.ofNat_le.mpr (pbCount_le_card D P)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [CardOp.eval] <;> omega

/-! ### Multiplicity quantifiers (`no`, `some`, `lone`, `one`) on `A ∩ B` -/

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_eq_zero_iff {U : Type u} (D : Finset U) (P : U → Prop) :
    pbCount D P = 0 ↔ ∀ x ∈ D, ¬ P x := by
  classical
  rw [pbCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_ge_one_iff {U : Type u} (D : Finset U) (P : U → Prop) :
    1 ≤ pbCount D P ↔ ∃ x ∈ D, P x := by
  classical
  rw [pbCount_eq_card_filter, Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_le_one_iff {U : Type u} (D : Finset U) (P : U → Prop) :
    pbCount D P ≤ 1 ↔ ∀ x ∈ D, ∀ y ∈ D, P x → P y → x = y := by
  classical
  rw [pbCount_eq_card_filter, Finset.card_le_one]
  constructor
  · intro h x hx y hy hpx hpy
    exact h x (Finset.mem_filter.mpr ⟨hx, hpx⟩) y (Finset.mem_filter.mpr ⟨hy, hpy⟩)
  · intro h x hx y hy
    rcases Finset.mem_filter.mp hx with ⟨hxD, hpx⟩
    rcases Finset.mem_filter.mp hy with ⟨hyD, hpy⟩
    exact h x hxD y hyD hpx hpy

-- [proof->req~behavioral-reference-atoms~1]
theorem pbCount_eq_one_iff {U : Type u} (D : Finset U) (P : U → Prop) :
    pbCount D P = 1 ↔ ∃ x ∈ D, P x ∧ ∀ y ∈ D, P y → y = x := by
  constructor
  · intro h
    obtain ⟨x, hxD, hpx⟩ := (pbCount_ge_one_iff D P).mp (by omega)
    have hle := (pbCount_le_one_iff D P).mp (by omega)
    exact ⟨x, hxD, hpx, fun y hyD hpy => hle y hyD x hxD hpy hpx⟩
  · rintro ⟨x, hxD, hpx, huniq⟩
    have hge : 1 ≤ pbCount D P := (pbCount_ge_one_iff D P).mpr ⟨x, hxD, hpx⟩
    have hle : pbCount D P ≤ 1 := (pbCount_le_one_iff D P).mpr fun a ha b hb hpa hpb =>
      (huniq a ha hpa).trans (huniq b hb hpb).symm
    omega

-- [proof->req~behavioral-reference-atoms~1]
/-- `no (A ∩ B)` lowers to pointwise exclusion on `D` (2-SAT clauses `!inA[i] ∨ !inB[i]`). -/
theorem no_inter_iff_pb {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    A ∩ B = ∅ ↔ ∀ x ∈ D, ¬ (x ∈ A ∧ x ∈ B) := by
  constructor
  · intro hempty x _ hmem
    have : x ∈ (∅ : Set U) := hempty ▸ hmem
    exact this
  · intro hall
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    intro hmem
    exact hall x (hcov hmem) hmem

-- [proof->req~behavioral-reference-atoms~1]
/-- 2-SAT clause form of `no (A ∩ B)` over Boolean channel variables `inA`, `inB`. -/
theorem no_inter_iff_twoSat {U : Type u} {D : Finset U} {A B : Set U}
    (M : IndicatorModel D A B) (hcov : CoveredBy D (A ∩ B)) :
    A ∩ B = ∅ ↔ ∀ x ∈ D, M.inA x = false ∨ M.inB x = false := by
  rw [no_inter_iff_pb D A B hcov]
  refine forall₂_congr fun x hx => ?_
  rw [← M.inA_spec x hx, ← M.inB_spec x hx]
  cases M.inA x <;> cases M.inB x <;> simp

-- [proof->req~behavioral-reference-atoms~1]
/-- `no (A ∩ B)` equals `pbCount D (inInter A B) = 0`. -/
theorem no_inter_iff_pbCount_zero {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    A ∩ B = ∅ ↔ pbCount D (inInter A B) = 0 := by
  rw [no_inter_iff_pb D A B hcov, pbCount_eq_zero_iff]
  rfl

-- [proof->req~behavioral-reference-atoms~1]
/-- `some (A ∩ B)` lowers to existential membership on `D` (`pbCount ≥ 1`). -/
theorem some_inter_iff_pb {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (A ∩ B).Nonempty ↔ ∃ x ∈ D, x ∈ A ∧ x ∈ B := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hcov hx, hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- `some (A ∩ B)` equals `1 ≤ pbCount D (inInter A B)`. -/
theorem some_inter_iff_pbCount_ge_one {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (A ∩ B).Nonempty ↔ 1 ≤ pbCount D (inInter A B) := by
  rw [some_inter_iff_pb D A B hcov, pbCount_ge_one_iff]
  rfl

-- [proof->req~behavioral-reference-atoms~1]
/-- Domain-restricted PB-count characterization on `D`: `pbCount D (inInter A B) ≤ 1`
iff membership in `A ∩ B` within `D` is pairwise at-most-one. Unlike
`subsingleton_inter_iff_pbCount_le_one`, this does not take `CoveredBy D (A ∩ B)` and
characterizes only the domain-restricted count rather than `(A ∩ B).Subsingleton`. -/
theorem lone_inter_iff_pb {U : Type u} (D : Finset U) (A B : Set U) :
    pbCount D (inInter A B) ≤ 1 ↔
      ∀ x ∈ D, ∀ y ∈ D, (x ∈ A ∧ x ∈ B) → (y ∈ A ∧ y ∈ B) → x = y :=
  pbCount_le_one_iff D (inInter A B)

-- [proof->req~behavioral-reference-atoms~1]
/-- Under domain coverage, `(A ∩ B).Subsingleton` is equivalent to `pbCount ≤ 1`. -/
theorem subsingleton_inter_iff_pbCount_le_one {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (A ∩ B).Subsingleton ↔ pbCount D (inInter A B) ≤ 1 := by
  rw [lone_inter_iff_pb]
  constructor
  · intro h x _ y _ hx hy
    exact h hx hy
  · intro h x hx y hy
    exact h x (hcov hx) y (hcov hy) hx hy

-- [proof->req~behavioral-reference-atoms~1]
/-- Domain-restricted PB-count characterization on `D`: `pbCount D (inInter A B) = 1`
iff `A ∩ B` has a unique member inside `D`. Unlike `unique_inter_iff_pbCount_eq_one`,
this does not take `CoveredBy D (A ∩ B)` and characterizes only the domain-restricted
count rather than `∃! x, x ∈ A ∩ B`. -/
theorem one_inter_iff_pb {U : Type u} (D : Finset U) (A B : Set U) :
    pbCount D (inInter A B) = 1 ↔
      ∃ x ∈ D, (x ∈ A ∧ x ∈ B) ∧ ∀ y ∈ D, (y ∈ A ∧ y ∈ B) → y = x :=
  pbCount_eq_one_iff D (inInter A B)

-- [proof->req~behavioral-reference-atoms~1]
/-- Under domain coverage, unique membership in `A ∩ B` is equivalent to `pbCount = 1`. -/
theorem unique_inter_iff_pbCount_eq_one {U : Type u} (D : Finset U) (A B : Set U)
    (hcov : CoveredBy D (A ∩ B)) :
    (∃! x, x ∈ A ∩ B) ↔ pbCount D (inInter A B) = 1 := by
  rw [one_inter_iff_pb]
  constructor
  · rintro ⟨x, hx, huniq⟩
    exact ⟨x, hcov hx, hx, fun y _ hy => huniq y hy⟩
  · rintro ⟨x, _, hx, huniq⟩
    exact ⟨x, hx, fun y hy => huniq y (hcov hy) hy⟩

/-! ### Missing-coverage undercounting obstruction -/

-- [proof->req~behavioral-reference-atoms~1]
/-- Missing domain coverage strictly undercounts `#(A ∩ B)`: whenever `A ∩ B` is
finite and contains an element `x₀ ∉ D`, `pbCount D (inInter A B) < (A ∩ B).ncard`. -/
theorem pbCount_undercounts_of_uncovered {U : Type u} (D : Finset U) (A B : Set U)
    (hfin : (A ∩ B).Finite) {x₀ : U} (hx₀ : x₀ ∈ A ∩ B) (hnotD : x₀ ∉ D) :
    pbCount D (inInter A B) < (A ∩ B).ncard := by
  classical
  rw [pbCount_eq_card_filter, Set.ncard_eq_toFinset_card (A ∩ B) hfin]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x₀, (Set.Finite.mem_toFinset hfin).mpr hx₀, ?_⟩
    intro hmem
    exact hnotD (Finset.mem_filter.mp hmem).1
  · intro x hx
    exact (Set.Finite.mem_toFinset hfin).mpr (Finset.mem_filter.mp hx).2

/-! ### D3 strict definedness over `Option (Set U)` and `PartialObservation.primitives` -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Strict partial intersection-cardinality comparison `#(A ∩ B) op k` over
`Option (Set U)` following adopted D3 strictness. -/
noncomputable def partialInterCard {U : Type u} (op : CardOp) (k : Int)
    (oA oB : Option (Set U)) : Option Prop :=
  (lift₂ (· ∩ ·) oA oB).bind fun S =>
    (finiteCard S).map fun c => op.eval c.down k

-- [impl->req~behavioral-reference-atoms~1]
/-- Guarded PB indicator lowering over `Option (Set U)`: evaluates `pbCount` only
when both operands are defined (`isSome`). -/
noncomputable def guardedPbInterCard {U : Type u} (D : Finset U) (op : CardOp) (k : Int)
    (oA oB : Option (Set U)) : Option Prop :=
  oA.bind fun A => oB.map fun B => op.eval (pbCount D (inInter A B) : Int) k

@[simp] theorem partialInterCard_none_left {U : Type u} (op : CardOp) (k : Int)
    (oB : Option (Set U)) :
    partialInterCard op k none oB = none := rfl

@[simp] theorem partialInterCard_none_right {U : Type u} (op : CardOp) (k : Int)
    (oA : Option (Set U)) :
    partialInterCard op k oA none = none := by
  cases oA <;> rfl

@[simp] theorem guardedPbInterCard_none_left {U : Type u} (D : Finset U)
    (op : CardOp) (k : Int) (oB : Option (Set U)) :
    guardedPbInterCard D op k none oB = none := rfl

@[simp] theorem guardedPbInterCard_none_right {U : Type u} (D : Finset U)
    (op : CardOp) (k : Int) (oA : Option (Set U)) :
    guardedPbInterCard D op k oA none = none := by
  cases oA <;> rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem partialInterCard_defined_iff {U : Type u} (op : CardOp) (k : Int)
    (oA oB : Option (Set U)) :
    (∃ p, partialInterCard op k oA oB = some p) ↔
      ∃ A B, oA = some A ∧ oB = some B ∧ (A ∩ B).Finite := by
  classical
  cases oA with
  | none => simp [partialInterCard, lift₂]
  | some A =>
    cases oB with
    | none => simp [partialInterCard, lift₂]
    | some B =>
      simp only [partialInterCard, lift₂, Option.bind_some, Option.map_some, finiteCard,
        Option.some.injEq, exists_and_left, exists_eq_left']
      by_cases hfin : (A ∩ B).Finite
      · simp only [ite_eq_left hfin, Option.map_some, Option.some.injEq]
        exact ⟨fun _ => hfin, fun _ => ⟨_, rfl⟩⟩
      · simp [hfin]

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact D3 agreement between `partialInterCard` and `guardedPbInterCard`:
holds when operands are covered by `D` whenever both are defined, and preserves
`none` whenever either operand is undefined. -/
theorem partialInterCard_eq_guardedPb_of_covered {U : Type u} (D : Finset U)
    (op : CardOp) (k : Int) (oA oB : Option (Set U))
    (hcov : ∀ A B, oA = some A → oB = some B → CoveredBy D (A ∩ B)) :
    partialInterCard op k oA oB = guardedPbInterCard D op k oA oB := by
  cases oA with
  | none => rfl
  | some A =>
    cases oB with
    | none => rfl
    | some B =>
      have hc := hcov A B rfl rfl
      simp only [partialInterCard, guardedPbInterCard, lift₂, Option.bind_some, Option.map_some,
        finiteCard_inter_eq_pbCount D A B hc]

-- [proof->req~behavioral-reference-atoms~1]
/-- Undefined operand obstruction: an undefined operand makes `#(A ∩ B) op k`
strictly undefined (`none`), never `some True` (even for tautological bounds
such as `k = 1` or `k > D.card`). -/
theorem partialInterCard_none_ne_some_true {U : Type u} (op : CardOp) (k : Int)
    (oB : Option (Set U)) :
    partialInterCard op k none oB ≠ some True := by
  simp [partialInterCard, lift₂]

/-! ### Direct bridge to `PrimitiveExpression` and `PartialObservation.primitives` -/

section PrimitiveBridge
open PrimitiveExpression

variable {k n : Nat} {U : Type u} (m : Structural.Core k) (τ : Trace (Fin k) U)
  (R : IntegerRealization U) (ρ : Environment U n) (t : Nat)

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_inter_less_eq_partialInterCard (a b : CollectionExpr (Fin k) n) (c : Int) :
    (PartialObservation.primitives m τ R).atom
        (.less (.cardinality (.inter a b)) (.literal c)) ρ t =
      partialInterCard .lt c
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t a)
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t b) := by
  simp only [PartialObservation.primitives, Atom.eval, integer, integerValue, collection,
    partialInterCard, lift₂]
  cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t a with
  | none => rfl
  | some A =>
    cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t b with
    | none => rfl
    | some B =>
      simp only [Option.bind_some, Option.map_some]
      cases finiteCard (A ∩ B) with
      | none => rfl
      | some v => rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_inter_gt_eq_partialInterCard (a b : CollectionExpr (Fin k) n) (c : Int) :
    (PartialObservation.primitives m τ R).atom
        (.less (.literal c) (.cardinality (.inter a b))) ρ t =
      partialInterCard .gt c
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t a)
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t b) := by
  simp only [PartialObservation.primitives, Atom.eval, integer, integerValue, collection,
    partialInterCard, lift₂]
  cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t a with
  | none => rfl
  | some A =>
    cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t b with
    | none => rfl
    | some B =>
      simp only [Option.bind_some, Option.map_some]
      cases finiteCard (A ∩ B) with
      | none => rfl
      | some v => rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_inter_eq_eq_partialInterCard (a b : CollectionExpr (Fin k) n) (c : Int) :
    (PartialObservation.primitives m τ R).atom
        (.integerEqual (.cardinality (.inter a b)) (.literal c)) ρ t =
      partialInterCard .eq c
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t a)
        (collection m.toEffectiveCore (Structural.observed m τ) R ρ t b) := by
  simp only [PartialObservation.primitives, Atom.eval, integer, integerValue, collection,
    partialInterCard, lift₂]
  cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t a with
  | none => rfl
  | some A =>
    cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t b with
    | none => rfl
    | some B =>
      simp only [Option.bind_some, Option.map_some]
      cases finiteCard (A ∩ B) with
      | none => rfl
      | some v => rfl

-- [proof->req~behavioral-reference-atoms~1]
/-- For `#(a ∩ b) ≤ c` encoded as `¬ (c < #(a ∩ b))` in `Formula`, an undefined
operand `a` fails `Formula.Satisfies` in BOTH source polarities under D3 strictness. -/
theorem prim_inter_le_undefined_neither (a b : CollectionExpr (Fin k) n) (c : Int)
    (hnone : collection m.toEffectiveCore (Structural.observed m τ) R ρ t a = none) :
    ¬ (Formula.not (.atom (.less (.literal c) (.cardinality (.inter a b))))).Satisfies
        τ (PartialObservation.primitives m τ R) true ρ t ∧
    ¬ (Formula.not (.atom (.less (.literal c) (.cardinality (.inter a b))))).Satisfies
        τ (PartialObservation.primitives m τ R) false ρ t := by
  apply Formula.undefined_neither
  simp [Formula.Defined, prim_inter_gt_eq_partialInterCard, hnone]

-- [proof->req~behavioral-reference-atoms~1]
/-- Under `a` and `b` defined and covered by `D`, `#(a ∩ b) ≤ c` (as `¬ (c < #(a ∩ b))`)
satisfies positive polarity iff `pbCount D (inInter A B) ≤ c`. -/
theorem prim_inter_le_satisfies_iff_pbCount (D : Finset U)
    (a b : CollectionExpr (Fin k) n) (c : Int) {A B : Set U}
    (ha : collection m.toEffectiveCore (Structural.observed m τ) R ρ t a = some A)
    (hb : collection m.toEffectiveCore (Structural.observed m τ) R ρ t b = some B)
    (hcov : CoveredBy D (A ∩ B)) :
    (Formula.not (.atom (.less (.literal c) (.cardinality (.inter a b))))).Satisfies
        τ (PartialObservation.primitives m τ R) true ρ t ↔
      CardOp.le.eval (pbCount D (inInter A B) : Int) c := by
  have hatom : (PartialObservation.primitives m τ R).atom
      (.less (.literal c) (.cardinality (.inter a b))) ρ t =
      some (CardOp.gt.eval (pbCount D (inInter A B) : Int) c) := by
    rw [prim_inter_gt_eq_partialInterCard, ha, hb,
      partialInterCard_eq_guardedPb_of_covered D .gt c (some A) (some B)
        (fun _ _ hA hB => by cases hA; cases hB; exact hcov)]
    rfl
  have hdef : (Formula.not (.atom (.less (.literal c) (.cardinality (.inter a b))))).Defined
      τ (PartialObservation.primitives m τ R) ρ t :=
    ⟨_, hatom⟩
  simp only [Formula.Satisfies, hdef, true_and, Formula.denote, polarity, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, PartialObservation.canonical, PartialObservation.complete,
    hatom, Option.getD_some, CardOp.eval]
  omega

-- [proof->req~behavioral-reference-atoms~1]
/-- Under `a` and `b` defined and covered by `D`, `some (a ∩ b)` (`Atom.inhabited (.inter a b)`)
satisfies positive polarity iff `1 ≤ pbCount D (inInter A B)`. -/
theorem prim_inter_some_satisfies_iff_pbCount (D : Finset U)
    (a b : CollectionExpr (Fin k) n) {A B : Set U}
    (ha : collection m.toEffectiveCore (Structural.observed m τ) R ρ t a = some A)
    (hb : collection m.toEffectiveCore (Structural.observed m τ) R ρ t b = some B)
    (hcov : CoveredBy D (A ∩ B)) :
    (Formula.atom (.inhabited (.inter a b))).Satisfies
        τ (PartialObservation.primitives m τ R) true ρ t ↔
      1 ≤ pbCount D (inInter A B) := by
  have hatom : (PartialObservation.primitives m τ R).atom (.inhabited (.inter a b)) ρ t =
      some (A ∩ B).Nonempty := by
    simp [PartialObservation.primitives, Atom.eval, collection, lift₂, ha, hb]
  have hdef : (Formula.atom (.inhabited (.inter a b))).Defined
      τ (PartialObservation.primitives m τ R) ρ t := ⟨_, hatom⟩
  simp only [Formula.Satisfies, hdef, true_and, Formula.denote, polarity, ↓reduceIte,
    PartialObservation.canonical, PartialObservation.complete, hatom, Option.getD_some]
  exact some_inter_iff_pbCount_ge_one D A B hcov

end PrimitiveBridge

/-! ## 2. Exact disjoint clique-cover bounds (`FiniteSetEncoding.finishSearch()`) -/

-- [proof->req~behavioral-reference-atoms~1]
/-- Pairwise-disjoint subsets inside `D` have total cardinality at most `D.card`. -/
theorem disjoint_clique_sum_le_card {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (c : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcard : ∀ i, (S i).card = c i) :
    ∑ i, c i ≤ D.card := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) S :=
    fun i _ j _ hij => hdisj hij
  have hunion_sub : Finset.univ.biUnion S ⊆ D :=
    Finset.biUnion_subset.mpr fun i _ => hsub i
  calc ∑ i, c i
      = ∑ i : Fin m, (S i).card := Finset.sum_congr rfl fun i _ => (hcard i).symm
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpw).symm
    _ ≤ D.card := Finset.card_le_card hunion_sub

-- [proof->req~behavioral-reference-atoms~1]
/-- UNSAT pruning rule: a pairwise-disjoint clique inside `D` cannot have sizes
summing strictly above `D.card`. -/
theorem disjoint_clique_unsat_of_sum_gt {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (c : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcard : ∀ i, (S i).card = c i)
    (hgt : D.card < ∑ i, c i) : False :=
  Nat.not_lt_of_ge (disjoint_clique_sum_le_card D S c hsub hdisj hcard) hgt

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact-cover union identity: when pairwise-disjoint subsets inside `D` have
sizes summing to `D.card`, their disjoint union is literally `D`. -/
theorem disjoint_clique_biUnion_eq_domain {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (c : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcard : ∀ i, (S i).card = c i)
    (hsum : ∑ i, c i = D.card) :
    Finset.univ.biUnion S = D := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) S :=
    fun i _ j _ hij => hdisj hij
  have hunion_sub : Finset.univ.biUnion S ⊆ D :=
    Finset.biUnion_subset.mpr fun i _ => hsub i
  have hunion_card : (Finset.univ.biUnion S).card = D.card := by
    rw [Finset.card_biUnion hpw]
    calc ∑ i : Fin m, (S i).card = ∑ i, c i := Finset.sum_congr rfl fun i _ => hcard i
      _ = D.card := hsum
  exact Finset.eq_of_subset_of_card_le hunion_sub (le_of_eq hunion_card.symm)

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact clique-cover theorem: if pairwise-disjoint subsets inside `D` have sizes
summing to `D.card`, every element of `D` belongs to some `S i`. -/
theorem disjoint_clique_exact_cover {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (c : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcard : ∀ i, (S i).card = c i)
    (hsum : ∑ i, c i = D.card) :
    ∀ x ∈ D, ∃ i, x ∈ S i := by
  intro x hx
  rw [← disjoint_clique_biUnion_eq_domain D S c hsub hdisj hcard hsum] at hx
  obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, hxi⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Stronger exact-partition theorem: under exact saturation `∑ i, c i = D.card`,
every element of `D` belongs to a *unique* clique member `S i` (so `∑ i, inS[i][x] = 1`). -/
theorem disjoint_clique_exact_unique_cover {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (c : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcard : ∀ i, (S i).card = c i)
    (hsum : ∑ i, c i = D.card) :
    ∀ x ∈ D, ∃! i, x ∈ S i := by
  intro x hx
  obtain ⟨i, hxi⟩ := disjoint_clique_exact_cover D S c hsub hdisj hcard hsum x hx
  refine ⟨i, hxi, fun j hxj => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hxj hxi

-- [proof->req~behavioral-reference-atoms~1]
/-- Lower-bound clique generalization: even when only cardinality lower bounds
`lo i ≤ (S i).card` are known, `∑ i, lo i ≤ D.card`. -/
theorem disjoint_clique_lower_sum_le_card {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (lo : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hlo : ∀ i, lo i ≤ (S i).card) :
    ∑ i, lo i ≤ D.card := by
  have h1 : ∑ i, lo i ≤ ∑ i, (S i).card := Finset.sum_le_sum fun i _ => hlo i
  have h2 : ∑ i, (S i).card ≤ D.card :=
    disjoint_clique_sum_le_card D S (fun i => (S i).card) hsub hdisj (fun _ => rfl)
  exact le_trans h1 h2

-- [proof->req~behavioral-reference-atoms~1]
/-- Lower-bound saturation tightening: if `∀ i, lo i ≤ (S i).card` and
`∑ i, lo i = D.card`, then every clique member is pinned to `(S i).card = lo i`
AND every element of `D` is uniquely covered. -/
theorem disjoint_clique_lower_exact_tight {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U) (lo : Fin m → Nat)
    (hsub : ∀ i, S i ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hlo : ∀ i, lo i ≤ (S i).card)
    (hsum : ∑ i, lo i = D.card) :
    (∀ i, (S i).card = lo i) ∧ (∀ x ∈ D, ∃! i, x ∈ S i) := by
  have hcard_le : ∑ i, (S i).card ≤ D.card :=
    disjoint_clique_sum_le_card D S (fun i => (S i).card) hsub hdisj (fun _ => rfl)
  have hsum_eq : ∑ i, (S i).card = ∑ i, lo i :=
    le_antisymm (hsum ▸ hcard_le) (Finset.sum_le_sum fun i _ => hlo i)
  have hpin : ∀ i, (S i).card = lo i := by
    intro i
    by_contra hne
    have hlt : lo i < (S i).card := lt_of_le_of_ne (hlo i) (Ne.symm hne)
    have hstrict : ∑ j, lo j < ∑ j, (S j).card :=
      Finset.sum_lt_sum (fun j _ => hlo j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  exact ⟨hpin, disjoint_clique_exact_unique_cover D S lo hsub hdisj hpin hsum⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Bridge from Section 1 (`no (S i ∩ S j)`) to Section 2 (`Pairwise Disjoint`):
if every pair `i ≠ j` satisfies `pbCount D (inInter (S i) (S j)) = 0` inside `D`,
the clique is pairwise disjoint. -/
theorem pairwise_disjoint_of_pbCount_zero {U : Type u} [DecidableEq U] {m : Nat}
    (D : Finset U) (S : Fin m → Finset U)
    (hsub : ∀ i, S i ⊆ D)
    (hno : ∀ i j, i ≠ j → pbCount D (inInter (S i : Set U) (S j : Set U)) = 0) :
    Pairwise fun i j => Disjoint (S i) (S j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hzero := (pbCount_eq_zero_iff D (inInter (S i : Set U) (S j : Set U))).mp (hno i j hij)
  exact hzero x (hsub i hxi) ⟨hxi, hxj⟩

/-! ## 3. Strictly monotonic lookup comparison rewrites (`recordMonotonicSearchCompare()`) -/

section MonotonicLookup

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `<` on `D`. -/
theorem strictMonoOn_lt_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a < f b ↔ a < b :=
  hf.lt_iff_lt ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `≤` on `D`. -/
theorem strictMonoOn_le_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≤ f b ↔ a ≤ b :=
  hf.le_iff_le ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `=` on `D`. -/
theorem strictMonoOn_eq_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a = f b ↔ a = b :=
  ⟨fun h => hf.injOn ha hb h, congrArg f⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `≠` on `D`. -/
theorem strictMonoOn_ne_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≠ f b ↔ a ≠ b :=
  not_congr (strictMonoOn_eq_iff hf ha hb)

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `>` on `D`. -/
theorem strictMonoOn_gt_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a > f b ↔ a > b :=
  strictMonoOn_lt_iff hf hb ha

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly increasing lookup preserves `≥` on `D`. -/
theorem strictMonoOn_ge_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≥ f b ↔ a ≥ b :=
  strictMonoOn_le_iff hf hb ha

-- [proof->req~behavioral-reference-atoms~1]
/-- Unified `CardOp` rewrite for `StrictMonoOn f D`: all six operators are preserved. -/
theorem strictMonoOn_cardOp_iff {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    (op : CardOp) {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    op.evalOrder (f a) (f b) ↔ op.evalOrder a b := by
  cases op with
  | le => exact strictMonoOn_le_iff hf ha hb
  | lt => exact strictMonoOn_lt_iff hf ha hb
  | ge => exact strictMonoOn_ge_iff hf ha hb
  | gt => exact strictMonoOn_gt_iff hf ha hb
  | eq => exact strictMonoOn_eq_iff hf ha hb
  | ne => exact strictMonoOn_ne_iff hf ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup flips `<` to `>` on `D`. -/
theorem strictAntiOn_lt_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a < f b ↔ b < a :=
  hf.lt_iff_gt ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup flips `≤` to `≥` on `D`. -/
theorem strictAntiOn_le_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≤ f b ↔ b ≤ a :=
  hf.le_iff_ge ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup preserves `=` on `D`. -/
theorem strictAntiOn_eq_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a = f b ↔ a = b :=
  ⟨fun h => hf.injOn ha hb h, congrArg f⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup preserves `≠` on `D`. -/
theorem strictAntiOn_ne_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≠ f b ↔ a ≠ b :=
  not_congr (strictAntiOn_eq_iff hf ha hb)

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup flips `>` to `<` on `D`. -/
theorem strictAntiOn_gt_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a > f b ↔ a < b :=
  strictAntiOn_lt_iff hf hb ha

-- [proof->req~behavioral-reference-atoms~1]
/-- Strictly decreasing lookup flips `≥` to `≤` on `D`. -/
theorem strictAntiOn_ge_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    f a ≥ f b ↔ a ≤ b :=
  strictAntiOn_le_iff hf hb ha

-- [proof->req~behavioral-reference-atoms~1]
/-- Unified `CardOp` rewrite for `StrictAntiOn f D`: flips `< ↔ >`, `≤ ↔ ≥`,
and preserves `=` and `≠`. -/
theorem strictAntiOn_cardOp_iff {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    (op : CardOp) {a b : α} (ha : a ∈ D) (hb : b ∈ D) :
    op.evalOrder (f a) (f b) ↔ op.flip.evalOrder a b := by
  cases op with
  | le => exact strictAntiOn_le_iff hf ha hb
  | lt => exact strictAntiOn_lt_iff hf ha hb
  | ge => exact strictAntiOn_ge_iff hf ha hb
  | gt => exact strictAntiOn_gt_iff hf ha hb
  | eq => exact strictAntiOn_eq_iff hf ha hb
  | ne => exact strictAntiOn_ne_iff hf ha hb

-- [proof->req~behavioral-reference-atoms~1]
/-- Plateau obstruction: any pair `a < b` with `f a = f b` (even inside a
non-strict `MonotoneOn f D` lookup table) breaks ALL SIX comparison rewrites. -/
theorem plateau_breaks_all_cardOps {f : α → β} {a b : α}
    (hlt : a < b) (heq : f a = f b) :
    ¬ (f a < f b ↔ a < b) ∧
    ¬ (f b ≤ f a ↔ b ≤ a) ∧
    ¬ (f a = f b ↔ a = b) ∧
    ¬ (f a ≠ f b ↔ a ≠ b) ∧
    ¬ (f b > f a ↔ b > a) ∧
    ¬ (f a ≥ f b ↔ a ≥ b) := by
  have hne : a ≠ b := ne_of_lt hlt
  have hnot_le : ¬ b ≤ a := not_le_of_gt hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : f a < f a := heq ▸ h.mpr hlt
    exact lt_irrefl _ this
  · intro h
    exact hnot_le (h.mp (le_of_eq heq.symm))
  · intro h
    exact hne (h.mp heq)
  · intro h
    exact (h.mpr hne) heq
  · intro h
    have : f a < f a := heq ▸ h.mpr hlt
    exact lt_irrefl _ this
  · intro h
    exact hnot_le (h.mp (le_of_eq heq.symm))

-- [proof->req~behavioral-reference-atoms~1]
/-- Finite index table criterion: `f : Fin n → β` is strictly increasing iff
every adjacent entry strictly increases. -/
theorem strictMono_fin_iff_adjacent {n : Nat} (f : Fin n → β) :
    StrictMono f ↔ ∀ (i : Nat) (hi : i + 1 < n), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩ := by
  constructor
  · intro hf i hi
    exact hf (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  · intro hadj a b hab
    change a.val < b.val at hab
    have hstep : ∀ d (hd : a.val + d + 1 < n),
        f a < f ⟨a.val + d + 1, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using hadj a.val hd
      | succ d ih =>
        intro hd
        have h1 : f a < f ⟨a.val + d + 1, by omega⟩ := ih (by omega)
        have h2 : f ⟨a.val + d + 1, by omega⟩ < f ⟨a.val + d + 1 + 1, hd⟩ :=
          hadj (a.val + d + 1) hd
        exact lt_trans h1 h2
    have hdiff : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
    have hlt := hstep (b.val - a.val - 1) (hdiff.symm ▸ b.isLt)
    have hbeq : (⟨a.val + (b.val - a.val - 1) + 1, hdiff.symm ▸ b.isLt⟩ : Fin n) = b :=
      Fin.ext hdiff
    simpa [hbeq] using hlt

-- [proof->req~behavioral-reference-atoms~1]
/-- Finite index table criterion: `f : Fin n → β` is strictly decreasing iff
every adjacent entry strictly decreases. -/
theorem strictAnti_fin_iff_adjacent {n : Nat} (f : Fin n → β) :
    StrictAnti f ↔ ∀ (i : Nat) (hi : i + 1 < n), f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩ := by
  constructor
  · intro hf i hi
    exact hf (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  · intro hadj a b hab
    change a.val < b.val at hab
    have hstep : ∀ d (hd : a.val + d + 1 < n),
        f ⟨a.val + d + 1, hd⟩ < f a := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using hadj a.val hd
      | succ d ih =>
        intro hd
        have h1 : f ⟨a.val + d + 1 + 1, hd⟩ < f ⟨a.val + d + 1, by omega⟩ :=
          hadj (a.val + d + 1) hd
        have h2 : f ⟨a.val + d + 1, by omega⟩ < f a := ih (by omega)
        exact lt_trans h1 h2
    have hdiff : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
    have hlt := hstep (b.val - a.val - 1) (hdiff.symm ▸ b.isLt)
    have hbeq : (⟨a.val + (b.val - a.val - 1) + 1, hdiff.symm ▸ b.isLt⟩ : Fin n) = b :=
      Fin.ext hdiff
    simpa [hbeq] using hlt

-- [proof->req~behavioral-reference-atoms~1]
/-- D3 strict definedness preservation for monotonic lookup comparison rewrites:
lifting `op.evalOrder (f a) (f b)` over `Option α` agrees with lifting
`op.evalOrder a b` whenever defined operands lie in `D`, and preserves `none`
when either operand is undefined. -/
theorem partial_strictMonoOn_cardOp_eq {f : α → β} {D : Set α} (hf : StrictMonoOn f D)
    (op : CardOp) (oa ob : Option α)
    (ha : ∀ a, oa = some a → a ∈ D) (hb : ∀ b, ob = some b → b ∈ D) :
    (oa.bind fun a => ob.map fun b => op.evalOrder (f a) (f b)) =
      (oa.bind fun a => ob.map fun b => op.evalOrder a b) := by
  cases oa with
  | none => rfl
  | some a =>
    cases ob with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, Option.map_some]
      exact congrArg some (propext (strictMonoOn_cardOp_iff hf op (ha a rfl) (hb b rfl)))

-- [proof->req~behavioral-reference-atoms~1]
/-- D3 strict definedness preservation for strictly decreasing lookup rewrites. -/
theorem partial_strictAntiOn_cardOp_eq {f : α → β} {D : Set α} (hf : StrictAntiOn f D)
    (op : CardOp) (oa ob : Option α)
    (ha : ∀ a, oa = some a → a ∈ D) (hb : ∀ b, ob = some b → b ∈ D) :
    (oa.bind fun a => ob.map fun b => op.evalOrder (f a) (f b)) =
      (oa.bind fun a => ob.map fun b => op.flip.evalOrder a b) := by
  cases oa with
  | none => rfl
  | some a =>
    cases ob with
    | none => rfl
    | some b =>
      simp only [Option.bind_some, Option.map_some]
      exact congrArg some (propext (strictAntiOn_cardOp_iff hf op (ha a rfl) (hb b rfl)))

end MonotonicLookup

end Clafer.Behavioral.FiniteSetIntersection
