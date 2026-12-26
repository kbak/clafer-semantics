module

public import Clafer.Behavioral.PartialCompatibility

/-!
# Filtered comprehension aggregates and D3 guarded-sum lowering boundaries

Issue gsdlab/clafer-semantics#441 (related to gsdlab/chocosolver#198). Formalizes
filtered integer comprehension aggregates `sum v : D where P(v) | e(v)` and
`product v : D where P(v) | e(v)` over the existing `Aggregate.Fold` and
`PrimitiveExpression` / `PartialObservation` behavioral semantics without
breaking existing `IntegerExpr` inductives.

Key semantic boundaries:
- Domain finiteness (`S.Finite`) and filter definedness (`∀ x ∈ S, (pred x).isSome`)
  are checked strictly across the entire domain `S` (D3 strict filter definedness).
- Body definedness (`(value x).isSome`) is required ONLY on selected elements
  (`pred x = some True`); unselected elements with `value x = none` do NOT
  invalidate the aggregate.
- Exact unconditional equivalence with non-strict guarded-term lowering
  `Aggregate.Fold.eval op S (fun x => guardedTerm op (pred x) (value x))`.
- Naive D3-strict `ite` lowering (`strictIteTerm`, requiring both `p` and `v`
  defined) agrees whenever `value` is total on `S`, and is unsound in general
  when an unselected element has `value x = none`.
- Exact equivalence with folding over an inverted **set** reference
  (`hosted -> VM *`), justified structurally by `Structural.Keys` injectivity
  (and failing for bag references `->>`).
-/

@[expose] public section
namespace Clafer.Behavioral.Aggregate
open scoped BigOperators

universe u
variable {H : Type u}

-- [impl->req~behavioral-integer-aggregates~1]
/-- Additive (`0`) and multiplicative (`1`) neutral elements for `Fold`. -/
def Fold.identity : Fold → Int
  | .sum => 0
  | .product => 1

@[simp] theorem Fold.identity_sum : Fold.sum.identity = 0 := rfl
@[simp] theorem Fold.identity_product : Fold.product.identity = 1 := rfl

-- [impl->req~behavioral-integer-aggregates~1]
/-- Filtered comprehension fold `sum/product v : S where pred v | value v`.
Requires a finite domain `S`, a defined filter predicate `pred x` on every
`x ∈ S` (strict filter definedness), and a defined integer `value x` on every
selected element `x ∈ S` with `pred x = some True` (non-strict on filtered-out
elements). An empty selected set evaluates to `op.identity`. -/
noncomputable def Fold.evalFiltered (op : Fold) (S : Set H)
    (pred : H → Option Prop) (value : H → Option Int) : Option Int := by
  classical
  exact if hS : S.Finite then
    if (∀ x ∈ S, (pred x).isSome) ∧ (∀ x ∈ S, pred x = some True → (value x).isSome) then
      let hSel : ({x ∈ S | pred x = some True}).Finite := hS.subset (fun _ hx => hx.1)
      some (match op with
        | .sum => ∑ x ∈ hSel.toFinset, (value x).getD 0
        | .product => ∏ x ∈ hSel.toFinset, (value x).getD 0)
    else none
  else none

end Clafer.Behavioral.Aggregate

namespace Clafer.Behavioral.FilteredAggregate
open Aggregate
open scoped BigOperators

universe u v w
variable {H : Type u} {K : Type v} {Server : Type w}

-- [impl->req~behavioral-integer-aggregates~1]
/-- Non-strict guarded term for lowering a filtered comprehension fold over `S`:
strict in the filter condition `p`, evaluating `v` only when `p = some P` with
`P` true, and returning `some op.identity` without inspecting `v` when `¬ P`. -/
noncomputable def guardedTerm (op : Fold) (p : Option Prop) (v : Option Int) : Option Int := by
  classical
  exact match p with
    | none => none
    | some P => if P then v else some op.identity

-- [impl->req~behavioral-integer-aggregates~1]
/-- Naive D3-strict `if-then-else` lowering term (`if P then v else op.identity`):
requires BOTH the condition `p` and the body `v` to be defined, even when `¬ P`. -/
noncomputable def strictIteTerm (op : Fold) (p : Option Prop) (v : Option Int) : Option Int := by
  classical
  exact p.bind (fun P => v.map (fun n => if P then n else op.identity))

@[simp] theorem guardedTerm_none (op : Fold) (v : Option Int) :
    guardedTerm op none v = none := rfl

theorem guardedTerm_some_true (op : Fold) {P : Prop} (hP : P) (v : Option Int) :
    guardedTerm op (some P) v = v := by
  classical
  simp [guardedTerm, hP]

theorem guardedTerm_some_false (op : Fold) {P : Prop} (hP : ¬ P) (v : Option Int) :
    guardedTerm op (some P) v = some op.identity := by
  classical
  simp [guardedTerm, hP]

theorem guardedTerm_isSome_iff (op : Fold) (p : Option Prop) (v : Option Int) :
    (guardedTerm op p v).isSome ↔ p.isSome ∧ (p = some True → v.isSome) := by
  classical
  cases p with
  | none => simp [guardedTerm]
  | some P =>
    by_cases hP : P
    · have hPt : P = True := propext (iff_true_intro hP)
      subst hPt
      simp [guardedTerm]
    · simp [guardedTerm, hP]

@[simp] theorem strictIteTerm_none_left (op : Fold) (v : Option Int) :
    strictIteTerm op none v = none := rfl

@[simp] theorem strictIteTerm_none_right (op : Fold) (p : Option Prop) :
    strictIteTerm op p none = none := by
  classical
  cases p <;> rfl

theorem strictIteTerm_some_some (op : Fold) (P : Prop) (n : Int) :
    strictIteTerm op (some P) (some n) = some (by classical exact if P then n else op.identity) :=
  rfl

theorem strictIteTerm_isSome_iff (op : Fold) (p : Option Prop) (v : Option Int) :
    (strictIteTerm op p v).isSome ↔ p.isSome ∧ v.isSome := by
  classical
  cases p <;> cases v <;> simp [strictIteTerm]

-- [proof->req~behavioral-integer-aggregates~1]
theorem guardedTerm_eq_strictIteTerm_of_isSome (op : Fold) (p : Option Prop) {v : Option Int}
    (hv : v.isSome) : guardedTerm op p v = strictIteTerm op p v := by
  classical
  cases v with
  | none => simp at hv
  | some n =>
    cases p with
    | none => rfl
    | some P =>
      by_cases hP : P <;> simp [guardedTerm, strictIteTerm, hP]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Exact necessary and sufficient definedness characterization of `Fold.evalFiltered`. -/
theorem foldFiltered_defined_iff (op : Fold) (S : Set H)
    (pred : H → Option Prop) (value : H → Option Int) :
    (∃ n, op.evalFiltered S pred value = some n) ↔
      S.Finite ∧ (∀ x ∈ S, (pred x).isSome) ∧
        (∀ x ∈ S, pred x = some True → (value x).isSome) := by
  classical
  unfold Fold.evalFiltered
  split <;> simp_all

theorem foldFiltered_finite (op : Fold) {S : Set H} (hS : S.Finite)
    (pred : H → Option Prop) (value : H → Option Int)
    (hpred : ∀ x ∈ S, (pred x).isSome)
    (hval : ∀ x ∈ S, pred x = some True → (value x).isSome) :
    let hSel : ({x ∈ S | pred x = some True}).Finite := hS.subset (fun _ hx => hx.1)
    op.evalFiltered S pred value = some (match op with
      | .sum => ∑ x ∈ hSel.toFinset, (value x).getD 0
      | .product => ∏ x ∈ hSel.toFinset, (value x).getD 0) := by
  classical
  have hdef : (∀ x ∈ S, (pred x).isSome) ∧
      (∀ x ∈ S, pred x = some True → (value x).isSome) :=
    ⟨hpred, hval⟩
  dsimp only
  simp only [Fold.evalFiltered, dite_eq_left hS, ite_eq_left hdef]

@[simp] theorem foldFiltered_empty (op : Fold) (pred : H → Option Prop)
    (value : H → Option Int) :
    op.evalFiltered ∅ pred value = some op.identity := by
  classical
  cases op <;> simp [Fold.evalFiltered, Fold.identity]

theorem foldFiltered_empty_selected (op : Fold) {S : Set H} (hS : S.Finite)
    (pred : H → Option Prop) (value : H → Option Int)
    (hpred : ∀ x ∈ S, (pred x).isSome)
    (hnone : ∀ x ∈ S, pred x ≠ some True) :
    op.evalFiltered S pred value = some op.identity := by
  classical
  have hval : ∀ x ∈ S, pred x = some True → (value x).isSome :=
    fun x hx hp => (hnone x hx hp).elim
  rw [foldFiltered_finite op hS pred value hpred hval]
  have hempty : (hS.subset (fun _ (hx : _ ∈ {x ∈ S | pred x = some True}) => hx.1)).toFinset = ∅ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false, not_and]
    exact fun hx => hnone x hx
  cases op <;> simp [hempty, Fold.identity]

theorem foldFiltered_infinite (op : Fold) {S : Set H} (hS : S.Infinite)
    (pred : H → Option Prop) (value : H → Option Int) :
    op.evalFiltered S pred value = none := by
  classical
  simp [Fold.evalFiltered, hS]

-- [proof->req~behavioral-integer-aggregates~1]
/-- An undefined filter on any domain member invalidates the entire filtered fold,
even if `value x` is defined (e.g., `some 0`). -/
theorem filter_missing_invalidates_fold (op : Fold) {S : Set H}
    (pred : H → Option Prop) (value : H → Option Int)
    {x : H} (hx : x ∈ S) (hmissing : pred x = none) :
    op.evalFiltered S pred value = none := by
  classical
  have bad : ¬ ((∀ y ∈ S, (pred y).isSome) ∧
      (∀ y ∈ S, pred y = some True → (value y).isSome)) := by
    rintro ⟨hp, _⟩
    simpa [hmissing] using hp x hx
  simp [Fold.evalFiltered, bad]

theorem selected_missing_invalidates_fold (op : Fold) {S : Set H}
    (pred : H → Option Prop) (value : H → Option Int)
    {x : H} (hx : x ∈ S) (hsel : pred x = some True) (hmissing : value x = none) :
    op.evalFiltered S pred value = none := by
  classical
  have bad : ¬ ((∀ y ∈ S, (pred y).isSome) ∧
      (∀ y ∈ S, pred y = some True → (value y).isSome)) := by
    rintro ⟨_, hv⟩
    simpa [hmissing] using hv x hx hsel
  simp [Fold.evalFiltered, bad]

theorem fold_congr (op : Fold) {S : Set H} {v₁ v₂ : H → Option Int}
    (h : ∀ x ∈ S, v₁ x = v₂ x) :
    op.eval S v₁ = op.eval S v₂ := by
  classical
  unfold Fold.eval
  split
  · next hS =>
    have hiff : (∀ x ∈ S, (v₁ x).isSome) ↔ (∀ x ∈ S, (v₂ x).isSome) :=
      forall₂_congr fun x hx => by rw [h x hx]
    by_cases hd : ∀ x ∈ S, (v₁ x).isSome
    · have hd₂ : ∀ x ∈ S, (v₂ x).isSome := hiff.mp hd
      simp only [ite_eq_left hd, ite_eq_left hd₂]
      congr 1
      cases op with
      | sum =>
        apply Finset.sum_congr rfl
        intro x hx
        rw [h x (hS.mem_toFinset.mp hx)]
      | product =>
        apply Finset.prod_congr rfl
        intro x hx
        rw [h x (hS.mem_toFinset.mp hx)]
    · have hnd₂ : ¬ ∀ x ∈ S, (v₂ x).isSome := mt hiff.mpr hd
      simp [hd, hnd₂]
  · rfl

-- [proof->req~behavioral-integer-aggregates~1]
/-- When `S` is finite and `pred` is defined on all of `S`, `evalFiltered` agrees
identically with `Fold.eval` over the selected subset `{x ∈ S | pred x = some True}`. -/
theorem foldFiltered_eq_fold_selected (op : Fold) {S : Set H} (hS : S.Finite)
    (pred : H → Option Prop) (value : H → Option Int)
    (hpred : ∀ x ∈ S, (pred x).isSome) :
    op.evalFiltered S pred value = op.eval {x ∈ S | pred x = some True} value := by
  classical
  have hSel : ({x ∈ S | pred x = some True}).Finite := hS.subset (fun _ hx => hx.1)
  by_cases hval : ∀ x ∈ S, pred x = some True → (value x).isSome
  · have hvalSel : ∀ x ∈ ({x ∈ S | pred x = some True} : Set H), (value x).isSome :=
      fun x hx => hval x hx.1 hx.2
    rw [foldFiltered_finite op hS pred value hpred hval, fold_finite op hSel value hvalSel]
    have hfinset : (hS.subset (fun _ (hx : _ ∈ {x ∈ S | pred x = some True}) => hx.1)).toFinset =
        hSel.toFinset := by
      ext x; simp
    rw [hfinset]
    rfl
  · have hnd1 : ¬ ((∀ x ∈ S, (pred x).isSome) ∧
        (∀ x ∈ S, pred x = some True → (value x).isSome)) := fun h => hval h.2
    have hnd2 : ¬ ∀ x ∈ ({x ∈ S | pred x = some True} : Set H), (value x).isSome :=
      fun h => hval (fun x hx hp => h x ⟨hx, hp⟩)
    unfold Fold.evalFiltered Fold.eval
    simp only [dite_eq_left hS, dite_eq_left hSel, ite_eq_right hnd1, ite_eq_right hnd2]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Unconditional exact equivalence between `Fold.evalFiltered` and folding
`guardedTerm` over the full domain `S`. Covers both `sum` and `product`, finite
and infinite `S`, undefined filters, and missing values on filtered-out elements. -/
theorem foldFiltered_eq_guarded_sum (op : Fold) (S : Set H)
    (pred : H → Option Prop) (value : H → Option Int) :
    op.evalFiltered S pred value =
      op.eval S (fun x => guardedTerm op (pred x) (value x)) := by
  classical
  by_cases hS : S.Finite
  · let selected : Set H := {x ∈ S | pred x = some True}
    have hSel : selected.Finite := hS.subset (fun _ hx => hx.1)
    have hdef_iff :
        ((∀ x ∈ S, (pred x).isSome) ∧ (∀ x ∈ S, pred x = some True → (value x).isSome)) ↔
          (∀ x ∈ S, (guardedTerm op (pred x) (value x)).isSome) := by
      constructor
      · rintro ⟨hp, hv⟩ x hx
        exact (guardedTerm_isSome_iff op (pred x) (value x)).mpr
          ⟨hp x hx, fun htrue => hv x hx htrue⟩
      · intro hg
        refine ⟨fun x hx => ((guardedTerm_isSome_iff op (pred x) (value x)).mp (hg x hx)).1,
          fun x hx htrue => ((guardedTerm_isSome_iff op (pred x) (value x)).mp (hg x hx)).2 htrue⟩
    by_cases hdef : (∀ x ∈ S, (pred x).isSome) ∧ (∀ x ∈ S, pred x = some True → (value x).isSome)
    · have hg : ∀ x ∈ S, (guardedTerm op (pred x) (value x)).isSome := hdef_iff.mp hdef
      rw [foldFiltered_finite op hS pred value hdef.1 hdef.2,
          fold_finite op hS _ hg]
      congr 1
      have hsub : hSel.toFinset ⊆ hS.toFinset := by
        intro x hx
        exact hS.mem_toFinset.mpr (hSel.mem_toFinset.mp hx).1
      have hagree : ∀ x ∈ hSel.toFinset,
          (value x).getD 0 = (guardedTerm op (pred x) (value x)).getD 0 := by
        intro x hx
        have hp : pred x = some True := (hSel.mem_toFinset.mp hx).2
        rw [hp, guardedTerm_some_true op trivial]
      have hout : ∀ x ∈ hS.toFinset, x ∉ hSel.toFinset →
          (guardedTerm op (pred x) (value x)).getD 0 = op.identity := by
        intro x hx hnsel
        have hxS : x ∈ S := hS.mem_toFinset.mp hx
        have hne : pred x ≠ some True := fun hp => hnsel (hSel.mem_toFinset.mpr ⟨hxS, hp⟩)
        cases hpx : pred x with
        | none =>
          have := hdef.1 x hxS
          simp [hpx] at this
        | some P =>
          have hnP : ¬ P := fun hP => hne (by rw [hpx, propext (iff_true_intro hP)])
          rw [guardedTerm_some_false op hnP]
          rfl
      cases op with
      | sum =>
        symm
        rw [← Finset.sum_subset hsub (fun x hx hnsel => hout x hx hnsel)]
        exact Finset.sum_congr rfl (fun x hx => (hagree x hx).symm)
      | product =>
        symm
        rw [← Finset.prod_subset hsub (fun x hx hnsel => hout x hx hnsel)]
        exact Finset.prod_congr rfl (fun x hx => (hagree x hx).symm)
    · have hng : ¬ ∀ x ∈ S, (guardedTerm op (pred x) (value x)).isSome := mt hdef_iff.mpr hdef
      unfold Fold.evalFiltered Fold.eval
      simp only [dite_eq_left hS, ite_eq_right hdef, ite_eq_right hng]
  · rw [foldFiltered_infinite op hS, fold_infinite op hS]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Extensionality for `Fold.evalFiltered`: `value₁` and `value₂` only need to
agree on selected elements (`pred₁ x = some True`). -/
theorem foldFiltered_congr (op : Fold) {S : Set H}
    {pred₁ pred₂ : H → Option Prop} {value₁ value₂ : H → Option Int}
    (hpred : ∀ x ∈ S, pred₁ x = pred₂ x)
    (hval : ∀ x ∈ S, pred₁ x = some True → value₁ x = value₂ x) :
    op.evalFiltered S pred₁ value₁ = op.evalFiltered S pred₂ value₂ := by
  rw [foldFiltered_eq_guarded_sum, foldFiltered_eq_guarded_sum]
  apply fold_congr op
  intro x hx
  rw [← hpred x hx]
  cases hp : pred₁ x with
  | none => rfl
  | some P =>
    by_cases hP : P
    · have hPt : P = True := propext (iff_true_intro hP)
      subst hPt
      rw [guardedTerm_some_true op trivial, guardedTerm_some_true op trivial]
      exact hval x hx hp
    · rw [guardedTerm_some_false op hP, guardedTerm_some_false op hP]

-- [proof->req~behavioral-integer-aggregates~1]
/-- When `value` is defined on every member of `S`, naive D3-strict `ite`
lowering agrees identically with `Fold.evalFiltered`. -/
theorem foldFiltered_eq_strictIte_of_total (op : Fold) (S : Set H)
    (pred : H → Option Prop) (value : H → Option Int)
    (htotal : ∀ x ∈ S, (value x).isSome) :
    op.evalFiltered S pred value =
      op.eval S (fun x => strictIteTerm op (pred x) (value x)) := by
  rw [foldFiltered_eq_guarded_sum]
  exact fold_congr op (fun x hx => guardedTerm_eq_strictIteTerm_of_isSome op (pred x) (htotal x hx))

-- [proof->req~behavioral-integer-aggregates~1]
/-- Any element `x ∈ S` with `value x = none` (even if filtered out by `pred x = some False`)
invalidates naive D3-strict `ite` lowering. -/
theorem strictIte_missing_of_any_none (op : Fold) {S : Set H}
    (pred : H → Option Prop) (value : H → Option Int)
    {x : H} (hx : x ∈ S) (hmissing : value x = none) :
    op.eval S (fun y => strictIteTerm op (pred y) (value y)) = none := by
  apply fold_missing op _ hx
  simp [hmissing]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Partition additivity for filtered sums: when `pred` is defined on all of `S`,
summing over `pred` and over its classical complement `pred.map Not` recovers
the unfiltered sum over `S` (including infinite domains and missing body values). -/
theorem foldFiltered_partition_add (S : Set H)
    (pred : H → Option Prop) (value : H → Option Int)
    (hpred : ∀ x ∈ S, (pred x).isSome) :
    Arithmetic.Binary.add.eval
      (Fold.sum.evalFiltered S pred value)
      (Fold.sum.evalFiltered S (fun x => (pred x).map Not) value) =
      Fold.sum.eval S value := by
  classical
  by_cases hS : S.Finite
  · by_cases hval : ∀ x ∈ S, (value x).isSome
    · have hpred_not : ∀ x ∈ S, ((pred x).map Not).isSome := fun x hx => by
        cases hpx : pred x with
        | none => simpa [hpx] using hpred x hx
        | some P => rfl
      have hgt1 : ∀ x ∈ S, (guardedTerm .sum (pred x) (value x)).isSome := fun x hx =>
        (guardedTerm_isSome_iff .sum (pred x) (value x)).mpr ⟨hpred x hx, fun _ => hval x hx⟩
      have hgt2 : ∀ x ∈ S, (guardedTerm .sum ((pred x).map Not) (value x)).isSome := fun x hx =>
        (guardedTerm_isSome_iff .sum ((pred x).map Not) (value x)).mpr ⟨hpred_not x hx, fun _ => hval x hx⟩
      rw [foldFiltered_eq_guarded_sum, foldFiltered_eq_guarded_sum,
          fold_finite .sum hS _ hgt1, fold_finite .sum hS _ hgt2, fold_finite .sum hS value hval]
      simp only [Arithmetic.Binary.eval, Arithmetic.Binary.apply, Option.bind_some, Option.some.injEq]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have hxS : x ∈ S := hS.mem_toFinset.mp hx
      cases hpx : pred x with
      | none =>
        have := hpred x hxS; simp [hpx] at this
      | some P =>
        cases hvx : value x with
        | none =>
          have := hval x hxS; simp [hvx] at this
        | some n =>
          by_cases hP : P <;> simp [guardedTerm, hP]
    · push Not at hval
      obtain ⟨x, hxS, hnone⟩ := hval
      have hvnone : value x = none := Option.not_isSome_iff_eq_none.mp hnone
      rw [fold_missing .sum value hxS hvnone]
      cases hpx : pred x with
      | none =>
        have := hpred x hxS; simp [hpx] at this
      | some P =>
        by_cases hP : P
        · have hsel : pred x = some True := by rw [hpx, propext (iff_true_intro hP)]
          rw [selected_missing_invalidates_fold .sum pred value hxS hsel hvnone]
          rfl
        · have hsel : (pred x).map Not = some True := by
            simp [hpx, propext (iff_true_intro hP)]
          rw [selected_missing_invalidates_fold .sum (fun y => (pred y).map Not) value hxS hsel hvnone]
          cases Fold.sum.evalFiltered S pred value <;> rfl
  · rw [foldFiltered_infinite .sum hS, foldFiltered_infinite .sum hS, fold_infinite .sum hS]
    rfl

-- [proof->req~behavioral-integer-aggregates~1]
/-- Bijection invariance of `Fold.eval` across distinct carrier sets (used to
equate folding over a set-reference head fiber with folding over its target set). -/
theorem fold_bij (op : Fold) {T : Set K} {S : Set H} {f : K → H}
    (hinj : Set.InjOn f T) (himg : f '' T = S) (value : H → Option Int) :
    op.eval S value = op.eval T (fun k => value (f k)) := by
  classical
  have hfin_iff : S.Finite ↔ T.Finite := by
    rw [← himg]
    exact ⟨fun h => h.of_finite_image hinj, fun h => h.image f⟩
  by_cases hT : T.Finite
  · have hS : S.Finite := hfin_iff.mpr hT
    have hdef_iff : (∀ x ∈ S, (value x).isSome) ↔ (∀ k ∈ T, (value (f k)).isSome) := by
      rw [← himg]
      exact ⟨fun h k hk => h (f k) ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩
    by_cases hdef : ∀ k ∈ T, (value (f k)).isSome
    · rw [fold_finite op hS value (hdef_iff.mpr hdef), fold_finite op hT _ hdef]
      congr 1
      cases op with
      | sum =>
        symm
        refine Finset.sum_bij (fun k _ => f k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          exact hS.mem_toFinset.mpr (himg ▸ ⟨k, hT.mem_toFinset.mp hk, rfl⟩)
        · intro k₁ hk₁ k₂ hk₂ heq
          exact hinj (hT.mem_toFinset.mp hk₁) (hT.mem_toFinset.mp hk₂) heq
        · intro x hx
          have hximg : x ∈ f '' T := himg.symm ▸ hS.mem_toFinset.mp hx
          obtain ⟨k, hk, rfl⟩ := hximg
          exact ⟨k, hT.mem_toFinset.mpr hk, rfl⟩
      | product =>
        symm
        refine Finset.prod_bij (fun k _ => f k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          exact hS.mem_toFinset.mpr (himg ▸ ⟨k, hT.mem_toFinset.mp hk, rfl⟩)
        · intro k₁ hk₁ k₂ hk₂ heq
          exact hinj (hT.mem_toFinset.mp hk₁) (hT.mem_toFinset.mp hk₂) heq
        · intro x hx
          have hximg : x ∈ f '' T := himg.symm ▸ hS.mem_toFinset.mp hx
          obtain ⟨k, hk, rfl⟩ := hximg
          exact ⟨k, hT.mem_toFinset.mpr hk, rfl⟩
    · have hndS : ¬ ∀ x ∈ S, (value x).isSome := mt hdef_iff.mp hdef
      unfold Fold.eval
      simp [hS, hT, hdef, hndS]
  · have hnS : S.Infinite := fun hS => hT (hfin_iff.mp hS)
    rw [fold_infinite op hnS, fold_infinite op hT]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Inverted set-reference equivalence: when `VM` is finite and `hosted s`
equals the exact set `{v ∈ VM | host v = s}`, folding over the filtered
comprehension `v : VM where host v = s | ram v` agrees identically with
folding directly over `hosted s`. Directly justifies encapsulating
`sum v : VM where v.host = this | v.ram` inside `abstract Server` without a
redundant inverse set-reference `hosted -> VM *`. -/
theorem foldFiltered_eq_inverse_setRef (op : Fold) {VM : Set H} (hVM : VM.Finite)
    (host : H → Server) (s : Server) (hosted : Server → Set H)
    (hinv : hosted s = {v ∈ VM | host v = s}) (ram : H → Option Int) :
    op.evalFiltered VM (fun v => some (host v = s)) ram = op.eval (hosted s) ram := by
  rw [foldFiltered_eq_fold_selected op hVM _ ram (fun _ _ => rfl)]
  have hsel : {v ∈ VM | some (host v = s) = some True} = hosted s := by
    rw [hinv]
    ext v
    simp only [Set.mem_ofPred_eq, Option.some.injEq, eq_iff_iff, iff_true]
  rw [hsel]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Reference-head form of inverted set-reference equivalence: when a parent's
reference-head fiber `heads` maps injectively via `target` onto
`{v ∈ VM | host v = s}` (as enforced by Clafer set-reference `->` uniqueness),
`evalFiltered` over `VM` agrees identically with folding over `heads`.
Dropping `Set.InjOn` (a bag reference `->>`) breaks this equivalence. -/
theorem foldFiltered_eq_inverse_setRef_heads (op : Fold) {VM : Set H} (hVM : VM.Finite)
    (host : H → Server) (s : Server) {heads : Set K} {target : K → H}
    (hinj : Set.InjOn target heads) (himg : target '' heads = {v ∈ VM | host v = s})
    (ram : H → Option Int) :
    op.evalFiltered VM (fun v => some (host v = s)) ram =
      op.eval heads (fun h => ram (target h)) := by
  rw [foldFiltered_eq_inverse_setRef op hVM host s (fun _ => {v ∈ VM | host v = s}) rfl ram]
  exact fold_bij op hinj himg ram

/-! ## Temporal / `PrimitiveExpression` and `Structural.Valid` bridge -/

section TemporalBridge
open PrimitiveExpression

variable {k n : Nat} {U : Type u}

-- [impl->req~behavioral-integer-aggregates~1]
/-- Partial Boolean observation of a temporal/primitive `Formula` filter at
bound element `x` and trace state `t`: `none` when `Formula.Defined` fails,
and `some (φ.raw τ O.canonical (ρ.push {x}) t)` when defined. Matches the
value-condition raw barrier rule (`Initializers.Transport.condition` and
`one`/`lone` counting barriers) so signed source negation outside a value
never rewrites the filter and complementation holds under T2 cancellation. -/
noncomputable def formulaObservation {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (φ : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) : Option Prop := by
  classical
  exact if φ.Defined τ O (ρ.push {x}) t then
    some (φ.raw τ O.canonical (ρ.push {x}) t)
  else none

theorem formulaObservation_isSome_iff {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (φ : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) :
    (formulaObservation τ O φ ρ t x).isSome ↔ φ.Defined τ O (ρ.push {x}) t := by
  classical
  unfold formulaObservation
  split <;> simp_all

theorem formulaObservation_eq_some_true_iff {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (φ : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) :
    formulaObservation τ O φ ρ t x = some True ↔
      φ.Defined τ O (ρ.push {x}) t ∧ φ.raw τ O.canonical (ρ.push {x}) t := by
  classical
  unfold formulaObservation
  split
  · next hdef =>
    simp only [Option.some.injEq, eq_iff_iff, iff_true, hdef, true_and]
  · next hndef =>
    simp [hndef]

theorem formulaObservation_atom {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (a : A (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) :
    formulaObservation τ O (.atom a) ρ t x = O.atom a (ρ.push {x}) t := by
  classical
  unfold formulaObservation
  cases ha : O.atom a (ρ.push {x}) t with
  | none =>
    have hnd : ¬ (Formula.atom a : Formula A D (n + 1)).Defined τ O (ρ.push {x}) t := by
      rintro ⟨p, hp⟩
      rw [ha] at hp
      cases hp
    simp [hnd]
  | some P =>
    have hd : (Formula.atom a : Formula A D (n + 1)).Defined τ O (ρ.push {x}) t := ⟨P, ha⟩
    simp [hd, Formula.raw, PartialObservation.canonical, PartialObservation.complete, ha]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Raw value-barrier negation complements `formulaObservation` pointwise on the
defined domain, preserving classical complementation even under T2 parent-lifetime
cancellation. -/
theorem formulaObservation_raw_not {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (φ : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) :
    formulaObservation τ O (.not φ) ρ t x =
      (formulaObservation τ O φ ρ t x).map Not := by
  classical
  unfold formulaObservation
  change (if φ.Defined τ O (ρ.push {x}) t then
      some (¬ φ.raw τ O.canonical (ρ.push {x}) t) else none) =
    (if φ.Defined τ O (ρ.push {x}) t then
      some (φ.raw τ O.canonical (ρ.push {x}) t) else none).map Not
  split <;> rfl

-- [proof->req~behavioral-integer-aggregates~1]
/-- On temporal-free filters, raw value-barrier selection agrees identically with
positive signed satisfaction `Formula.Satisfies ... true`. -/
theorem formulaObservation_temporalFree_satisfies_iff {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U)
    (φ : Formula A D (n + 1)) (h : φ.TemporalFree)
    (ρ : Environment U n) (t : Nat) (x : U) :
    formulaObservation τ O φ ρ t x = some True ↔
      φ.Satisfies τ O true (ρ.push {x}) t := by
  rw [formulaObservation_eq_some_true_iff, Formula.Satisfies,
    Formula.temporalFree_polarity τ O.canonical φ h true (ρ.push {x}) t]
  rfl

-- [proof->req~behavioral-integer-aggregates~1]
/-- `formulaObservation` is independent of the internal completion `O.canonical`. -/
theorem formulaObservation_extension_agrees {A D : Nat → Type} {C : Type}
    (τ : Trace C U) (O : PartialObservation A D U) (T : Observation A D U)
    (hext : O.Extends T) (φ : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat) (x : U) :
    formulaObservation τ O φ ρ t x =
      (by classical
          exact if φ.Defined τ O (ρ.push {x}) t then
            some (φ.raw τ T (ρ.push {x}) t)
          else none) := by
  classical
  unfold formulaObservation
  split
  · next hdef =>
    congr 1
    exact propext (Formula.raw_extension_agrees τ O O.canonical T
      (O.complete_extends _) hext φ (ρ.push {x}) t hdef)
  · rfl

-- [impl->req~behavioral-integer-aggregates~1]
/-- Filtered comprehension aggregate lifted over `CollectionExpr` domains,
`Formula` filters, and `IntegerExpr` bodies at trace state `t`, without modifying
existing `IntegerExpr` inductives. -/
noncomputable def evalComprehension (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) : Option Int :=
  (collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain).bind
    (fun S =>
      op.evalFiltered S
        (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t)
        (fun x => integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body))

-- [proof->req~behavioral-integer-aggregates~1]
theorem evalComprehension_defined_iff (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) :
    (∃ i, evalComprehension m τ R op domain filter body ρ t = some i) ↔
      ∃ S, collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some S ∧
        S.Finite ∧
        (∀ x ∈ S, filter.Defined τ (PartialObservation.primitives m τ R) (ρ.push {x}) t) ∧
        (∀ x ∈ S, filter.raw τ (PartialObservation.primitives m τ R).canonical (ρ.push {x}) t →
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body).isSome) := by
  unfold evalComprehension
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨i, S, hS, hi⟩
    obtain ⟨hfin, hpred, hval⟩ := (foldFiltered_defined_iff op S _ _).mp ⟨i, hi⟩
    have hdef : ∀ x ∈ S, filter.Defined τ (PartialObservation.primitives m τ R) (ρ.push {x}) t :=
      fun x hx => (formulaObservation_isSome_iff τ _ filter ρ t x).mp (hpred x hx)
    exact ⟨S, hS, hfin, hdef, fun x hx hraw =>
      hval x hx ((formulaObservation_eq_some_true_iff τ _ filter ρ t x).mpr ⟨hdef x hx, hraw⟩)⟩
  · rintro ⟨S, hS, hfin, hdef, hval⟩
    obtain ⟨i, hi⟩ := (foldFiltered_defined_iff op S _ _).mpr
      ⟨hfin,
        fun x hx => (formulaObservation_isSome_iff τ _ filter ρ t x).mpr (hdef x hx),
        fun x hx htrue => hval x hx ((formulaObservation_eq_some_true_iff τ _ filter ρ t x).mp htrue).2⟩
    exact ⟨i, S, hS, hi⟩

-- [proof->req~behavioral-integer-aggregates~1]
/-- Unconditional comprehension partition additivity: because `formulaObservation`
evaluates filters through the raw value-barrier `Formula.raw`, summing over
`filter` and `.not filter` recovers the unfiltered sum even under T2 parent-lifetime
cancellation. -/
theorem evalComprehension_partition_add (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some S)
    (hfilter : ∀ x ∈ S, filter.Defined τ (PartialObservation.primitives m τ R) (ρ.push {x}) t) :
    Arithmetic.Binary.add.eval
      (evalComprehension m τ R .sum domain filter body ρ t)
      (evalComprehension m τ R .sum domain (.not filter) body ρ t) =
      Fold.sum.eval S
        (fun x => integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body) := by
  simp only [evalComprehension, hdom, Option.bind_some]
  have hnot :
      formulaObservation τ (PartialObservation.primitives m τ R) (.not filter) ρ t =
      fun x => (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t x).map Not := by
    funext x
    exact formulaObservation_raw_not τ (PartialObservation.primitives m τ R) filter ρ t x
  rw [hnot]
  exact foldFiltered_partition_add S _ _ (fun x hx =>
    (formulaObservation_isSome_iff τ _ filter ρ t x).mpr (hfilter x hx))

-- [proof->req~behavioral-integer-aggregates~1]
theorem evalComprehension_eq_guarded_fold (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some S) :
    evalComprehension m τ R op domain filter body ρ t =
      op.eval S (fun x =>
        guardedTerm op
          (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t x)
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body)) := by
  simp only [evalComprehension, hdom, Option.bind_some]
  exact foldFiltered_eq_guarded_sum op S _ _

-- [proof->req~behavioral-integer-aggregates~1]
theorem evalComprehension_eq_strictIte_of_total (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some S)
    (htotal : ∀ x ∈ S,
      (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body).isSome) :
    evalComprehension m τ R op domain filter body ρ t =
      op.eval S (fun x =>
        strictIteTerm op
          (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t x)
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body)) := by
  simp only [evalComprehension, hdom, Option.bind_some]
  exact foldFiltered_eq_strictIte_of_total op S _ _ htotal

-- [proof->req~behavioral-integer-aggregates~1]
/-- Completion independence of `evalComprehension`: replacing the internal
`PartialObservation.canonical` completion with any `T` extending
`PartialObservation.primitives m τ R` leaves the comprehension value identical. -/
theorem evalComprehension_extension_agrees (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U)
    (T : Observation (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) U)
    (hext : (PartialObservation.primitives m τ R).Extends T)
    (op : Fold) (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) :
    evalComprehension m τ R op domain filter body ρ t =
      (collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain).bind
        (fun S =>
          op.evalFiltered S
            (fun x => by
              classical
              exact if filter.Defined τ (PartialObservation.primitives m τ R) (ρ.push {x}) t then
                some (filter.raw τ T (ρ.push {x}) t)
              else none)
            (fun x => integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body)) := by
  unfold evalComprehension
  cases collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain with
  | none => rfl
  | some S =>
    simp only [Option.bind_some]
    exact foldFiltered_congr op
      (fun x _ => formulaObservation_extension_agrees τ _ T hext filter ρ t x)
      (fun _ _ _ => rfl)

-- [proof->req~behavioral-integer-aggregates~1]
/-- Under `Structural.Valid`, a finite domain observation whose filter is defined
on every member and whose body coerces a typed integer reference dereference is
both defined and agrees with naive strict-`ite` lowering. -/
theorem evalComprehension_structural_finite_ref (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (valid : Structural.Valid m τ) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (ρ : Environment U n) (t : Nat) {S : Set U} {d o c : Fin k}
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some S)
    (hfin : S.Finite)
    (hfilter : ∀ x ∈ S, filter.Defined τ (PartialObservation.primitives m τ R) (ρ.push {x}) t)
    (owner : InheritedReference.Owner m.family d o)
    (target : (m.family.reference o).target = some c)
    (primitive : (τ.raw m.toEffectiveCore t).head c ⊆ R.domain) :
    let body : IntegerExpr (Fin k) (n + 1) := .coerce (.set (.step (.deref d) (.var 0)))
    (∃ i, evalComprehension m τ R op domain filter body ρ t = some i) ∧
    evalComprehension m τ R op domain filter body ρ t =
      op.eval S (fun x =>
        strictIteTerm op
          (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t x)
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body)) := by
  intro body
  have htotal : ∀ x ∈ S,
      (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {x}) t body).isSome := by
    intro x _
    obtain ⟨i, hi⟩ :=
      finite_reference_operand τ R ρ t m valid (Set.finite_singleton x) owner target primitive
    simp [body, hi]
  refine ⟨?_, evalComprehension_eq_strictIte_of_total m τ R op domain filter body ρ t hdom htotal⟩
  exact (evalComprehension_defined_iff m τ R op domain filter body ρ t).mpr
    ⟨S, hdom, hfin, hfilter, fun x hx _ => htotal x hx⟩

/-- Reference-head containment fiber `{h | contains d s h}` under parent `s` at state `t`. -/
def headFiber (m : Structural.Core k) (τ : Trace (Fin k) U) (t : Nat) (d : Fin k) (s : U) :
    Set U :=
  {h | (τ.raw m.toEffectiveCore t).contains d s h}

-- [proof->req~behavioral-integer-aggregates~1]
/-- Under `Structural.Valid`, any target function realizing a **set** reference
(`.referenceSet`) is injective on a parent's head fiber (by `Structural.Keys`). -/
theorem structural_setRef_heads_injOn (m : Structural.Core k) (τ : Trace (Fin k) U)
    (valid : Structural.Valid m τ) (t : Nat) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o)
    (hset : (m.family.reference o).kind = .referenceSet)
    (s : U) {target : U → U}
    (htarget : ∀ h ∈ headFiber m τ t d s,
      InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d h (target h)) :
    Set.InjOn target (headFiber m τ t d s) := by
  intro h₁ hh₁ h₂ hh₂ heq
  exact (valid.states t).keys d o owner hset s (target h₂) h₁ h₂
    hh₁ (heq ▸ htarget h₁ hh₁) hh₂ (htarget h₂ hh₂)

-- [proof->req~behavioral-integer-aggregates~1]
/-- Structural trace-level inverted set-reference equivalence: under `Structural.Valid`
at trace state `t`, if `d` is a set reference (`hosted -> VM *`) whose target map on
`headFiber m τ t d s` covers `{v ∈ VM | host v = s}` and `domain` observes a finite
`VM` with filter `v.host = s`, then `evalComprehension` agrees identically with folding
the body over the reference-head fiber `headFiber m τ t d s`. -/
theorem evalComprehension_structural_inverse_setRef (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : Constraints.IntegerRealization U) (valid : Structural.Valid m τ) (op : Fold)
    (domain : CollectionExpr (Fin k) n)
    (filter : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) (n + 1))
    (body : IntegerExpr (Fin k) (n + 1))
    (ρ : Environment U n) (t : Nat) {VM : Set U} (hVM : VM.Finite)
    (hdom : collection m.toEffectiveCore (Structural.observed m τ) R ρ t domain = some VM)
    (host : U → U) (s : U)
    (hfilter : ∀ v ∈ VM,
      formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t v = some (host v = s))
    {d o : Fin k} (owner : InheritedReference.Owner m.family d o)
    (hset : (m.family.reference o).kind = .referenceSet)
    {target : U → U}
    (htarget : ∀ h ∈ headFiber m τ t d s,
      InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d h (target h))
    (himg : target '' headFiber m τ t d s = {v ∈ VM | host v = s}) :
    evalComprehension m τ R op domain filter body ρ t =
      op.eval (headFiber m τ t d s)
        (fun h => integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {target h}) t body) := by
  have hinj := structural_setRef_heads_injOn m τ valid t owner hset s htarget
  rw [evalComprehension_eq_guarded_fold m τ R op domain filter body ρ t hdom]
  have hcongr :
      op.eval VM (fun v =>
        guardedTerm op
          (formulaObservation τ (PartialObservation.primitives m τ R) filter ρ t v)
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t body)) =
      op.eval VM (fun v =>
        guardedTerm op (some (host v = s))
          (integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {v}) t body)) :=
    fold_congr op (fun v hv => by rw [hfilter v hv])
  rw [hcongr, ← foldFiltered_eq_guarded_sum]
  exact foldFiltered_eq_inverse_setRef_heads op hVM host s hinj himg _

end TemporalBridge
end Clafer.Behavioral.FilteredAggregate
