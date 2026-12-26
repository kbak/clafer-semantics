module

public import Clafer.Behavioral.FilteredAggregate
public import Clafer.Behavioral.PrimitiveExpressionExamples

/-!
# Filtered comprehension aggregate witnesses and counterexamples

Kernel-checked witnesses for issue gsdlab/clafer-semantics#441 (related to
gsdlab/chocosolver#198):
- VM-packing counterexample separating `Fold.evalFiltered` / `guardedTerm` from
  naive D3-strict `strictIteTerm` lowering when an unselected VM has missing RAM.
- Agreement when all body values are defined (`strictIte_agrees_when_total`).
- Filter-undefined invalidation even when every body value is `some 0`.
- Empty selected sets yielding `0` (`sum`) and `1` (`product`), even with
  missing unselected bodies.
- Infinite-domain rejection even when the filter selects a singleton.
- Inverted set-reference equivalence vs. bag-reference double-counting.
- Temporal `PrimitiveExpression` witnesses on an admitted `Structural.Valid`
  trace, including division-by-zero on an unselected element and in a filter.
-/

@[expose] public section
namespace Clafer.Behavioral.FilteredAggregateExamples
open Aggregate FilteredAggregate

abbrev VM := Fin 3
abbrev Server := Fin 3

/-- Three VMs: `vm0` and `vm1` hosted on server `0`, `vm2` hosted on server `1`.
Server `2` hosts no VMs. -/
def vmHost : VM → Server
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Partial RAM observation: `vm0 ↦ 4`, `vm1 ↦ 8`, and unhosted-on-`s0` `vm2 ↦ none`
(an absent optional RAM attribute under strict singleton extraction
`IntegerExpr.extract`, as opposed to D3 empty-to-zero `IntegerExpr.coerce`,
or any partial body such as division by zero). -/
def vmRamPartial : VM → Option Int
  | 0 => some 4
  | 1 => some 8
  | 2 => none

/-- Total RAM observation: `vm0 ↦ 4`, `vm1 ↦ 8`, `vm2 ↦ 16`. -/
def vmRamTotal : VM → Option Int
  | 0 => some 4
  | 1 => some 8
  | 2 => some 16

private theorem fin3_toFinset_01 :
    ((Set.finite_singleton (1 : VM)).insert 0).toFinset = ({0, 1} : Finset VM) := by
  ext x; simp

private theorem fin3_toFinset_2 :
    (Set.finite_singleton (2 : VM)).toFinset = ({2} : Finset VM) := by
  ext x; simp

private theorem fin3_toFinset_univ :
    (Set.finite_univ (α := Fin 3)).toFinset = ({0, 1, 2} : Finset (Fin 3)) := by
  ext x; fin_cases x <;> simp

private theorem selected_s0_eq :
    {v : VM | v ∈ (Set.univ : Set VM) ∧ some (vmHost v = (0 : Server)) = some True} =
      ({0, 1} : Set VM) := by
  ext v
  fin_cases v <;> simp [vmHost]

private theorem selected_s1_eq :
    {v : VM | v ∈ (Set.univ : Set VM) ∧ some (vmHost v = (1 : Server)) = some True} =
      ({2} : Set VM) := by
  ext v
  fin_cases v <;> simp [vmHost]

-- [utest->req~behavioral-integer-aggregates~1]
/-- Kernel-checked VM-packing counterexample: an unhosted VM (`vm2`, `vmHost 2 = 1 ≠ 0`)
has an undefined body `ram = none` (e.g., an absent optional attribute under strict
singleton extraction `IntegerExpr.extract`, as opposed to D3 empty-to-zero
`IntegerExpr.coerce`, or a partial expression such as division by zero). Both
`Fold.evalFiltered` and `guardedTerm` yield `some 12` (`sum`) and `some 32`
(`product`) for server `0`, whereas naive D3-strict `strictIteTerm` lowering yields
`none`. -/
theorem strictIte_unsound_on_unselected_missing :
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial = some 12 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => guardedTerm .sum (some (vmHost v = 0)) (vmRamPartial v)) = some 12 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 0)) (vmRamPartial v)) = none ∧
    Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial = some 32 ∧
    Fold.product.eval (Set.univ : Set VM)
      (fun v => guardedTerm .product (some (vmHost v = 0)) (vmRamPartial v)) = some 32 ∧
    Fold.product.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .product (some (vmHost v = 0)) (vmRamPartial v)) = none := by
  classical
  have hsum_filt :
      Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial = some 12 := by
    rw [foldFiltered_eq_fold_selected .sum Set.finite_univ _ vmRamPartial (fun _ _ => rfl),
        selected_s0_eq]
    rw [fold_finite .sum ((Set.finite_singleton (1 : VM)).insert 0) vmRamPartial (by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | h
      · rfl
      · cases Set.mem_singleton_iff.mp h; rfl)]
    rw [fin3_toFinset_01]
    decide
  have hprod_filt :
      Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial = some 32 := by
    rw [foldFiltered_eq_fold_selected .product Set.finite_univ _ vmRamPartial (fun _ _ => rfl),
        selected_s0_eq]
    rw [fold_finite .product ((Set.finite_singleton (1 : VM)).insert 0) vmRamPartial (by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | h
      · rfl
      · cases Set.mem_singleton_iff.mp h; rfl)]
    rw [fin3_toFinset_01]
    decide
  refine ⟨hsum_filt, ?_, ?_, hprod_filt, ?_, ?_⟩
  · rw [← foldFiltered_eq_guarded_sum]; exact hsum_filt
  · exact strictIte_missing_of_any_none .sum _ vmRamPartial (x := 2) trivial rfl
  · rw [← foldFiltered_eq_guarded_sum]; exact hprod_filt
  · exact strictIte_missing_of_any_none .product _ vmRamPartial (x := 2) trivial rfl

-- [utest->req~behavioral-integer-aggregates~1]
/-- When all VMs have defined `ram`, naive strict-`ite` lowering agrees identically
with `Fold.evalFiltered` on every server (populated or empty). -/
theorem strictIte_agrees_when_total :
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamTotal = some 12 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 0)) (vmRamTotal v)) = some 12 ∧
    Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamTotal = some 32 ∧
    Fold.product.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .product (some (vmHost v = 0)) (vmRamTotal v)) = some 32 ∧
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 1)) vmRamTotal = some 16 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 1)) (vmRamTotal v)) = some 16 ∧
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamTotal = some 0 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 2)) (vmRamTotal v)) = some 0 ∧
    Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamTotal = some 1 ∧
    Fold.product.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .product (some (vmHost v = 2)) (vmRamTotal v)) = some 1 := by
  classical
  have htot : ∀ v ∈ (Set.univ : Set VM), (vmRamTotal v).isSome := by
    intro v _; fin_cases v <;> rfl
  have hsum0 :
      Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamTotal = some 12 := by
    rw [foldFiltered_eq_fold_selected .sum Set.finite_univ _ vmRamTotal (fun _ _ => rfl),
        selected_s0_eq]
    rw [fold_finite .sum ((Set.finite_singleton (1 : VM)).insert 0) vmRamTotal (fun v _ => htot v trivial)]
    rw [fin3_toFinset_01]
    decide
  have hprod0 :
      Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamTotal = some 32 := by
    rw [foldFiltered_eq_fold_selected .product Set.finite_univ _ vmRamTotal (fun _ _ => rfl),
        selected_s0_eq]
    rw [fold_finite .product ((Set.finite_singleton (1 : VM)).insert 0) vmRamTotal (fun v _ => htot v trivial)]
    rw [fin3_toFinset_01]
    decide
  have hsum1 :
      Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 1)) vmRamTotal = some 16 := by
    rw [foldFiltered_eq_fold_selected .sum Set.finite_univ _ vmRamTotal (fun _ _ => rfl),
        selected_s1_eq]
    rw [fold_finite .sum (Set.finite_singleton (2 : VM)) vmRamTotal (fun v _ => htot v trivial)]
    rw [fin3_toFinset_2]
    decide
  have hnone2 : ∀ v ∈ (Set.univ : Set VM), some (vmHost v = (2 : Server)) ≠ some True := by
    intro v _
    fin_cases v <;> simp [vmHost]
  have hsum2 :
      Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamTotal = some 0 :=
    foldFiltered_empty_selected .sum Set.finite_univ _ vmRamTotal (fun _ _ => rfl) hnone2
  have hprod2 :
      Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamTotal = some 1 :=
    foldFiltered_empty_selected .product Set.finite_univ _ vmRamTotal (fun _ _ => rfl) hnone2
  refine ⟨hsum0, ?_, hprod0, ?_, hsum1, ?_, hsum2, ?_, hprod2, ?_⟩
  · rw [← foldFiltered_eq_strictIte_of_total .sum _ _ _ htot]; exact hsum0
  · rw [← foldFiltered_eq_strictIte_of_total .product _ _ _ htot]; exact hprod0
  · rw [← foldFiltered_eq_strictIte_of_total .sum _ _ _ htot]; exact hsum1
  · rw [← foldFiltered_eq_strictIte_of_total .sum _ _ _ htot]; exact hsum2
  · rw [← foldFiltered_eq_strictIte_of_total .product _ _ _ htot]; exact hprod2

-- [utest->req~behavioral-integer-aggregates~1]
/-- A missing `ram` on a SELECTED VM (`vm2` hosted on server `1`) invalidates
`evalFiltered` as well. -/
theorem selected_missing_invalidates_witness :
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 1)) vmRamPartial = none ∧
    Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 1)) vmRamPartial = none := by
  have hsel : some (vmHost 2 = (1 : Server)) = some True := by simp [vmHost]
  exact ⟨selected_missing_invalidates_fold .sum _ vmRamPartial (x := 2) trivial hsel rfl,
         selected_missing_invalidates_fold .product _ vmRamPartial (x := 2) trivial hsel rfl⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- An empty selected set yields `0` (`sum`) and `1` (`product`) even when an
unselected element has `ram = none`, whereas strict-`ite` lowering yields `none`. -/
theorem empty_selection_identities_with_missing_unselected :
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamPartial = some 0 ∧
    Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 2)) vmRamPartial = some 1 ∧
    Fold.sum.eval (Set.univ : Set VM)
      (fun v => strictIteTerm .sum (some (vmHost v = 2)) (vmRamPartial v)) = none := by
  have hnone : ∀ v ∈ (Set.univ : Set VM), some (vmHost v = (2 : Server)) ≠ some True := by
    intro v _
    fin_cases v <;> simp [vmHost]
  exact ⟨foldFiltered_empty_selected .sum Set.finite_univ _ vmRamPartial (fun _ _ => rfl) hnone,
         foldFiltered_empty_selected .product Set.finite_univ _ vmRamPartial (fun _ _ => rfl) hnone,
         strictIte_missing_of_any_none .sum _ vmRamPartial (x := 2) trivial rfl⟩

def predMissing : VM → Option Prop
  | 0 => some True
  | 1 => some True
  | 2 => none

-- [utest->req~behavioral-integer-aggregates~1]
/-- Filter-undefined counterexample: `predMissing 2 = none` invalidates the
entire filtered aggregate even when every body value is `some 0`. -/
theorem filter_missing_invalidates_fold_witness :
    Fold.sum.evalFiltered (Set.univ : Set VM) predMissing (fun _ => some 0) = none ∧
    Fold.product.evalFiltered (Set.univ : Set VM) predMissing (fun _ => some 0) = none :=
  ⟨filter_missing_invalidates_fold .sum predMissing (fun _ => some 0) (x := 2) trivial rfl,
   filter_missing_invalidates_fold .product predMissing (fun _ => some 0) (x := 2) trivial rfl⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Infinite domain witness: even when the filter selects only singleton `{0}`
over `Set.univ : Set Nat` with total value `some 5`, `evalFiltered` is `none`. -/
theorem infinite_domain_filtered_none :
    Fold.sum.evalFiltered (Set.univ : Set Nat) (fun n => some (n = 0)) (fun _ => some 5) = none ∧
    Fold.product.evalFiltered (Set.univ : Set Nat) (fun n => some (n = 0)) (fun _ => some 5) = none :=
  ⟨foldFiltered_infinite .sum Set.infinite_univ _ _,
   foldFiltered_infinite .product Set.infinite_univ _ _⟩

def hostedSet : Server → Set VM
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => ∅

def setRefTarget : Fin 2 → VM
  | 0 => 0
  | 1 => 1

def bagRefTarget : Fin 3 → VM
  | 0 => 0
  | 1 => 0
  | 2 => 1

-- [utest->req~behavioral-integer-aggregates~1]
/-- Inverted set-reference equivalence witness: `evalFiltered` over `VM` agrees
identically with folding over `hostedSet 0` and over an injective set-reference
head fiber `Fin 2`. -/
theorem vm_packing_inverse_setRef_witness :
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial =
      Fold.sum.eval (hostedSet 0) vmRamPartial ∧
    Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial =
      Fold.sum.eval (Set.univ : Set (Fin 2)) (fun h => vmRamPartial (setRefTarget h)) ∧
    Fold.sum.eval (Set.univ : Set (Fin 2)) (fun h => vmRamPartial (setRefTarget h)) = some 12 := by
  have hinv : hostedSet 0 = {v ∈ (Set.univ : Set VM) | vmHost v = 0} := by
    ext v; fin_cases v <;> simp [hostedSet, vmHost]
  have hinj : Set.InjOn setRefTarget (Set.univ : Set (Fin 2)) := by
    intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> simp [setRefTarget] at hab ⊢
  have himg : setRefTarget '' (Set.univ : Set (Fin 2)) =
      {v ∈ (Set.univ : Set VM) | vmHost v = 0} := by
    ext v
    constructor
    · rintro ⟨h, _, rfl⟩
      fin_cases h <;> simp [vmHost, setRefTarget]
    · intro hv
      fin_cases v
      · exact ⟨0, trivial, rfl⟩
      · exact ⟨1, trivial, rfl⟩
      · simp [vmHost] at hv
  have h1 := foldFiltered_eq_inverse_setRef .sum Set.finite_univ vmHost 0 hostedSet hinv vmRamPartial
  have h2 := foldFiltered_eq_inverse_setRef_heads .sum Set.finite_univ vmHost 0 hinj himg vmRamPartial
  exact ⟨h1, h2, h2.symm.trans strictIte_unsound_on_unselected_missing.1⟩

-- [utest->req~behavioral-integer-aggregates~1]
/-- Bag-reference separation counterexample: dropping per-parent set uniqueness
(allowing two heads `0, 1` to point to `vm0` and head `2` to point to `vm1`)
causes bag-reference folding to double-count `vm0` (`16 ≠ 12` for `sum`,
`128 ≠ 32` for `product`). -/
theorem bag_reference_double_counts_witness :
    Fold.sum.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) = some 16 ∧
    Fold.sum.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) ≠
      Fold.sum.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial ∧
    Fold.product.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) = some 128 ∧
    Fold.product.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) ≠
      Fold.product.evalFiltered (Set.univ : Set VM) (fun v => some (vmHost v = 0)) vmRamPartial := by
  classical
  have hdef : ∀ h ∈ (Set.univ : Set (Fin 3)), (vmRamPartial (bagRefTarget h)).isSome := by
    intro h _; fin_cases h <;> rfl
  have hsum : Fold.sum.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) = some 16 := by
    rw [fold_finite .sum Set.finite_univ _ hdef, fin3_toFinset_univ]
    decide
  have hprod : Fold.product.eval (Set.univ : Set (Fin 3)) (fun h => vmRamPartial (bagRefTarget h)) = some 128 := by
    rw [fold_finite .product Set.finite_univ _ hdef, fin3_toFinset_univ]
    decide
  refine ⟨hsum, ?_, hprod, ?_⟩
  · rw [hsum, strictIte_unsound_on_unselected_missing.1]; decide
  · rw [hprod, strictIte_unsound_on_unselected_missing.2.2.2.1]; decide

/-! ## Temporal / `PrimitiveExpression` witnesses on an admitted `Structural.Valid` trace -/

section TemporalWitnesses
open PrimitiveExpression PrimitiveExpressionExamples

def selThisFilter :
    Formula (PrimitiveExpression.Atom (Fin 3)) (CollectionExpr (Fin 3)) 1 :=
  .atom (.equal (.set (.var 0)) (.set .this))

def divByOverlapBody : IntegerExpr (Fin 3) 1 :=
  .binary .divide
    (.coerce (.set targetVariable))
    (.cardinality (.inter (.set (.var 0)) (.set .this)))

private theorem head_extent_two (t : Nat) :
    collection model.toEffectiveCore (Structural.observed model trace) integers
      (Behavioral.Environment.closed (.inl 1)) t (.set (.extent 1)) =
      some {Sum.inl 1, Sum.inl 2} := by
  have he : (trace.raw model.toEffectiveCore t).head 1 = {Sum.inl 1, Sum.inl 2} := by
    ext x
    rw [heads]
    cases x with
    | inl i => fin_cases i <;> decide
    | inr _ => simp [pool]
  simp [collection, SetExpr.eval, Structural.observed_head, he]

private theorem selThisFilter_obs (t : Nat) (x : Object) :
    formulaObservation trace (PartialObservation.primitives model trace integers)
      selThisFilter (Behavioral.Environment.closed (.inl 1)) t x =
      some ({x} = ({Sum.inl 1} : Set Object)) := by
  rw [selThisFilter, formulaObservation_atom]
  simp [PartialObservation.primitives, PrimitiveExpression.Atom.eval, collection,
    SetExpr.eval, Structural.observed, trace, Behavioral.Environment.closed,
    Behavioral.Environment.push]

private theorem integer_binary {k n : Nat} {U : Type} (core : Semantics.EffectiveCore k)
    (τ : Trace (Fin k) U) (R : Constraints.IntegerRealization U) (ρ : Behavioral.Environment U n)
    (t : Nat) (op : Arithmetic.Binary) (a b : IntegerExpr (Fin k) n) :
    integer core τ R ρ t (.binary op a b) =
      op.eval (integer core τ R ρ t a) (integer core τ R ρ t b) := by
  unfold integer
  conv_lhs => rw [integerValue]
  cases op.eval ((integerValue core τ R ρ t a).map ULift.down)
      ((integerValue core τ R ρ t b).map ULift.down) <;> rfl

-- [utest->req~behavioral-integer-aggregates~1]
/-- Temporal `PrimitiveExpression` witness on the admitted `Structural.Valid`
trace `PrimitiveExpressionExamples.trace`: filtering reference heads to `this`
with a body that divides by `|{var 0} ∩ {this}|` produces `some 3` at `t = 0`
and `some 5` at `t = 1` despite division by zero on the filtered-out head
`Sum.inl 2`, while naive strict-`ite` lowering yields `none`. -/
theorem temporal_comprehension_unselected_div_zero :
    evalComprehension model trace integers .sum
      (.set (.extent 1)) selThisFilter divByOverlapBody
      (Behavioral.Environment.closed (.inl 1)) 0 = some 3 ∧
    evalComprehension model trace integers .sum
      (.set (.extent 1)) selThisFilter divByOverlapBody
      (Behavioral.Environment.closed (.inl 1)) 1 = some 5 ∧
    Fold.sum.eval ({Sum.inl 1, Sum.inl 2} : Set Object)
      (fun x => strictIteTerm .sum
        (formulaObservation trace (PartialObservation.primitives model trace integers)
          selThisFilter (Behavioral.Environment.closed (.inl 1)) 0 x)
        (integer model.toEffectiveCore (Structural.observed model trace) integers
          ((Behavioral.Environment.closed (.inl 1)).push {x}) 0 divByOverlapBody)) = none := by
  classical
  have hbody1 (t : Nat) :
      integer model.toEffectiveCore (Structural.observed model trace) integers
        ((Behavioral.Environment.closed (.inl 1)).push {Sum.inl 1}) t divByOverlapBody =
        some (if t = 0 then 3 else 5) := by
    have hnum := current_value (Behavioral.Environment.closed (.inl 1)) t (x := Sum.inl 1) (Or.inl rfl)
    have hcard :
        integer model.toEffectiveCore (Structural.observed model trace) integers
          ((Behavioral.Environment.closed (.inl 1)).push {Sum.inl 1}) t
          (.cardinality (.inter (.set (.var 0)) (.set .this))) = some 1 := by
      simp [integer, integerValue, collection, SetExpr.eval, Structural.observed, trace,
        Behavioral.Environment.closed, Behavioral.Environment.push,
        Constraints.lift₂, Constraints.finiteCard]
    rw [divByOverlapBody, integer_binary, hnum, hcard]
    simp only [Arithmetic.Binary.eval, Arithmetic.Binary.apply]
    split <;> decide
  have hbody2_none :
      integer model.toEffectiveCore (Structural.observed model trace) integers
        ((Behavioral.Environment.closed (.inl 1)).push {Sum.inl 2}) 0 divByOverlapBody = none := by
    have hdisj : ({Sum.inl 2} : Set Object) ∩ {Sum.inl 1} = ∅ := by
      ext y; simp
    have hcard :
        integer model.toEffectiveCore (Structural.observed model trace) integers
          ((Behavioral.Environment.closed (.inl 1)).push {Sum.inl 2}) 0
          (.cardinality (.inter (.set (.var 0)) (.set .this))) = some 0 := by
      simp [integer, integerValue, collection, SetExpr.eval, Structural.observed, trace,
        Behavioral.Environment.closed, Behavioral.Environment.push,
        Constraints.lift₂, hdisj, Constraints.finiteCard]
    rw [divByOverlapBody, integer_binary, hcard]
    cases integer model.toEffectiveCore (Structural.observed model trace) integers
        ((Behavioral.Environment.closed (.inl 1)).push {Sum.inl 2}) 0
        (.coerce (.set targetVariable)) <;> simp [Arithmetic.Binary.eval, Arithmetic.Binary.apply]
  have heval (t : Nat) :
      evalComprehension model trace integers .sum
        (.set (.extent 1)) selThisFilter divByOverlapBody
        (Behavioral.Environment.closed (.inl 1)) t = some (if t = 0 then 3 else 5) := by
    rw [evalComprehension_eq_guarded_fold _ _ _ _ _ _ _ _ _ (head_extent_two t)]
    rw [fold_finite .sum ((Set.finite_singleton _).insert _) _ (by
      intro x hx
      rw [selThisFilter_obs]
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · rw [guardedTerm_some_true .sum rfl, hbody1 t]; rfl
      · have hx2' := Set.mem_singleton_iff.mp hx2
        subst x
        have hne : ({Sum.inl 2} : Set Object) ≠ {Sum.inl 1} := by
          intro h
          have : (Sum.inl 2 : Object) ∈ ({Sum.inl 1} : Set Object) := h ▸ Set.mem_singleton _
          simp at this
        rw [guardedTerm_some_false .sum hne]; rfl)]
    have h12 : (Sum.inl 1 : Object) ≠ Sum.inl 2 := by simp
    simp [selThisFilter_obs, h12, guardedTerm_some_true, guardedTerm_some_false, hbody1 t]
  refine ⟨by simpa using heval 0, by simpa using heval 1, ?_⟩
  exact strictIte_missing_of_any_none .sum _ _ (x := Sum.inl 2) (by simp) hbody2_none

-- [utest->req~behavioral-integer-aggregates~1]
/-- An undefined filter (`5 / 0 = 0`) inside `evalComprehension` invalidates
the aggregate even with constant body `.literal 0`. -/
theorem temporal_comprehension_undefined_filter :
    evalComprehension model trace integers .sum
      (.set (.extent 1))
      (.atom (.integerEqual (.binary .divide (.literal 5) (.literal 0)) (.literal 0)))
      (.literal 0)
      (Behavioral.Environment.closed (.inl 1)) 0 = none := by
  simp only [evalComprehension, head_extent_two, Option.bind_some]
  apply filter_missing_invalidates_fold .sum _ _ (x := Sum.inl 1) (by simp)
  rw [formulaObservation_atom]
  simp [PartialObservation.primitives, PrimitiveExpression.Atom.eval,
    PrimitiveExpression.division_zero, Constraints.lift₂]

-- [utest->req~behavioral-integer-aggregates~1]
/-- Raw value-barrier witness under T2 parent-lifetime cancellation: when the
attachment's parent is absent at `t + 1`, signed `Formula.denote` makes both
`X a` and `!(X a)` true (breaking partition additivity), whereas raw-barrier
`formulaObservation` makes `X a` yield `some True` and `!(X a)` yield `some False`,
so `sum(where X a | 1) + sum(where !(X a) | 1) = sum(1)` holds unconditionally. -/
theorem t2_cancellation_filter_partition_witness :
    let ids : Identities Unit (Fin 2) :=
      { root := 0, directType := fun _ => (), parent := fun x => if x = 0 then none else some 0 }
    let τ : Trace Unit (Fin 2) :=
      { identities := ids, live := fun t => if t = 0 then {0, 1} else ∅, deref := fun _ _ _ _ => False }
    let O : PartialObservation (fun _ => Unit) (fun _ => Unit) (Fin 2) :=
      { atom := fun _ _ _ => some False, domain := fun _ _ _ => some Set.univ }
    let φ : Formula (fun _ => Unit) (fun _ => Unit) 1 := .next (.atom ())
    let ρ : Behavioral.Environment (Fin 2) 0 := Behavioral.Environment.closed 1
    -- Under signed `denote`, BOTH `φ` and `.not φ` hold under T2 cancellation:
    (φ.denote τ O.canonical true (ρ.push {0}) 0 ∧
      (Formula.not φ).denote τ O.canonical true (ρ.push {0}) 0) ∧
    -- Under raw value-barrier `formulaObservation`, `φ` and `.not φ` strictly complement:
    (∀ x : Fin 2, formulaObservation τ O φ ρ 0 x = some True ∧
      formulaObservation τ O (.not φ) ρ 0 x = some False) ∧
    -- Partition additivity holds (`2 + 0 = 2`):
    Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O φ ρ 0) (fun _ => some 1) = some 2 ∧
    Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O (.not φ) ρ 0) (fun _ => some 1) = some 0 ∧
    Arithmetic.Binary.add.eval
      (Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O φ ρ 0) (fun _ => some 1))
      (Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O (.not φ) ρ 0) (fun _ => some 1)) =
      Fold.sum.eval (Set.univ : Set (Fin 2)) (fun _ => some 1) := by
  classical
  dsimp only
  set ids : Identities Unit (Fin 2) :=
    { root := 0, directType := fun _ => (), parent := fun x => if x = 0 then none else some 0 }
  set τ : Trace Unit (Fin 2) :=
    { identities := ids, live := fun t => if t = 0 then {0, 1} else ∅, deref := fun _ _ _ _ => False }
  set O : PartialObservation (fun _ => Unit) (fun _ => Unit) (Fin 2) :=
    { atom := fun _ _ _ => some False, domain := fun _ _ _ => some Set.univ }
  set φ : Formula (fun _ => Unit) (fun _ => Unit) 1 := .next (.atom ())
  set ρ : Behavioral.Environment (Fin 2) 0 := Behavioral.Environment.closed 1
  have hdead : ¬ τ.ParentPresent ρ.this 1 := by
    simp [Trace.ParentPresent, τ, ids, ρ, Behavioral.Environment.closed]
  have hdef : ∀ x : Fin 2, φ.Defined τ O (ρ.push {x}) 0 := by
    intro x hp
    exact (hdead hp).elim
  have hobs : ∀ x : Fin 2, formulaObservation τ O φ ρ 0 x = some True := by
    intro x
    rw [formulaObservation_eq_some_true_iff]
    refine ⟨hdef x, ?_⟩
    intro hp
    exact (hdead hp).elim
  have hobs_not : ∀ x : Fin 2, formulaObservation τ O (.not φ) ρ 0 x = some False := by
    intro x
    rw [formulaObservation_raw_not, hobs x]
    simp
  have hsum_pos :
      Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O φ ρ 0) (fun _ => some 1) = some 2 := by
    rw [foldFiltered_eq_fold_selected .sum Set.finite_univ _ _ (fun x _ => by simp [hobs x])]
    have hsel : {x : Fin 2 | x ∈ (Set.univ : Set (Fin 2)) ∧ formulaObservation τ O φ ρ 0 x = some True} =
        Set.univ := by
      ext x; simp [hobs x]
    rw [hsel, fold_finite .sum Set.finite_univ _ (fun _ _ => rfl)]
    have hfin : (Set.finite_univ (α := Fin 2)).toFinset = ({0, 1} : Finset (Fin 2)) := by
      ext x; fin_cases x <;> simp
    rw [hfin]
    decide
  have hsum_neg :
      Fold.sum.evalFiltered (Set.univ : Set (Fin 2)) (formulaObservation τ O (.not φ) ρ 0) (fun _ => some 1) = some 0 := by
    apply foldFiltered_empty_selected .sum Set.finite_univ _ _
      (fun x _ => by simp [hobs_not x])
    intro x _
    simp [hobs_not x]
  refine ⟨⟨fun hp => (hdead hp).elim, fun hp => (hdead hp).elim⟩,
    fun x => ⟨hobs x, hobs_not x⟩, hsum_pos, hsum_neg, ?_⟩
  have hnot_fn : formulaObservation τ O (.not φ) ρ 0 =
      fun x => (formulaObservation τ O φ ρ 0 x).map Not := by
    funext x; exact formulaObservation_raw_not τ O φ ρ 0 x
  rw [hnot_fn]
  exact foldFiltered_partition_add (Set.univ : Set (Fin 2)) _ _ (fun x _ => by simp [hobs x])

end TemporalWitnesses
end Clafer.Behavioral.FilteredAggregateExamples
