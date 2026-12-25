module

public import Clafer.Behavioral.Properties
public import Clafer.Behavioral.ReferenceObservation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card

/-!
# Set-reference weighted indicator sums, functional-partition duality, and optional-parent guarding

Formalizes the semantic foundations behind solver encodings of reference-head
aggregates (`sum s.r.attr`), functional-partition bin-packing duals (`one`/`lone`),
and optional-parent constraint guarding (issue #446):

1. **Set-reference weighted indicator sum (`sum s.r.attr` / `sum s.r`):**
   Under Clafer's D3 occurrence-indexed folds (`Aggregate.Fold.eval`,
   `PrimitiveExpression`), folding a target-valued expression over reference
   heads `h ∈ heads s r` (as in direct primitive references `r -> int` /
   `r ->> int`, `sum s.r`, or explicit head comprehensions `sum h : s.r | h.attr`)
   sums `attr (target h)` per head. When `r` is a set reference (`->`),
   `Structural.Keys` forces `target` to be injective on each parent's head
   fiber, so the head fold equals the weighted target-membership indicator sum
   `weightedIndicatorSum T (target '' H) attr` as an exact `Option Int` equality
   — requiring `attr t` to be defined ONLY for selected targets `t ∈ target '' H`,
   never for unselected targets `t ∈ T \ target '' H`. (Here `attr t = none`
   models an undefined expression such as `1 / 0` or strict `.extract` on an
   undefined value; an absent optional child `w -> int ?` under Clafer's chained
   `sum s.r.w` simply has no `w`-head and contributes `0`.)
   For a bag reference (`->>`), the head fold equals the multiplicity-weighted
   target sum `∑ t ∈ T, fiberCard H target t * attr t`, and dropping multiplicity
   weights strictly undercounts whenever two distinct heads share a
   positive-weight target (e.g. `sum s.r` over `r ->> int`). By contrast, a
   chained object-attribute sum `sum s.r.w` over `r ->> Item` (`Item { w -> int }`)
   strips only the outermost `.dref` (`sum (s.r.dref.w)`) and folds over `w`-heads
   reached via the deduplicated relational image `s.r.dref`; bag references
   `r ->> Item` remain disqualified from `TargetGroup` / functional-partition
   encodings because `#heads(s, r)` can exceed `|s.r.dref|` (breaking
   `binCard_inRange_of_setRef_multiplicity`).

2. **Functional-partition duality (`one`/`lone` → `owner : T → Option P` & bin packing):**
   `all v : T | one s : P | v in s.r.dref` (`FunctionalPartitionTotal`) bijects with
   total `owner : T → P` (and `all v : T | lone s : P | v in s.r.dref`,
   `FunctionalPartitionPartial`, bijects with partial `owner : T → Option P`, where
   `none` represents the unassigned/`Unused` bin). Live-scoped assignments satisfy
   `owner v = some s → s ∈ liveP ∧ v ∈ liveT`, preserve per-bin loads, conserve
   global load (`∑ s ∈ P, load s = ∑_{v assigned} w v`, plus `unusedLoad` for `lone`,
   and `= ∑_{v ∈ T} w v` for `one`), preserve cardinality conservation and per-bin
   set-reference multiplicity bounds, and fail load conservation if a positive-weight
   item is shared across two distinct bins.

3. **Optional-parent guarding boundary:**
   An attached nested constraint (`Properties.Constraint.nested m d body`) constrains
   only live instances of `d` (`s ∈ head d → s ∈ live ∧ ...`) and holds vacuously when
   `d` has no live instances. Dropping the parent-liveness guard (emitting an
   unconditional global negation `¬ member` at root) turns a satisfiable model with
   absent optional parent into false UNSAT.
-/

@[expose] public section
namespace Clafer.Behavioral.SetSumPartition
open Semantics Constraints DPGraph.Predicates
open scoped BigOperators Classical

universe u v

/-! ## 1. Weighted membership-indicator sums and bag multiplicity decomposition -/

section WeightedIndicatorSum

variable {H' : Type u} {U : Type v}

-- [impl->req~behavioral-integer-aggregates~1]
/-- D3-partial weighted target-membership indicator sum over a target domain `T`.
Requires `T` finite and `attr t` defined ONLY for selected targets `t ∈ T ∩ selected`;
unselected targets contribute `0` even if `attr t = none`. Here `attr t = none`
models an undefined target expression (e.g., division by zero or strict extraction
on an undefined value); an absent optional child `w -> int ?` contributes `0` via
an empty `w`-head set. -/
noncomputable def weightedIndicatorSum (T selected : Set U) (attr : U → Option Int) :
    Option Int :=
  if hT : T.Finite then
    if ∀ t ∈ T, t ∈ selected → (attr t).isSome then
      some (∑ t ∈ hT.toFinset, if t ∈ selected then (attr t).getD 0 else 0)
    else none
  else none

-- [impl->req~behavioral-integer-aggregates~1]
/-- Number of heads in `H` mapping to target `t` (occurrence multiplicity). -/
noncomputable def fiberCard (H : Set H') (target : H' → U) (t : U) : Nat :=
  {h | h ∈ H ∧ target h = t}.ncard

-- [proof->req~behavioral-integer-aggregates~1]
theorem weightedIndicatorSum_defined_iff (T selected : Set U) (attr : U → Option Int) :
    (∃ n, weightedIndicatorSum T selected attr = some n) ↔
      T.Finite ∧ ∀ t ∈ T, t ∈ selected → (attr t).isSome := by
  unfold weightedIndicatorSum
  split <;> simp_all

theorem weightedIndicatorSum_finite {T : Set U} (hT : T.Finite) (selected : Set U)
    (attr : U → Option Int) (hdef : ∀ t ∈ T, t ∈ selected → (attr t).isSome) :
    weightedIndicatorSum T selected attr =
      some (∑ t ∈ hT.toFinset, if t ∈ selected then (attr t).getD 0 else 0) := by
  simp only [weightedIndicatorSum, dite_eq_left hT, ite_eq_left hdef]

@[simp] theorem weightedIndicatorSum_empty_selected {T : Set U} (hT : T.Finite)
    (attr : U → Option Int) :
    weightedIndicatorSum T ∅ attr = some 0 := by
  rw [weightedIndicatorSum_finite hT ∅ attr (by simp)]
  simp

theorem weightedIndicatorSum_infinite {T : Set U} (hT : T.Infinite) (selected : Set U)
    (attr : U → Option Int) :
    weightedIndicatorSum T selected attr = none := by
  simp [weightedIndicatorSum, hT]

theorem weightedIndicatorSum_missing (T selected : Set U) (attr : U → Option Int)
    {t : U} (htT : t ∈ T) (htS : t ∈ selected) (hnone : attr t = none) :
    weightedIndicatorSum T selected attr = none := by
  have bad : ¬ ∀ x ∈ T, x ∈ selected → (attr x).isSome := by
    intro h
    simpa [hnone] using h t htT htS
  by_cases hT : T.Finite
  · simp only [weightedIndicatorSum, dite_eq_left hT, ite_eq_right bad]
  · simp only [weightedIndicatorSum, dite_eq_right hT]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Unselected targets in `T \ selected` do not affect either definedness or value
of `weightedIndicatorSum`; in particular, `attr` may be `none` outside `selected`. -/
theorem weightedIndicatorSum_congr_on_selected (T selected : Set U)
    (attr₁ attr₂ : U → Option Int)
    (hagree : ∀ t ∈ T, t ∈ selected → attr₁ t = attr₂ t) :
    weightedIndicatorSum T selected attr₁ = weightedIndicatorSum T selected attr₂ := by
  unfold weightedIndicatorSum
  split
  · rename_i hT
    have hdefIff :
        (∀ t ∈ T, t ∈ selected → (attr₁ t).isSome) ↔
        (∀ t ∈ T, t ∈ selected → (attr₂ t).isSome) := by
      constructor <;> intro h t htT htS
      · rw [← hagree t htT htS]; exact h t htT htS
      · rw [hagree t htT htS]; exact h t htT htS
    by_cases hdef : ∀ t ∈ T, t ∈ selected → (attr₁ t).isSome
    · have hdef₂ : ∀ t ∈ T, t ∈ selected → (attr₂ t).isSome := hdefIff.mp hdef
      simp only [ite_eq_left hdef, ite_eq_left hdef₂]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htT : t ∈ T := hT.mem_toFinset.mp ht
      by_cases htS : t ∈ selected
      · simp [htS, hagree t htT htS]
      · simp [htS]
    · have hdef₂ : ¬ ∀ t ∈ T, t ∈ selected → (attr₂ t).isSome := mt hdefIff.mpr hdef
      simp only [ite_eq_right hdef, ite_eq_right hdef₂]
  · rfl

private theorem fiberCard_eq_filter_card {H : Set H'} (hH : H.Finite)
    (target : H' → U) (t : U) :
    fiberCard H target t = (hH.toFinset.filter (fun h => target h = t)).card := by
  unfold fiberCard
  have hEq : {h | h ∈ H ∧ target h = t} = ↑(hH.toFinset.filter (fun h => target h = t)) := by
    ext h
    simp [hH.mem_toFinset]
  rw [hEq, Set.ncard_coe_finset]

-- [proof->req~behavioral-integer-aggregates~1]
/-- General multiplicity-weighted target decomposition of an occurrence-indexed sum
(valid for both set references and bag references). -/
theorem sum_heads_eq_multiplicity_weighted {H : Set H'} {T : Set U}
    (hH : H.Finite) (hT : T.Finite) (target : H' → U) (hsub : target '' H ⊆ T)
    (f : U → Int) :
    (∑ h ∈ hH.toFinset, f (target h)) =
      ∑ t ∈ hT.toFinset, (fiberCard H target t : Int) * f t := by
  have hmaps : ∀ h ∈ hH.toFinset, target h ∈ hT.toFinset := fun h hh =>
    hT.mem_toFinset.mpr (hsub ⟨h, hH.mem_toFinset.mp hh, rfl⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro t _
  have hconst :
      ∑ h ∈ hH.toFinset.filter (fun h => target h = t), f (target h) =
      ∑ _h ∈ hH.toFinset.filter (fun h => target h = t), f t := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [(Finset.mem_filter.mp hh).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, fiberCard_eq_filter_card hH target t]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Occurrence-indexed `Aggregate.Fold.sum.eval` equals the multiplicity-weighted
target sum whenever all selected targets have defined attribute values. -/
theorem fold_sum_eq_multiplicity_weighted {H : Set H'} {T : Set U}
    (hH : H.Finite) (hT : T.Finite) (target : H' → U) (hsub : target '' H ⊆ T)
    (attr : U → Option Int) (hdef : ∀ t ∈ target '' H, (attr t).isSome) :
    Aggregate.Fold.sum.eval H (fun h => attr (target h)) =
      some (∑ t ∈ hT.toFinset, (fiberCard H target t : Int) * (attr t).getD 0) := by
  have hdefH : ∀ h ∈ H, (attr (target h)).isSome := fun h hh => hdef (target h) ⟨h, hh, rfl⟩
  rw [Aggregate.fold_finite .sum hH _ hdefH]
  congr 1
  exact sum_heads_eq_multiplicity_weighted hH hT target hsub (fun t => (attr t).getD 0)

-- [proof->req~behavioral-integer-aggregates~1]
/-- Injective target mapping (set reference) collapses every fiber multiplicity to `0` or `1`. -/
theorem fiberCard_eq_ite_of_injOn {H : Set H'} {target : H' → U}
    (hinj : Set.InjOn target H) (t : U) :
    fiberCard H target t = if t ∈ target '' H then 1 else 0 := by
  unfold fiberCard
  by_cases ht : t ∈ target '' H
  · obtain ⟨h₀, hh₀, rfl⟩ := ht
    have hEq : {h | h ∈ H ∧ target h = target h₀} = {h₀} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hh, heq⟩ => hinj hh hh₀ heq, fun heq => by subst heq; exact ⟨hh₀, rfl⟩⟩
    rw [hEq, Set.ncard_singleton, ite_eq_left ⟨h₀, hh₀, rfl⟩]
  · have hEq : {h | h ∈ H ∧ target h = t} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hh, rfl⟩
      exact ht ⟨h, hh, rfl⟩
    rw [hEq, Set.ncard_empty, ite_eq_right ht]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Exact `Option Int` equivalence for set-reference sums: when `target` is injective on `H`
and `target '' H ⊆ T`, the D3 occurrence-indexed fold `Fold.sum.eval H (attr ∘ target)`
equals `weightedIndicatorSum T (target '' H) attr` — matching both value AND partial
definedness (requiring `attr t` defined only on selected targets `target '' H`). -/
theorem set_ref_fold_sum_eq_weightedIndicatorSum {H : Set H'} {T : Set U}
    (hH : H.Finite) (hT : T.Finite) (target : H' → U)
    (hinj : Set.InjOn target H) (hsub : target '' H ⊆ T)
    (attr : U → Option Int) :
    Aggregate.Fold.sum.eval H (fun h => attr (target h)) =
      weightedIndicatorSum T (target '' H) attr := by
  have hdefIff :
      (∀ h ∈ H, (attr (target h)).isSome) ↔
      (∀ t ∈ T, t ∈ target '' H → (attr t).isSome) := by
    constructor
    · rintro hdef t _ ⟨h, hh, rfl⟩
      exact hdef h hh
    · intro hdef h hh
      exact hdef (target h) (hsub ⟨h, hh, rfl⟩) ⟨h, hh, rfl⟩
  by_cases hdef : ∀ h ∈ H, (attr (target h)).isSome
  · have hdefT : ∀ t ∈ T, t ∈ target '' H → (attr t).isSome := hdefIff.mp hdef
    have hdefImg : ∀ t ∈ target '' H, (attr t).isSome := fun t ht => hdefT t (hsub ht) ht
    rw [fold_sum_eq_multiplicity_weighted hH hT target hsub attr hdefImg,
      weightedIndicatorSum_finite hT (target '' H) attr hdefT]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [fiberCard_eq_ite_of_injOn hinj t]
    by_cases ht : t ∈ target '' H
    · simp [ht]
    · simp [ht]
  · have hdefT : ¬ ∀ t ∈ T, t ∈ target '' H → (attr t).isSome := mt hdefIff.mpr hdef
    have hleft : Aggregate.Fold.sum.eval H (fun h => attr (target h)) = none := by
      simp only [Aggregate.Fold.eval, dite_eq_left hH, ite_eq_right hdef]
    have hright : weightedIndicatorSum T (target '' H) attr = none := by
      simp only [weightedIndicatorSum, dite_eq_left hT, ite_eq_right hdefT]
    rw [hleft, hright]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Exact excess of an occurrence-indexed bag fold over the unweighted target-indicator sum. -/
theorem bag_vs_indicator_difference {H : Set H'} {T : Set U}
    (hH : H.Finite) (hT : T.Finite) (target : H' → U) (hsub : target '' H ⊆ T)
    (f : U → Int) :
    (∑ h ∈ hH.toFinset, f (target h)) -
      (∑ t ∈ hT.toFinset, if t ∈ target '' H then f t else 0) =
      ∑ t ∈ hT.toFinset,
        (if t ∈ target '' H then ((fiberCard H target t : Int) - 1) * f t else 0) := by
  rw [sum_heads_eq_multiplicity_weighted hH hT target hsub f, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ target '' H
  · simp [ht, sub_mul]
  · have hzero : fiberCard H target t = 0 := by
      unfold fiberCard
      have hEmpty : {h | h ∈ H ∧ target h = t} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hh, rfl⟩
        exact ht ⟨h, hh, rfl⟩
      rw [hEmpty, Set.ncard_empty]
    simp [ht, hzero]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Bag-reference soundness boundary: with nonnegative target weights, whenever two
distinct heads share a positive-weight target, occurrence-indexed `Fold.sum.eval` is
strictly greater than the unweighted target-membership indicator sum. -/
theorem bag_duplicate_head_strictly_greater {H : Set H'} {T : Set U}
    (hH : H.Finite) (hT : T.Finite) (target : H' → U) (hsub : target '' H ⊆ T)
    (attr : U → Option Int) (hdef : ∀ t ∈ target '' H, (attr t).isSome)
    (hnonneg : ∀ t ∈ target '' H, 0 ≤ (attr t).getD 0)
    {h₁ h₂ : H'} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hne : h₁ ≠ h₂)
    (hsame : target h₁ = target h₂) (hpos : 0 < (attr (target h₁)).getD 0) :
    ∃ nOcc nInd,
      Aggregate.Fold.sum.eval H (fun h => attr (target h)) = some nOcc ∧
      weightedIndicatorSum T (target '' H) attr = some nInd ∧
      nInd < nOcc := by
  have hdefH : ∀ h ∈ H, (attr (target h)).isSome := fun h hh => hdef (target h) ⟨h, hh, rfl⟩
  have hdefT : ∀ t ∈ T, t ∈ target '' H → (attr t).isSome := fun t _ ht => hdef t ht
  refine ⟨∑ h ∈ hH.toFinset, (attr (target h)).getD 0,
    ∑ t ∈ hT.toFinset, if t ∈ target '' H then (attr t).getD 0 else 0,
    Aggregate.fold_finite .sum hH _ hdefH,
    weightedIndicatorSum_finite hT (target '' H) attr hdefT, ?_⟩
  have hdiff := bag_vs_indicator_difference hH hT target hsub (fun t => (attr t).getD 0)
  suffices hgt : 0 < ∑ t ∈ hT.toFinset,
      (if t ∈ target '' H then ((fiberCard H target t : Int) - 1) * (attr t).getD 0 else 0) by
    omega
  have hterm_nonneg : ∀ t ∈ hT.toFinset,
      0 ≤ (if t ∈ target '' H then ((fiberCard H target t : Int) - 1) * (attr t).getD 0 else 0) := by
    intro t _
    by_cases ht : t ∈ target '' H
    · rw [ite_eq_left ht]
      obtain ⟨h₀, hh₀, rfl⟩ := ht
      have hcard_ge : 1 ≤ fiberCard H target (target h₀) := by
        rw [fiberCard_eq_filter_card hH target (target h₀)]
        exact Finset.one_le_card.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hH.mem_toFinset.mpr hh₀, rfl⟩⟩
      exact Int.mul_nonneg (by omega) (hnonneg _ ⟨h₀, hh₀, rfl⟩)
    · rw [ite_eq_right ht]
  have ht₁_mem : target h₁ ∈ hT.toFinset := hT.mem_toFinset.mpr (hsub ⟨h₁, hh₁, rfl⟩)
  have hcard_ge2 : 2 ≤ fiberCard H target (target h₁) := by
    rw [fiberCard_eq_filter_card hH target (target h₁)]
    have hsubPair : ({h₁, h₂} : Finset H') ⊆ hH.toFinset.filter (fun h => target h = target h₁) := by
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact Finset.mem_filter.mpr ⟨hH.mem_toFinset.mpr hh₁, rfl⟩
      · rw [Finset.mem_singleton.mp hh']
        exact Finset.mem_filter.mpr ⟨hH.mem_toFinset.mpr hh₂, hsame.symm⟩
    have hpair : ({h₁, h₂} : Finset H').card = 2 := Finset.card_pair hne
    exact hpair ▸ Finset.card_le_card hsubPair
  have hterm_pos :
      0 < (if target h₁ ∈ target '' H
        then ((fiberCard H target (target h₁) : Int) - 1) * (attr (target h₁)).getD 0
        else 0) := by
    rw [ite_eq_left ⟨h₁, hh₁, rfl⟩]
    exact Int.mul_pos (by omega) hpos
  exact Finset.sum_pos' hterm_nonneg ⟨target h₁, ht₁_mem, hterm_pos⟩

end WeightedIndicatorSum

/-! ## 2. `Structural.Keys` `.referenceSet` injectivity bridge & `PrimitiveExpression` -/

section StructuralKeysBridge

variable {k : Nat} {U : Type u}

-- [impl->req~behavioral-reference-atoms~1]
/-- Inherited target image of a parent `p`'s head fiber under declaration `d` at time `t`. -/
def inheritedTargets (m : Structural.Core k) (τ : Trace (Fin k) U) (t : Nat)
    (d : Fin k) (p : U) : Set U :=
  {y | ∃ x ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d p,
    InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d x y}

-- [impl->req~behavioral-reference-atoms~1]
/-- Canonical totalized target function on live heads of `d` at time `t`, obtained from
`Structural.Valid.inherited_reference`. Values outside `(τ.raw ... t).head d` are unused. -/
noncomputable def targetOf {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o) (t : Nat) (x : U) : U :=
  if hx : x ∈ (τ.raw m.toEffectiveCore t).head d then
    (valid.inherited_reference owner hx).choose
  else x

-- [proof->req~behavioral-reference-atoms~1]
theorem targetOf_deref {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o) {t : Nat} {x : U}
    (hx : x ∈ (τ.raw m.toEffectiveCore t).head d) :
    InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d x
      (targetOf valid owner t x) := by
  simpa [targetOf, hx] using (valid.inherited_reference owner hx).choose_spec.1

theorem targetOf_eq_of_deref {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o) {t : Nat} {x y : U}
    (hlink : InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d x y) :
    targetOf valid owner t x = y := by
  have hx : x ∈ (τ.raw m.toEffectiveCore t).head d :=
    ((InheritedReference.deref_owner owner x y).mp hlink).1
  exact valid.refined_reference_agrees (targetOf_deref valid owner hx) hlink

theorem targetOf_image_heads {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o) (t : Nat) (p : U) :
    targetOf valid owner t '' ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d p =
      inheritedTargets m τ t d p := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxHead : x ∈ (τ.raw m.toEffectiveCore t).head d :=
      ((valid.states t).typed.1 d p x hx).1
    exact ⟨x, hx, targetOf_deref valid owner hxHead⟩
  · rintro ⟨x, hx, hlink⟩
    exact ⟨x, hx, targetOf_eq_of_deref valid owner hlink⟩

theorem inheritedTargets_subset_head {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o c : Fin k}
    (owner : InheritedReference.Owner m.family d o)
    (htarget : (m.family.reference o).target = some c) (t : Nat) (p : U) :
    inheritedTargets m τ t d p ⊆ (τ.raw m.toEffectiveCore t).head c := by
  rintro y ⟨_, _, hlink⟩
  exact valid.target_typed owner htarget hlink

-- [proof->req~behavioral-reference-atoms~1]
/-- `Structural.Keys` for `.referenceSet` guarantees that the dereference target function
is injective on every parent's head fiber `ReferenceObservation.heads`. -/
theorem structural_keys_injOn_heads {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d o : Fin k}
    (owner : InheritedReference.Owner m.family d o)
    (hset : (m.family.reference o).kind = .referenceSet) (t : Nat) (p : U) :
    Set.InjOn (targetOf valid owner t)
      (ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d p) := by
  intro x hx z hz heq
  have hxHead : x ∈ (τ.raw m.toEffectiveCore t).head d :=
    ((valid.states t).typed.1 d p x hx).1
  have hzHead : z ∈ (τ.raw m.toEffectiveCore t).head d :=
    ((valid.states t).typed.1 d p z hz).1
  have hxy := targetOf_deref valid owner hxHead
  have hzy := targetOf_deref valid owner hzHead
  rw [heq] at hxy
  exact (valid.states t).keys d o owner hset p (targetOf valid owner t z) x z hx hxy hz hzy

theorem child_this_eval_eq_heads (m : Structural.Core k) (τ : Trace (Fin k) U)
    {n : Nat} (ρ : Environment U n) (t : Nat) (d : Fin k) :
    (SetExpr.step (.child d) .this).eval m.toEffectiveCore (Structural.observed m τ) ρ t =
      ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this := by
  ext x
  simp only [SetExpr.eval, Step.image, Step.relation, Structural.observed_contains,
    ReferenceObservation.heads, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨rfl, _⟩, hcont⟩
    exact hcont
  · intro hcont
    exact ⟨ρ.this, ⟨rfl, hcont.1.1⟩, hcont⟩

private theorem fold_occurrences_singleton {S : Set U} (val : U → Option Int) :
    Aggregate.Fold.sum.eval (PrimitiveExpression.occurrences [S]) (fun ix => val ix.2) =
      Aggregate.Fold.sum.eval S val := by
  let e : (Fin ([S] : List (Set U)).length × U) ≃ U :=
    { toFun := Prod.snd
      invFun := fun x => (⟨0, Nat.zero_lt_one⟩, x)
      left_inv := fun ⟨i, x⟩ => by
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        rfl
      right_inv := fun _ => rfl }
  have hImg : e '' PrimitiveExpression.occurrences [S] = S := by
    ext x
    constructor
    · rintro ⟨⟨i, y⟩, hy, rfl⟩
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      exact hy
    · intro hx
      exact ⟨(⟨0, Nat.zero_lt_one⟩, x), hx, rfl⟩
  have hFinIff : (PrimitiveExpression.occurrences [S]).Finite ↔ S.Finite := by
    have h := Set.finite_image_iff (f := e) (s := PrimitiveExpression.occurrences [S])
      e.injective.injOn
    rw [hImg] at h
    exact h.symm
  by_cases hS : S.Finite
  · have hOcc : (PrimitiveExpression.occurrences [S]).Finite := hFinIff.mpr hS
    have hDefIff :
        (∀ ix ∈ PrimitiveExpression.occurrences [S], (val ix.2).isSome) ↔
        (∀ x ∈ S, (val x).isSome) := by
      constructor
      · intro h x hx
        exact h (⟨0, Nat.zero_lt_one⟩, x) hx
      · intro h ⟨i, x⟩ hx
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        exact h x hx
    by_cases hdef : ∀ x ∈ S, (val x).isSome
    · rw [Aggregate.fold_finite .sum hOcc _ (hDefIff.mpr hdef),
        Aggregate.fold_finite .sum hS _ hdef]
      dsimp only
      congr 1
      have hFinEq : hOcc.toFinset.image e = hS.toFinset := by
        ext x
        simp only [Finset.mem_image, Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨⟨i, y⟩, hy, rfl⟩
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi
          exact hy
        · intro hx
          exact ⟨(⟨0, Nat.zero_lt_one⟩, x), hx, rfl⟩
      rw [← hFinEq, Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      rfl
    · have hdefOcc : ¬ ∀ ix ∈ PrimitiveExpression.occurrences [S], (val ix.2).isSome :=
        mt hDefIff.mp hdef
      simp only [Aggregate.Fold.eval, dite_eq_left hOcc, ite_eq_right hdefOcc,
        dite_eq_left hS, ite_eq_right hdef]
  · have hOcc : ¬ (PrimitiveExpression.occurrences [S]).Finite := mt hFinIff.mp hS
    simp only [Aggregate.Fold.eval, dite_eq_right hOcc, dite_eq_right hS]

-- [proof->req~behavioral-integer-aggregates~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Full `PrimitiveExpression` bridge: under `Structural.Valid`, for any set reference `d`
(`->`, owned by `o` with `.referenceSet`), evaluating `sum this.d.body` where `body` factors
through the dereferenced target attribute `attr` equals `weightedIndicatorSum` over any
finite target superset `T`. -/
theorem structural_set_ref_primitive_fold_eq_weightedIndicatorSum
    {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) (R : IntegerRealization U)
    {d o : Fin k} (owner : InheritedReference.Owner m.family d o)
    (hset : (m.family.reference o).kind = .referenceSet)
    {n : Nat} (ρ : Environment U n) (t : Nat)
    {T : Set U} (hHeads : (ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this).Finite)
    (hT : T.Finite) (hsub : inheritedTargets m τ t d ρ.this ⊆ T)
    (body : IntegerExpr (Fin k) (n + 1)) (attr : U → Option Int)
    (hfactor : ∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this, ∀ y,
      InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d h y →
      PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {h}) t body =
        attr y) :
    PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R ρ t
      (.fold .sum (.cons (.set (.step (.child d) .this)) .nil) body) =
      weightedIndicatorSum T (inheritedTargets m τ t d ρ.this) attr := by
  rw [PrimitiveExpression.fold_eval]
  simp only [PrimitiveExpression.collections, PrimitiveExpression.collection,
    child_this_eval_eq_heads, lift₂, Option.bind_some, Option.map_some]
  rw [fold_occurrences_singleton (val := fun h =>
    PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R (ρ.push {h}) t body)]
  have hEqVal :
      Aggregate.Fold.sum.eval
        (ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this)
        (fun h => PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
          (ρ.push {h}) t body) =
      Aggregate.Fold.sum.eval
        (ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this)
        (fun h => attr (targetOf valid owner t h)) := by
    have hPoint : ∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this,
        PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
          (ρ.push {h}) t body = attr (targetOf valid owner t h) := by
      intro h hh
      have hhHead : h ∈ (τ.raw m.toEffectiveCore t).head d :=
        ((valid.states t).typed.1 d ρ.this h hh).1
      exact hfactor h hh (targetOf valid owner t h) (targetOf_deref valid owner hhHead)
    unfold Aggregate.Fold.eval
    simp only [dite_eq_left hHeads]
    have hDefIff :
        (∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this,
          (PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
            (ρ.push {h}) t body).isSome) ↔
        (∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this,
          (attr (targetOf valid owner t h)).isSome) := by
      constructor <;> intro hdef h hh
      · rw [← hPoint h hh]; exact hdef h hh
      · rw [hPoint h hh]; exact hdef h hh
    by_cases hdef : ∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this,
        (attr (targetOf valid owner t h)).isSome
    · simp only [ite_eq_left (hDefIff.mpr hdef), ite_eq_left hdef]
      congr 1
      apply Finset.sum_congr rfl
      intro h hh
      rw [hPoint h (hHeads.mem_toFinset.mp hh)]
    · have hdef' : ¬ ∀ h ∈ ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d ρ.this,
          (PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
            (ρ.push {h}) t body).isSome := mt hDefIff.mp hdef
      simp only [ite_eq_right hdef', ite_eq_right hdef]
  rw [hEqVal, ← targetOf_image_heads valid owner t ρ.this]
  exact set_ref_fold_sum_eq_weightedIndicatorSum hHeads hT (targetOf valid owner t)
    (structural_keys_injOn_heads valid owner hset t ρ.this)
    ((targetOf_image_heads valid owner t ρ.this).symm ▸ hsub) attr

end StructuralKeysBridge

/-! ## 3. Functional-partition duality (`one`/`lone` → `owner : T → Option P` & `IrBinPacking`) -/

section FunctionalPartition

variable {P : Type u} {T : Type v} {U : Type u}

-- [impl->req~behavioral-integer-aggregates~1]
/-- Typing invariant for a binary bin-item relation restricted to live parents and targets. -/
def RelationScoped (liveP liveT : Set U) (rel : U → U → Prop) : Prop :=
  ∀ s v, rel s v → s ∈ liveP ∧ v ∈ liveT

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-integer-aggregates~1]
/-- Under `Structural.Valid`, the inherited-target membership relation
`fun s v => v ∈ inheritedTargets m τ t d s` is scoped to the live heads of the
parent declaration `p` and the target declaration `c`. -/
theorem inheritedTargets_relationScoped {k : Nat} {m : Structural.Core k} {τ : Trace (Fin k) U}
    (valid : Structural.Valid m τ) {d p o c : Fin k}
    (hparent : m.family.parent d = some p)
    (owner : InheritedReference.Owner m.family d o)
    (htarget : (m.family.reference o).target = some c) (t : Nat) :
    RelationScoped ((τ.raw m.toEffectiveCore t).head p) ((τ.raw m.toEffectiveCore t).head c)
      (fun s v => v ∈ inheritedTargets m τ t d s) := by
  intro s v ⟨x, hx, hlink⟩
  refine ⟨?_, valid.target_typed owner htarget hlink⟩
  obtain ⟨_, p', hp', hs⟩ := (valid.states t).typed.1 d s x hx
  have heq : p' = p := Option.some.inj (hp'.symm.trans hparent)
  exact heq ▸ hs

-- [impl->req~behavioral-integer-aggregates~1]
/-- Total functional partition (`all v : T | one s : P | rel s v`): every live target
belongs to a unique live parent bin. -/
def FunctionalPartitionTotal (liveP liveT : Set U) (rel : U → U → Prop) : Prop :=
  Quantifier.all.eval liveT (fun v => Quantifier.one.eval liveP (fun s => rel s v))

-- [impl->req~behavioral-integer-aggregates~1]
/-- Partial functional partition (`all v : T | lone s : P | rel s v`): every live target
belongs to at most one live parent bin (unassigned targets map to Choco's `Unused` bin). -/
def FunctionalPartitionPartial (liveP liveT : Set U) (rel : U → U → Prop) : Prop :=
  Quantifier.all.eval liveT (fun v => Quantifier.lone.eval liveP (fun s => rel s v))

-- [impl->req~behavioral-integer-aggregates~1]
/-- Liveness invariant for a dual `owner : U → Option U` assignment: assigned items and
their owning bins must both be live (respecting optional parents and optional targets). -/
def OwnerScoped (liveP liveT : Set U) (owner : U → Option U) : Prop :=
  ∀ v s, owner v = some s → s ∈ liveP ∧ v ∈ liveT

-- [impl->req~behavioral-integer-aggregates~1]
/-- Total liveness-scoped owner assignment (`one` partition dual). -/
def OwnerTotal (liveP liveT : Set U) (owner : U → Option U) : Prop :=
  OwnerScoped liveP liveT owner ∧ ∀ v ∈ liveT, ∃ s ∈ liveP, owner v = some s

-- [proof->req~behavioral-integer-aggregates~1]
theorem functionalPartitionTotal_implies_partial {liveP liveT : Set U} {rel : U → U → Prop}
    (h : FunctionalPartitionTotal liveP liveT rel) :
    FunctionalPartitionPartial liveP liveT rel := by
  intro v hv s₁ hs₁ s₂ hs₂ hrel₁ hrel₂
  obtain ⟨s₀, _, huniq⟩ := h v hv
  exact (huniq s₁ ⟨hs₁, hrel₁⟩).trans (huniq s₂ ⟨hs₂, hrel₂⟩).symm

-- [proof->req~behavioral-integer-aggregates~1]
/-- Pure typed bijection for `one` (total functional partition): relations where every
item `v : T` has a unique bin `s : P` biject with total functions `owner : T → P`
via `rel s v ↔ owner v = s`. -/
noncomputable def totalPartitionEquiv (P : Type u) (T : Type v) :
    { rel : P → T → Prop // ∀ v, ∃! s, rel s v } ≃ (T → P) where
  toFun r v := (r.property v).choose
  invFun owner := ⟨fun s v => owner v = s, fun v => ⟨owner v, rfl, fun _ hs => hs.symm⟩⟩
  left_inv r := by
    apply Subtype.ext
    funext s v
    apply propext
    exact ⟨fun h => h ▸ (r.property v).choose_spec.1,
      fun h => ((r.property v).choose_spec.2 s h).symm⟩
  right_inv owner := by
    funext v
    have hex : ∃! s, owner v = s := ⟨owner v, rfl, fun _ hs => hs.symm⟩
    exact hex.choose_spec.1.symm

-- [proof->req~behavioral-integer-aggregates~1]
/-- Pure typed bijection for `lone` (partial functional partition): relations where every
item `v : T` has at most one bin `s : P` biject with partial functions `owner : T → Option P`
via `rel s v ↔ owner v = some s` (with `none` modeling the `Unused` bin). -/
noncomputable def partialPartitionEquiv (P : Type u) (T : Type v) :
    { rel : P → T → Prop // ∀ v s₁ s₂, rel s₁ v → rel s₂ v → s₁ = s₂ } ≃ (T → Option P) where
  toFun r v :=
    if h : ∃ s, r.val s v then some h.choose else none
  invFun owner := ⟨fun s v => owner v = some s, fun v s₁ s₂ h₁ h₂ =>
    Option.some.inj (h₁.symm.trans h₂)⟩
  left_inv r := by
    apply Subtype.ext
    funext s v
    apply propext
    by_cases h : ∃ s', r.val s' v
    · simp only [dite_eq_left h, Option.some.injEq]
      exact ⟨fun heq => heq ▸ h.choose_spec, fun hsv => r.property v h.choose s h.choose_spec hsv⟩
    · simp only [dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hsv => h ⟨s, hsv⟩
  right_inv owner := by
    funext v
    cases hv : owner v with
    | none =>
      have hno : ¬ ∃ s, owner v = some s := by
        rintro ⟨s, hs⟩
        rw [hv] at hs
        cases hs
      simp only [dite_eq_right hno]
    | some s₀ =>
      have hex : ∃ s, owner v = some s := ⟨s₀, hv⟩
      simp only [dite_eq_left hex, Option.some.injEq]
      exact Option.some.inj (hv.symm.trans hex.choose_spec).symm

-- [proof->req~behavioral-integer-aggregates~1]
/-- Live-set bijection for `lone` (partial functional partition over live parents `liveP`
and live targets `liveT`): bijects with liveness-scoped `owner : U → Option U` via
`rel s v ↔ owner v = some s`. -/
noncomputable def scopedPartialPartitionEquiv (liveP liveT : Set U) :
    { rel : U → U → Prop // RelationScoped liveP liveT rel ∧
        FunctionalPartitionPartial liveP liveT rel } ≃
    { owner : U → Option U // OwnerScoped liveP liveT owner } where
  toFun r :=
    ⟨fun v => if h : ∃ s, r.val s v then some h.choose else none,
     fun v s hs => by
      by_cases h : ∃ s', r.val s' v
      · simp only [dite_eq_left h, Option.some.injEq] at hs
        exact r.property.1 s v (hs ▸ h.choose_spec)
      · simp only [dite_eq_right h, reduceCtorEq] at hs⟩
  invFun o :=
    ⟨fun s v => o.val v = some s,
     ⟨fun s v h => o.property v s h,
      fun v _ s₁ _ s₂ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)⟩⟩
  left_inv r := by
    apply Subtype.ext
    funext s v
    apply propext
    by_cases h : ∃ s', r.val s' v
    · simp only [dite_eq_left h, Option.some.injEq]
      constructor
      · intro heq
        exact heq ▸ h.choose_spec
      · intro hsv
        have ⟨hs₁, hv⟩ := r.property.1 h.choose v h.choose_spec
        have ⟨hs₂, _⟩ := r.property.1 s v hsv
        exact r.property.2 v hv h.choose hs₁ s hs₂ h.choose_spec hsv
    · simp only [dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hsv => h ⟨s, hsv⟩
  right_inv o := by
    apply Subtype.ext
    funext v
    cases hv : o.val v with
    | none =>
      have hno : ¬ ∃ s, o.val v = some s := by
        rintro ⟨s, hs⟩
        rw [hv] at hs
        cases hs
      simp only [dite_eq_right hno]
    | some s₀ =>
      have hex : ∃ s, o.val v = some s := ⟨s₀, hv⟩
      simp only [dite_eq_left hex, Option.some.injEq]
      exact Option.some.inj (hv.symm.trans hex.choose_spec).symm

-- [proof->req~behavioral-integer-aggregates~1]
/-- Live-set bijection for `one` (total functional partition over live parents `liveP`
and live targets `liveT`): bijects with total liveness-scoped `owner : U → Option U`. -/
noncomputable def scopedTotalPartitionEquiv (liveP liveT : Set U) :
    { rel : U → U → Prop // RelationScoped liveP liveT rel ∧
        FunctionalPartitionTotal liveP liveT rel } ≃
    { owner : U → Option U // OwnerTotal liveP liveT owner } where
  toFun r :=
    ⟨(scopedPartialPartitionEquiv liveP liveT ⟨r.val, r.property.1,
        functionalPartitionTotal_implies_partial r.property.2⟩).val,
     ⟨(scopedPartialPartitionEquiv liveP liveT ⟨r.val, r.property.1,
        functionalPartitionTotal_implies_partial r.property.2⟩).property,
      fun v hv => by
        obtain ⟨s, ⟨hsP, hsv⟩, _⟩ := r.property.2 v hv
        have hex : ∃ s', r.val s' v := ⟨s, hsv⟩
        refine ⟨hex.choose, (r.property.1 hex.choose v hex.choose_spec).1, ?_⟩
        simp only [scopedPartialPartitionEquiv, Equiv.coe_fn_mk, dite_eq_left hex]⟩⟩
  invFun o :=
    ⟨fun s v => o.val v = some s,
     ⟨fun s v h => o.property.1 v s h,
      fun v hv => by
        obtain ⟨s, hsP, hsv⟩ := o.property.2 v hv
        exact ⟨s, ⟨hsP, hsv⟩, fun s' ⟨_, hs'v⟩ => Option.some.inj (hs'v.symm.trans hsv)⟩⟩⟩
  left_inv r := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((scopedPartialPartitionEquiv liveP liveT).left_inv
      ⟨r.val, r.property.1, functionalPartitionTotal_implies_partial r.property.2⟩)
    exact h
  right_inv o := by
    apply Subtype.ext
    have h := congrArg Subtype.val ((scopedPartialPartitionEquiv liveP liveT).right_inv
      ⟨o.val, o.property.1⟩)
    exact h

-- [proof->req~behavioral-integer-aggregates~1]
/-- Behavioral `Formula.denote` correspondence for `all v : T | one s : P | body`:
positive source denotation agrees with `FunctionalPartitionTotal`. -/
theorem formula_all_one_iff_functionalPartitionTotal
    {A D : Nat → Type} {C : Type} {n : Nat} {liveP : Set U}
    (τ : Trace C U) (O : Observation A D U) (ρ : Environment U n) (t : Nat)
    (domT : D n) (domP : D (n + 1)) (body : Formula A D (n + 2))
    (hdomP : ∀ v ∈ O.domain domT ρ t, O.domain domP (ρ.push {v}) t = liveP) :
    (Formula.quant .all domT (.quant .one domP body)).denote τ O true ρ t ↔
      FunctionalPartitionTotal liveP (O.domain domT ρ t)
        (fun s v => body.raw τ O ((ρ.push {v}).push {s}) t) := by
  simp only [Formula.denote, polarity, ite_true, FunctionalPartitionTotal, Quantifier.eval]
  constructor <;> intro h v hv
  · simpa only [hdomP v hv] using h v hv
  · simpa only [hdomP v hv] using h v hv

-- [proof->req~behavioral-integer-aggregates~1]
/-- Behavioral `Formula.denote` correspondence for `all v : T | lone s : P | body`:
positive source denotation agrees with `FunctionalPartitionPartial`. -/
theorem formula_all_lone_iff_functionalPartitionPartial
    {A D : Nat → Type} {C : Type} {n : Nat} {liveP : Set U}
    (τ : Trace C U) (O : Observation A D U) (ρ : Environment U n) (t : Nat)
    (domT : D n) (domP : D (n + 1)) (body : Formula A D (n + 2))
    (hdomP : ∀ v ∈ O.domain domT ρ t, O.domain domP (ρ.push {v}) t = liveP) :
    (Formula.quant .all domT (.quant .lone domP body)).denote τ O true ρ t ↔
      FunctionalPartitionPartial liveP (O.domain domT ρ t)
        (fun s v => body.raw τ O ((ρ.push {v}).push {s}) t) := by
  simp only [Formula.denote, polarity, ite_true, FunctionalPartitionPartial, Quantifier.eval]
  constructor <;> intro h v hv
  · simpa only [hdomP v hv] using h v hv
  · simpa only [hdomP v hv] using h v hv

/-! ### `IrBinPacking` bin loads, global conservation, and cardinality bounds -/

-- [impl->req~behavioral-integer-aggregates~1]
/-- Bin load of parent `s` under dual assignment `owner : U → Option U` and weights `w`. -/
noncomputable def binLoad {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (w : U → Int) (s : U) : Int :=
  ∑ v ∈ hT.toFinset.filter (fun v => owner v = some s), w v

-- [impl->req~behavioral-integer-aggregates~1]
/-- Total weight of all assigned items (`owner v ≠ none`). -/
noncomputable def assignedLoad {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (w : U → Int) : Int :=
  ∑ v ∈ hT.toFinset.filter (fun v => (owner v).isSome), w v

-- [impl->req~behavioral-integer-aggregates~1]
/-- Total weight of unassigned items (`owner v = none`, modeling Choco's `Unused` bin). -/
noncomputable def unusedLoad {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (w : U → Int) : Int :=
  ∑ v ∈ hT.toFinset.filter (fun v => owner v = none), w v

-- [impl->req~behavioral-integer-aggregates~1]
/-- Number of live items assigned to bin `s`. -/
noncomputable def binCard {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (s : U) : Nat :=
  (hT.toFinset.filter (fun v => owner v = some s)).card

-- [proof->req~behavioral-integer-aggregates~1]
/-- Each bin's `weightedIndicatorSum` under `rel s v ↔ owner v = some s` equals `binLoad`. -/
theorem binLoad_eq_weightedIndicatorSum {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (w : U → Int) (s : U) :
    weightedIndicatorSum liveT {v | owner v = some s} (fun v => some (w v)) =
      some (binLoad hT owner w s) := by
  rw [weightedIndicatorSum_finite hT _ _ (by simp)]
  congr 1
  unfold binLoad
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : owner t = some s <;> simp [ht]

-- [proof->req~behavioral-integer-aggregates~1]
/-- An absent (non-live) parent owns no items: its bin load and cardinality are zero. -/
theorem binLoad_and_card_absent_parent {liveP liveT : Set U} (hT : liveT.Finite)
    {owner : U → Option U} (hscoped : OwnerScoped liveP liveT owner)
    (w : U → Int) {s : U} (habsent : s ∉ liveP) :
    binLoad hT owner w s = 0 ∧ binCard hT owner s = 0 := by
  have hEmpty : hT.toFinset.filter (fun v => owner v = some s) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hown
    exact habsent (hscoped v s hown).1
  simp [binLoad, binCard, hEmpty]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Nonnegative item weights yield nonnegative per-bin loads bounded by total item weight. -/
theorem binLoad_nonneg_and_le_total {liveT : Set U} (hT : liveT.Finite)
    (owner : U → Option U) (w : U → Int)
    (hnonneg : ∀ v ∈ liveT, 0 ≤ w v) (s : U) :
    0 ≤ binLoad hT owner w s ∧ binLoad hT owner w s ≤ ∑ v ∈ hT.toFinset, w v := by
  constructor
  · exact Finset.sum_nonneg (fun v hv => hnonneg v (hT.mem_toFinset.mp (Finset.mem_filter.mp hv).1))
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v hv _ => hnonneg v (hT.mem_toFinset.mp hv))

-- [proof->req~behavioral-integer-aggregates~1]
/-- Global load conservation for `lone` (partial functional partition):
the sum of bin loads over live parents equals `assignedLoad`, and adding Choco's
`Unused` bin (`unusedLoad`) recovers the total item weight `∑ v ∈ liveT, w v`. -/
theorem binPacking_partial_load_conservation {liveP liveT : Set U}
    (hP : liveP.Finite) (hT : liveT.Finite)
    {owner : U → Option U} (hscoped : OwnerScoped liveP liveT owner) (w : U → Int) :
    (∑ s ∈ hP.toFinset, binLoad hT owner w s) = assignedLoad hT owner w ∧
    (∑ s ∈ hP.toFinset, binLoad hT owner w s) + unusedLoad hT owner w =
      ∑ v ∈ hT.toFinset, w v := by
  have hpart :
      (∑ s ∈ hP.toFinset, binLoad hT owner w s) = assignedLoad hT owner w := by
    unfold binLoad assignedLoad
    have hsplit :
        ∀ v ∈ hT.toFinset.filter (fun v => (owner v).isSome),
          (∑ s ∈ hP.toFinset, if owner v = some s then w v else 0) = w v := by
      intro v hv
      have hsome : (owner v).isSome := (Finset.mem_filter.mp hv).2
      cases hown : owner v with
      | none => simp [hown] at hsome
      | some s₀ =>
        have hs₀P : s₀ ∈ hP.toFinset := hP.mem_toFinset.mpr (hscoped v s₀ hown).1
        simp [hs₀P]
    calc
      ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset.filter (fun v => owner v = some s), w v
        = ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset, if owner v = some s then w v else 0 := by
          apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_filter]
      _ = ∑ v ∈ hT.toFinset, ∑ s ∈ hP.toFinset, if owner v = some s then w v else 0 :=
          Finset.sum_comm
      _ = ∑ v ∈ hT.toFinset,
            if (owner v).isSome then (∑ s ∈ hP.toFinset, if owner v = some s then w v else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          cases hown : owner v with
          | none => simp
          | some s₀ => simp
      _ = ∑ v ∈ hT.toFinset.filter (fun v => (owner v).isSome),
            ∑ s ∈ hP.toFinset, if owner v = some s then w v else 0 := by
          rw [← Finset.sum_filter]
      _ = ∑ v ∈ hT.toFinset.filter (fun v => (owner v).isSome), w v :=
          Finset.sum_congr rfl hsplit
  refine ⟨hpart, ?_⟩
  rw [hpart]
  unfold assignedLoad unusedLoad
  have hcomp :
      hT.toFinset.filter (fun v => owner v = none) =
      hT.toFinset.filter (fun v => ¬ (owner v).isSome) := by
    ext v
    simp only [Finset.mem_filter]
    cases owner v <;> simp
  rw [hcomp]
  exact Finset.sum_filter_add_sum_filter_not hT.toFinset (fun v => (owner v).isSome) w

-- [proof->req~behavioral-integer-aggregates~1]
/-- Global load conservation for `one` (total functional partition):
the `Unused` bin has load `0`, and `∑ s ∈ liveP, binLoad s = ∑ v ∈ liveT, w v`. -/
theorem binPacking_total_load_conservation {liveP liveT : Set U}
    (hP : liveP.Finite) (hT : liveT.Finite)
    {owner : U → Option U} (htotal : OwnerTotal liveP liveT owner) (w : U → Int) :
    unusedLoad hT owner w = 0 ∧
    (∑ s ∈ hP.toFinset, binLoad hT owner w s) = ∑ v ∈ hT.toFinset, w v := by
  have hunused : unusedLoad hT owner w = 0 := by
    unfold unusedLoad
    have hEmpty : hT.toFinset.filter (fun v => owner v = none) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hv hnone
      obtain ⟨s, _, hs⟩ := htotal.2 v (hT.mem_toFinset.mp hv)
      rw [hnone] at hs
      cases hs
    simp [hEmpty]
  have ⟨_, hsum⟩ := binPacking_partial_load_conservation hP hT htotal.1 w
  rw [hunused, add_zero] at hsum
  exact ⟨hunused, hsum⟩

-- [proof->req~behavioral-integer-aggregates~1]
/-- Global cardinality conservation for `lone` (partial functional partition). -/
theorem binPacking_cardinality_conservation {liveP liveT : Set U}
    (hP : liveP.Finite) (hT : liveT.Finite)
    {owner : U → Option U} (hscoped : OwnerScoped liveP liveT owner) :
    (∑ s ∈ hP.toFinset, binCard hT owner s) =
      (hT.toFinset.filter (fun v => (owner v).isSome)).card := by
  unfold binCard
  have hsplit :
      ∀ v ∈ hT.toFinset.filter (fun v => (owner v).isSome),
        (∑ s ∈ hP.toFinset, if owner v = some s then (1 : Nat) else 0) = 1 := by
    intro v hv
    have hsome : (owner v).isSome := (Finset.mem_filter.mp hv).2
    cases hown : owner v with
    | none => simp [hown] at hsome
    | some s₀ =>
      have hs₀P : s₀ ∈ hP.toFinset := hP.mem_toFinset.mpr (hscoped v s₀ hown).1
      simp [hs₀P]
  calc
    ∑ s ∈ hP.toFinset, (hT.toFinset.filter (fun v => owner v = some s)).card
      = ∑ s ∈ hP.toFinset, ∑ _v ∈ hT.toFinset.filter (fun v => owner v = some s), (1 : Nat) := by
        apply Finset.sum_congr rfl; intro s _; simp
    _ = ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset, if owner v = some s then (1 : Nat) else 0 := by
        apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_filter]
    _ = ∑ v ∈ hT.toFinset, ∑ s ∈ hP.toFinset, if owner v = some s then (1 : Nat) else 0 :=
        Finset.sum_comm
    _ = ∑ v ∈ hT.toFinset,
          if (owner v).isSome then (∑ s ∈ hP.toFinset, if owner v = some s then (1 : Nat) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        cases hown : owner v with
        | none => simp
        | some s₀ => simp
    _ = ∑ v ∈ hT.toFinset.filter (fun v => (owner v).isSome),
          ∑ s ∈ hP.toFinset, if owner v = some s then (1 : Nat) else 0 := by
        rw [← Finset.sum_filter]
    _ = ∑ _v ∈ hT.toFinset.filter (fun v => (owner v).isSome), (1 : Nat) :=
        Finset.sum_congr rfl hsplit
    _ = (hT.toFinset.filter (fun v => (owner v).isSome)).card := by simp

theorem binPacking_total_cardinality_conservation {liveP liveT : Set U}
    (hP : liveP.Finite) (hT : liveT.Finite)
    {owner : U → Option U} (htotal : OwnerTotal liveP liveT owner) :
    (∑ s ∈ hP.toFinset, binCard hT owner s) = hT.toFinset.card := by
  rw [binPacking_cardinality_conservation hP hT htotal.1]
  have hAll : hT.toFinset.filter (fun v => (owner v).isSome) = hT.toFinset := by
    ext v
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hv
    obtain ⟨s, _, hs⟩ := htotal.2 v (hT.mem_toFinset.mp hv)
    simp [hs]
  rw [hAll]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Per-bin cardinality respects the declared set-reference multiplicity `range`:
if `target` is injective on heads `H` and maps `H` onto `{v ∈ liveT | owner v = some s}`,
then `InRange range H` implies `CountInRange range (binCard hT owner s)`. -/
theorem binCard_inRange_of_setRef_multiplicity {H' : Type v} {liveT : Set U}
    (hT : liveT.Finite) {H : Set H'} (hH : H.Finite)
    (target : H' → U) (hinj : Set.InjOn target H)
    (owner : U → Option U) (s : U)
    (himg : target '' H = {v | v ∈ liveT ∧ owner v = some s})
    {range : DPGraph.Predicates.Range}
    (hrange : DPGraph.Predicates.InRange range {h // h ∈ H}) :
    DPGraph.Predicates.CountInRange range (binCard hT owner s) := by
  have hEqFin : hH.toFinset.image target = hT.toFinset.filter (fun v => owner v = some s) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
    change v ∈ target '' H ↔ v ∈ liveT ∧ owner v = some s
    rw [himg]
    rfl
  have hCard : binCard hT owner s = hH.toFinset.card := by
    unfold binCard
    rw [← hEqFin, Finset.card_image_of_injOn (by
      intro a ha b hb hab
      exact hinj (hH.mem_toFinset.mp ha) (hH.mem_toFinset.mp hb) hab)]
  let e : {h // h ∈ H} ≃ Fin (hH.toFinset.card) :=
    (Equiv.subtypeEquivRight (fun h => hH.mem_toFinset.symm)).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe hH.toFinset))
  rw [hCard]
  cases range with
  | mk lo hi =>
    constructor
    · obtain ⟨emb⟩ := hrange.1
      have hle := Fintype.card_le_of_embedding (emb.trans e.toEmbedding)
      simpa using hle
    · cases hi with
      | unbounded => trivial
      | finite hi =>
        obtain ⟨emb⟩ := hrange.2
        have hle := Fintype.card_le_of_embedding (e.symm.toEmbedding.trans emb)
        simpa using hle

-- [proof->req~behavioral-integer-aggregates~1]
/-- Necessity of `lone` for bin-packing load conservation: if a positive-weight item `v₀`
is shared by two distinct live bins `s₁ ≠ s₂` (and all weights are nonnegative), then the
sum of per-bin loads strictly exceeds the sum of assigned item weights. -/
theorem nonPartition_shared_item_breaks_conservation {liveP liveT : Set U}
    (hP : liveP.Finite) (hT : liveT.Finite)
    (rel : U → U → Prop) (w : U → Int)
    (hnonneg : ∀ v ∈ liveT, 0 ≤ w v)
    {s₁ s₂ v₀ : U} (hs₁ : s₁ ∈ liveP) (hs₂ : s₂ ∈ liveP) (hne : s₁ ≠ s₂)
    (hv₀ : v₀ ∈ liveT) (hrel₁ : rel s₁ v₀) (hrel₂ : rel s₂ v₀) (hpos : 0 < w v₀) :
    (∑ v ∈ hT.toFinset.filter (fun v => ∃ s ∈ liveP, rel s v), w v) <
      ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset.filter (fun v => rel s v), w v := by
  have hcomm :
      (∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset.filter (fun v => rel s v), w v) =
      ∑ v ∈ hT.toFinset, ((hP.toFinset.filter (fun s => rel s v)).card : Int) * w v := by
    calc
      ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset.filter (fun v => rel s v), w v
        = ∑ s ∈ hP.toFinset, ∑ v ∈ hT.toFinset, if rel s v then w v else 0 := by
          apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_filter]
      _ = ∑ v ∈ hT.toFinset, ∑ s ∈ hP.toFinset, if rel s v then w v else 0 := Finset.sum_comm
      _ = ∑ v ∈ hT.toFinset, ∑ _s ∈ hP.toFinset.filter (fun s => rel s v), w v := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
      _ = ∑ v ∈ hT.toFinset, ((hP.toFinset.filter (fun s => rel s v)).card : Int) * w v := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcomm, Finset.sum_filter]
  apply Finset.sum_lt_sum
  · intro v hv
    have hvT : v ∈ liveT := hT.mem_toFinset.mp hv
    by_cases hex : ∃ s ∈ liveP, rel s v
    · rw [ite_eq_left hex]
      obtain ⟨s, hsP, hsv⟩ := hex
      have hge1 : 1 ≤ (hP.toFinset.filter (fun s => rel s v)).card :=
        Finset.one_le_card.mpr ⟨s, Finset.mem_filter.mpr ⟨hP.mem_toFinset.mpr hsP, hsv⟩⟩
      have hmul : (1 : Int) * w v ≤ ((hP.toFinset.filter (fun s => rel s v)).card : Int) * w v :=
        Int.mul_le_mul_of_nonneg_right (by omega) (hnonneg v hvT)
      simpa using hmul
    · rw [ite_eq_right hex]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (hnonneg v hvT)
  · refine ⟨v₀, hT.mem_toFinset.mpr hv₀, ?_⟩
    rw [ite_eq_left ⟨s₁, hs₁, hrel₁⟩]
    have hsubPair : ({s₁, s₂} : Finset U) ⊆ hP.toFinset.filter (fun s => rel s v₀) := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact Finset.mem_filter.mpr ⟨hP.mem_toFinset.mpr hs₁, hrel₁⟩
      · rw [Finset.mem_singleton.mp hs']
        exact Finset.mem_filter.mpr ⟨hP.mem_toFinset.mpr hs₂, hrel₂⟩
    have hge2 : 2 ≤ (hP.toFinset.filter (fun s => rel s v₀)).card :=
      Finset.card_pair hne ▸ Finset.card_le_card hsubPair
    have hlt : (1 : Int) * w v₀ < ((hP.toFinset.filter (fun s => rel s v₀)).card : Int) * w v₀ :=
      Int.mul_lt_mul_of_pos_right (by omega) hpos
    simpa using hlt

end FunctionalPartition

/-! ## 4. Optional-parent guarding boundary (downstream `concatRefs` optional-parent false-UNSAT boundary) -/

section OptionalParentGuarding

variable {k : Nat} {A D : Nat → Type} {U : Type u}

-- [proof->req~behavioral-properties~1]
/-- An attached nested constraint (`Constraint.nested m d body`) constrains ONLY live
instances of `d`. Whenever `d` has no live instances across the trace, the nested
constraint holds vacuously — regardless of `body` (even if `body` is unsatisfiable
or undefined at absent slots). -/
theorem nested_constraint_vacuous_when_absent (m : Structural.Core k) (d : Fin k)
    (body : Formula A D 0) (τ : Trace (Fin k) U) (O : PartialObservation A D U)
    (habsent : ∀ t, (τ.raw m.toEffectiveCore t).head d = ∅) :
    (Properties.Constraint.nested m d body).Holds τ O := by
  rw [Properties.Constraint.nested_holds]
  intro t c hc
  rw [habsent t] at hc
  exact False.elim hc

-- [proof->req~behavioral-integer-aggregates~1]
/-- When an optional parent `s` is absent (`s ∉ τ.live t`), every reference child `d`
under `s` has an empty live head fiber and its `sum` fold evaluates to `some 0`. -/
theorem absent_parent_ref_sum_zero (m : Structural.Core k) (τ : Trace (Fin k) U)
    (R : IntegerRealization U) (d : Fin k) (s : U) (t : Nat) (habsent : s ∉ τ.live t)
    (body : IntegerExpr (Fin k) 1) :
    ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d s = ∅ ∧
    PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
      (.closed s) t (.fold .sum (.cons (.set (.step (.child d) .this)) .nil) body) = some 0 := by
  have hEmpty := ReferenceObservation.absent_parent_heads (m := m.toEffectiveCore) τ t d s habsent
  refine ⟨hEmpty, ?_⟩
  rw [PrimitiveExpression.fold_eval]
  simp only [PrimitiveExpression.collections, PrimitiveExpression.collection,
    child_this_eval_eq_heads, lift₂, Option.bind_some, Option.map_some]
  change Aggregate.Fold.sum.eval
    (PrimitiveExpression.occurrences [ReferenceObservation.heads (τ.raw m.toEffectiveCore t) d s])
    (fun ix => PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
      ((Environment.closed s).push {ix.2}) t body) = some 0
  rw [hEmpty, fold_occurrences_singleton (val := fun h =>
    PrimitiveExpression.integer m.toEffectiveCore (Structural.observed m τ) R
      ((Environment.closed s).push {h}) t body), Aggregate.sum_empty]

-- [proof->req~behavioral-properties~1]
/-- Guarded vs. unguarded optional-parent boundary:
if `τ₀` is an admissible trace in which optional parent `d` is absent (`head d = ∅`),
while every admissible trace falsifies the unguarded root constraint `Constraint.root body`,
then the guarded model (`Constraint.nested m d body`) is satisfiable (`Possible ∅`)
whereas dropping the `s ∈ live` guard (asserting `body` globally) produces false UNSAT. -/
theorem optional_parent_guarded_sat_vs_unguarded_unsat
    (m : Structural.Core k) (d : Fin k) (body : Formula A D 0)
    (admissible : Set (Trace (Fin k) U))
    (O : Trace (Fin k) U → PartialObservation A D U)
    (τ₀ : Trace (Fin k) U) (hτ₀ : τ₀ ∈ admissible)
    (habsent : ∀ t, (τ₀.raw m.toEffectiveCore t).head d = ∅)
    (hglobalFails : ∀ τ ∈ admissible, ¬ (Properties.Constraint.root body).Holds τ (O τ)) :
    (Properties.Model.mk admissible O {Properties.Constraint.nested m d body}).Possible ∅ ∧
    ¬ (Properties.Model.mk admissible O {Properties.Constraint.root body}).Possible ∅ := by
  constructor
  · refine ⟨τ₀, ⟨hτ₀, ?_⟩, fun _ hc => False.elim hc⟩
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst c
    exact nested_constraint_vacuous_when_absent m d body τ₀ (O τ₀) habsent
  · rintro ⟨τ, ⟨hadm, hcons⟩, _⟩
    exact hglobalFails τ hadm (hcons _ (Set.mem_singleton _))

end OptionalParentGuarding

end Clafer.Behavioral.SetSumPartition
