module

public import Clafer.Behavioral.Aggregate
public import Clafer.Behavioral.Modifiers
public import Clafer.Behavioral.TraceSystem
public import Clafer.Behavioral.CapacityBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Compile-time indexed finite sequences and demand-driven monomorphization

Formalizes the semantic lowering contract for static expansion of:
1. Multi-dimensional indexed declarations `cell[d₀][d₁]...[d_{r-1}]` flattened
   row-major into `∏ dᵢ` sibling declarations (with 0-sized dimensions yielding 0
   declarations).
2. Compile-time indexing `a[i]`, inclusive slices `a[lo..hi]` (empty when
   `lo > hi` or under a 0-sized dimension), wildcards `a[*]`, partial trailing
   dimensions, and balanced binary union (`balancedUnion`) with relational join
   distribution.
3. Cardinality and occurrence-indexed aggregate (`Aggregate.Fold.eval`)
   preservation over pairwise-disjoint slots, contrasted with aliasing
   discrepancies when indices overlap.
4. Compile-time `for i in lo..hi` inclusive unrolling, static `if/else`,
   demand-driven parameterized abstraction monomorphization memoization, and
   alpha-hygiene against both immediate and inherited `superScope` names.
5. Temporal preservation: additive `EverLive` and `WithinScope` decomposition
   across disjoint expanded slots, plus per-slot propagation of `initial`,
   `final`, `finalref`, and `finaltarget` modifiers.

This module intentionally stays outside `Clafer.Behavioral` because it composes
with `TraceSystem` and `CapacityBounds` for T1 trace-wide scopes.
-/

@[expose] public section
namespace Clafer.Behavioral.IndexedSequence

open Clafer.Behavioral
open Clafer.Behavioral.Aggregate
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.CapacityBounds
open Clafer.Semantics
open scoped BigOperators

universe u v

/-! ## 1. Multi-dimensional shapes and row-major flattening -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Dimension vector `d₀, d₁, ..., d_{r-1}` of an indexed declaration. -/
abbrev Shape := List Nat

/-- Total number of flattened sibling slots `∏ dᵢ` for a shape `dims`.
An empty shape `[]` has size `1` (scalar declaration); any `0` dimension
collapses the product to `0`. -/
def Shape.size (dims : Shape) : Nat :=
  List.rec 1 (fun d _ acc => d * acc) dims

-- [proof->req~behavioral-structural-compatibility~1]
@[simp] theorem Shape.size_nil : Shape.size [] = 1 := rfl

@[simp] theorem Shape.size_cons (d : Nat) (ds : Shape) :
    Shape.size (d :: ds) = d * Shape.size ds := rfl

theorem Shape.size_eq_prod (dims : Shape) : Shape.size dims = dims.prod := by
  induction dims with
  | nil => rfl
  | cons d ds ih => rw [Shape.size_cons, List.prod_cons, ih]

theorem Shape.size_eq_zero_iff (dims : Shape) : Shape.size dims = 0 ↔ 0 ∈ dims := by
  induction dims with
  | nil => simp [Shape.size]
  | cons d ds ih =>
    simp only [Shape.size_cons, Nat.mul_eq_zero, List.mem_cons, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem Shape.size_pos_iff (dims : Shape) : 0 < Shape.size dims ↔ 0 ∉ dims := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Shape.size_eq_zero_iff]

-- [impl->req~behavioral-structural-compatibility~1]
/-- Componentwise bounds validity `0 ≤ ix[k] < dims[k]` for a multi-dimensional
index `ix` against `dims`. -/
inductive ValidIndex : Shape → List Nat → Prop where
  | nil : ValidIndex [] []
  | cons {d : Nat} {ds : Shape} {i : Nat} {ix : List Nat} :
      i < d → ValidIndex ds ix → ValidIndex (d :: ds) (i :: ix)

instance instDecidableValidIndex (dims : Shape) (ix : List Nat) : Decidable (ValidIndex dims ix) :=
  List.rec
    (motive := fun ds => ∀ jx, Decidable (ValidIndex ds jx))
    (fun jx => match jx with
      | [] => isTrue .nil
      | _ :: _ => isFalse (fun h => by cases h))
    (fun d ds ih jx => match jx with
      | [] => isFalse (fun h => by cases h)
      | i :: ix' =>
        match inferInstanceAs (Decidable (i < d)), ih ix' with
        | isTrue hi, isTrue hix => isTrue (.cons hi hix)
        | isFalse hi, _ => isFalse (fun h => by cases h with | cons hi' _ => exact hi hi')
        | _, isFalse hix => isFalse (fun h => by cases h with | cons _ hix' => exact hix hix'))
    dims ix

-- [proof->req~behavioral-structural-compatibility~1]
theorem validIndex_length {dims : Shape} {ix : List Nat} (h : ValidIndex dims ix) :
    ix.length = dims.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Any shape containing a `0`-sized dimension admits no valid multi-dimensional
index (0 expanded sibling declarations). -/
theorem zero_dim_empty {dims : Shape} (h0 : 0 ∈ dims) :
    ∀ ix, ¬ ValidIndex dims ix := by
  induction dims with
  | nil => cases h0
  | cons d ds ih =>
    intro ix h
    cases h with
    | cons hi hix =>
      rcases List.mem_cons.mp h0 with rfl | hmem
      · exact Nat.not_lt_zero _ hi
      · exact ih hmem _ hix

theorem validIndex_set_empty_of_zero_dim {dims : Shape} (h0 : 0 ∈ dims) :
    {ix : List Nat | ValidIndex dims ix} = ∅ := by
  ext ix
  simp [zero_dim_empty h0 ix]

-- [impl->req~behavioral-structural-compatibility~1]
/-- Row-major linear offset of a multi-dimensional index `ix` under `dims`. -/
def rowMajorIndex (dims : Shape) (ix : List Nat) : Nat :=
  List.rec (fun _ => 0)
    (fun _ ds ih jx => match jx with
      | i :: ix' => i * Shape.size ds + ih ix'
      | [] => 0)
    dims ix

@[simp] theorem rowMajorIndex_nil (ix : List Nat) : rowMajorIndex [] ix = 0 := rfl

@[simp] theorem rowMajorIndex_cons (d : Nat) (ds : Shape) (i : Nat) (ix : List Nat) :
    rowMajorIndex (d :: ds) (i :: ix) = i * Shape.size ds + rowMajorIndex ds ix := rfl

/-- Inverse of `rowMajorIndex`: decodes a linear offset `k < dims.size` into its
row-major multi-dimensional coordinate vector. -/
def ofRowMajorIndex (dims : Shape) (k : Nat) : List Nat :=
  List.rec (fun _ => [])
    (fun _ ds ih m => (m / Shape.size ds) :: ih (m % Shape.size ds))
    dims k

@[simp] theorem ofRowMajorIndex_nil (k : Nat) : ofRowMajorIndex [] k = [] := rfl

@[simp] theorem ofRowMajorIndex_cons (d : Nat) (ds : Shape) (k : Nat) :
    ofRowMajorIndex (d :: ds) k = (k / Shape.size ds) :: ofRowMajorIndex ds (k % Shape.size ds) := rfl

-- [proof->req~behavioral-structural-compatibility~1]
theorem rowMajorIndex_lt {dims : Shape} {ix : List Nat} (h : ValidIndex dims ix) :
    rowMajorIndex dims ix < Shape.size dims := by
  induction h with
  | nil => simp
  | @cons d ds i ix hi hix ih =>
    rw [rowMajorIndex_cons, Shape.size_cons]
    have hle : i + 1 ≤ d := hi
    calc i * Shape.size ds + rowMajorIndex ds ix
        < i * Shape.size ds + Shape.size ds := Nat.add_lt_add_left ih _
      _ = (i + 1) * Shape.size ds := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * Shape.size ds := Nat.mul_le_mul_right _ hle

theorem ofRowMajorIndex_valid {dims : Shape} {k : Nat} (hk : k < Shape.size dims) :
    ValidIndex dims (ofRowMajorIndex dims k) := by
  induction dims generalizing k with
  | nil =>
    exact .nil
  | cons d ds ih =>
    simp only [Shape.size_cons] at hk
    have hds_pos : 0 < Shape.size ds := by
      by_contra h
      have h0 : Shape.size ds = 0 := by omega
      rw [h0, Nat.mul_zero] at hk
      exact Nat.not_lt_zero _ hk
    rw [ofRowMajorIndex_cons]
    refine .cons ?_ (ih (Nat.mod_lt k hds_pos))
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- Row-major round-trip (coordinate -> linear -> coordinate). -/
theorem rowMajor_roundtrip {dims : Shape} {ix : List Nat} (h : ValidIndex dims ix) :
    ofRowMajorIndex dims (rowMajorIndex dims ix) = ix := by
  induction h with
  | nil => rfl
  | @cons d ds i ix hi hix ih =>
    have hlt : rowMajorIndex ds ix < Shape.size ds := rowMajorIndex_lt hix
    have hpos : 0 < Shape.size ds := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    rw [rowMajorIndex_cons, ofRowMajorIndex_cons]
    have hdiv : (i * Shape.size ds + rowMajorIndex ds ix) / Shape.size ds = i := by
      rw [Nat.mul_comm i (Shape.size ds), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (i * Shape.size ds + rowMajorIndex ds ix) % Shape.size ds = rowMajorIndex ds ix := by
      rw [Nat.mul_comm i (Shape.size ds), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod, ih]

/-- Inverse row-major round-trip (linear -> coordinate -> linear). -/
theorem ofRowMajor_roundtrip {dims : Shape} {k : Nat} (hk : k < Shape.size dims) :
    rowMajorIndex dims (ofRowMajorIndex dims k) = k := by
  induction dims generalizing k with
  | nil =>
    simp only [Shape.size_nil] at hk
    have : k = 0 := by omega
    subst this
    rfl
  | cons d ds ih =>
    simp only [Shape.size_cons] at hk
    have hds_pos : 0 < Shape.size ds := by
      by_contra h
      have h0 : Shape.size ds = 0 := by omega
      rw [h0, Nat.mul_zero] at hk
      exact Nat.not_lt_zero _ hk
    rw [ofRowMajorIndex_cons, rowMajorIndex_cons, ih (Nat.mod_lt k hds_pos),
      Nat.mul_comm (k / Shape.size ds) (Shape.size ds), Nat.div_add_mod]

/-- Exact bijection between valid multi-dimensional indices and `Fin dims.size`. -/
def rowMajorEquiv (dims : Shape) : {ix : List Nat // ValidIndex dims ix} ≃ Fin (Shape.size dims) where
  toFun ix := ⟨rowMajorIndex dims ix.val, rowMajorIndex_lt ix.property⟩
  invFun k := ⟨ofRowMajorIndex dims k.val, ofRowMajorIndex_valid k.isLt⟩
  left_inv ix := Subtype.ext (rowMajor_roundtrip ix.property)
  right_inv k := Fin.ext (ofRowMajor_roundtrip k.isLt)

theorem validIndex_finite (dims : Shape) : ({ix : List Nat | ValidIndex dims ix}).Finite := by
  have : Finite {ix : List Nat // ValidIndex dims ix} :=
    Finite.of_equiv (Fin (Shape.size dims)) (rowMajorEquiv dims).symm
  exact Set.toFinite _

theorem validIndex_card_eq_size (dims : Shape) :
    Nat.card {ix : List Nat // ValidIndex dims ix} = Shape.size dims := by
  rw [Nat.card_congr (rowMajorEquiv dims), Nat.card_fin]

theorem validIndex_encard_eq_size (dims : Shape) :
    ({ix : List Nat | ValidIndex dims ix}).encard = Shape.size dims := by
  change ENat.card {ix : List Nat // ValidIndex dims ix} = Shape.size dims
  rw [ENat.card_congr (rowMajorEquiv dims)]
  simp

/-! ## 2. Compile-time `for`-loop ranges, static `if/else`, slices, and wildcards -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Inclusive compile-time range `lo..hi`, empty whenever `lo > hi`. -/
def forRange (lo hi : Nat) : List Nat :=
  if lo ≤ hi then (List.range (hi - lo + 1)).map (lo + ·) else []

-- [proof->req~behavioral-structural-compatibility~1]
theorem forRange_empty_of_gt {lo hi : Nat} (h : hi < lo) : forRange lo hi = [] := by
  have hnot : ¬ lo ≤ hi := Nat.not_le.mpr h
  simp [forRange, hnot]

theorem mem_forRange {lo hi i : Nat} : i ∈ forRange lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  unfold forRange
  split_ifs with h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · rintro ⟨hlo, hhi⟩
      exact ⟨i - lo, by omega, by omega⟩
  · simp only [List.not_mem_nil, false_iff]
    omega

theorem forRange_nodup (lo hi : Nat) : (forRange lo hi).Nodup := by
  unfold forRange
  split_ifs
  · exact List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
  · exact List.nodup_nil

theorem forRange_length (lo hi : Nat) :
    (forRange lo hi).length = if lo ≤ hi then hi - lo + 1 else 0 := by
  unfold forRange
  split_ifs <;> simp

theorem forRange_zero_pred (d : Nat) :
    (if d = 0 then [] else forRange 0 (d - 1)) = List.range d := by
  cases d with
  | zero => rfl
  | succ n =>
    simp [forRange]

/-- Static `for i in lo..hi` conjunction unrolling equivalence. -/
theorem forRange_conj_unroll (lo hi : Nat) (P : Nat → Prop) :
    (∀ i ∈ forRange lo hi, P i) ↔ ∀ i, lo ≤ i ∧ i ≤ hi → P i := by
  constructor
  · intro h i hi
    exact h i (mem_forRange.mpr hi)
  · intro h i hi
    exact h i (mem_forRange.mp hi)

/-- Explicit syntactic conjunction produced by unrolling `for i in lo..hi { P(i) }`. -/
def unrollConj (lo hi : Nat) (P : Nat → Prop) : Prop :=
  (forRange lo hi).foldr (fun i acc => P i ∧ acc) True

private theorem foldr_and_iff {α : Type*} (xs : List α) (P : α → Prop) :
    xs.foldr (fun i acc => P i ∧ acc) True ↔ ∀ i ∈ xs, P i := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, ih, List.mem_cons, forall_eq_or_imp]

theorem unrollConj_iff (lo hi : Nat) (P : Nat → Prop) :
    unrollConj lo hi P ↔ ∀ i, lo ≤ i ∧ i ≤ hi → P i := by
  rw [unrollConj, foldr_and_iff, forRange_conj_unroll]

theorem unrollConj_empty_of_gt {lo hi : Nat} (h : hi < lo) (P : Nat → Prop) :
    unrollConj lo hi P ↔ True := by
  simp [unrollConj, forRange_empty_of_gt h]

-- [impl->req~behavioral-structural-compatibility~1]
/-- Signed inclusive compile-time range `lo..hi` over `Int`, matching Clafer's
signed integer loop bounds (e.g. `for d in -1..1`) and empty whenever `lo > hi`. -/
def forRangeInt (lo hi : Int) : List Int :=
  if lo ≤ hi then (List.range (hi - lo + 1).toNat).map (fun k : Nat => lo + Int.ofNat k) else []

-- [proof->req~behavioral-structural-compatibility~1]
theorem forRangeInt_empty_of_gt {lo hi : Int} (h : hi < lo) : forRangeInt lo hi = [] := by
  have hnot : ¬ lo ≤ hi := Int.not_le.mpr h
  simp [forRangeInt, hnot]

theorem mem_forRangeInt {lo hi i : Int} : i ∈ forRangeInt lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  unfold forRangeInt
  split_ifs with h
  · simp only [List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · rintro ⟨hlo, hhi⟩
      exact ⟨(i - lo).toNat, by omega, by omega⟩
  · simp only [List.not_mem_nil, false_iff]
    omega

theorem forRangeInt_nodup (lo hi : Int) : (forRangeInt lo hi).Nodup := by
  unfold forRangeInt
  split_ifs
  · exact List.Nodup.map (fun a b h => by simp only [Int.ofNat_eq_natCast] at h; omega) List.nodup_range
  · exact List.nodup_nil

theorem forRangeInt_ofNat (lo hi : Nat) :
    forRangeInt (lo : Int) (hi : Int) = (forRange lo hi).map Int.ofNat := by
  unfold forRangeInt forRange
  split_ifs with h1 h2 h2
  · have hlen : ((hi : Int) - (lo : Int) + 1).toNat = hi - lo + 1 := by omega
    rw [hlen, List.map_map]
    apply List.map_congr_left
    intro k _
    simp [Int.ofNat_eq_natCast]
  · omega
  · omega
  · rfl

-- [impl->req~behavioral-structural-compatibility~1]
/-- Signed single-dimension range selector `a[lo..hi]` matching Clafer's signed
index arithmetic:
- when `lo > hi` (including `a[0..-1]` arising from `a[0..i-1]` at `i = 0`),
  the slice is unconditionally empty (`some []`);
- when `lo ≤ hi`, both endpoints must lie in `0 ≤ lo` and `hi < d` (negative
  `lo < 0` on a non-empty range like `a[-1..0]` is rejected as out of bounds). -/
def selectDimInt (d : Nat) (lo hi : Int) : Option (List Nat) :=
  if lo ≤ hi then
    if 0 ≤ lo ∧ hi < (d : Int) then some (forRange lo.toNat hi.toNat) else none
  else some []

-- [proof->req~behavioral-structural-compatibility~1]
theorem selectDimInt_empty_of_gt {d : Nat} {lo hi : Int} (h : hi < lo) :
    selectDimInt d lo hi = some [] := by
  have hnot : ¬ lo ≤ hi := Int.not_le.mpr h
  simp [selectDimInt, hnot]

theorem selectDimInt_neg_lo_none {d : Nat} {lo hi : Int} (hle : lo ≤ hi) (hneg : lo < 0) :
    selectDimInt d lo hi = none := by
  have hnot : ¬ (0 ≤ lo ∧ hi < (d : Int)) := by omega
  simp [selectDimInt, hle, hnot]

theorem selectDimInt_ofNat (d lo hi : Nat) :
    selectDimInt d (lo : Int) (hi : Int) =
      (if lo ≤ hi then if hi < d then some (forRange lo hi) else none else some []) := by
  unfold selectDimInt
  have h0 : (0 : Int) ≤ (lo : Int) := Int.natCast_nonneg lo
  simp only [Int.ofNat_le, Int.ofNat_lt, h0, true_and, Int.toNat_natCast]

/-- Compile-time conditional `if c then t else e` evaluated during static expansion. -/
def staticIf {α : Type*} (c : Bool) (t e : α) : α :=
  if c then t else e

@[simp] theorem staticIf_true {α : Type*} (t e : α) : staticIf true t e = t := rfl
@[simp] theorem staticIf_false {α : Type*} (t e : α) : staticIf false t e = e := rfl

/-- Guarded compile-time `for i in lo..hi { if c i then P i else True }`
unrolls to universal quantification over active iterations with `c i = true`. -/
theorem unrollConj_staticIf (lo hi : Nat) (c : Nat → Bool) (P : Nat → Prop) :
    unrollConj lo hi (fun i => staticIf (c i) (P i) True) ↔
      ∀ i, lo ≤ i ∧ i ≤ hi → c i = true → P i := by
  rw [unrollConj_iff]
  constructor
  · intro h i hi hc
    have := h i hi
    simpa [staticIf, hc] using this
  · intro h i hi
    cases hc : c i with
    | false => simp [staticIf]
    | true => simpa [staticIf] using h i hi hc

-- [impl->req~behavioral-structural-compatibility~1]
/-- Subscript selector along a single dimension: exact index `a[i]`, inclusive
range `a[lo..hi]`, or wildcard `a[*]`. -/
inductive DimSelector where
  | single (i : Nat)
  | range (lo hi : Nat)
  | wildcard
  deriving DecidableEq

/-- Bounds-checked single-dimension index selection.
- `single i` requires `i < d`;
- `range lo hi` yields `[]` whenever `lo > hi` (including on a `0`-sized dim),
  requires `hi < d` when `lo ≤ hi`, and otherwise returns `forRange lo hi`;
- `wildcard` expands to `0..d-1` (empty when `d = 0`). -/
def selectDim (d : Nat) : DimSelector → Option (List Nat)
  | .single i => if i < d then some [i] else none
  | .range lo hi =>
      if lo ≤ hi then
        if hi < d then some (forRange lo hi) else none
      else some []
  | .wildcard => some (List.range d)

-- [proof->req~behavioral-structural-compatibility~1]
/-- Exact coordinate matching predicate for a single dimension selector `sel`
within bound `d`. -/
def DimSelector.Matches (d : Nat) (sel : DimSelector) (i : Nat) : Prop :=
  match sel with
  | .single j => i = j ∧ j < d
  | .range lo hi => lo ≤ i ∧ i ≤ hi ∧ hi < d
  | .wildcard => i < d

theorem DimSelector.Matches.lt {d : Nat} {sel : DimSelector} {i : Nat}
    (h : sel.Matches d i) : i < d := by
  cases sel with
  | single j => exact h.1 ▸ h.2
  | range lo hi =>
    dsimp [DimSelector.Matches] at h
    omega
  | wildcard => exact h

/-- Exact membership characterization of `selectDim`: `selectDim d sel = some xs`
contains every and only coordinate matching `sel` within `d`. -/
theorem mem_selectDim {d : Nat} {sel : DimSelector} {xs : List Nat}
    (h : selectDim d sel = some xs) {i : Nat} :
    i ∈ xs ↔ sel.Matches d i := by
  cases sel with
  | single j =>
    simp only [selectDim] at h
    by_cases hj : j < d
    · simp only [hj, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [DimSelector.Matches, hj]
    · simp [hj] at h
  | range lo hi =>
    simp only [selectDim] at h
    by_cases hle : lo ≤ hi
    · by_cases hlt : hi < d
      · simp only [hle, hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [mem_forRange, DimSelector.Matches, hlt]
      · simp [hle, hlt] at h
    · simp only [hle, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [List.not_mem_nil, DimSelector.Matches, false_iff]
      omega
  | wildcard =>
    simp only [selectDim, Option.some.injEq] at h
    subst h
    simp [DimSelector.Matches]

theorem selectDim_valid {d : Nat} {sel : DimSelector} {xs : List Nat}
    (h : selectDim d sel = some xs) : ∀ i ∈ xs, i < d :=
  fun _ hi => ((mem_selectDim h).mp hi).lt

theorem selectDim_nodup {d : Nat} {sel : DimSelector} {xs : List Nat}
    (h : selectDim d sel = some xs) : xs.Nodup := by
  cases sel with
  | single j =>
    simp only [selectDim] at h
    by_cases hj : j < d
    · simp only [hj, ↓reduceIte, Option.some.injEq] at h
      subst h; exact List.nodup_singleton _
    · simp [hj] at h
  | range lo hi =>
    simp only [selectDim] at h
    by_cases hle : lo ≤ hi
    · by_cases hlt : hi < d
      · simp only [hle, hlt, ↓reduceIte, Option.some.injEq] at h
        subst h; exact forRange_nodup lo hi
      · simp [hle, hlt] at h
    · simp only [hle, ↓reduceIte, Option.some.injEq] at h
      subst h; exact List.nodup_nil
  | wildcard =>
    simp only [selectDim, Option.some.injEq] at h
    subst h
    exact List.nodup_range

-- [impl->req~behavioral-structural-compatibility~1]
/-- Pads partial trailing subscripts with `.wildcard`, rejecting excess subscripts. -/
def padSelectors (dims : Shape) (sels : List DimSelector) : Option (List DimSelector) :=
  if sels.length ≤ dims.length then
    some (sels ++ List.replicate (dims.length - sels.length) .wildcard)
  else none

/-- Recursive row-major Cartesian expansion of aligned dimension selectors. -/
def expandAligned (dims : Shape) (sels : List DimSelector) : Option (List (List Nat)) :=
  List.rec
    (fun ss => match ss with
      | [] => some [[]]
      | _ :: _ => none)
    (fun d _ ih ss => match ss with
      | [] => none
      | sel :: sels' =>
        match selectDim d sel, ih sels' with
        | some is, some rest => some (is.flatMap (fun i => rest.map (i :: ·)))
        | _, _ => none)
    dims sels

@[simp] theorem expandAligned_nil_nil : expandAligned [] [] = some [[]] := rfl
@[simp] theorem expandAligned_nil_cons (s : DimSelector) (ss : List DimSelector) :
    expandAligned [] (s :: ss) = none := rfl
@[simp] theorem expandAligned_cons_nil (d : Nat) (ds : Shape) :
    expandAligned (d :: ds) [] = none := rfl
theorem expandAligned_cons_cons (d : Nat) (ds : Shape) (sel : DimSelector) (sels : List DimSelector) :
    expandAligned (d :: ds) (sel :: sels) =
      match selectDim d sel, expandAligned ds sels with
      | some is, some rest => some (is.flatMap (fun i => rest.map (i :: ·)))
      | _, _ => none := rfl

/-- Full multi-dimensional slice expansion (with trailing partial dimensions
filled by wildcards) in row-major order. -/
def expandSlice (dims : Shape) (sels : List DimSelector) : Option (List (List Nat)) :=
  match padSelectors dims sels with
  | none => none
  | some full => expandAligned dims full

private theorem nodup_flatMap_cons {is : List Nat} {rest : List (List Nat)}
    (his : is.Nodup) (hrest : rest.Nodup) :
    (is.flatMap (fun i => rest.map (i :: ·))).Nodup := by
  induction is with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [List.nodup_cons] at his
    refine List.nodup_append.mpr ⟨?_, ih his.2, ?_⟩
    · exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) hrest
    · intro x hx y hy
      rw [List.mem_map] at hx
      obtain ⟨r₁, _, rfl⟩ := hx
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hy'⟩ := hy
      rw [List.mem_map] at hy'
      obtain ⟨r₂, _, rfl⟩ := hy'
      intro heq
      have hab : a = b := (List.cons.inj heq).1
      exact his.1 (hab ▸ hb)

private theorem expandAligned_nodup :
    ∀ {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)},
      expandAligned dims sels = some ixs → ixs.Nodup
  | [], [], _, h => by
    simp only [expandAligned_nil_nil, Option.some.injEq] at h
    subst h
    exact List.nodup_singleton _
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | d :: ds, sel :: sels, ixs, h => by
    rw [expandAligned_cons_cons] at h
    cases hsel : selectDim d sel with
    | none => simp [hsel] at h
    | some is =>
      cases hrest : expandAligned ds sels with
      | none => simp [hsel, hrest] at h
      | some rest =>
        simp only [hsel, hrest, Option.some.injEq] at h
        subst h
        exact nodup_flatMap_cons (selectDim_nodup hsel) (expandAligned_nodup hrest)

/-- Componentwise matching of a multi-dimensional index `ix` against aligned
dimensions `dims` and selectors `sels`. -/
inductive AlignedMatches : Shape → List DimSelector → List Nat → Prop where
  | nil : AlignedMatches [] [] []
  | cons {d : Nat} {ds : Shape} {sel : DimSelector} {sels : List DimSelector}
      {i : Nat} {ix : List Nat} :
      sel.Matches d i → AlignedMatches ds sels ix →
      AlignedMatches (d :: ds) (sel :: sels) (i :: ix)

theorem AlignedMatches.validIndex {dims : Shape} {sels : List DimSelector} {ix : List Nat}
    (h : AlignedMatches dims sels ix) : ValidIndex dims ix := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons hm.lt ih

theorem alignedMatches_wildcards_iff_validIndex :
    ∀ {dims : Shape} {ix : List Nat},
      AlignedMatches dims (List.replicate dims.length .wildcard) ix ↔ ValidIndex dims ix
  | [], ix => by
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .nil
  | d :: ds, ix => by
    simp only [List.length_cons, List.replicate_succ]
    constructor
    · intro h
      cases h with
      | cons hm hrest =>
        exact .cons hm (alignedMatches_wildcards_iff_validIndex.mp hrest)
    · intro h
      cases h with
      | cons hi hrest =>
        exact .cons hi (alignedMatches_wildcards_iff_validIndex.mpr hrest)

theorem alignedMatches_pad_iff :
    ∀ {dims : Shape} {sels : List DimSelector} (_ : sels.length ≤ dims.length) {ix : List Nat},
      AlignedMatches dims (sels ++ List.replicate (dims.length - sels.length) .wildcard) ix ↔
        ValidIndex dims ix ∧ AlignedMatches (dims.take sels.length) sels (ix.take sels.length)
  | dims, [], _, ix => by
    simp [alignedMatches_wildcards_iff_validIndex, AlignedMatches.nil]
  | [], _ :: _, hlen, _ => by simp at hlen
  | d :: ds, sel :: sels, hlen, ix => by
    have hlen' : sels.length ≤ ds.length := by simpa using hlen
    have hsub : (d :: ds).length - (sel :: sels).length = ds.length - sels.length := by simp
    rw [hsub, List.cons_append]
    constructor
    · intro h
      cases h with
      | @cons _ _ _ _ i ix' hm hrest =>
        have ⟨hv, ht⟩ := (alignedMatches_pad_iff hlen').mp hrest
        exact ⟨.cons hm.lt hv, .cons hm ht⟩
    · rintro ⟨hv, ht⟩
      cases hv with
      | @cons _ _ i ix' _ hix' =>
        simp only [List.length_cons, List.take_succ_cons] at ht
        cases ht with
        | cons hm ht' =>
          exact .cons hm ((alignedMatches_pad_iff hlen').mpr ⟨hix', ht'⟩)

/-- Exact membership characterization of `expandAligned`. -/
theorem mem_expandAligned :
    ∀ {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)},
      expandAligned dims sels = some ixs →
      ∀ {ix : List Nat}, ix ∈ ixs ↔ AlignedMatches dims sels ix
  | [], [], _, h, ix => by
    simp only [expandAligned_nil_nil, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact .nil
    · intro hm; cases hm; rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | d :: ds, sel :: sels, ixs, h, ix => by
    rw [expandAligned_cons_cons] at h
    cases hsel : selectDim d sel with
    | none => simp [hsel] at h
    | some is =>
      cases hrest : expandAligned ds sels with
      | none => simp [hsel, hrest] at h
      | some rest =>
        simp only [hsel, hrest, Option.some.injEq] at h
        subst h
        simp only [List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨i, hi, r, hr, rfl⟩
          exact .cons ((mem_selectDim hsel).mp hi) ((mem_expandAligned hrest).mp hr)
        · intro hm
          cases hm with
          | @cons _ _ _ _ i r hmi hmr =>
            exact ⟨i, (mem_selectDim hsel).mpr hmi, r, (mem_expandAligned hrest).mpr hmr, rfl⟩

/-- Exact membership characterization of `expandSlice`: `ix ∈ ixs` iff `ix` is a
valid index for `dims` whose prefix coordinates match `sels` (with trailing
dimensions unconstrained wildcards). -/
theorem mem_expandSlice {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) {ix : List Nat} :
    ix ∈ ixs ↔
      ValidIndex dims ix ∧
      AlignedMatches (dims.take sels.length) sels (ix.take sels.length) := by
  unfold expandSlice at h
  unfold padSelectors at h
  by_cases hlen : sels.length ≤ dims.length
  · simp only [hlen, ↓reduceIte] at h
    rw [mem_expandAligned h, alignedMatches_pad_iff hlen]
  · simp [hlen] at h

private theorem flatMap_range_eq_map_div_mod {α : Type*} (d s : Nat) (f : Nat → Nat → α) :
    (List.range d).flatMap (fun i => (List.range s).map (fun r => f i r)) =
      (List.range (d * s)).map (fun k => f (k / s) (k % s)) := by
  cases s with
  | zero =>
    simp
  | succ s' =>
    have hs : 0 < s' + 1 := Nat.succ_pos s'
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul : (d + 1) * (s' + 1) = d * (s' + 1) + (s' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [List.range_succ (n := d), List.flatMap_append, List.flatMap_singleton, ih, hmul,
        List.range_add (n := d * (s' + 1)) (m := s' + 1), List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun r hr => ?_
      have hlt : r < s' + 1 := List.mem_range.mp hr
      have hdiv : (d * (s' + 1) + r) / (s' + 1) = d := by
        rw [Nat.mul_comm d (s' + 1), Nat.mul_add_div hs, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmod : (d * (s' + 1) + r) % (s' + 1) = r := by
        rw [Nat.mul_comm d (s' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp [Function.comp, hdiv, hmod]

/-- Expanding all-wildcard aligned selectors produces the exact row-major
enumeration of every valid index in `0 .. Shape.size dims - 1`. -/
theorem expandAligned_wildcards_rowMajor (dims : Shape) :
    expandAligned dims (List.replicate dims.length .wildcard) =
      some ((List.range (Shape.size dims)).map (ofRowMajorIndex dims)) := by
  induction dims with
  | nil =>
    simp [Shape.size, ofRowMajorIndex]
  | cons d ds ih =>
    simp only [List.length_cons, List.replicate_succ, expandAligned_cons_cons, selectDim, ih,
      Shape.size_cons]
    congr 1
    rw [List.flatMap_congr (fun i _ => List.map_map)]
    have h := flatMap_range_eq_map_div_mod d (Shape.size ds) (fun i r => i :: ofRowMajorIndex ds r)
    exact h

/-- All-wildcard `expandSlice` always succeeds and produces the exact row-major
enumeration of all valid indices of `dims`. -/
theorem expandSlice_wildcards_rowMajor (dims : Shape) :
    expandSlice dims (List.replicate dims.length .wildcard) =
      some ((List.range (Shape.size dims)).map (ofRowMajorIndex dims)) := by
  unfold expandSlice padSelectors
  simp [expandAligned_wildcards_rowMajor]

/-- Every `ValidIndex dims ix` appears in the all-wildcard row-major expansion,
and conversely every element of that expansion is a `ValidIndex`. -/
theorem mem_expandSlice_wildcards (dims : Shape) (ix : List Nat) :
    ix ∈ (List.range (Shape.size dims)).map (ofRowMajorIndex dims) ↔ ValidIndex dims ix := by
  rw [mem_expandAligned (expandAligned_wildcards_rowMajor dims),
    alignedMatches_wildcards_iff_validIndex]

-- [proof->req~behavioral-structural-compatibility~1]
theorem expandSlice_valid {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) : ∀ ix ∈ ixs, ValidIndex dims ix :=
  fun _ hmem => ((mem_expandSlice h).mp hmem).1

theorem expandSlice_nodup {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) : ixs.Nodup := by
  unfold expandSlice at h
  cases hpad : padSelectors dims sels with
  | none => simp [hpad] at h
  | some full =>
    simp only [hpad] at h
    exact expandAligned_nodup h

/-- When any dimension is `0`, any valid slice expansion yields `[]` (0 slots). -/
theorem expandSlice_zero_dim_empty {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h0 : 0 ∈ dims) (h : expandSlice dims sels = some ixs) : ixs = [] := by
  cases ixs with
  | nil => rfl
  | cons ix _ =>
    exfalso
    exact zero_dim_empty h0 ix (expandSlice_valid h ix (List.mem_cons_self ..))

/-- 1D bounded slice index list `lo..hi` restricted to `Fin n`. -/
def sliceIndices (n lo hi : Nat) : List (Fin n) :=
  (forRange lo hi).filterMap (fun i => if h : i < n then some ⟨i, h⟩ else none)

/-- `Finset` view of the 1D slice indices `lo..hi` within `Fin n`. -/
def sliceFinset (n lo hi : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val ≤ hi)

theorem mem_sliceIndices {n lo hi : Nat} {j : Fin n} :
    j ∈ sliceIndices n lo hi ↔ lo ≤ j.val ∧ j.val ≤ hi := by
  simp only [sliceIndices, List.mem_filterMap, mem_forRange]
  constructor
  · rintro ⟨i, hi_rng, hi_eq⟩
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi_eq
      subst hi_eq
      exact hi_rng
    · simp [hlt] at hi_eq
  · intro hj
    refine ⟨j.val, hj, ?_⟩
    simp [j.isLt]

theorem sliceIndices_nodup (n lo hi : Nat) : (sliceIndices n lo hi).Nodup := by
  have haux : ∀ (xs : List Nat), xs.Nodup →
      (xs.filterMap (fun i => if h : i < n then some (⟨i, h⟩ : Fin n) else none)).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons]
      by_cases hlt : a < n
      · simp only [hlt, ↓reduceDIte]
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        obtain ⟨b, hb, hbeq⟩ := hmem
        by_cases hblt : b < n
        · simp only [hblt, ↓reduceDIte, Option.some.injEq] at hbeq
          have : b = a := congrArg Fin.val hbeq
          exact hnd.1 (this ▸ hb)
        · simp [hblt] at hbeq
      · simp only [hlt, ↓reduceDIte]
        exact ih hnd.2
  exact haux (forRange lo hi) (forRange_nodup lo hi)

theorem sliceIndices_toFinset (n lo hi : Nat) :
    (sliceIndices n lo hi).toFinset = sliceFinset n lo hi := by
  ext j
  simp [List.mem_toFinset, mem_sliceIndices, sliceFinset]

theorem sliceIndices_empty_of_gt (n : Nat) {lo hi : Nat} (h : hi < lo) :
    sliceIndices n lo hi = [] := by
  simp [sliceIndices, forRange_empty_of_gt h]

theorem sliceIndices_zero_dim (lo hi : Nat) :
    sliceIndices 0 lo hi = [] := by
  cases h : sliceIndices 0 lo hi with
  | nil => rfl
  | cons j _ => exact Fin.elim0 j

/-- 1D slice of slot extents `E : Fin n → Set U` over inclusive bounds `lo..hi`. -/
def slice {U : Type u} {n : Nat} (E : Fin n → Set U) (lo hi : Nat) : List (Set U) :=
  (sliceIndices n lo hi).map E

@[simp] theorem slice_empty_of_gt {U : Type u} {n : Nat} (E : Fin n → Set U)
    {lo hi : Nat} (h : hi < lo) : slice E lo hi = [] := by
  simp [slice, sliceIndices_empty_of_gt n h]

@[simp] theorem slice_zero_dim {U : Type u} (E : Fin 0 → Set U) (lo hi : Nat) :
    slice E lo hi = [] := by
  simp [slice, sliceIndices_zero_dim]

/-- 1D bridge connecting bounds-checked `selectDim n (.range lo hi)` with
`sliceIndices n lo hi` whenever `lo ≤ hi → hi < n` (including empty `lo > hi`
ranges). -/
theorem selectDim_range_eq_sliceIndices {n lo hi : Nat} (h : lo ≤ hi → hi < n) :
    selectDim n (.range lo hi) = some ((sliceIndices n lo hi).map Fin.val) := by
  have hmap_filterMap : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
      (xs.filterMap (fun i => if hlt : i < n then some (⟨i, hlt⟩ : Fin n) else none)).map Fin.val = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hlt
      have ha : a < n := hlt a (List.mem_cons_self ..)
      simp only [List.filterMap_cons, ha, ↓reduceDIte, List.map_cons]
      exact congrArg (a :: ·) (ih (fun b hb => hlt b (List.mem_cons_of_mem _ hb)))
  simp only [selectDim, sliceIndices]
  by_cases hle : lo ≤ hi
  · have hhi : hi < n := h hle
    simp only [hle, hhi, ↓reduceIte, Option.some.injEq]
    symm
    exact hmap_filterMap (forRange lo hi) (fun i hi' => by
      have ⟨_, hihi⟩ := mem_forRange.mp hi'
      omega)
  · have hgt : hi < lo := Nat.lt_of_not_ge hle
    simp [hle, forRange_empty_of_gt hgt]

/-- Multi-dimensional bridge: converts a validated `expandSlice dims sels = some ixs`
into flat row-major slot indices `List (Fin (Shape.size dims))` via
`rowMajorEquiv dims`. -/
def expandSliceIndices {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) : List (Fin (Shape.size dims)) :=
  ixs.attach.map (fun ⟨ix, hmem⟩ => rowMajorEquiv dims ⟨ix, expandSlice_valid h ix hmem⟩)

theorem mem_expandSliceIndices {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) {k : Fin (Shape.size dims)} :
    k ∈ expandSliceIndices h ↔ ofRowMajorIndex dims k.val ∈ ixs := by
  unfold expandSliceIndices
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨ix, hmem, heq⟩
    have hinv := congrArg (rowMajorEquiv dims).symm heq
    rw [(rowMajorEquiv dims).symm_apply_apply] at hinv
    have hval : ix = ofRowMajorIndex dims k.val := congrArg Subtype.val hinv
    exact hval ▸ hmem
  · intro hmem
    refine ⟨ofRowMajorIndex dims k.val, hmem, ?_⟩
    exact Fin.ext (ofRowMajor_roundtrip k.isLt)

theorem expandSliceIndices_nodup {dims : Shape} {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs) :
    (expandSliceIndices h).Nodup := by
  unfold expandSliceIndices
  refine List.Nodup.map ?_ (List.nodup_attach.mpr (expandSlice_nodup h))
  rintro ⟨ix₁, h₁⟩ ⟨ix₂, h₂⟩ heq
  have hsub := (rowMajorEquiv dims).injective heq
  have hval : ix₁ = ix₂ := congrArg Subtype.val hsub
  exact Subtype.ext hval

/-! ## 3. Balanced binary union (`balancedUnion`) and relational join distribution -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Structurally recursive fuel-bounded core for balanced binary union:
splits at `length / 2` while fuel remains and falls back to linear fold at `0`. -/
def balancedUnionFuel {U : Type u} (fuel : Nat) (xs : List (Set U)) : Set U :=
  Nat.rec (fun ys => ys.foldr (· ∪ ·) ∅)
    (fun _ ih ys => match ys with
      | [] => ∅
      | [x] => x
      | a :: b :: rest =>
        let full := a :: b :: rest
        let mid := full.length / 2
        ih (full.take mid) ∪ ih (full.drop mid))
    fuel xs

/-- Balanced binary union mirroring `StaticExpansion.balancedUnion`:
`[] ↦ ∅`, `[x] ↦ x`, and otherwise split at `length / 2` and union the halves. -/
def balancedUnion {U : Type u} (xs : List (Set U)) : Set U :=
  balancedUnionFuel xs.length xs

-- [proof->req~behavioral-structural-compatibility~1]
@[simp] theorem balancedUnion_nil {U : Type u} :
    balancedUnion ([] : List (Set U)) = ∅ := rfl

@[simp] theorem balancedUnion_singleton {U : Type u} (x : Set U) :
    balancedUnion [x] = x := rfl

private theorem mem_balancedUnionFuel {U : Type u} :
    ∀ (fuel : Nat) (xs : List (Set U)) (u : U),
      u ∈ balancedUnionFuel fuel xs ↔ ∃ S ∈ xs, u ∈ S
  | 0, xs, u => by
    change u ∈ xs.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ xs, u ∈ S
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, Set.mem_union, List.mem_cons, exists_eq_or_imp]
      exact or_congr_right ih
  | _ + 1, [], _ => by simp [balancedUnionFuel]
  | _ + 1, [x], _ => by simp [balancedUnionFuel]
  | fuel + 1, a :: b :: rest, u => by
    let xs := a :: b :: rest
    let mid := xs.length / 2
    change u ∈ balancedUnionFuel fuel (xs.take mid) ∪ balancedUnionFuel fuel (xs.drop mid) ↔ _
    rw [Set.mem_union, mem_balancedUnionFuel fuel (xs.take mid) u,
      mem_balancedUnionFuel fuel (xs.drop mid) u]
    constructor
    · rintro (⟨S, hS, hu⟩ | ⟨S, hS, hu⟩)
      · exact ⟨S, List.mem_of_mem_take hS, hu⟩
      · exact ⟨S, List.mem_of_mem_drop hS, hu⟩
    · rintro ⟨S, hS, hu⟩
      have hS' : S ∈ xs.take mid ++ xs.drop mid := by
        rw [List.take_append_drop]
        exact hS
      rcases List.mem_append.mp hS' with hL | hR
      · exact Or.inl ⟨S, hL, hu⟩
      · exact Or.inr ⟨S, hR, hu⟩

theorem mem_balancedUnion {U : Type u} (xs : List (Set U)) (u : U) :
    u ∈ balancedUnion xs ↔ ∃ S ∈ xs, u ∈ S :=
  mem_balancedUnionFuel xs.length xs u

/-- Top-down midpoint split equation matching `StaticExpansion.balancedUnion`. -/
theorem balancedUnion_split {U : Type u} (a b : Set U) (rest : List (Set U)) :
    let xs := a :: b :: rest
    let mid := xs.length / 2
    balancedUnion xs = balancedUnion (xs.take mid) ∪ balancedUnion (xs.drop mid) := by
  intro xs mid
  ext u
  rw [Set.mem_union, mem_balancedUnion, mem_balancedUnion, mem_balancedUnion]
  constructor
  · rintro ⟨S, hS, hu⟩
    have hS' : S ∈ xs.take mid ++ xs.drop mid := by
      rw [List.take_append_drop]
      exact hS
    rcases List.mem_append.mp hS' with hL | hR
    · exact Or.inl ⟨S, hL, hu⟩
    · exact Or.inr ⟨S, hR, hu⟩
  · rintro (⟨S, hS, hu⟩ | ⟨S, hS, hu⟩)
    · exact ⟨S, List.mem_of_mem_take hS, hu⟩
    · exact ⟨S, List.mem_of_mem_drop hS, hu⟩

theorem balancedUnion_eq_foldr {U : Type u} (xs : List (Set U)) :
    balancedUnion xs = xs.foldr (· ∪ ·) ∅ := by
  ext u
  rw [mem_balancedUnion]
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

theorem balancedUnion_append {U : Type u} (xs ys : List (Set U)) :
    balancedUnion (xs ++ ys) = balancedUnion xs ∪ balancedUnion ys := by
  ext u
  simp only [mem_balancedUnion, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨S, hS | hS, hu⟩
    · exact Or.inl ⟨S, hS, hu⟩
    · exact Or.inr ⟨S, hS, hu⟩
  · rintro (⟨S, hS, hu⟩ | ⟨S, hS, hu⟩)
    · exact ⟨S, Or.inl hS, hu⟩
    · exact ⟨S, Or.inr hS, hu⟩

theorem balancedUnion_cons {U : Type u} (x : Set U) (xs : List (Set U)) :
    balancedUnion (x :: xs) = x ∪ balancedUnion xs := by
  have := balancedUnion_append [x] xs
  simpa using this

/-- Exact equivalence between balanced binary union and flat indexed union. -/
theorem balancedUnion_eq_iUnion {ι : Type*} {U : Type u}
    (f : ι → Set U) (idxs : List ι) :
    balancedUnion (idxs.map f) = ⋃ i ∈ idxs, f i := by
  ext u
  simp only [mem_balancedUnion, List.mem_map, Set.mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hu⟩
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, hu⟩

theorem balancedUnion_slice_eq_iUnion {U : Type u} {n : Nat}
    (E : Fin n → Set U) (lo hi : Nat) :
    balancedUnion (slice E lo hi) = ⋃ i ∈ sliceFinset n lo hi, E i := by
  ext u
  simp only [slice, balancedUnion_eq_iUnion, Set.mem_iUnion, mem_sliceIndices,
    sliceFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Guarded compile-time `staticIf c xs []` collapses under `balancedUnion` to
`balancedUnion xs` when `c = true` and `∅` when `c = false`. -/
theorem balancedUnion_staticIf_nil {U : Type u} (c : Bool) (xs : List (Set U)) :
    balancedUnion (staticIf c xs []) = if c then balancedUnion xs else ∅ := by
  cases c <;> simp [staticIf]

/-- Multi-dimensional bridge: balanced binary union over a flattened
`expandSlice` equals the indexed union over its row-major slot indices. -/
theorem balancedUnion_expandSlice_eq_iUnion {U : Type u} {dims : Shape}
    {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs)
    (E : Fin (Shape.size dims) → Set U) :
    balancedUnion ((expandSliceIndices h).map E) =
      ⋃ k ∈ expandSliceIndices h, E k :=
  balancedUnion_eq_iUnion E (expandSliceIndices h)

/-- Set-image distribution over `balancedUnion`: `f '' (balancedUnion xs) = balancedUnion (xs.map (f '' ·))`. -/
theorem image_balancedUnion {U : Type u} {V : Type v} (f : U → V) (xs : List (Set U)) :
    f '' balancedUnion xs = balancedUnion (xs.map (f '' ·)) := by
  ext y
  simp only [Set.mem_image, mem_balancedUnion, List.mem_map]
  constructor
  · rintro ⟨x, ⟨S, hS, hx⟩, rfl⟩
    exact ⟨f '' S, ⟨S, hS, rfl⟩, x, hx, rfl⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, x, hx, rfl⟩
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩

/-- Relational join / image of a set `S` along a binary relation `R : U → V → Prop`. -/
def relImage {U : Type u} {V : Type v} (R : U → V → Prop) (S : Set U) : Set V :=
  {y | ∃ x ∈ S, R x y}

/-- Relational join distributes over `balancedUnion`:
`a[lo..hi].x` evaluates identically to `balancedUnion` of per-slot joins `a_i.x`. -/
theorem relImage_balancedUnion {U : Type u} {V : Type v}
    (R : U → V → Prop) (xs : List (Set U)) :
    relImage R (balancedUnion xs) = balancedUnion (xs.map (relImage R)) := by
  ext y
  simp only [relImage, Set.mem_ofPred_eq, mem_balancedUnion, List.mem_map]
  constructor
  · rintro ⟨x, ⟨S, hS, hx⟩, hxy⟩
    exact ⟨relImage R S, ⟨S, hS, rfl⟩, x, hx, hxy⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, x, hx, hxy⟩
    exact ⟨x, ⟨S, hS, hx⟩, hxy⟩

/-- Clafer's `Constraints.relationalImage` distributes over `balancedUnion`. -/
theorem relationalImage_balancedUnion {U : Type u}
    (R : Set (U × U)) (xs : List (Set U)) :
    Constraints.relationalImage (balancedUnion xs) R =
      balancedUnion (xs.map (fun S => Constraints.relationalImage S R)) :=
  relImage_balancedUnion (fun x y => (x, y) ∈ R) xs

/-- Behavioral navigation `Step.image` distributes over `balancedUnion`. -/
theorem stepImage_balancedUnion {k : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (step : Step (Fin k)) (t : Nat)
    (xs : List (Set U)) :
    step.image m τ t (balancedUnion xs) =
      balancedUnion (xs.map (step.image m τ t)) :=
  relImage_balancedUnion (step.relation m τ t) xs

/-! ## 4. Cardinality and occurrence-fold preservation (plus aliasing boundary) -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Pairwise disjointness across an indexed family of sets. -/
def PairwiseDisjoint {ι : Type*} {U : Type u} (E : ι → Set U) : Prop :=
  ∀ i j, i ≠ j → Disjoint (E i) (E j)

-- [proof->req~behavioral-structural-compatibility~1]
theorem balancedUnion_finite {U : Type u} (xs : List (Set U))
    (hfin : ∀ S ∈ xs, S.Finite) : (balancedUnion xs).Finite := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [balancedUnion_cons]
    exact (hfin a (List.mem_cons_self ..)).union (ih (fun S hS => hfin S (List.mem_cons_of_mem _ hS)))

theorem encard_balancedUnion_pairwiseDisjoint {ι : Type*} {U : Type u}
    (E : ι → Set U) (hdisj : PairwiseDisjoint E) :
    ∀ (idxs : List ι), idxs.Nodup →
      (balancedUnion (idxs.map E)).encard = (idxs.map (fun i => (E i).encard)).sum
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, balancedUnion_cons, List.map_cons, List.sum_cons]
    have hda : Disjoint (E a) (balancedUnion (t.map E)) := by
      rw [Set.disjoint_left]
      intro u hua hut
      rw [mem_balancedUnion] at hut
      obtain ⟨_, ht, hu⟩ := hut
      rw [List.mem_map] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact Set.disjoint_left.mp (hdisj a b hab) hua hu
    rw [Set.encard_union_eq hda, encard_balancedUnion_pairwiseDisjoint E hdisj t hnd.2]

private theorem list_map_sum_eq_finset_sum {ι : Type*} [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] (f : ι → M) :
    ∀ (idxs : List ι), idxs.Nodup → (idxs.map f).sum = ∑ i ∈ idxs.toFinset, f i
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      list_map_sum_eq_finset_sum f t hnd.2]

/-- Exact `ENat` cardinality decomposition of a slice over pairwise-disjoint slots. -/
theorem encard_balancedUnion_slice {U : Type u} {n : Nat}
    (E : Fin n → Set U) (hdisj : PairwiseDisjoint E) (lo hi : Nat) :
    (balancedUnion (slice E lo hi)).encard = ∑ i ∈ sliceFinset n lo hi, (E i).encard := by
  unfold slice
  rw [encard_balancedUnion_pairwiseDisjoint E hdisj (sliceIndices n lo hi) (sliceIndices_nodup n lo hi),
    list_map_sum_eq_finset_sum _ _ (sliceIndices_nodup n lo hi), sliceIndices_toFinset]

private theorem coe_finset_sum_enat {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Nat) :
    ((∑ i ∈ s, f i : Nat) : ENat) = ∑ i ∈ s, (f i : ENat) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Nat.cast_add, ih, Finset.sum_insert ha]

/-- Exact `Nat` cardinality (`Set.ncard`) decomposition of a finite slice over
pairwise-disjoint slots: `#(balancedUnion (slice E lo hi)) = ∑_{i ∈ [lo..hi]} #(E i)`. -/
theorem ncard_balancedUnion_slice {U : Type u} {n : Nat}
    (E : Fin n → Set U) (hdisj : PairwiseDisjoint E) (lo hi : Nat)
    (hfin : ∀ i ∈ sliceFinset n lo hi, (E i).Finite) :
    (balancedUnion (slice E lo hi)).ncard = ∑ i ∈ sliceFinset n lo hi, (E i).ncard := by
  have hfinU : (balancedUnion (slice E lo hi)).Finite := by
    apply balancedUnion_finite
    intro S hS
    simp only [slice, List.mem_map] at hS
    obtain ⟨i, hi_mem, rfl⟩ := hS
    exact hfin i (by rw [← sliceIndices_toFinset]; exact List.mem_toFinset.mpr hi_mem)
  have hcast : ((balancedUnion (slice E lo hi)).ncard : ENat) =
      ((∑ i ∈ sliceFinset n lo hi, (E i).ncard : Nat) : ENat) := by
    rw [hfinU.cast_ncard_eq, encard_balancedUnion_slice E hdisj lo hi, coe_finset_sum_enat]
    refine Finset.sum_congr rfl fun i hi_mem => ?_
    exact ((hfin i hi_mem).cast_ncard_eq).symm
  exact Nat.cast_injective hcast

/-- Multi-dimensional bridge: exact `ENat` cardinality decomposition of a
flattened `expandSlice` over pairwise-disjoint slots. -/
theorem encard_balancedUnion_expandSlice {U : Type u} {dims : Shape}
    {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs)
    (E : Fin (Shape.size dims) → Set U) (hdisj : PairwiseDisjoint E) :
    (balancedUnion ((expandSliceIndices h).map E)).encard =
      ((expandSliceIndices h).map (fun k => (E k).encard)).sum :=
  encard_balancedUnion_pairwiseDisjoint E hdisj (expandSliceIndices h)
    (expandSliceIndices_nodup h)

-- [impl->req~behavioral-integer-aggregates~1]
/-- Monoid identity for `Aggregate.Fold`. -/
def Fold.identity : Aggregate.Fold → Int
  | .sum => 0
  | .product => 1

/-- Monoid combination operator for `Aggregate.Fold`. -/
def Fold.combine : Aggregate.Fold → Int → Int → Int
  | .sum => (· + ·)
  | .product => (· * ·)

/-- Slot-by-slot evaluation of an occurrence-indexed fold across a list of slot
extents, propagating `none` if any slot is infinite or has an undefined element. -/
noncomputable def foldSlots {U : Type u} (op : Aggregate.Fold)
    (xs : List (Set U)) (val : U → Option Int) : Option Int :=
  xs.foldr (fun S acc =>
    match op.eval S val, acc with
    | some v, some a => some (Fold.combine op v a)
    | _, _ => none) (some (Fold.identity op))

private theorem fold_eval_union_disjoint {U : Type u} (op : Aggregate.Fold)
    {A B : Set U} (hdisj : Disjoint A B) (val : U → Option Int) :
    op.eval (A ∪ B) val =
      match op.eval A val, op.eval B val with
      | some a, some b => some (Fold.combine op a b)
      | _, _ => none := by
  classical
  by_cases hA : A.Finite ∧ ∀ x ∈ A, (val x).isSome
  · by_cases hB : B.Finite ∧ ∀ x ∈ B, (val x).isSome
    · have hAB : (A ∪ B).Finite := hA.1.union hB.1
      have hdefAB : ∀ x ∈ A ∪ B, (val x).isSome := by
        rintro x (hx | hx)
        · exact hA.2 x hx
        · exact hB.2 x hx
      rw [Aggregate.fold_finite op hAB val hdefAB,
          Aggregate.fold_finite op hA.1 val hA.2,
          Aggregate.fold_finite op hB.1 val hB.2]
      have hfinset_eq : hAB.toFinset = hA.1.toFinset ∪ hB.1.toFinset := by
        ext x; simp
      have hfinset_disj : Disjoint hA.1.toFinset hB.1.toFinset := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact Set.disjoint_left.mp hdisj (hA.1.mem_toFinset.mp hxA) (hB.1.mem_toFinset.mp hxB)
      cases op with
      | sum =>
        simp only [Fold.combine, hfinset_eq, Finset.sum_union hfinset_disj]
      | product =>
        simp only [Fold.combine, hfinset_eq, Finset.prod_union hfinset_disj]
    · have hBnone : op.eval B val = none := by
        cases h : op.eval B val with
        | none => rfl
        | some v => exact absurd ((Aggregate.fold_defined_iff op B val).mp ⟨v, h⟩) hB
      have hABnone : op.eval (A ∪ B) val = none := by
        cases h : op.eval (A ∪ B) val with
        | none => rfl
        | some v =>
          have ⟨hfin, hdef⟩ := (Aggregate.fold_defined_iff op (A ∪ B) val).mp ⟨v, h⟩
          exact absurd ⟨hfin.subset Set.subset_union_right,
            fun x hx => hdef x (Or.inr hx)⟩ hB
      rw [hABnone, hBnone]
      cases op.eval A val <;> rfl
  · have hAnone : op.eval A val = none := by
      cases h : op.eval A val with
      | none => rfl
      | some v => exact absurd ((Aggregate.fold_defined_iff op A val).mp ⟨v, h⟩) hA
    have hABnone : op.eval (A ∪ B) val = none := by
      cases h : op.eval (A ∪ B) val with
      | none => rfl
      | some v =>
        have ⟨hfin, hdef⟩ := (Aggregate.fold_defined_iff op (A ∪ B) val).mp ⟨v, h⟩
        exact absurd ⟨hfin.subset Set.subset_union_left,
          fun x hx => hdef x (Or.inl hx)⟩ hA
    rw [hABnone, hAnone]

-- [proof->req~behavioral-integer-aggregates~1]
/-- Exact occurrence-fold preservation over `balancedUnion` for any pairwise-disjoint
slot family and duplicate-free index list, unconditionally including partial/infinite cases. -/
theorem fold_balancedUnion_eq_foldSlots {ι : Type*} {U : Type u}
    (op : Aggregate.Fold) (E : ι → Set U) (hdisj : PairwiseDisjoint E)
    (val : U → Option Int) :
    ∀ (idxs : List ι), idxs.Nodup →
      op.eval (balancedUnion (idxs.map E)) val = foldSlots op (idxs.map E) val
  | [], _ => by
    cases op <;> simp [foldSlots, Fold.identity]
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, balancedUnion_cons]
    have hda : Disjoint (E a) (balancedUnion (t.map E)) := by
      rw [Set.disjoint_left]
      intro u hua hut
      rw [mem_balancedUnion] at hut
      obtain ⟨_, ht, hu⟩ := hut
      rw [List.mem_map] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      exact Set.disjoint_left.mp (hdisj a b (fun h => hnd.1 (h ▸ hb))) hua hu
    rw [fold_eval_union_disjoint op hda val,
      fold_balancedUnion_eq_foldSlots op E hdisj val t hnd.2]
    rfl

/-- Exact occurrence-fold preservation over a 1D slice `slice E lo hi`. -/
theorem fold_balancedUnion_slice_eq_foldSlots {U : Type u} {n : Nat}
    (op : Aggregate.Fold) (E : Fin n → Set U) (hdisj : PairwiseDisjoint E)
    (lo hi : Nat) (val : U → Option Int) :
    op.eval (balancedUnion (slice E lo hi)) val = foldSlots op (slice E lo hi) val :=
  fold_balancedUnion_eq_foldSlots op E hdisj val (sliceIndices n lo hi) (sliceIndices_nodup n lo hi)

/-- Multi-dimensional bridge: exact occurrence-fold preservation over a
flattened `expandSlice` of pairwise-disjoint slots. -/
theorem fold_balancedUnion_expandSlice_eq_foldSlots {U : Type u} {dims : Shape}
    {sels : List DimSelector} {ixs : List (List Nat)}
    (h : expandSlice dims sels = some ixs)
    (op : Aggregate.Fold) (E : Fin (Shape.size dims) → Set U)
    (hdisj : PairwiseDisjoint E) (val : U → Option Int) :
    op.eval (balancedUnion ((expandSliceIndices h).map E)) val =
      foldSlots op ((expandSliceIndices h).map E) val :=
  fold_balancedUnion_eq_foldSlots op E hdisj val (expandSliceIndices h)
    (expandSliceIndices_nodup h)

-- [proof->req~behavioral-integer-aggregates~1]
/-- Empty-slice neutral aggregate law: whenever a slice is empty (`hi < lo` or
`n = 0`), `balancedUnion (slice E lo hi)` collapses to the typed empty set `∅`,
so `Aggregate.Fold.eval` returns the monoid identity (`Fold.sum.eval = some 0`,
`Fold.product.eval = some 1`) unconditionally without requiring `val`
definedness or slot finiteness. Empty slices must therefore retain typed empty
semantics rather than lowering to untyped `noclafer` or failing typechecking. -/
theorem empty_slice_fold_eq_identity {U : Type u} {n : Nat}
    (op : Aggregate.Fold) (E : Fin n → Set U) (lo hi : Nat)
    (hempty : hi < lo ∨ n = 0) (val : U → Option Int) :
    op.eval (balancedUnion (slice E lo hi)) val = some (Fold.identity op) := by
  rcases hempty with hgt | rfl
  · rw [slice_empty_of_gt E hgt, balancedUnion_nil]
    cases op <;> simp [Fold.identity]
  · rw [slice_zero_dim E lo hi, balancedUnion_nil]
    cases op <;> simp [Fold.identity]

/-- Explicit empty-slice sum (`some 0`) and product (`some 1`) corollary. -/
theorem empty_slice_sum_and_product {U : Type u} {n : Nat}
    (E : Fin n → Set U) (lo hi : Nat)
    (hempty : hi < lo ∨ n = 0) (val : U → Option Int) :
    Fold.sum.eval (balancedUnion (slice E lo hi)) val = some 0 ∧
    Fold.product.eval (balancedUnion (slice E lo hi)) val = some 1 :=
  ⟨empty_slice_fold_eq_identity .sum E lo hi hempty val,
   empty_slice_fold_eq_identity .product E lo hi hempty val⟩

/-- Multi-dimensional zero-dimension empty-slice neutral aggregate law: when
`0 ∈ dims`, any valid `expandSlice` collapses to `∅` and `Fold.eval` evaluates
to the monoid identity (`0` for `sum`, `1` for `product`). -/
theorem empty_expandSlice_fold_eq_identity {U : Type u} {dims : Shape}
    {sels : List DimSelector} {ixs : List (List Nat)}
    (h0 : 0 ∈ dims) (h : expandSlice dims sels = some ixs)
    (op : Aggregate.Fold) (E : Fin (Shape.size dims) → Set U) (val : U → Option Int) :
    op.eval (balancedUnion ((expandSliceIndices h).map E)) val = some (Fold.identity op) := by
  have hnil : ixs = [] := expandSlice_zero_dim_empty h0 h
  subst hnil
  simp only [expandSliceIndices, List.attach_nil, List.map_nil, balancedUnion_nil]
  cases op <;> simp [Fold.identity]

/-- Explicit `Finset` sum formula for `Fold.sum.eval` over a finite defined slice
of pairwise-disjoint slots. -/
theorem sum_balancedUnion_slice {U : Type u} {n : Nat}
    (E : Fin n → Set U) (hdisj : PairwiseDisjoint E) (lo hi : Nat)
    (hfin : ∀ i ∈ sliceFinset n lo hi, (E i).Finite)
    (val : U → Option Int)
    (hdef : ∀ i ∈ sliceFinset n lo hi, ∀ x ∈ E i, (val x).isSome) :
    Fold.sum.eval (balancedUnion (slice E lo hi)) val =
      some (∑ i ∈ sliceFinset n lo hi, (Fold.sum.eval (E i) val).getD 0) := by
  have hslot_val : ∀ i ∈ sliceIndices n lo hi, ∃ v, Fold.sum.eval (E i) val = some v := by
    intro i hmem
    have hi' : i ∈ sliceFinset n lo hi := by
      rw [← sliceIndices_toFinset]; exact List.mem_toFinset.mpr hmem
    exact (Aggregate.fold_defined_iff .sum (E i) val).mpr ⟨hfin i hi', hdef i hi'⟩
  have hfold : ∀ (idxs : List (Fin n)), idxs.Nodup →
      (∀ i ∈ idxs, ∃ v, Fold.sum.eval (E i) val = some v) →
      foldSlots .sum (idxs.map E) val =
        some (∑ i ∈ idxs.toFinset, (Fold.sum.eval (E i) val).getD 0) := by
    intro idxs
    induction idxs with
    | nil =>
      intro _ _
      simp [foldSlots, Fold.identity]
    | cons a t ih =>
      intro hnd hval
      rw [List.nodup_cons] at hnd
      obtain ⟨va, hva⟩ := hval a (List.mem_cons_self ..)
      have iht := ih hnd.2 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
      simp only [foldSlots, List.map_cons, List.foldr_cons] at iht ⊢
      rw [iht, hva, List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1)]
      simp [Fold.combine, hva]
  rw [fold_balancedUnion_slice_eq_foldSlots .sum E hdisj lo hi val, slice,
    hfold (sliceIndices n lo hi) (sliceIndices_nodup n lo hi) hslot_val, sliceIndices_toFinset]

/-- Explicit `Finset` product formula for `Fold.product.eval` over a finite defined
slice of pairwise-disjoint slots. -/
theorem product_balancedUnion_slice {U : Type u} {n : Nat}
    (E : Fin n → Set U) (hdisj : PairwiseDisjoint E) (lo hi : Nat)
    (hfin : ∀ i ∈ sliceFinset n lo hi, (E i).Finite)
    (val : U → Option Int)
    (hdef : ∀ i ∈ sliceFinset n lo hi, ∀ x ∈ E i, (val x).isSome) :
    Fold.product.eval (balancedUnion (slice E lo hi)) val =
      some (∏ i ∈ sliceFinset n lo hi, (Fold.product.eval (E i) val).getD 1) := by
  have hslot_val : ∀ i ∈ sliceIndices n lo hi, ∃ v, Fold.product.eval (E i) val = some v := by
    intro i hmem
    have hi' : i ∈ sliceFinset n lo hi := by
      rw [← sliceIndices_toFinset]; exact List.mem_toFinset.mpr hmem
    exact (Aggregate.fold_defined_iff .product (E i) val).mpr ⟨hfin i hi', hdef i hi'⟩
  have hfold : ∀ (idxs : List (Fin n)), idxs.Nodup →
      (∀ i ∈ idxs, ∃ v, Fold.product.eval (E i) val = some v) →
      foldSlots .product (idxs.map E) val =
        some (∏ i ∈ idxs.toFinset, (Fold.product.eval (E i) val).getD 1) := by
    intro idxs
    induction idxs with
    | nil =>
      intro _ _
      simp [foldSlots, Fold.identity]
    | cons a t ih =>
      intro hnd hval
      rw [List.nodup_cons] at hnd
      obtain ⟨va, hva⟩ := hval a (List.mem_cons_self ..)
      have iht := ih hnd.2 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
      simp only [foldSlots, List.map_cons, List.foldr_cons] at iht ⊢
      rw [iht, hva, List.toFinset_cons,
        Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
      simp [Fold.combine, hva]
  rw [fold_balancedUnion_slice_eq_foldSlots .product E hdisj lo hi val, slice,
    hfold (sliceIndices n lo hi) (sliceIndices_nodup n lo hi) hslot_val, sliceIndices_toFinset]

/-- Aliasing boundary: when two positions alias the exact same singleton slot
`{x}` with value `v`, set-deduplicated `balancedUnion` collapses `{x} ∪ {x} = {x}`
(card 1, sum `v`), whereas occurrence-indexed per-slot summation (`foldSlots`)
counts each occurrence separately (sum `v + v`). Whenever `v ≠ 0`, the two
strictly disagree.

For a single slice `a[lo..hi]`, distinct slot indices have pairwise-disjoint
extents so `balancedUnion` and `foldSlots` agree (`fold_balancedUnion_slice_eq_foldSlots`).
By contrast, a user-written syntactic union of overlapping slices such as
`sum (a[0..0] ++ a[0..0])` or `sum (a[0..1] ++ a[1..2])` evaluates under Clafer's
occurrence-indexed `PrimitiveExpression.fold` (counting each syntactic `++`
operand occurrence separately, like `foldSlots`), so static lowering MUST NOT
deduplicate overlapping slice expressions across `++`. -/
theorem aliasing_discrepancy {U : Type u} (x : U) (val : U → Option Int)
    {v : Int} (hval : val x = some v) :
    (balancedUnion [{x}, {x}]).encard = 1 ∧
    ({x} : Set U).encard + ({x} : Set U).encard = 2 ∧
    Fold.sum.eval (balancedUnion [{x}, {x}]) val = some v ∧
    foldSlots .sum [{x}, {x}] val = some (v + v) ∧
    (v ≠ 0 → Fold.sum.eval (balancedUnion [{x}, {x}]) val ≠ foldSlots .sum [{x}, {x}] val) := by
  have hunion : balancedUnion [{x}, {x}] = {x} := by
    rw [balancedUnion_cons, balancedUnion_singleton, Set.union_self]
  have hsingle : Fold.sum.eval {x} val = some v := by
    have hdef : ∀ y ∈ ({x} : Set U), (val y).isSome := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy; simp [hval]
    rw [Aggregate.fold_finite .sum (Set.finite_singleton x) val hdef]
    simp [hval]
  have hslots : foldSlots .sum [{x}, {x}] val = some (v + v) := by
    simp [foldSlots, Fold.identity, Fold.combine, hsingle]
  refine ⟨?_, ?_, ?_, hslots, ?_⟩
  · rw [hunion, Set.encard_singleton]
  · simp [Set.encard_singleton, one_add_one_eq_two]
  · rw [hunion, hsingle]
  · intro hv heq
    rw [hunion, hsingle, hslots] at heq
    have : v = v + v := Option.some.inj heq
    omega

/-! ## 5. Demand-driven monomorphization memoization and alpha-hygiene -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Specialization key `(templateName, argKeys)` for demand-driven
parameterized abstraction monomorphization (`abstract Name<P1, ...>`). -/
structure SpecKey (Name ArgKey : Type) where
  template : Name
  argKeys : List ArgKey
  deriving DecidableEq

/-- Ambient lexical scope of an owner declaration, explicitly separating names
declared in the immediate owner (`ownNames`) from inherited names visible via
`superScope` (`superNames`). -/
structure ScopeEnv (Name Decl : Type) where
  ownNames : Set Name
  superNames : Set Name
  resolve : Name → Option Decl
  resolve_some_iff : ∀ nm, (resolve nm).isSome ↔ nm ∈ ownNames ∪ superNames

/-- All names visible in `env`: BOTH immediate owner-scope names AND inherited
`superScope` names. -/
def ScopeEnv.visibleNames {Name Decl : Type} (env : ScopeEnv Name Decl) : Set Name :=
  env.ownNames ∪ env.superNames

/-- Alpha-hygiene condition for static expansion (flattened arrays or monomorphized
abstractions): emitted fresh names must be pairwise distinct and disjoint from
BOTH immediate `ownNames` AND inherited `superNames`. -/
def HygienicExpansion {Name Decl : Type} (env : ScopeEnv Name Decl)
    (emitted : List (Name × Decl)) : Prop :=
  (emitted.map Prod.fst).Nodup ∧ ∀ p ∈ emitted, p.1 ∉ env.visibleNames

/-- Lookup after installing `emitted` sibling declarations into `env`. Emitted
declarations take precedence on name collision, so a non-hygienic emission
shadows or merges an existing immediate or inherited declaration. -/
def extendScope {Name Decl : Type} [DecidableEq Name]
    (env : ScopeEnv Name Decl) (emitted : List (Name × Decl)) (nm : Name) : Option Decl :=
  match emitted.find? (fun p => p.1 == nm) with
  | some p => some p.2
  | none => env.resolve nm

-- [proof->req~behavioral-structural-compatibility~1]
/-- Hygienic expansion preserves resolution of EVERY existing visible name,
covering BOTH immediate owner-scope names and inherited `superScope` names. -/
theorem hygienic_expansion_preserves_existing {Name Decl : Type} [DecidableEq Name]
    (env : ScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : HygienicExpansion env emitted) {nm : Name} (hvis : nm ∈ env.visibleNames) :
    extendScope env emitted nm = env.resolve nm := by
  unfold extendScope
  cases hfind : emitted.find? (fun p => p.1 == nm) with
  | none => rfl
  | some p =>
    have hmem : p ∈ emitted := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    have hpeq : p.1 = nm := beq_iff_eq.mp hbeq
    exact absurd (hpeq ▸ hvis) (hhyg.2 p hmem)

/-- Hygienic expansion resolves every emitted declaration `(nm, d)` uniquely to `d`. -/
theorem hygienic_expansion_resolves_emitted {Name Decl : Type} [DecidableEq Name]
    (env : ScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : HygienicExpansion env emitted) {nm : Name} {d : Decl}
    (hmem : (nm, d) ∈ emitted) :
    extendScope env emitted nm = some d := by
  unfold extendScope
  have haux : ∀ (xs : List (Name × Decl)), (xs.map Prod.fst).Nodup →
      (nm, d) ∈ xs → xs.find? (fun p => p.1 == nm) = some (nm, d) := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro hnd h
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp h with rfl | htail
      · simp
      · have hne : (a.1 == nm) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          apply hnd.1
          rw [List.mem_map]
          exact ⟨(nm, d), htail, heq.symm⟩
        rw [hne]
        exact ih hnd.2 htail
  rw [haux emitted hhyg.1 hmem]

/-- Hygienic expansion keeps every emitted name disjoint from every immediate
and inherited `superScope` name, and pairwise distinct across emitted slots. -/
theorem hygienic_expansion_distinct {Name Decl : Type}
    (env : ScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : HygienicExpansion env emitted) :
    (emitted.map Prod.fst).Nodup ∧
    (∀ p ∈ emitted, p.1 ∉ env.ownNames) ∧
    (∀ p ∈ emitted, p.1 ∉ env.superNames) :=
  ⟨hhyg.1,
   fun p hp hown => hhyg.2 p hp (Or.inl hown),
   fun p hp hsup => hhyg.2 p hp (Or.inr hsup)⟩

-- [impl->req~behavioral-structural-compatibility~1]
/-- Bidirectional inheritance scope of an owner declaration, tracking:
- `ownNames`: names declared directly in the owner,
- `superNames`: names inherited from ancestors (`superScope`), and
- `subNames`: names declared or already monomorphized in descendant subtypes
  (`subScope`), which inherit every declaration emitted into the owner. -/
structure BidirectionalScopeEnv (Name Decl : Type) extends ScopeEnv Name Decl where
  subNames : Set Name

/-- Full bidirectional reserved name set: `ownNames ∪ superNames ∪ subNames`. -/
def BidirectionalScopeEnv.reservedNames {Name Decl : Type}
    (env : BidirectionalScopeEnv Name Decl) : Set Name :=
  env.ownNames ∪ env.superNames ∪ env.subNames

/-- Bidirectional alpha-hygiene for static expansion and monomorphization:
emitted fresh names must be pairwise distinct and disjoint from
`ownNames ∪ superNames ∪ subNames`. Checking `subNames` prevents reverse-order
monomorphization (where `Sub` allocates `Inner_2` before `Base` expands) from
emitting a colliding `Base.Inner_2` that overwrites `Sub.Inner_2` on inheritance. -/
def BidirectionalHygienicExpansion {Name Decl : Type}
    (env : BidirectionalScopeEnv Name Decl) (emitted : List (Name × Decl)) : Prop :=
  (emitted.map Prod.fst).Nodup ∧ ∀ p ∈ emitted, p.1 ∉ env.reservedNames

-- [proof->req~behavioral-structural-compatibility~1]
/-- Bidirectional hygiene strictly strengthens upward `HygienicExpansion`. -/
theorem BidirectionalHygienicExpansion.toHygienic {Name Decl : Type}
    {env : BidirectionalScopeEnv Name Decl} {emitted : List (Name × Decl)}
    (hhyg : BidirectionalHygienicExpansion env emitted) :
    HygienicExpansion env.toScopeEnv emitted :=
  ⟨hhyg.1, fun p hp hvis => hhyg.2 p hp (Or.inl hvis)⟩

/-- Bidirectional hygiene keeps emitted names pairwise distinct and disjoint
from `ownNames`, `superNames`, AND `subNames`. -/
theorem bidirectional_hygienic_expansion_distinct {Name Decl : Type}
    (env : BidirectionalScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : BidirectionalHygienicExpansion env emitted) :
    (emitted.map Prod.fst).Nodup ∧
    (∀ p ∈ emitted, p.1 ∉ env.ownNames) ∧
    (∀ p ∈ emitted, p.1 ∉ env.superNames) ∧
    (∀ p ∈ emitted, p.1 ∉ env.subNames) :=
  ⟨hhyg.1,
   fun p hp hown => hhyg.2 p hp (Or.inl (Or.inl hown)),
   fun p hp hsup => hhyg.2 p hp (Or.inl (Or.inr hsup)),
   fun p hp hsub => hhyg.2 p hp (Or.inr hsub)⟩

/-- Bidirectional hygiene preserves resolution of every visible name in the
owner's own and inherited scope (`ownNames ∪ superNames`). -/
theorem bidirectional_hygienic_preserves_existing {Name Decl : Type} [DecidableEq Name]
    (env : BidirectionalScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : BidirectionalHygienicExpansion env emitted) {nm : Name}
    (hvis : nm ∈ env.visibleNames) :
    extendScope env.toScopeEnv emitted nm = env.resolve nm :=
  hygienic_expansion_preserves_existing env.toScopeEnv emitted hhyg.toHygienic hvis

/-- Bidirectional hygiene resolves every emitted declaration `(nm, d)` uniquely
to `d` in the owner scope. -/
theorem bidirectional_hygienic_resolves_emitted {Name Decl : Type} [DecidableEq Name]
    (env : BidirectionalScopeEnv Name Decl) (emitted : List (Name × Decl))
    (hhyg : BidirectionalHygienicExpansion env emitted) {nm : Name} {d : Decl}
    (hmem : (nm, d) ∈ emitted) :
    extendScope env.toScopeEnv emitted nm = some d :=
  hygienic_expansion_resolves_emitted env.toScopeEnv emitted hhyg.toHygienic hmem

/-- Downward inheritance hygiene: whenever `subEnv` is a descendant subtype
whose visible names (`subEnv.ownNames ∪ subEnv.superNames`) are accounted for
in `baseEnv.reservedNames`, bidirectional hygiene on `baseEnv` implies full
`HygienicExpansion` when `baseEnv`'s emitted declarations are inherited by
`subEnv`. -/
theorem bidirectional_hygienic_to_subtype {Name Decl : Type}
    (baseEnv : BidirectionalScopeEnv Name Decl) (subEnv : ScopeEnv Name Decl)
    (hsub : subEnv.visibleNames ⊆ baseEnv.reservedNames)
    (emitted : List (Name × Decl))
    (hhyg : BidirectionalHygienicExpansion baseEnv emitted) :
    HygienicExpansion subEnv emitted :=
  ⟨hhyg.1, fun p hp hvis => hhyg.2 p hp (hsub hvis)⟩

/-- Downward inheritance preservation: bidirectional hygiene on `baseEnv`
preserves every own name of any subtype `subEnv` with
`subEnv.ownNames ⊆ baseEnv.subNames` (preventing reverse-order monomorphization
collisions where `Base` emits after `Sub` has already allocated a name). -/
theorem bidirectional_hygienic_preserves_subtype {Name Decl : Type} [DecidableEq Name]
    (baseEnv : BidirectionalScopeEnv Name Decl) (subEnv : ScopeEnv Name Decl)
    (hsubOwn : subEnv.ownNames ⊆ baseEnv.subNames)
    (emitted : List (Name × Decl))
    (hhyg : BidirectionalHygienicExpansion baseEnv emitted) {nm : Name}
    (hnm : nm ∈ subEnv.ownNames) :
    extendScope subEnv emitted nm = subEnv.resolve nm := by
  unfold extendScope
  cases hfind : emitted.find? (fun p => p.1 == nm) with
  | none => rfl
  | some p =>
    have hmem : p ∈ emitted := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    have hpeq : p.1 = nm := beq_iff_eq.mp hbeq
    exact absurd (Or.inr (hsubOwn (hpeq ▸ hnm))) (hhyg.2 p hmem)

-- [impl->req~behavioral-structural-compatibility~1]
/-- Demand-driven monomorphization memoization table mapping specialization keys
`(template, argKeys)` to mangled fresh names. -/
structure MonoTable (Name ArgKey : Type) where
  entries : List (SpecKey Name ArgKey × Name)

/-- Look up an already-monomorphized specialization in `tbl`. -/
def MonoTable.lookup {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (tbl : MonoTable Name ArgKey) (key : SpecKey Name ArgKey) : Option Name :=
  (tbl.entries.find? (fun e => e.1 == key)).map Prod.snd

/-- Demand-driven request: returns the cached mangled name without emitting a
new entry when `key` is already memoized; otherwise allocates `mangle key` once. -/
def MonoTable.request {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (key : SpecKey Name ArgKey) : MonoTable Name ArgKey × Name :=
  match tbl.lookup key with
  | some nm => (tbl, nm)
  | none => (⟨(key, mangle key) :: tbl.entries⟩, mangle key)

/-- Invariant of a hygienic demand-driven monomorphization table:
keys are unique, every stored name equals `mangle key`, `mangle` is injective,
and every emitted name avoids `visible` (both immediate and `superScope` names). -/
structure MonoTable.Valid {Name ArgKey : Type}
    (mangle : SpecKey Name ArgKey → Name) (visible : Set Name)
    (tbl : MonoTable Name ArgKey) : Prop where
  mangle_inj : Function.Injective mangle
  mangle_fresh : ∀ k, mangle k ∉ visible
  keys_nodup : (tbl.entries.map Prod.fst).Nodup
  entries_eq : ∀ e ∈ tbl.entries, e.2 = mangle e.1

-- [proof->req~behavioral-structural-compatibility~1]
/-- Requesting an already-cached specialization reuses the exact same mangled
name without modifying the table or emitting duplicate declarations. -/
theorem MonoTable.request_hit {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (key : SpecKey Name ArgKey) {nm : Name} (hlook : tbl.lookup key = some nm) :
    tbl.request mangle key = (tbl, nm) := by
  simp [MonoTable.request, hlook]

/-- Requesting any specialization is monotonic with respect to prior memoized
entries: every previously cached key continues to resolve to the same mangled
name. -/
theorem MonoTable.request_preserves_lookup {Name ArgKey : Type}
    [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (key other : SpecKey Name ArgKey) {nm : Name}
    (hlook : tbl.lookup other = some nm) :
    (tbl.request mangle key).1.lookup other = some nm := by
  unfold MonoTable.request
  cases hkey : tbl.lookup key with
  | some nm' =>
    simpa using hlook
  | none =>
    have hne : key ≠ other := by
      intro heq
      subst heq
      rw [hkey] at hlook
      cases hlook
    have hbeq : (key == other) = false := beq_eq_false_iff_ne.mpr hne
    simpa [MonoTable.lookup, hbeq] using hlook

/-- Requesting any specialization preserves table validity, memoizes the key
for subsequent requests, and keeps all emitted mangled names pairwise distinct
and disjoint from `visible`. -/
theorem MonoTable.request_valid {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (visible : Set Name)
    (tbl : MonoTable Name ArgKey) (hv : tbl.Valid mangle visible)
    (key : SpecKey Name ArgKey) :
    let res := tbl.request mangle key
    res.1.Valid mangle visible ∧
    res.2 = mangle key ∧
    res.1.lookup key = some (mangle key) ∧
    (res.1.entries.map Prod.snd).Nodup ∧
    (∀ nm ∈ res.1.entries.map Prod.snd, nm ∉ visible) := by
  have hnames : ∀ (t : MonoTable Name ArgKey), t.Valid mangle visible →
      (t.entries.map Prod.snd).Nodup ∧ ∀ nm ∈ t.entries.map Prod.snd, nm ∉ visible := by
    intro t ht
    have hmap : t.entries.map Prod.snd = (t.entries.map Prod.fst).map mangle := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ht.entries_eq e he
    refine ⟨?_, ?_⟩
    · rw [hmap]
      exact List.Nodup.map ht.mangle_inj ht.keys_nodup
    · intro nm hnm
      rw [hmap, List.mem_map] at hnm
      obtain ⟨k, _, rfl⟩ := hnm
      exact ht.mangle_fresh k
  cases hlook : tbl.lookup key with
  | some nm =>
    dsimp only [MonoTable.request]
    rw [hlook]
    have hfind : ∃ e, tbl.entries.find? (fun e => e.1 == key) = some e ∧ e.2 = nm := by
      unfold MonoTable.lookup at hlook
      cases hf : tbl.entries.find? (fun e => e.1 == key) with
      | none => simp [hf] at hlook
      | some e =>
        simp only [hf, Option.map_some, Option.some.injEq] at hlook
        exact ⟨e, rfl, hlook⟩
    obtain ⟨e, hfe, rfl⟩ := hfind
    have hmem : e ∈ tbl.entries := List.mem_of_find?_eq_some hfe
    have hbeq := List.find?_some hfe
    have hek : e.1 = key := beq_iff_eq.mp hbeq
    have hnm_eq : e.2 = mangle key := (hv.entries_eq e hmem).trans (congrArg mangle hek)
    exact ⟨hv, hnm_eq, hnm_eq ▸ hlook, (hnames tbl hv).1, (hnames tbl hv).2⟩
  | none =>
    dsimp only [MonoTable.request]
    rw [hlook]
    have hnotmem : key ∉ tbl.entries.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨e, he, rfl⟩ := hmem
      have hne : tbl.entries.find? (fun p => p.1 == e.1) = none := by
        unfold MonoTable.lookup at hlook
        cases hf : tbl.entries.find? (fun p => p.1 == e.1) with
        | none => rfl
        | some p => simp [hf] at hlook
      have hfalse := List.find?_eq_none.mp hne e he
      simp at hfalse
    let tbl' : MonoTable Name ArgKey := ⟨(key, mangle key) :: tbl.entries⟩
    have hv' : tbl'.Valid mangle visible :=
      ⟨hv.mangle_inj, hv.mangle_fresh,
       List.nodup_cons.mpr ⟨hnotmem, hv.keys_nodup⟩,
       fun e he => by
         rcases List.mem_cons.mp he with rfl | htail
         · rfl
         · exact hv.entries_eq e htail⟩
    have hlook' : tbl'.lookup key = some (mangle key) := by
      simp [tbl', MonoTable.lookup]
    exact ⟨hv', rfl, hlook', (hnames tbl' hv').1, (hnames tbl' hv').2⟩

-- [impl->req~behavioral-structural-compatibility~1]
/-- Demand-driven monomorphization request gated on a non-empty expanded array
shape `dims`: calls `MonoTable.request` ONLY when `0 < Shape.size dims`
(equivalently `0 ∉ dims`). When `0 ∈ dims`, no slots are emitted and no
monomorph is requested, preserving satisfiability of models with `arr[0] : Word<0>`
and terminating conditional recursion such as `child[if N > 0 then 2 else 0] : Tree<N - 1>`. -/
def MonoTable.requestIfNonEmpty {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (dims : Shape) (key : SpecKey Name ArgKey) : MonoTable Name ArgKey × Option Name :=
  if 0 < Shape.size dims then
    let res := tbl.request mangle key
    (res.1, some res.2)
  else
    (tbl, none)

/-- Top-level alias for shape-gated demand-driven monomorphization request. -/
def expandIndexedRequest {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (dims : Shape) (key : SpecKey Name ArgKey) : MonoTable Name ArgKey × Option Name :=
  tbl.requestIfNonEmpty mangle dims key

-- [proof->req~behavioral-structural-compatibility~1]
/-- Zero-length array non-instantiation: whenever `0 ∈ dims` (so `Shape.size dims = 0`),
`MonoTable.requestIfNonEmpty` leaves the monomorphization table completely
unchanged and returns `none` without emitting any monomorph. -/
theorem zero_dim_no_request {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    {dims : Shape} (h0 : 0 ∈ dims) (key : SpecKey Name ArgKey) :
    tbl.requestIfNonEmpty mangle dims key = (tbl, none) := by
  have hsize : Shape.size dims = 0 := (Shape.size_eq_zero_iff dims).mpr h0
  simp [MonoTable.requestIfNonEmpty, hsize]

theorem expandIndexedRequest_zero_dim {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    {dims : Shape} (h0 : 0 ∈ dims) (key : SpecKey Name ArgKey) :
    expandIndexedRequest mangle tbl dims key = (tbl, none) :=
  zero_dim_no_request mangle tbl h0 key

/-- Non-empty shape branch: when `0 ∉ dims` (`0 < Shape.size dims`),
`MonoTable.requestIfNonEmpty` delegates directly to `MonoTable.request`. -/
theorem MonoTable.requestIfNonEmpty_pos {Name ArgKey : Type} [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    {dims : Shape} (hpos : 0 ∉ dims) (key : SpecKey Name ArgKey) :
    tbl.requestIfNonEmpty mangle dims key =
      ((tbl.request mangle key).1, some (tbl.request mangle key).2) := by
  have hlt : 0 < Shape.size dims := (Shape.size_pos_iff dims).mpr hpos
  simp [MonoTable.requestIfNonEmpty, hlt]

/-- Shape-gated monomorphization preserves `MonoTable.Valid` unconditionally:
zero-sized shapes leave `tbl` unchanged (emitting no unreferenced monomorph),
while positive-sized shapes allocate or reuse `mangle key` hygienically. -/
theorem MonoTable.requestIfNonEmpty_valid {Name ArgKey : Type}
    [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (visible : Set Name)
    (tbl : MonoTable Name ArgKey) (hv : tbl.Valid mangle visible)
    (dims : Shape) (key : SpecKey Name ArgKey) :
    let res := tbl.requestIfNonEmpty mangle dims key
    res.1.Valid mangle visible ∧
    (0 ∈ dims → res = (tbl, none)) ∧
    (0 ∉ dims → res.2 = some (mangle key) ∧ res.1.lookup key = some (mangle key)) := by
  by_cases h0 : 0 ∈ dims
  · have heq := zero_dim_no_request mangle tbl h0 key
    refine ⟨by simpa [heq] using hv, fun _ => heq, fun hnot => absurd h0 hnot⟩
  · have hpos := MonoTable.requestIfNonEmpty_pos mangle tbl h0 key
    have hreq := MonoTable.request_valid mangle visible tbl hv key
    refine ⟨by simpa [hpos] using hreq.1, fun hmem => absurd hmem h0, fun _ => ?_⟩
    exact ⟨by simp [hpos, hreq.2.1], by simpa [hpos] using hreq.2.2.1⟩

/-- Conditional recursion termination boundary: for a gated recursive field
`child[if N > 0 then stepDims else [0]] : Tree<N - 1>`, when `N = 0` the shape
contains `0`, so `requestIfNonEmpty` emits no request for `Tree<N - 1>` and
terminates with `tbl` unchanged. -/
theorem zero_dim_conditional_recursion_stops {Name ArgKey : Type}
    [DecidableEq Name] [DecidableEq ArgKey]
    (mangle : SpecKey Name ArgKey → Name) (tbl : MonoTable Name ArgKey)
    (stepDims : Shape) (key : SpecKey Name ArgKey) :
    tbl.requestIfNonEmpty mangle (if (0 : Nat) > 0 then stepDims else [0]) key = (tbl, none) :=
  zero_dim_no_request mangle tbl (by simp) key

-- [impl->req~behavioral-structural-compatibility~1]
/-- Compile-time constant index expression inside a specialization argument
(e.g. `1 + 1` in `n[1 + 1]` or `1 - 2` in `n[1 - 2]`), evaluated over signed
`Int` so subtraction never saturates to `0`. -/
inductive ConstIdxExpr where
  | lit (z : Int)
  | neg (a : ConstIdxExpr)
  | add (a b : ConstIdxExpr)
  | sub (a b : ConstIdxExpr)
  | mul (a b : ConstIdxExpr)

/-- Structurally recursive Boolean equality on `ConstIdxExpr` (`noncomputable`
to avoid Lean's unsafe codegen recursion wrapper). -/
noncomputable def ConstIdxExpr.beq : ConstIdxExpr → ConstIdxExpr → Bool
  | .lit z, .lit w => z == w
  | .neg a₁, .neg a₂ => beq a₁ a₂
  | .add a₁ b₁, .add a₂ b₂ => beq a₁ a₂ && beq b₁ b₂
  | .sub a₁ b₁, .sub a₂ b₂ => beq a₁ a₂ && beq b₁ b₂
  | .mul a₁ b₁, .mul a₂ b₂ => beq a₁ a₂ && beq b₁ b₂
  | _, _ => false

theorem ConstIdxExpr.beq_iff : ∀ a b : ConstIdxExpr, a.beq b = true ↔ a = b
  | .lit z, .lit w => by simp [ConstIdxExpr.beq]
  | .neg a₁, .neg a₂ => by simp [ConstIdxExpr.beq, ConstIdxExpr.beq_iff a₁ a₂]
  | .add a₁ b₁, .add a₂ b₂ => by
    simp [ConstIdxExpr.beq, ConstIdxExpr.beq_iff a₁ a₂, ConstIdxExpr.beq_iff b₁ b₂]
  | .sub a₁ b₁, .sub a₂ b₂ => by
    simp [ConstIdxExpr.beq, ConstIdxExpr.beq_iff a₁ a₂, ConstIdxExpr.beq_iff b₁ b₂]
  | .mul a₁ b₁, .mul a₂ b₂ => by
    simp [ConstIdxExpr.beq, ConstIdxExpr.beq_iff a₁ a₂, ConstIdxExpr.beq_iff b₁ b₂]
  | .lit _, .neg _ | .lit _, .add _ _ | .lit _, .sub _ _ | .lit _, .mul _ _
  | .neg _, .lit _ | .neg _, .add _ _ | .neg _, .sub _ _ | .neg _, .mul _ _
  | .add _ _, .lit _ | .add _ _, .neg _ | .add _ _, .sub _ _ | .add _ _, .mul _ _
  | .sub _ _, .lit _ | .sub _ _, .neg _ | .sub _ _, .add _ _ | .sub _ _, .mul _ _
  | .mul _ _, .lit _ | .mul _ _, .neg _ | .mul _ _, .add _ _ | .mul _ _, .sub _ _ => by
    simp [ConstIdxExpr.beq]

noncomputable instance instDecidableEqConstIdxExpr : DecidableEq ConstIdxExpr := fun a b =>
  decidable_of_iff (a.beq b = true) (ConstIdxExpr.beq_iff a b)

/-- Evaluates a compile-time constant index expression to its canonical signed
`Int` (matching Clafer's signed compile-time index arithmetic without `Nat`
truncating subtraction). -/
noncomputable def ConstIdxExpr.eval : ConstIdxExpr → Int
  | .lit z => z
  | .neg a => -a.eval
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval

/-- Scope-qualified declaration reference `(scope, localName)`, distinguishing
identically named local types declared in different enclosing scopes
(e.g. `C1.Local` vs. `C2.Local`). -/
structure ScopedName (Name : Type) where
  scope : List Name
  localName : Name
  deriving DecidableEq

/-- Canonical specialization argument key for `MonoTable`:
- `intVal z`: evaluated constant integer argument;
- `typeRef q`: scope-qualified type reference `(scope, localName)`;
- `indexedRef base idxs`: scope-qualified indexed reference with evaluated
  canonical signed `Int` indices (`n[1+1]` and `n[2]` both canonicalize to
  `(n, [2])`, while `n[1-2]` evaluates to `(n, [-1])` and never aliases `n[0]`). -/
inductive CanonicalArgKey (Name : Type) where
  | intVal (z : Int)
  | typeRef (q : ScopedName Name)
  | indexedRef (base : ScopedName Name) (idxs : List Int)
  deriving DecidableEq

/-- Uncanonicalized specialization argument containing unevaluated constant
index expressions (`n[1 + 1]`). -/
inductive RawArg (Name : Type) where
  | intVal (z : Int)
  | typeRef (q : ScopedName Name)
  | indexedExpr (base : ScopedName Name) (idxExprs : List ConstIdxExpr)

noncomputable instance instDecidableEqRawArg {Name : Type} [DecidableEq Name] :
    DecidableEq (RawArg Name) := fun a b =>
  match a, b with
  | .intVal z₁, .intVal z₂ =>
    match inferInstanceAs (Decidable (z₁ = z₂)) with
    | isTrue h => isTrue (congrArg RawArg.intVal h)
    | isFalse h => isFalse (fun heq => h (RawArg.intVal.inj heq))
  | .typeRef q₁, .typeRef q₂ =>
    match inferInstanceAs (Decidable (q₁ = q₂)) with
    | isTrue h => isTrue (congrArg RawArg.typeRef h)
    | isFalse h => isFalse (fun heq => h (RawArg.typeRef.inj heq))
  | .indexedExpr b₁ e₁, .indexedExpr b₂ e₂ =>
    match inferInstanceAs (Decidable (b₁ = b₂)), inferInstanceAs (Decidable (e₁ = e₂)) with
    | isTrue hb, isTrue he => isTrue (congrArg₂ RawArg.indexedExpr hb he)
    | isFalse hb, _ => isFalse (fun heq => hb (RawArg.indexedExpr.inj heq).1)
    | _, isFalse he => isFalse (fun heq => he (RawArg.indexedExpr.inj heq).2)
  | .intVal _, .typeRef _ | .intVal _, .indexedExpr _ _
  | .typeRef _, .intVal _ | .typeRef _, .indexedExpr _ _
  | .indexedExpr _ _, .intVal _ | .indexedExpr _ _, .typeRef _ =>
    isFalse (fun h => by cases h)

/-- Canonicalize a raw specialization argument by evaluating constant index
expressions while retaining full scope qualification. -/
noncomputable def RawArg.canonicalize {Name : Type} : RawArg Name → CanonicalArgKey Name
  | .intVal z => .intVal z
  | .typeRef q => .typeRef q
  | .indexedExpr base exprs => .indexedRef base (exprs.map ConstIdxExpr.eval)

/-- Build a canonical `SpecKey` from a template name and raw specialization arguments. -/
noncomputable def RawArg.toSpecKey {Name : Type} (tmpl : Name) (args : List (RawArg Name)) :
    SpecKey Name (CanonicalArgKey Name) :=
  ⟨tmpl, args.map RawArg.canonicalize⟩

-- [proof->req~behavioral-structural-compatibility~1]
/-- Scoped type-argument hygiene: distinct enclosing scopes `s₁ ≠ s₂` with the
same local type name `localName` produce strictly distinct `CanonicalArgKey`
specialization keys (`C1.Local` vs. `C2.Local`). Requesting both in a valid
`MonoTable` (where `k₂` is initially absent) allocates two distinct monomorphs
and preserves both entries, avoiding the unsound aliasing that occurs when
unqualified local names collapse to a single key. -/
theorem scoped_type_arg_distinct_keys {Name : Type} [DecidableEq Name]
    (mangle : SpecKey Name (CanonicalArgKey Name) → Name) (visible : Set Name)
    (tbl : MonoTable Name (CanonicalArgKey Name)) (hv : tbl.Valid mangle visible)
    (tmpl localName : Name) {s₁ s₂ : List Name} (hne : s₁ ≠ s₂)
    (habs : tbl.lookup ⟨tmpl, [.typeRef ⟨s₂, localName⟩]⟩ = none) :
    let k₁ : SpecKey Name (CanonicalArgKey Name) := ⟨tmpl, [.typeRef ⟨s₁, localName⟩]⟩
    let k₂ : SpecKey Name (CanonicalArgKey Name) := ⟨tmpl, [.typeRef ⟨s₂, localName⟩]⟩
    let r₁ := tbl.request mangle k₁
    let r₂ := r₁.1.request mangle k₂
    k₁ ≠ k₂ ∧
    r₁.1.lookup k₂ = none ∧
    r₁.2 ≠ r₂.2 ∧
    r₂.1.Valid mangle visible ∧
    r₂.1.lookup k₁ = some (mangle k₁) ∧
    r₂.1.lookup k₂ = some (mangle k₂) := by
  intro k₁ k₂ r₁ r₂
  have hkne : k₁ ≠ k₂ := by
    intro heq
    have hargs : ([CanonicalArgKey.typeRef ⟨s₁, localName⟩] : List (CanonicalArgKey Name)) =
        [.typeRef ⟨s₂, localName⟩] := congrArg SpecKey.argKeys heq
    have hq : (ScopedName.mk s₁ localName) = ⟨s₂, localName⟩ :=
      CanonicalArgKey.typeRef.inj (List.cons.inj hargs).1
    exact hne (congrArg ScopedName.scope hq)
  have hreq1 := MonoTable.request_valid mangle visible tbl hv k₁
  have hreq2 := MonoTable.request_valid mangle visible r₁.1 hreq1.1 k₂
  have hlook2_none : r₁.1.lookup k₂ = none := by
    dsimp only [r₁, MonoTable.request]
    cases h1 : tbl.lookup k₁ with
    | some _ => exact habs
    | none =>
      have hbeq : (k₁ == k₂) = false := beq_eq_false_iff_ne.mpr hkne
      simpa [MonoTable.lookup, hbeq] using habs
  have hnm_ne : r₁.2 ≠ r₂.2 := by
    rw [hreq1.2.1, hreq2.2.1]
    intro heq
    exact hkne (hv.mangle_inj heq)
  have hpres1 : r₂.1.lookup k₁ = some (mangle k₁) :=
    MonoTable.request_preserves_lookup mangle r₁.1 k₂ k₁ hreq1.2.2.1
  exact ⟨hkne, hlook2_none, hnm_ne, hreq2.1, hpres1, hreq2.2.2.1⟩

/-- Canonicalized constant-index `ArgKey` deduplication: whenever two raw
indexed arguments refer to the same base and their constant index expressions
evaluate to the same canonical signed `Int` coordinates (e.g. `n[1+1]` and
`n[2]`), their canonical `SpecKey`s coincide, so requesting the second after
the first hits the `MonoTable` cache without duplicating monomorphs. -/
theorem canonical_indexed_arg_key_dedup {Name : Type} [DecidableEq Name]
    (mangle : SpecKey Name (CanonicalArgKey Name) → Name) (visible : Set Name)
    (tbl : MonoTable Name (CanonicalArgKey Name)) (hv : tbl.Valid mangle visible)
    (tmpl : Name) (base : ScopedName Name) (e₁ e₂ : List ConstIdxExpr)
    (heval : e₁.map ConstIdxExpr.eval = e₂.map ConstIdxExpr.eval) :
    let k₁ := RawArg.toSpecKey tmpl [.indexedExpr base e₁]
    let k₂ := RawArg.toSpecKey tmpl [.indexedExpr base e₂]
    let r₁ := tbl.request mangle k₁
    let r₂ := r₁.1.request mangle k₂
    k₁ = k₂ ∧
    r₂ = (r₁.1, r₁.2) ∧
    r₂.1.entries = r₁.1.entries ∧
    r₂.1.Valid mangle visible := by
  intro k₁ k₂ r₁ r₂
  have hkeq : k₁ = k₂ := by
    simp [k₁, k₂, RawArg.toSpecKey, RawArg.canonicalize, heval]
  have hreq1 := MonoTable.request_valid mangle visible tbl hv k₁
  have hlook : r₁.1.lookup k₂ = some r₁.2 := by
    rw [← hkeq, hreq1.2.1]
    exact hreq1.2.2.1
  have hhit : r₂ = (r₁.1, r₁.2) := MonoTable.request_hit mangle r₁.1 k₂ hlook
  exact ⟨hkeq, hhit, by simp [hhit], by simpa [hhit] using hreq1.1⟩

-- [proof->req~behavioral-structural-compatibility~1]
/-- Signed subtraction non-saturation: `1 - 2` evaluates to `-1` (never
truncating to `0` as under `Nat` subtraction), so `n[1 - 2]` and `n[0]` produce
strictly distinct canonical specialization keys. -/
theorem constIdxExpr_sub_no_nat_saturation {Name : Type} (tmpl : Name) (base : ScopedName Name) :
    (ConstIdxExpr.sub (.lit 1) (.lit 2)).eval = (-1 : Int) ∧
    (ConstIdxExpr.sub (.lit 1) (.lit 2)).eval ≠ (ConstIdxExpr.lit 0).eval ∧
    RawArg.toSpecKey tmpl [.indexedExpr base [.sub (.lit 1) (.lit 2)]] ≠
      RawArg.toSpecKey tmpl [.indexedExpr base [.lit 0]] := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hargs := congrArg SpecKey.argKeys h
  have harg := (List.cons.inj hargs).1
  have hidxs := (CanonicalArgKey.indexedRef.inj harg).2
  have hhd := (List.cons.inj hidxs).1
  simp [ConstIdxExpr.eval] at hhd

/-! ## 6. Temporal preservation: `EverLive`, `WithinScope`, and per-slot modifiers -/

-- [impl->req~behavioral-structural-compatibility~1]
/-- Subtype-disjointness of expanded slot declarations `slots : Fin n → Fin k`:
no declaration `c` inherits from two distinct expanded slots. -/
def DisjointSubtypes {k n : Nat} (m : EffectiveCore k) (slots : Fin n → Fin k) : Prop :=
  ∀ i j, i ≠ j → ∀ c, ¬ (m.Ancestor c (slots i) ∧ m.Ancestor c (slots j))

/-- Leaf-slot specialization: `slots` are distinct concrete leaf declarations
with no proper subtypes. -/
def SlotLeaf {k n : Nat} (m : EffectiveCore k) (slots : Fin n → Fin k) : Prop :=
  Function.Injective slots ∧ ∀ i c, m.Ancestor c (slots i) → c = slots i

-- [proof->req~behavioral-structural-compatibility~1]
theorem SlotLeaf.disjointSubtypes {k n : Nat} {m : EffectiveCore k} {slots : Fin n → Fin k}
    (h : SlotLeaf m slots) : DisjointSubtypes m slots := by
  intro i j hij c ⟨hci, hcj⟩
  exact hij (h.1 ((h.2 i c hci).symm.trans (h.2 j c hcj)))

theorem disjointSubtypes_head_pairwiseDisjoint {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) (t : Nat) :
    PairwiseDisjoint (fun i => (τ.raw m t).head (slots i)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hdisj i j hij (τ.identities.directType x) ⟨hxi.2, hxj.2⟩

theorem disjointSubtypes_heads_pairwiseDisjoint {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m.toEffectiveCore slots) (t : Nat) (p : U) :
    PairwiseDisjoint (fun i => ReferenceObservation.heads (Structural.current m τ t) (slots i) p) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hdisj i j hij (τ.identities.directType x) ⟨hxi.2.1, hxj.2.1⟩

theorem disjointSubtypes_everLive_pairwiseDisjoint {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) :
    PairwiseDisjoint (fun i => TraceSystem.EverLive m τ (slots i)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hdisj i j hij (τ.identities.directType x) ⟨hxi.2, hxj.2⟩

theorem disjointSubtypes_everLiveUnder_pairwiseDisjoint {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) (p : U) :
    PairwiseDisjoint (fun i => CapacityBounds.EverLiveUnder m τ (slots i) p) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hdisj i j hij (τ.identities.directType x) ⟨hxi.1.2, hxj.1.2⟩

-- [impl->req~behavioral-structural-compatibility~1]
/-- Whole-slice live extent at step `t` via `balancedUnion`. -/
def sliceLive {k n : Nat} {U : Type u} (m : EffectiveCore k) (τ : Trace (Fin k) U)
    (slots : Fin n → Fin k) (lo hi : Nat) (t : Nat) : Set U :=
  balancedUnion (slice (fun i => (τ.raw m t).head (slots i)) lo hi)

/-- Per-parent slice head extent at step `t` via `balancedUnion`. -/
def sliceHeads {k n : Nat} {U : Type u} (m : Structural.Core k) (τ : Trace (Fin k) U)
    (slots : Fin n → Fin k) (lo hi : Nat) (p : U) (t : Nat) : Set U :=
  balancedUnion (slice (fun i => ReferenceObservation.heads (Structural.current m τ t) (slots i) p) lo hi)

/-- Per-parent slice target image at step `t` via `balancedUnion`. -/
def sliceTargets {k n : Nat} {U : Type u} (m : Structural.Core k) (τ : Trace (Fin k) U)
    (slots : Fin n → Fin k) (lo hi : Nat) (p : U) (t : Nat) : Set U :=
  balancedUnion (slice (fun i => ReferenceObservation.targets (Structural.current m τ t) (slots i) p) lo hi)

/-- Per-head slice dereference image at step `t`: targets reached from `x`
through any slot in `lo..hi`. -/
def sliceDeref {k n : Nat} {U : Type u} (m : Structural.Core k) (τ : Trace (Fin k) U)
    (slots : Fin n → Fin k) (lo hi : Nat) (x : U) (t : Nat) : Set U :=
  {y | ∃ i ∈ sliceFinset n lo hi, (Structural.current m τ t).deref (slots i) x y}

-- [proof->req~behavioral-structural-compatibility~1]
/-- Trace-wide `EverLive` of an indexed slice decomposes exactly into the
`balancedUnion` (and indexed union) of per-slot `EverLive` sets. -/
theorem everLive_slice_eq_balancedUnion {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k) (lo hi : Nat) :
    {x | ∃ t, x ∈ sliceLive m τ slots lo hi t} =
      balancedUnion (slice (fun i => TraceSystem.EverLive m τ (slots i)) lo hi) := by
  ext x
  simp only [Set.mem_ofPred_eq, sliceLive, balancedUnion_slice_eq_iUnion, Set.mem_iUnion,
    Trace.raw, TraceSystem.EverLive]
  constructor
  · rintro ⟨t, i, hi_mem, hxt, hanc⟩
    exact ⟨i, hi_mem, ⟨t, hxt⟩, hanc⟩
  · rintro ⟨i, hi_mem, ⟨t, hxt⟩, hanc⟩
    exact ⟨t, i, hi_mem, hxt, hanc⟩

theorem everLive_slice_eq_iUnion {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k) (lo hi : Nat) :
    {x | ∃ t, x ∈ sliceLive m τ slots lo hi t} =
      ⋃ i ∈ sliceFinset n lo hi, TraceSystem.EverLive m τ (slots i) := by
  rw [everLive_slice_eq_balancedUnion, balancedUnion_slice_eq_iUnion]

/-- Per-parent `EverLiveUnder` of an indexed slice decomposes into the
`balancedUnion` of per-slot `EverLiveUnder` sets. -/
theorem everLiveUnder_slice_eq_balancedUnion {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    (slots : Fin n → Fin k) (hpar : ∀ i, m.family.parent (slots i) ≠ none)
    (lo hi : Nat) (p : U) :
    {x | ∃ t, x ∈ sliceHeads m τ slots lo hi p t} =
      balancedUnion (slice (fun i => CapacityBounds.EverLiveUnder m.toEffectiveCore τ (slots i) p) lo hi) := by
  ext x
  simp only [Set.mem_ofPred_eq, sliceHeads, balancedUnion_slice_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨t, i, hi_mem, hx⟩
    exact ⟨i, hi_mem, CapacityBounds.heads_subset_everLiveUnder m τ t (slots i) p hx⟩
  · rintro ⟨i, hi_mem, hx⟩
    rw [CapacityBounds.everLiveUnder_eq_iUnion_heads m τ hv (hpar i) p, Set.mem_iUnion] at hx
    obtain ⟨t, hxt⟩ := hx
    exact ⟨t, i, hi_mem, hxt⟩

/-- Exact additive T1 `EverLive` cardinality decomposition across pairwise-disjoint
expanded slots. -/
theorem everLive_slice_encard_eq_sum {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) (lo hi : Nat) :
    ({x | ∃ t, x ∈ sliceLive m τ slots lo hi t}).encard =
      ∑ i ∈ sliceFinset n lo hi, (TraceSystem.EverLive m τ (slots i)).encard := by
  rw [everLive_slice_eq_balancedUnion,
    encard_balancedUnion_slice _ (disjointSubtypes_everLive_pairwiseDisjoint m τ slots hdisj)]

/-- T1 `WithinScope` decomposes additively across pairwise-disjoint expanded slots. -/
theorem withinScope_slice_bound {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hs : TraceSystem.WithinScope m τ scopes) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) (lo hi : Nat) (cap : Fin n → Nat)
    (hcap : ∀ i ∈ sliceFinset n lo hi, scopes (slots i) = some (cap i)) :
    ({x | ∃ t, x ∈ sliceLive m τ slots lo hi t}).encard ≤
      ∑ i ∈ sliceFinset n lo hi, (cap i : ENat) := by
  rw [everLive_slice_encard_eq_sum m τ slots hdisj lo hi]
  exact Finset.sum_le_sum fun i hi => hs (slots i) (cap i) (hcap i hi)

/-- Uniform per-slot T1 scope `s` on a full `n`-element array bounds the whole-array
`EverLive` extent by `n * s`. -/
theorem withinScope_array_uniform_bound {k n : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hs : TraceSystem.WithinScope m τ scopes) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m slots) (s : Nat)
    (hcap : ∀ i : Fin n, scopes (slots i) = some s) :
    (⋃ i : Fin n, TraceSystem.EverLive m τ (slots i)).encard ≤ ((n * s : Nat) : ENat) := by
  cases n with
  | zero =>
    simp
  | succ m' =>
    have hfull : sliceFinset (m' + 1) 0 m' = Finset.univ := by
      ext i
      simp only [sliceFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp i.isLt⟩
    have hle := withinScope_slice_bound m τ scopes hs slots hdisj 0 m' (fun _ => s)
      (fun i _ => hcap i)
    rw [everLive_slice_eq_iUnion, hfull] at hle
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul] using hle

/-- Per-slot `final` head stability implies whole-slice head stability across
every uninterrupted parent lifetime. -/
theorem slice_finalHeads_stable {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (hfin : ∀ i ∈ sliceFinset n lo hi, Modifiers.FinalHeads m τ (slots i)) :
    ∀ p, Modifiers.Stable (fun t => p ∈ τ.live t) (sliceHeads m τ slots lo hi p) := by
  intro p
  rw [Modifiers.stable_iff_adjacent]
  intro t hpt hpt'
  ext x
  simp only [sliceHeads, balancedUnion_slice_eq_iUnion, Set.mem_iUnion]
  refine exists_congr fun i => exists_congr fun hi_mem => ?_
  have heq := (Modifiers.stable_iff_adjacent _ _).mp (hfin i hi_mem p) t hpt hpt'
  rw [heq]

/-- Per-slot `finaltarget` stability implies whole-slice target-image stability
across every uninterrupted parent lifetime. -/
theorem slice_finalTarget_stable {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (hft : ∀ i ∈ sliceFinset n lo hi, Modifiers.FinalTarget m τ (slots i)) :
    ∀ p, Modifiers.Stable (fun t => p ∈ τ.live t) (sliceTargets m τ slots lo hi p) := by
  intro p
  rw [Modifiers.stable_iff_adjacent]
  intro t hpt hpt'
  ext y
  simp only [sliceTargets, balancedUnion_slice_eq_iUnion, Set.mem_iUnion]
  refine exists_congr fun i => exists_congr fun hi_mem => ?_
  have heq := (Modifiers.stable_iff_adjacent _ _).mp (hft i hi_mem p) t hpt hpt'
  rw [heq]

/-- Per-slot `final` propagation preserves BOTH slice-level head stability and
slice-level target-image stability. -/
theorem slice_final_preserves_heads_and_targets {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (hfin : ∀ i ∈ sliceFinset n lo hi, Modifiers.Final m τ (slots i)) :
    (∀ p, Modifiers.Stable (fun t => p ∈ τ.live t) (sliceHeads m τ slots lo hi p)) ∧
    (∀ p, Modifiers.Stable (fun t => p ∈ τ.live t) (sliceTargets m τ slots lo hi p)) :=
  ⟨slice_finalHeads_stable m τ slots lo hi (fun i hi => (hfin i hi).1),
   slice_finalTarget_stable m τ slots lo hi
     (fun i hi => Modifiers.final_implies_finalTarget m τ (slots i) (hfin i hi))⟩

theorem sliceDeref_eq_balancedUnion {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (x : U) (t : Nat) :
    sliceDeref m τ slots lo hi x t =
      balancedUnion (slice (fun i => {y | (Structural.current m τ t).deref (slots i) x y}) lo hi) := by
  ext y
  simp [sliceDeref, balancedUnion_slice_eq_iUnion]

-- [proof->req~behavioral-structural-compatibility~1]
/-- Empty-slice `.dref` law: dereferencing through an empty slice (`hi < lo` or
`n = 0`) yields the typed empty target set `∅` (agreeing with `balancedUnion []`),
rather than lowering to untyped `noclafer` or failing typechecking. -/
theorem empty_slice_dref_eq_empty {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (hempty : hi < lo ∨ n = 0) (x : U) (t : Nat) :
    sliceDeref m τ slots lo hi x t = ∅ := by
  rw [sliceDeref_eq_balancedUnion]
  rcases hempty with hgt | rfl
  · rw [slice_empty_of_gt _ hgt, balancedUnion_nil]
  · rw [slice_zero_dim _ lo hi, balancedUnion_nil]

/-- Under `DisjointSubtypes`, the slice-level dereference of a head `x` owned by
slot `i ∈ sliceFinset n lo hi` collapses to slot `i`'s own dereference view. -/
theorem sliceDeref_eq_slot {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m.toEffectiveCore slots)
    (lo hi : Nat) {i : Fin n} (hi_mem : i ∈ sliceFinset n lo hi)
    {x : U} (hx : m.toEffectiveCore.Ancestor (τ.identities.directType x) (slots i))
    (t : Nat) :
    sliceDeref m τ slots lo hi x t = {y | (Structural.current m τ t).deref (slots i) x y} := by
  ext y
  constructor
  · rintro ⟨j, _, hderef⟩
    have hj : m.toEffectiveCore.Ancestor (τ.identities.directType x) (slots j) :=
      hderef.choose_spec.2.1.2
    have hji : j = i := by
      by_contra hne
      exact hdisj j i hne (τ.identities.directType x) ⟨hj, hx⟩
    subst hji
    exact hderef
  · intro hderef
    exact ⟨i, hi_mem, hderef⟩

theorem sliceDeref_eq_balancedUnion_view {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    (slots : Fin n → Fin k) (lo hi : Nat) (x : U) (t : Nat) :
    sliceDeref m τ slots lo hi x t =
      balancedUnion (slice (fun i => (Modifiers.View.reference (slots i)).value m τ x t) lo hi) := by
  rw [sliceDeref_eq_balancedUnion]
  congr 1
  simp only [slice]
  refine List.map_congr_left fun i _ => ?_
  exact (Modifiers.reference_value m τ hv (slots i) x t).symm

theorem sliceDeref_subsingleton {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    (slots : Fin n → Fin k) (lo hi : Nat) (x : U) (t : Nat) :
    (sliceDeref m τ slots lo hi x t).Subsingleton := by
  rintro y ⟨i, _, hy⟩ z ⟨j, _, hz⟩
  exact hv.refined_reference_agrees hy hz

/-- Per-slot `finalref` propagation preserves genuine slice-level dereference
stability (`sliceDeref`) for every head `x` owned by a slot `i ∈ sliceFinset n lo hi`
under `DisjointSubtypes`. -/
theorem slice_finalRef_stable {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (hdisj : DisjointSubtypes m.toEffectiveCore slots)
    (lo hi : Nat) (hfr : ∀ i ∈ sliceFinset n lo hi, Modifiers.FinalRef m τ (slots i))
    {i : Fin n} (hi_mem : i ∈ sliceFinset n lo hi)
    {x : U} (hx : m.toEffectiveCore.Ancestor (τ.identities.directType x) (slots i)) :
    Modifiers.Stable (fun t => x ∈ τ.live t) (sliceDeref m τ slots lo hi x) := by
  have heq : sliceDeref m τ slots lo hi x =
      fun t => {y | (Structural.current m τ t).deref (slots i) x y} :=
    funext (sliceDeref_eq_slot m τ slots hdisj lo hi hi_mem hx)
  rw [heq]
  exact hfr i hi_mem x hx

/-- Under `Structural.Valid`, per-slot `finalref` preserves stability of the
`Modifiers.View.reference` balanced-union view and single-valuedness of
`sliceDeref`. -/
theorem slice_finalRef_view_stable {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    (slots : Fin n → Fin k) (hdisj : DisjointSubtypes m.toEffectiveCore slots)
    (lo hi : Nat) (hfr : ∀ i ∈ sliceFinset n lo hi, Modifiers.FinalRef m τ (slots i))
    {i : Fin n} (hi_mem : i ∈ sliceFinset n lo hi)
    {x : U} (hx : m.toEffectiveCore.Ancestor (τ.identities.directType x) (slots i)) :
    Modifiers.Stable (fun t => x ∈ τ.live t)
      (fun t => balancedUnion (slice (fun j => (Modifiers.View.reference (slots j)).value m τ x t) lo hi)) ∧
    (∀ t, (sliceDeref m τ slots lo hi x t).Subsingleton) := by
  have hview : (fun t => balancedUnion (slice (fun j => (Modifiers.View.reference (slots j)).value m τ x t) lo hi)) =
      sliceDeref m τ slots lo hi x :=
    funext fun t => (sliceDeref_eq_balancedUnion_view m τ hv slots lo hi x t).symm
  rw [hview]
  exact ⟨slice_finalRef_stable m τ slots hdisj lo hi hfr hi_mem hx,
    sliceDeref_subsingleton m τ hv slots lo hi x⟩

/-- Per-slot `initial` propagation guarantees at every parent birth `τ.Starts t p`
that every slice slot is inhabited (hence a nonempty slice is inhabited, and
under `DisjointSubtypes` its head cardinality is at least the slice length). -/
theorem slice_initial_at_birth {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (slots : Fin n → Fin k)
    (lo hi : Nat) (c : Fin k)
    (hpar : ∀ i ∈ sliceFinset n lo hi, m.family.parent (slots i) = some c)
    (hinit : ∀ i ∈ sliceFinset n lo hi, Modifiers.Initial m τ (slots i))
    {t : Nat} {p : U} (hp : p ∈ (τ.raw m.toEffectiveCore t).head c) (hbirth : τ.Starts t p) :
    (∀ i ∈ sliceFinset n lo hi,
      (ReferenceObservation.heads (Structural.current m τ t) (slots i) p).Nonempty) ∧
    ((sliceFinset n lo hi).Nonempty → (sliceHeads m τ slots lo hi p t).Nonempty) ∧
    (DisjointSubtypes m.toEffectiveCore slots →
      ((sliceFinset n lo hi).card : ENat) ≤ (sliceHeads m τ slots lo hi p t).encard) := by
  have hall : ∀ i ∈ sliceFinset n lo hi,
      (ReferenceObservation.heads (Structural.current m τ t) (slots i) p).Nonempty := by
    intro i hi
    exact hinit i hi t p ⟨c, hpar i hi, hp⟩ hbirth
  refine ⟨hall, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := hall i hi
    refine ⟨x, ?_⟩
    rw [sliceHeads, balancedUnion_slice_eq_iUnion, Set.mem_iUnion]
    exact ⟨i, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩
  · intro hdisj
    rw [sliceHeads,
      encard_balancedUnion_slice _ (disjointSubtypes_heads_pairwiseDisjoint m τ slots hdisj t p)]
    calc ((sliceFinset n lo hi).card : ENat)
        = ∑ _i ∈ sliceFinset n lo hi, (1 : ENat) := by simp
      _ ≤ ∑ i ∈ sliceFinset n lo hi,
            (ReferenceObservation.heads (Structural.current m τ t) (slots i) p).encard := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨x, hx⟩ := hall i hi
          calc (1 : ENat) = ({x} : Set U).encard := by simp
            _ ≤ (ReferenceObservation.heads (Structural.current m τ t) (slots i) p).encard :=
              Set.encard_le_encard (Set.singleton_subset_iff.mpr hx)

/-- Per-slot `final` under a `StaticFinalChain` parent collapses the slice's
trace-wide `EverLiveUnder` to its `t = 0` slice heads. -/
theorem slice_final_staticParent_everLiveUnder_eq_zero {k n : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    (slots : Fin n → Fin k) (lo hi : Nat) (c : Fin k)
    (hpar : ∀ i, m.family.parent (slots i) = some c)
    (hfin : ∀ i ∈ sliceFinset n lo hi, Modifiers.Effective m.family declared (slots i) .final)
    (hchain : StaticFinalChain m declared c) (p : U) :
    {x | ∃ t, x ∈ sliceHeads m τ slots lo hi p t} = sliceHeads m τ slots lo hi p 0 := by
  rw [everLiveUnder_slice_eq_balancedUnion m τ hv slots
      (fun i => by rw [hpar i]; exact Option.some_ne_none _)]
  ext x
  simp only [sliceHeads, balancedUnion_slice_eq_iUnion, Set.mem_iUnion]
  refine exists_congr fun i => exists_congr fun hi_mem => ?_
  rw [CapacityBounds.final_staticParent_everLiveUnder_eq_heads_zero m τ declared hv hmod
      (hpar i) (hfin i hi_mem) hchain p]

end Clafer.Behavioral.IndexedSequence
