module

public import Clafer.Behavioral.IndexedSequence
public import Clafer.Behavioral.AbstractMultiplicity
public import Mathlib.Tactic.FinCases

/-!
# Kernel-checked witnesses and counterexamples for indexed sequences and monomorphization

Exercises:
1. 2D (`[2, 3]`) row-major flattening, partial trailing dimensions, and 0-sized
   dimension collapse (`[2, 0, 3]`).
2. `balancedUnion`, empty slice collapse, and relational join distribution.
3. Pairwise-disjoint slice cardinality and `Aggregate.Fold.eval` vs. an
   explicit aliasing/collision counterexample where two indices share one slot.
4. Static `for i in lo..hi` inclusive unrolling (including empty `lo > hi`) and
   compile-time `staticIf` conditional unrolling.
5. Alpha-hygiene counterexamples:
   - upward `superScope` collision when checking only `ownNames` (`"x_0"` from `Base`),
   - reverse-order subtype monomorphization collision when `Base` allocates
     `"Inner_2"` after `Sub` has already allocated `"Inner_2"`, proving why
     `BidirectionalHygienicExpansion` (`ownNames ∪ superNames ∪ subNames`) is required,
   - demand-driven monomorphization memoization with genuinely injective
     length-prefixed manglers, scope-qualified type arguments (`C1.Local` vs.
     `C2.Local`), and canonicalized constant-index argument keys (`n[1+1] = n[2]`).
6. Full `AbstractMultiplicity.Valid` boundary witnesses:
   - per-monomorph independent multiplicity (`Word_8 1..2`, `Word_16 1..2`) vs.
     single shared abstract multiplicity (`Word 1..2`) separating in both directions (`2+2` and `2+0`),
   - zero-length array non-instantiation (`arr[0] : Word<0>`): satisfiable when
     gated by `MonoTable.requestIfNonEmpty`, whereas eagerly emitting an
     unreferenced `abstract Word_0 1..2` with 0 subtypes makes the model UNSAT
     (0 admissible traces across all carriers).
7. Full `WellFormed` / `Structural.Valid` / `Modifiers.Holds` temporal witness
   for additive `EverLive`/`WithinScope` decomposition, per-slot
   `initial`/`final`/`finalref` slice preservation, `StaticFinalChain.root`
   collapse, and empty-slice neutral aggregate (`sum = 0`, `product = 1`) and
   `.dref = ∅` laws.
-/

@[expose] public section
namespace Clafer.Behavioral.IndexedSequenceExamples

open Clafer.Behavioral
open Clafer.Behavioral.IndexedSequence
open Clafer.Behavioral.Aggregate
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.CapacityBounds
open Clafer.Behavioral.AbstractMultiplicity
open Clafer.Semantics
open DPGraph.Predicates

set_option synthInstance.maxSize 4096

/-! ## 1. Multi-dimensional shape, partial trailing dims, and 0-sized collapse -/

-- [utest->req~behavioral-structural-compatibility~1]
theorem grid2x3_witness :
    Shape.size [2, 3] = 6 ∧
    Nat.card {ix : List Nat // ValidIndex [2, 3] ix} = 6 ∧
    rowMajorIndex [2, 3] [1, 2] = 5 ∧
    ofRowMajorIndex [2, 3] 5 = [1, 2] ∧
    expandSlice [2, 3] [.single 1] = some [[1, 0], [1, 1], [1, 2]] ∧
    expandSlice [2, 3] [.single 2, .single 0] = none ∧
    expandSlice [2, 3] [.range 2 1, .wildcard] = some [] := by
  refine ⟨rfl, validIndex_card_eq_size [2, 3], rfl, rfl, rfl, rfl, rfl⟩

theorem zero_dim_collapse_witness :
    Shape.size [2, 0, 3] = 0 ∧
    (∀ ix, ¬ ValidIndex [2, 0, 3] ix) ∧
    expandSlice [2, 0, 3] [.wildcard, .wildcard, .wildcard] = some [] := by
  refine ⟨rfl, zero_dim_empty (by simp), rfl⟩

def grid2x3Slots : Fin (Shape.size [2, 3]) → Set Nat
  | k => {k.val + 1}

theorem grid2x3Slots_disjoint : PairwiseDisjoint grid2x3Slots := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [grid2x3Slots, Set.mem_singleton_iff] at hxi hxj
  exact hij (Fin.ext (by omega))

/-- Multi-dimensional bridge witness on `[2, 3]` with partial slice `[.single 1]`:
flattens `expandSlice [2, 3] [.single 1] = some [[1, 0], [1, 1], [1, 2]]` via
`rowMajorEquiv [2, 3]` into `Nodup` flat indices `[3, 4, 5]` and composes with
`balancedUnion_expandSlice_eq_iUnion`, `encard_balancedUnion_expandSlice`, and
`fold_balancedUnion_expandSlice_eq_foldSlots`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem grid2x3_multidim_bridge_witness :
    let h : expandSlice [2, 3] [.single 1] = some [[1, 0], [1, 1], [1, 2]] := rfl
    (expandSliceIndices h).Nodup ∧
    (expandSliceIndices h).map Fin.val = [3, 4, 5] ∧
    balancedUnion ((expandSliceIndices h).map grid2x3Slots) =
      ⋃ k ∈ expandSliceIndices h, grid2x3Slots k ∧
    (balancedUnion ((expandSliceIndices h).map grid2x3Slots)).encard = 3 ∧
    Fold.sum.eval (balancedUnion ((expandSliceIndices h).map grid2x3Slots)) (fun n => some (n : Int)) =
      foldSlots .sum ((expandSliceIndices h).map grid2x3Slots) (fun n => some (n : Int)) := by
  intro h
  refine ⟨expandSliceIndices_nodup h, rfl,
    balancedUnion_expandSlice_eq_iUnion h grid2x3Slots, ?_,
    fold_balancedUnion_expandSlice_eq_foldSlots h .sum grid2x3Slots grid2x3Slots_disjoint _⟩
  rw [encard_balancedUnion_expandSlice h grid2x3Slots grid2x3Slots_disjoint]
  have hlen : ((expandSliceIndices h).map (fun k => (grid2x3Slots k).encard)) = [1, 1, 1] := by
    simp [expandSliceIndices, rowMajorEquiv, grid2x3Slots]
  rw [hlen]
  simp only [List.sum_cons, List.sum_nil, add_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
  rfl

/-! ## 2. `balancedUnion`, empty slices, and relational join distribution -/

def slotSet4 : Fin 4 → Set Nat
  | ⟨0, _⟩ => {10}
  | ⟨1, _⟩ => {20}
  | ⟨2, _⟩ => {30}
  | ⟨3, _⟩ => {40}

theorem slotSet4_disjoint : PairwiseDisjoint slotSet4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [slotSet4]

def succRel (x y : Nat) : Prop := y = x + 1

-- [utest->req~behavioral-structural-compatibility~1]
theorem balanced_union_and_join_witness :
    balancedUnion (slice slotSet4 1 3) = {20, 30, 40} ∧
    balancedUnion (slice slotSet4 3 1) = ∅ ∧
    relImage succRel (balancedUnion (slice slotSet4 1 3)) =
      balancedUnion ((slice slotSet4 1 3).map (relImage succRel)) ∧
    relImage succRel (balancedUnion (slice slotSet4 1 3)) = {21, 31, 41} := by
  have hslice : balancedUnion (slice slotSet4 1 3) = {20, 30, 40} := by
    ext u
    rw [balancedUnion_slice_eq_iUnion]
    simp only [Set.mem_iUnion, sliceFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, hu⟩
      fin_cases i <;> simp_all [slotSet4]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨1, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨2, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨3, by decide⟩, by decide, rfl⟩
  have hjoin : relImage succRel {20, 30, 40} = {21, 31, 41} := by
    ext y
    simp only [relImage, succRel, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨20, Or.inl rfl, rfl⟩
      · exact ⟨30, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨40, Or.inr (Or.inr rfl), rfl⟩
  refine ⟨hslice, by simp, relImage_balancedUnion succRel _, hslice ▸ hjoin⟩

/-! ## 3. Cardinality and occurrence-fold preservation vs. aliasing counterexample -/

def valOfSlot (x : Nat) : Option Int :=
  if x = 10 then some 3 else if x = 20 then some 5 else if x = 30 then some 7 else some 11

-- [utest->req~behavioral-integer-aggregates~1]
theorem disjoint_slice_fold_witness :
    (balancedUnion (slice slotSet4 0 2)).ncard = 3 ∧
    Fold.sum.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot = some 15 ∧
    Fold.product.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot = some 105 ∧
    Fold.sum.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot =
      foldSlots .sum (slice slotSet4 0 2) valOfSlot ∧
    Fold.product.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot =
      foldSlots .product (slice slotSet4 0 2) valOfSlot := by
  have hfin : ∀ i : Fin 4, (slotSet4 i).Finite := by
    intro i; fin_cases i <;> exact Set.finite_singleton _
  have hcard : (balancedUnion (slice slotSet4 0 2)).ncard = 3 := by
    rw [ncard_balancedUnion_slice slotSet4 slotSet4_disjoint 0 2 (fun i _ => hfin i)]
    have hset : sliceFinset 4 0 2 = ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 4)) := by
      decide
    rw [hset]
    simp [slotSet4]
  have hsum : Fold.sum.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot = some 15 := by
    rw [sum_balancedUnion_slice slotSet4 slotSet4_disjoint 0 2 (fun i _ => hfin i) valOfSlot
        (fun i _ x hx => by fin_cases i <;> simp_all [slotSet4, valOfSlot])]
    have hset : sliceFinset 4 0 2 = ({0, 1, 2} : Finset (Fin 4)) := by decide
    rw [hset]
    have h0 : Fold.sum.eval (slotSet4 0) valOfSlot = some 3 := by
      change Fold.sum.eval {10} valOfSlot = some 3
      rw [Aggregate.fold_finite .sum (Set.finite_singleton 10) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    have h1 : Fold.sum.eval (slotSet4 1) valOfSlot = some 5 := by
      change Fold.sum.eval {20} valOfSlot = some 5
      rw [Aggregate.fold_finite .sum (Set.finite_singleton 20) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    have h2 : Fold.sum.eval (slotSet4 2) valOfSlot = some 7 := by
      change Fold.sum.eval {30} valOfSlot = some 7
      rw [Aggregate.fold_finite .sum (Set.finite_singleton 30) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    simp [h0, h1, h2]
  have hprod : Fold.product.eval (balancedUnion (slice slotSet4 0 2)) valOfSlot = some 105 := by
    rw [product_balancedUnion_slice slotSet4 slotSet4_disjoint 0 2 (fun i _ => hfin i) valOfSlot
        (fun i _ x hx => by fin_cases i <;> simp_all [slotSet4, valOfSlot])]
    have hset : sliceFinset 4 0 2 = ({0, 1, 2} : Finset (Fin 4)) := by decide
    rw [hset]
    have h0 : Fold.product.eval (slotSet4 0) valOfSlot = some 3 := by
      change Fold.product.eval {10} valOfSlot = some 3
      rw [Aggregate.fold_finite .product (Set.finite_singleton 10) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    have h1 : Fold.product.eval (slotSet4 1) valOfSlot = some 5 := by
      change Fold.product.eval {20} valOfSlot = some 5
      rw [Aggregate.fold_finite .product (Set.finite_singleton 20) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    have h2 : Fold.product.eval (slotSet4 2) valOfSlot = some 7 := by
      change Fold.product.eval {30} valOfSlot = some 7
      rw [Aggregate.fold_finite .product (Set.finite_singleton 30) valOfSlot (by simp [valOfSlot])]
      simp [valOfSlot]
    simp [h0, h1, h2]
  exact ⟨hcard, hsum, hprod,
    fold_balancedUnion_slice_eq_foldSlots .sum slotSet4 slotSet4_disjoint 0 2 valOfSlot,
    fold_balancedUnion_slice_eq_foldSlots .product slotSet4 slotSet4_disjoint 0 2 valOfSlot⟩

/-- Kernel-checked aliasing/collision counterexample: two slice indices aliased to
the same singleton slot `{10}` (value `3`) have deduplicated cardinality `1` and
`Fold.sum.eval = some 3`, whereas per-slot summation gives `2` and `some 6`
(strictly disagreeing whenever `v ≠ 0`). -/
-- [utest->req~behavioral-integer-aggregates~1]
theorem aliasing_counterexample :
    (balancedUnion [{10}, {10}]).encard = 1 ∧
    ({10} : Set Nat).encard + ({10} : Set Nat).encard = 2 ∧
    Fold.sum.eval (balancedUnion [{10}, {10}]) valOfSlot = some 3 ∧
    foldSlots .sum [{10}, {10}] valOfSlot = some 6 ∧
    Fold.sum.eval (balancedUnion [{10}, {10}]) valOfSlot ≠
      foldSlots .sum [{10}, {10}] valOfSlot := by
  have h := aliasing_discrepancy 10 valOfSlot (v := 3) (by simp [valOfSlot])
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2 (by decide)⟩

/-! ## 4. Static `for`-loop inclusive unrolling and `staticIf` conditional unrolling -/

-- [utest->req~behavioral-structural-compatibility~1]
theorem for_loop_unroll_witness :
    forRange 1 3 = [1, 2, 3] ∧
    forRange 3 1 = [] ∧
    unrollConj 1 3 (fun i => i < 4) ∧
    unrollConj 3 1 (fun _ => False) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [unrollConj_iff]; intro i hi; omega
  · rw [unrollConj_empty_of_gt (by decide)]; trivial

/-- Compile-time `staticIf` conditional unrolling witness: guarding an unrolled
loop body skips inactive iterations (`i = 1, 3`), while guarding a slice list
under `balancedUnion` collapses to `∅` when the compile-time condition is false. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem static_if_unroll_witness :
    unrollConj 0 3 (fun i => staticIf (i % 2 == 0) (i ≤ 2) True) ∧
    ¬ unrollConj 0 3 (fun i => i ≤ 2) ∧
    balancedUnion (staticIf true (slice slotSet4 0 1) []) = {10, 20} ∧
    balancedUnion (staticIf false (slice slotSet4 0 1) []) = ∅ := by
  have hslice01 : balancedUnion (slice slotSet4 0 1) = {10, 20} := by
    ext u
    rw [balancedUnion_slice_eq_iUnion]
    simp only [Set.mem_iUnion, sliceFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, hu⟩
      fin_cases i <;> simp_all [slotSet4]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨1, by decide⟩, by decide, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unrollConj_staticIf]
    intro i hi hmod
    have heven : i % 2 = 0 := beq_iff_eq.mp hmod
    omega
  · intro h
    rw [unrollConj_iff] at h
    have h3 := h 3 ⟨by decide, by decide⟩
    omega
  · rw [balancedUnion_staticIf_nil]
    simpa using hslice01
  · rw [balancedUnion_staticIf_nil]
    rfl

/-! ## 5. `superScope` name-collision counterexample & monomorphization memoization -/

inductive SampleDecl where
  | baseField
  | subOwn
  | arraySlot (idx : Nat)
  deriving DecidableEq

/-- Scope of `Sub : Base`: `"y"` is declared in `Sub` (`ownNames`), while `"x_0"`
is inherited from `Base` (`superNames`). -/
def subScopeEnv : ScopeEnv String SampleDecl where
  ownNames := {"y"}
  superNames := {"x_0"}
  resolve nm := if nm = "y" then some .subOwn else if nm = "x_0" then some .baseField else none
  resolve_some_iff nm := by
    by_cases hy : nm = "y"
    · subst hy; simp
    · by_cases hx : nm = "x_0"
      · subst hx; simp [hy]
      · simp [hy, hx]

def naiveExpanded : List (String × SampleDecl) :=
  [("x_0", .arraySlot 0), ("x_1", .arraySlot 1)]

def hygienicExpanded : List (String × SampleDecl) :=
  [("x__slot_0", .arraySlot 0), ("x__slot_1", .arraySlot 1)]

/-- Kernel-checked `superScope` collision counterexample:
naive expansion checks only immediate `ownNames` (missing inherited `"x_0"` from
`Base`), causing `"x_0"` to collide with and overwrite `Base.x_0`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem superScope_collision_merges_declarations :
    (∀ p ∈ naiveExpanded, p.1 ∉ subScopeEnv.ownNames) ∧
    ¬ HygienicExpansion subScopeEnv naiveExpanded ∧
    subScopeEnv.resolve "x_0" = some .baseField ∧
    extendScope subScopeEnv naiveExpanded "x_0" = some (.arraySlot 0) ∧
    extendScope subScopeEnv naiveExpanded "x_0" ≠ subScopeEnv.resolve "x_0" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [naiveExpanded, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [subScopeEnv]
  · intro hhyg
    exact hhyg.2 ("x_0", .arraySlot 0) (by simp [naiveExpanded]) (Or.inr (by simp [subScopeEnv]))
  · decide
  · decide
  · decide

/-- Hygienic expansion checking `ownNames ∪ superNames` preserves BOTH immediate
`"y"` and inherited `"x_0"` while resolving every fresh expanded slot distinctly. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem hygienic_superScope_preserves_all :
    HygienicExpansion subScopeEnv hygienicExpanded ∧
    extendScope subScopeEnv hygienicExpanded "x_0" = some .baseField ∧
    extendScope subScopeEnv hygienicExpanded "y" = some .subOwn ∧
    extendScope subScopeEnv hygienicExpanded "x__slot_0" = some (.arraySlot 0) ∧
    extendScope subScopeEnv hygienicExpanded "x__slot_1" = some (.arraySlot 1) := by
  have hhyg : HygienicExpansion subScopeEnv hygienicExpanded := by
    refine ⟨by decide, ?_⟩
    intro p hp
    simp only [hygienicExpanded, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [ScopeEnv.visibleNames, subScopeEnv]
  refine ⟨hhyg,
    hygienic_expansion_preserves_existing subScopeEnv hygienicExpanded hhyg (Or.inr (by simp [subScopeEnv])),
    hygienic_expansion_preserves_existing subScopeEnv hygienicExpanded hhyg (Or.inl (by simp [subScopeEnv])),
    hygienic_expansion_resolves_emitted subScopeEnv hygienicExpanded hhyg (by simp [hygienicExpanded]),
    hygienic_expansion_resolves_emitted subScopeEnv hygienicExpanded hhyg (by simp [hygienicExpanded])⟩

/-- Unary length-prefixed character encoding of a string (`n` copies of `'I'`,
delimiter `'_'`, then the string's characters). Prefix-free on all strings. -/
def encodeAtom (s : String) : List Char :=
  List.replicate s.toList.length 'I' ++ ('_' :: s.toList)

private theorem replicate_delim_inj {c d : Char} (hcd : c ≠ d) :
    ∀ {n₁ n₂ : Nat} {t₁ t₂ : List Char},
      List.replicate n₁ c ++ (d :: t₁) = List.replicate n₂ c ++ (d :: t₂) →
      n₁ = n₂ ∧ t₁ = t₂
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => absurd (List.cons.inj h).1.symm hcd
  | _ + 1, 0, _, _, h => absurd (List.cons.inj h).1 hcd
  | _ + 1, _ + 1, _, _, h => by
    have ⟨hn, ht⟩ := replicate_delim_inj hcd (List.cons.inj h).2
    exact ⟨congrArg Nat.succ hn, ht⟩

private theorem encodeAtom_prefix_free {s₁ s₂ : String} {r₁ r₂ : List Char}
    (h : encodeAtom s₁ ++ r₁ = encodeAtom s₂ ++ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [encodeAtom, List.append_assoc, List.cons_append] at h
  have ⟨hlen, htail⟩ := replicate_delim_inj (by decide : ('I' : Char) ≠ '_') h
  have ⟨hs, hr⟩ := List.append_inj htail hlen
  exact ⟨String.toList_inj.mp hs, hr⟩

/-- Prefix-free encoding of a list of argument keys into characters. -/
def encodeList (xs : List String) : List Char :=
  xs.flatMap encodeAtom

private theorem encodeAtom_ne_nil (s : String) : encodeAtom s ≠ [] := by
  intro h
  have hmem : '_' ∈ encodeAtom s := by simp [encodeAtom]
  rw [h] at hmem
  cases hmem

private theorem encodeList_injective : Function.Injective encodeList := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys' =>
      exfalso
      simp only [encodeList, List.flatMap_nil, List.flatMap_cons] at h
      have : encodeAtom y = [] := (List.append_eq_nil_iff.mp h.symm).1
      exact encodeAtom_ne_nil y this
  | cons x xs' ih =>
    intro ys h
    cases ys with
    | nil =>
      exfalso
      simp only [encodeList, List.flatMap_nil, List.flatMap_cons] at h
      have : encodeAtom x = [] := (List.append_eq_nil_iff.mp h).1
      exact encodeAtom_ne_nil x this
    | cons y ys' =>
      simp only [encodeList, List.flatMap_cons] at h
      have ⟨hxy, hrest⟩ := encodeAtom_prefix_free h
      exact congrArg₂ List.cons hxy (ih hrest)

/-- Genuinely injective length-prefixed string mangler for `SpecKey String String`
whose outputs all begin with `"mono__"`. -/
def mangleSpec (k : SpecKey String String) : String :=
  String.ofList ("mono__".toList ++ encodeAtom k.template ++ encodeList k.argKeys)

theorem mangleSpec_injective : Function.Injective mangleSpec := by
  intro k₁ k₂ h
  have hlist : ("mono__".toList ++ encodeAtom k₁.template ++ encodeList k₁.argKeys) =
      ("mono__".toList ++ encodeAtom k₂.template ++ encodeList k₂.argKeys) := by
    have := congrArg String.toList h
    simpa [mangleSpec, String.toList_ofList] using this
  simp only [List.append_assoc] at hlist
  have htail := List.append_cancel_left hlist
  have ⟨ht, ha⟩ := encodeAtom_prefix_free htail
  have hargs := encodeList_injective ha
  cases k₁; cases k₂
  simp_all

theorem mangleSpec_fresh_subScope (k : SpecKey String String) :
    mangleSpec k ∉ subScopeEnv.visibleNames := by
  have hhead : (mangleSpec k).toList.head? = some 'm' := by
    simp [mangleSpec, String.toList_ofList]
  rintro (hown | hsup)
  · have : mangleSpec k = "y" := by simpa [subScopeEnv] using hown
    rw [this] at hhead
    exact absurd hhead (by decide)
  · have : mangleSpec k = "x_0" := by simpa [subScopeEnv] using hsup
    rw [this] at hhead
    exact absurd hhead (by decide)

/-- Demand-driven monomorphization memoization witness: instantiates
`MonoTable.Valid`, `MonoTable.request_valid`, `MonoTable.request_hit`, and
`MonoTable.request_preserves_lookup` with the genuinely injective mangler
`mangleSpec`. Repeated requests for `Word<8>` reuse the cached mangled name
without duplicating entries, while `Word<16>` allocates a distinct fresh name
avoiding `subScopeEnv.visibleNames`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem mono_memoization_witness :
    let k8 : SpecKey String String := ⟨"Word", ["8"]⟩
    let k16 : SpecKey String String := ⟨"Word", ["16"]⟩
    let t0 : MonoTable String String := ⟨[]⟩
    let r1 := t0.request mangleSpec k8
    let r2 := r1.1.request mangleSpec k8
    let r3 := r2.1.request mangleSpec k16
    t0.Valid mangleSpec subScopeEnv.visibleNames ∧
    r1.1.Valid mangleSpec subScopeEnv.visibleNames ∧
    r3.1.Valid mangleSpec subScopeEnv.visibleNames ∧
    r1.2 = "mono__IIII_WordI_8" ∧
    r2 = (r1.1, "mono__IIII_WordI_8") ∧
    r3.2 = "mono__IIII_WordII_16" ∧
    r3.1.lookup k8 = some "mono__IIII_WordI_8" ∧
    r3.1.entries.length = 2 ∧
    r1.2 ≠ r3.2 ∧
    r1.2 ∉ subScopeEnv.visibleNames ∧
    r3.2 ∉ subScopeEnv.visibleNames := by
  intro k8 k16 t0 r1 r2 r3
  have hv0 : t0.Valid mangleSpec subScopeEnv.visibleNames :=
    ⟨mangleSpec_injective, mangleSpec_fresh_subScope, List.nodup_nil, fun _ h => nomatch h⟩
  have hreq1 := MonoTable.request_valid mangleSpec subScopeEnv.visibleNames t0 hv0 k8
  have hv1 : r1.1.Valid mangleSpec subScopeEnv.visibleNames := hreq1.1
  have hlook1 : r1.1.lookup k8 = some (mangleSpec k8) := hreq1.2.2.1
  have hr2 : r2 = (r1.1, mangleSpec k8) := MonoTable.request_hit mangleSpec r1.1 k8 hlook1
  have hv2 : r2.1.Valid mangleSpec subScopeEnv.visibleNames := by
    simpa [hr2] using hv1
  have hreq3 := MonoTable.request_valid mangleSpec subScopeEnv.visibleNames r2.1 hv2 k16
  have hpres : r3.1.lookup k8 = some (mangleSpec k8) :=
    MonoTable.request_preserves_lookup mangleSpec r2.1 k16 k8 (by simpa [hr2] using hlook1)
  have hm8 : mangleSpec k8 = "mono__IIII_WordI_8" := by decide
  have hm16 : mangleSpec k16 = "mono__IIII_WordII_16" := by decide
  refine ⟨hv0, hv1, hreq3.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hreq1.2.1.trans hm8
  · exact hm8 ▸ hr2
  · exact hreq3.2.1.trans hm16
  · exact hm8 ▸ hpres
  · decide
  · intro h
    have h1 : r1.2 = "mono__IIII_WordI_8" := hreq1.2.1.trans hm8
    have h3 : r3.2 = "mono__IIII_WordII_16" := hreq3.2.1.trans hm16
    rw [h1, h3] at h
    exact absurd h (by decide)
  · rw [hreq1.2.1]; exact mangleSpec_fresh_subScope k8
  · rw [hreq3.2.1]; exact mangleSpec_fresh_subScope k16

/-! ### 5b. Reverse-order subtype monomorphization collision (bidirectional hygiene) -/

inductive MonoScopeDecl where
  | rootField
  | baseField
  | subInnerMono
  | baseInnerMono
  deriving DecidableEq

/-- `Base`'s bidirectional scope after `Sub : Base` has ALREADY monomorphized
`Inner<2>` into `"Inner_2"` (reverse-order monomorphization):
- `ownNames = {"b"}`,
- `superNames = {"r"}` (inherited from `Root`),
- `subNames = {"Inner_2"}` (already allocated in `Sub`). -/
def baseBidirectionalEnv : BidirectionalScopeEnv String MonoScopeDecl where
  ownNames := {"b"}
  superNames := {"r"}
  subNames := {"Inner_2"}
  resolve nm := if nm = "b" then some .baseField else if nm = "r" then some .rootField else none
  resolve_some_iff nm := by
    by_cases hb : nm = "b"
    · subst hb; simp
    · by_cases hr : nm = "r"
      · subst hr; simp [hb]
      · simp [hb, hr]

/-- `Sub`'s scope after `Sub` has already allocated `"Inner_2"`, inheriting
`Base`'s `"b"` and `Root`'s `"r"`. -/
def subAfterMonoEnv : ScopeEnv String MonoScopeDecl where
  ownNames := {"Inner_2"}
  superNames := {"b", "r"}
  resolve nm :=
    if nm = "Inner_2" then some .subInnerMono
    else if nm = "b" then some .baseField
    else if nm = "r" then some .rootField
    else none
  resolve_some_iff nm := by
    by_cases hi : nm = "Inner_2"
    · subst hi; simp
    · by_cases hb : nm = "b"
      · subst hb; simp [hi]
      · by_cases hr : nm = "r"
        · subst hr; simp [hi, hb]
        · simp [hi, hb, hr]

def baseNaiveMono : List (String × MonoScopeDecl) :=
  [("Inner_2", .baseInnerMono)]

def baseBidirectionalMono : List (String × MonoScopeDecl) :=
  [("Inner_2__base", .baseInnerMono)]

/-- Kernel-checked boundary witness for bidirectional inheritance hygiene:
when `Sub : Base` allocates `"Inner_2"` before `Base` expands, checking ONLY
`Base.ownNames ∪ Base.superNames` (`HygienicExpansion baseBidirectionalEnv.toScopeEnv`)
accepts `Base` emitting `"Inner_2"`, which then collides with and overwrites
`Sub.Inner_2` when inherited into `Sub`. Checking `ownNames ∪ superNames ∪ subNames`
(`BidirectionalHygienicExpansion`) rejects `"Inner_2"` and accepts fresh
`"Inner_2__base"`, preserving `Base`, `Root`, AND `Sub.Inner_2`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem reverse_order_subtype_monomorph_collision :
    HygienicExpansion baseBidirectionalEnv.toScopeEnv baseNaiveMono ∧
    ¬ BidirectionalHygienicExpansion baseBidirectionalEnv baseNaiveMono ∧
    ¬ HygienicExpansion subAfterMonoEnv baseNaiveMono ∧
    subAfterMonoEnv.resolve "Inner_2" = some .subInnerMono ∧
    extendScope subAfterMonoEnv baseNaiveMono "Inner_2" = some .baseInnerMono ∧
    extendScope subAfterMonoEnv baseNaiveMono "Inner_2" ≠ subAfterMonoEnv.resolve "Inner_2" ∧
    BidirectionalHygienicExpansion baseBidirectionalEnv baseBidirectionalMono ∧
    HygienicExpansion subAfterMonoEnv baseBidirectionalMono ∧
    extendScope subAfterMonoEnv baseBidirectionalMono "Inner_2" = some .subInnerMono ∧
    extendScope subAfterMonoEnv baseBidirectionalMono "Inner_2__base" = some .baseInnerMono ∧
    extendScope baseBidirectionalEnv.toScopeEnv baseBidirectionalMono "b" = some .baseField ∧
    extendScope baseBidirectionalEnv.toScopeEnv baseBidirectionalMono "Inner_2__base" = some .baseInnerMono := by
  have hnaive_up : HygienicExpansion baseBidirectionalEnv.toScopeEnv baseNaiveMono := by
    refine ⟨by decide, ?_⟩
    intro p hp
    simp only [baseNaiveMono, List.mem_singleton] at hp
    subst hp
    simp [ScopeEnv.visibleNames, baseBidirectionalEnv]
  have hnaive_not_bi : ¬ BidirectionalHygienicExpansion baseBidirectionalEnv baseNaiveMono := by
    intro h
    exact h.2 ("Inner_2", .baseInnerMono) (by simp [baseNaiveMono])
      (Or.inr (by simp [baseBidirectionalEnv]))
  have hnaive_not_sub : ¬ HygienicExpansion subAfterMonoEnv baseNaiveMono := by
    intro h
    exact h.2 ("Inner_2", .baseInnerMono) (by simp [baseNaiveMono])
      (Or.inl (by simp [subAfterMonoEnv]))
  have hbi : BidirectionalHygienicExpansion baseBidirectionalEnv baseBidirectionalMono := by
    refine ⟨by decide, ?_⟩
    intro p hp
    simp only [baseBidirectionalMono, List.mem_singleton] at hp
    subst hp
    simp [BidirectionalScopeEnv.reservedNames, baseBidirectionalEnv]
  have hsub_vis : subAfterMonoEnv.visibleNames ⊆ baseBidirectionalEnv.reservedNames := by
    intro nm hnm
    simp only [ScopeEnv.visibleNames, BidirectionalScopeEnv.reservedNames,
      subAfterMonoEnv, baseBidirectionalEnv, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff] at hnm ⊢
    rcases hnm with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have hsub_hyg : HygienicExpansion subAfterMonoEnv baseBidirectionalMono :=
    bidirectional_hygienic_to_subtype baseBidirectionalEnv subAfterMonoEnv hsub_vis
      baseBidirectionalMono hbi
  have hsub_own : subAfterMonoEnv.ownNames ⊆ baseBidirectionalEnv.subNames := by
    intro nm hnm
    simpa [subAfterMonoEnv, baseBidirectionalEnv] using hnm
  refine ⟨hnaive_up, hnaive_not_bi, hnaive_not_sub, by decide, by decide, by decide,
    hbi, hsub_hyg,
    bidirectional_hygienic_preserves_subtype baseBidirectionalEnv subAfterMonoEnv hsub_own
      baseBidirectionalMono hbi (by simp [subAfterMonoEnv]),
    hygienic_expansion_resolves_emitted subAfterMonoEnv baseBidirectionalMono hsub_hyg
      (by simp [baseBidirectionalMono]),
    bidirectional_hygienic_preserves_existing baseBidirectionalEnv baseBidirectionalMono hbi
      (Or.inl (by simp [baseBidirectionalEnv])),
    bidirectional_hygienic_resolves_emitted baseBidirectionalEnv baseBidirectionalMono hbi
      (by simp [baseBidirectionalMono])⟩

/-! ### 5c. Scoped & canonical `ArgKey` hygiene witnesses -/

/-- Prefix-free unary encoding of a `Nat`: `n` copies of `'I'` followed by `'_'`. -/
def encodeNatPF (n : Nat) : List Char :=
  List.replicate n 'I' ++ ['_']

private theorem encodeNatPF_prefix_free {n₁ n₂ : Nat} {r₁ r₂ : List Char}
    (h : encodeNatPF n₁ ++ r₁ = encodeNatPF n₂ ++ r₂) : n₁ = n₂ ∧ r₁ = r₂ := by
  simp only [encodeNatPF, List.append_assoc, List.cons_append, List.nil_append] at h
  exact replicate_delim_inj (by decide : ('I' : Char) ≠ '_') h

/-- Prefix-free encoding of an `Int`. -/
def encodeIntPF : Int → List Char
  | .ofNat n => 'P' :: encodeNatPF n
  | .negSucc n => 'N' :: encodeNatPF n

private theorem encodeIntPF_prefix_free {z₁ z₂ : Int} {r₁ r₂ : List Char}
    (h : encodeIntPF z₁ ++ r₁ = encodeIntPF z₂ ++ r₂) : z₁ = z₂ ∧ r₁ = r₂ := by
  cases z₁ with
  | ofNat n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      simp only [encodeIntPF, List.cons_append] at h
      have ⟨hn, hr⟩ := encodeNatPF_prefix_free (List.cons.inj h).2
      exact ⟨congrArg Int.ofNat hn, hr⟩
    | negSucc n₂ =>
      simp only [encodeIntPF, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
  | negSucc n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      simp only [encodeIntPF, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | negSucc n₂ =>
      simp only [encodeIntPF, List.cons_append] at h
      have ⟨hn, hr⟩ := encodeNatPF_prefix_free (List.cons.inj h).2
      exact ⟨congrArg Int.negSucc hn, hr⟩

/-- Generic prefix-free list encoding delimited by element tag `'C'` and stop sentinel `'E'`. -/
def encodeSeqPF {α : Type} (enc : α → List Char) (xs : List α) : List Char :=
  xs.flatMap (fun a => 'C' :: enc a) ++ ['E']

private theorem encodeSeqPF_prefix_free {α : Type} {enc : α → List Char}
    (hpf : ∀ {a₁ a₂ : α} {r₁ r₂ : List Char}, enc a₁ ++ r₁ = enc a₂ ++ r₂ → a₁ = a₂ ∧ r₁ = r₂) :
    ∀ {xs ys : List α} {r₁ r₂ : List Char},
      encodeSeqPF enc xs ++ r₁ = encodeSeqPF enc ys ++ r₂ → xs = ys ∧ r₁ = r₂
  | [], [], _, _, h => by
    simp only [encodeSeqPF, List.flatMap_nil, List.nil_append, List.cons_append] at h
    exact ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by
    simp only [encodeSeqPF, List.flatMap_nil, List.flatMap_cons, List.nil_append,
      List.append_assoc, List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | _ :: _, [], _, _, h => by
    simp only [encodeSeqPF, List.flatMap_nil, List.flatMap_cons, List.nil_append,
      List.append_assoc, List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | x :: xs', y :: ys', r₁, r₂, h => by
    simp only [encodeSeqPF, List.flatMap_cons, List.append_assoc, List.cons_append] at h
    have htail := (List.cons.inj h).2
    have ⟨hxy, hrest⟩ := hpf htail
    have hseq : encodeSeqPF enc xs' ++ r₁ = encodeSeqPF enc ys' ++ r₂ := by
      simpa [encodeSeqPF, List.append_assoc] using hrest
    have ⟨hxs, hr⟩ := encodeSeqPF_prefix_free hpf hseq
    exact ⟨congrArg₂ List.cons hxy hxs, hr⟩

/-- Prefix-free encoding of a `ScopedName String`. -/
def encodeScopedPF (q : ScopedName String) : List Char :=
  encodeAtom q.localName ++ encodeSeqPF encodeAtom q.scope

private theorem encodeScopedPF_prefix_free {q₁ q₂ : ScopedName String} {r₁ r₂ : List Char}
    (h : encodeScopedPF q₁ ++ r₁ = encodeScopedPF q₂ ++ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  simp only [encodeScopedPF, List.append_assoc] at h
  have ⟨hnm, hrest⟩ := encodeAtom_prefix_free h
  have ⟨hscope, hr⟩ := encodeSeqPF_prefix_free encodeAtom_prefix_free hrest
  cases q₁; cases q₂
  simp_all

/-- Prefix-free non-empty encoding of a `CanonicalArgKey String`. -/
def encodeCanonicalArg : CanonicalArgKey String → List Char
  | .intVal z => 'Z' :: encodeIntPF z
  | .typeRef q => 'T' :: encodeScopedPF q
  | .indexedRef base idxs => 'X' :: (encodeScopedPF base ++ encodeSeqPF encodeIntPF idxs)

private theorem encodeCanonicalArg_ne_nil (a : CanonicalArgKey String) :
    encodeCanonicalArg a ≠ [] := by
  cases a <;> simp [encodeCanonicalArg]

private theorem encodeCanonicalArg_prefix_free {a₁ a₂ : CanonicalArgKey String} {r₁ r₂ : List Char}
    (h : encodeCanonicalArg a₁ ++ r₁ = encodeCanonicalArg a₂ ++ r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  cases a₁ with
  | intVal z₁ =>
    cases a₂ with
    | intVal z₂ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      have ⟨hz, hr⟩ := encodeIntPF_prefix_free (List.cons.inj h).2
      exact ⟨congrArg CanonicalArgKey.intVal hz, hr⟩
    | typeRef _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | indexedRef _ _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
  | typeRef q₁ =>
    cases a₂ with
    | intVal _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | typeRef q₂ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      have ⟨hq, hr⟩ := encodeScopedPF_prefix_free (List.cons.inj h).2
      exact ⟨congrArg CanonicalArgKey.typeRef hq, hr⟩
    | indexedRef _ _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
  | indexedRef b₁ is₁ =>
    cases a₂ with
    | intVal _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | typeRef _ =>
      simp only [encodeCanonicalArg, List.cons_append] at h
      exact absurd (List.cons.inj h).1 (by decide)
    | indexedRef b₂ is₂ =>
      simp only [encodeCanonicalArg, List.cons_append, List.append_assoc] at h
      have ⟨hb, hrest⟩ := encodeScopedPF_prefix_free (List.cons.inj h).2
      have ⟨his, hr⟩ := encodeSeqPF_prefix_free encodeIntPF_prefix_free hrest
      exact ⟨congrArg₂ CanonicalArgKey.indexedRef hb his, hr⟩

private theorem encodeCanonicalArgList_injective :
    Function.Injective (fun xs : List (CanonicalArgKey String) => xs.flatMap encodeCanonicalArg) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys' =>
      exfalso
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact encodeCanonicalArg_ne_nil y (List.append_eq_nil_iff.mp h.symm).1
  | cons x xs' ih =>
    intro ys h
    cases ys with
    | nil =>
      exfalso
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact encodeCanonicalArg_ne_nil x (List.append_eq_nil_iff.mp h).1
    | cons y ys' =>
      simp only [List.flatMap_cons] at h
      have ⟨hxy, hrest⟩ := encodeCanonicalArg_prefix_free h
      exact congrArg₂ List.cons hxy (ih hrest)

/-- Genuinely injective mangler for canonical specialization keys `SpecKey String (CanonicalArgKey String)`. -/
def mangleCanonicalSpec (k : SpecKey String (CanonicalArgKey String)) : String :=
  String.ofList ("mono__".toList ++ encodeAtom k.template ++ k.argKeys.flatMap encodeCanonicalArg)

theorem mangleCanonicalSpec_injective : Function.Injective mangleCanonicalSpec := by
  intro k₁ k₂ h
  have hlist : ("mono__".toList ++ encodeAtom k₁.template ++ k₁.argKeys.flatMap encodeCanonicalArg) =
      ("mono__".toList ++ encodeAtom k₂.template ++ k₂.argKeys.flatMap encodeCanonicalArg) := by
    have := congrArg String.toList h
    simpa [mangleCanonicalSpec, String.toList_ofList] using this
  simp only [List.append_assoc] at hlist
  have htail := List.append_cancel_left hlist
  have ⟨ht, ha⟩ := encodeAtom_prefix_free htail
  have hargs := encodeCanonicalArgList_injective ha
  cases k₁; cases k₂
  simp_all

/-- Scoped type-argument witness: `Box<C1.Local>` and `Box<C2.Local>` receive
distinct `CanonicalArgKey` entries and distinct monomorphs in `MonoTable`,
whereas naive unqualified keys collapse both to `⟨"Box", ["Local"]⟩` and
unsoundly alias the second request to the first. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem scoped_type_arg_witness :
    let k1 : SpecKey String (CanonicalArgKey String) := ⟨"Box", [.typeRef ⟨["C1"], "Local"⟩]⟩
    let k2 : SpecKey String (CanonicalArgKey String) := ⟨"Box", [.typeRef ⟨["C2"], "Local"⟩]⟩
    let t0 : MonoTable String (CanonicalArgKey String) := ⟨[]⟩
    let r1 := t0.request mangleCanonicalSpec k1
    let r2 := r1.1.request mangleCanonicalSpec k2
    let naiveKey : SpecKey String String := ⟨"Box", ["Local"]⟩
    let nt0 : MonoTable String String := ⟨[]⟩
    let nr1 := nt0.request mangleSpec naiveKey
    let nr2 := nr1.1.request mangleSpec naiveKey
    k1 ≠ k2 ∧
    r1.2 ≠ r2.2 ∧
    r2.1.entries.length = 2 ∧
    r2.1.lookup k1 = some (mangleCanonicalSpec k1) ∧
    r2.1.lookup k2 = some (mangleCanonicalSpec k2) ∧
    nr2 = (nr1.1, nr1.2) ∧
    nr2.1.entries.length = 1 := by
  intro k1 k2 t0 r1 r2 naiveKey nt0 nr1 nr2
  have hv0 : t0.Valid mangleCanonicalSpec (∅ : Set String) :=
    ⟨mangleCanonicalSpec_injective, fun _ h => h, List.nodup_nil, fun _ h => nomatch h⟩
  have hsc := scoped_type_arg_distinct_keys mangleCanonicalSpec (∅ : Set String) t0 hv0
    "Box" "Local" (s₁ := ["C1"]) (s₂ := ["C2"]) (by decide) rfl
  have hnhit : nr2 = (nr1.1, nr1.2) :=
    MonoTable.request_hit mangleSpec nr1.1 naiveKey (by simp [nr1, nt0, MonoTable.request, MonoTable.lookup])
  refine ⟨hsc.1, hsc.2.2.1, by decide, hsc.2.2.2.2.1, hsc.2.2.2.2.2, hnhit, by decide⟩

/-- Canonicalized constant-index `ArgKey` witness: `n[1+1]` and `n[2]`
canonicalize to the exact same `CanonicalArgKey` (`indexedRef n [2]`) and hit
the `MonoTable` cache (table length `1`, zero duplicated monomorphs), whereas
raw uncanonicalized `RawArg` keys treat them as distinct keys (duplicating to
length `2`). -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem canonical_indexed_arg_witness :
    let base : ScopedName String := ⟨[], "n"⟩
    let eAdd : List ConstIdxExpr := [.add (.lit 1) (.lit 1)]
    let eLit : List ConstIdxExpr := [.lit 2]
    let k1 := RawArg.toSpecKey "Ref" [.indexedExpr base eAdd]
    let k2 := RawArg.toSpecKey "Ref" [.indexedExpr base eLit]
    let t0 : MonoTable String (CanonicalArgKey String) := ⟨[]⟩
    let r1 := t0.request mangleCanonicalSpec k1
    let r2 := r1.1.request mangleCanonicalSpec k2
    let rk1 : SpecKey String (RawArg String) := ⟨"Ref", [.indexedExpr base eAdd]⟩
    let rk2 : SpecKey String (RawArg String) := ⟨"Ref", [.indexedExpr base eLit]⟩
    let rt0 : MonoTable String (RawArg String) := ⟨[]⟩
    let rr1 := rt0.request (fun _ => "raw_1") rk1
    let rr2 := rr1.1.request (fun _ => "raw_2") rk2
    k1 = k2 ∧
    r2 = (r1.1, r1.2) ∧
    r2.1.entries.length = 1 ∧
    rk1 ≠ rk2 ∧
    rr2.1.entries.length = 2 := by
  intro base eAdd eLit k1 k2 t0 r1 r2 rk1 rk2 rt0 rr1 rr2
  have hv0 : t0.Valid mangleCanonicalSpec (∅ : Set String) :=
    ⟨mangleCanonicalSpec_injective, fun _ h => h, List.nodup_nil, fun _ h => nomatch h⟩
  have hdedup := canonical_indexed_arg_key_dedup mangleCanonicalSpec (∅ : Set String) t0 hv0
    "Ref" base eAdd eLit rfl
  have hrk_ne : rk1 ≠ rk2 := by
    intro h
    have hargs := congrArg SpecKey.argKeys h
    have he := (RawArg.indexedExpr.inj (List.cons.inj hargs).1).2
    have hhead := (List.cons.inj he).1
    cases hhead
  have hlen1 : r2.1.entries.length = 1 := by
    rw [hdedup.2.2.1]
    simp [t0, MonoTable.request, MonoTable.lookup]
  have hlen2 : rr2.1.entries.length = 2 := by
    have hbeq : (rk1 == rk2) = false := beq_eq_false_iff_ne.mpr hrk_ne
    simp [rr2, rr1, rt0, MonoTable.request, MonoTable.lookup, hbeq]
  exact ⟨hdedup.1, hdedup.2.1, hlen1, hrk_ne, hlen2⟩

/-- Signed index arithmetic witness:
1. `n[1 - 2]` evaluates to `-1` and does not alias `n[0]`;
2. `a[0..-1]` (e.g. `a[0..i-1]` at `i = 0`) is an empty slice (`some []`);
3. `a[-1..0]` is rejected as out of bounds (`none`);
4. `for d in -1..1` unrolls to `[-1, 0, 1]`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem signed_index_range_and_non_saturation_witness :
    let base : ScopedName String := ⟨[], "n"⟩
    (ConstIdxExpr.sub (.lit 1) (.lit 2)).eval = (-1 : Int) ∧
    RawArg.toSpecKey "Ref" [.indexedExpr base [.sub (.lit 1) (.lit 2)]] ≠
      RawArg.toSpecKey "Ref" [.indexedExpr base [.lit 0]] ∧
    selectDimInt 4 0 (-1) = some [] ∧
    selectDimInt 4 (-1) 0 = none ∧
    forRangeInt (-1) 1 = [-1, 0, 1] := by
  intro base
  have hns := constIdxExpr_sub_no_nat_saturation "Ref" base
  refine ⟨hns.1, hns.2.2, selectDimInt_empty_of_gt (by omega),
    selectDimInt_neg_lo_none (by omega) (by omega), ?_⟩
  decide

/-! ## 6. Abstract-multiplicity boundary witness on monomorphization -/

/-!
Declarations (5 total):
- `0`: synthetic root
- `1`: `Word_8` (parentless abstract; in the shared model, `WordShared`)
- `2`: `Word_16` (parentless abstract in the monomorphized model; unused dummy abstract in the shared model)
- `3`: `A` (concrete child of root, extends `Word_8` / `WordShared`)
- `4`: `B` (concrete child of root, extends `Word_16` in monomorphized model, or `WordShared` in shared model)

Pool (`Fin 5`):
- `0`: root (type `0`, parent `none`)
- `1, 2`: two concrete `A` instances (type `3`, parent `some 0`)
- `3, 4`: two concrete `B` instances (type `4`, parent `some 0`)
-/

def range12 : Range := ⟨1, .finite 2⟩

/-- Monomorphized model: `Word_8` (1) and `Word_16` (2) each carry an independent
top-level abstract multiplicity `1..2`. -/
def monoWordCore : AbstractMultiplicity.Core 5 where
  family := {
    root := 0
    parent d := if d = 0 ∨ d = 1 ∨ d = 2 then none else some 0
    reference _ := .basic
    super d := if d = 3 then some 1 else if d = 4 then some 2 else none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract d := d == 1 || d == 2
    name _ := ""
    multiplicity _ := unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract d := d == 1 || d == 2
  authoredMultiplicity d := if d = 1 ∨ d = 2 then some range12 else none

/-- Shared-abstract model: `A` (3) and `B` (4) both extend a single shared parentless
abstract `WordShared` (1) with authored multiplicity `1..2` (`2` is an unrestricted
abstract with no subtypes). -/
def sharedWordCore : AbstractMultiplicity.Core 5 where
  family := {
    root := 0
    parent d := if d = 0 ∨ d = 1 ∨ d = 2 then none else some 0
    reference _ := .basic
    super d := if d = 3 ∨ d = 4 then some 1 else none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract d := d == 1 || d == 2
    name _ := ""
    multiplicity _ := unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract d := d == 1 || d == 2
  authoredMultiplicity d := if d = 1 then some range12 else none

def wordPool : Identities (Fin 5) (Fin 5) where
  root := 0
  directType x := if x = 0 then 0 else if x = 1 ∨ x = 2 then 3 else 4
  parent x := if x = 0 then none else some 0

/-- Constant trace with 2 live `A` instances and 2 live `B` instances (total 4). -/
def wordTrace_2_2 : Trace (Fin 5) (Fin 5) where
  identities := wordPool
  live _ := Set.univ
  deref _ _ _ _ := False

/-- Constant trace with 2 live `A` instances and 0 live `B` instances (total 2). -/
def wordTrace_2_0 : Trace (Fin 5) (Fin 5) where
  identities := wordPool
  live _ := {x : Fin 5 | x = 0 ∨ x = 1 ∨ x = 2}
  deref _ _ _ _ := False

private theorem wordCore_mono_wf : monoWordCore.source.WellFormed := by
  constructor
  · decide
  · simp [monoWordCore, AbstractMultiplicity.Core.source]
  · intro d p h; fin_cases d <;> simp [monoWordCore, AbstractMultiplicity.Core.source] at h
  · intro d e p h; fin_cases d <;> simp [monoWordCore, AbstractMultiplicity.Core.source] at h
  · decide
  · decide
  · decide
  · intro d s o a b _ _ ha _
    fin_cases d <;> simp [monoWordCore, AbstractMultiplicity.Core.source, MCS.ReferenceTo.target] at ha
  · exact ⟨fun d => if d = 3 ∨ d = 4 then 1 else 0, by decide⟩
  · exact ⟨fun d => if d = 3 ∨ d = 4 then 1 else 0, by decide⟩
  · intro d e h; exact Fin.ext (congrArg DeclId.value h)
  · intro d; fin_cases d <;>
      simp [monoWordCore, AbstractMultiplicity.Core.source, Semantics.AbstractMultiplicity.range,
        range12, ValidRange, unrestricted]
  · intro d; trivial
  · decide

private theorem wordCore_shared_wf : sharedWordCore.source.WellFormed := by
  constructor
  · decide
  · simp [sharedWordCore, AbstractMultiplicity.Core.source]
  · intro d p h; fin_cases d <;> simp [sharedWordCore, AbstractMultiplicity.Core.source] at h
  · intro d e p h; fin_cases d <;> simp [sharedWordCore, AbstractMultiplicity.Core.source] at h
  · decide
  · decide
  · decide
  · intro d s o a b _ _ ha _
    fin_cases d <;> simp [sharedWordCore, AbstractMultiplicity.Core.source, MCS.ReferenceTo.target] at ha
  · exact ⟨fun d => if d = 3 ∨ d = 4 then 1 else 0, by decide⟩
  · exact ⟨fun d => if d = 3 ∨ d = 4 then 1 else 0, by decide⟩
  · intro d e h; exact Fin.ext (congrArg DeclId.value h)
  · intro d; fin_cases d <;>
      simp [sharedWordCore, AbstractMultiplicity.Core.source, Semantics.AbstractMultiplicity.range,
        range12, ValidRange, unrestricted]
  · intro d; trivial
  · decide

private theorem word_inRange_unrestricted {α : Type} : InRange unrestricted α :=
  ⟨⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩, trivial⟩

private theorem word_structural_valid (c : AbstractMultiplicity.Core 5) (τ : Trace (Fin 5) (Fin 5))
    (hc_eq : c = monoWordCore ∨ c = sharedWordCore)
    (hτ_eq : τ = wordTrace_2_2 ∨ τ = wordTrace_2_0) :
    Structural.Valid c.source τ := by
  have hlive_eq : ∀ t, τ.live t = τ.live 0 := by
    rcases hτ_eq with rfl | rfl <;> intro t <;> rfl
  have hderef_eq : ∀ t, τ.deref t = τ.deref 0 := by
    rcases hτ_eq with rfl | rfl <;> intro t <;> rfl
  have hident : Structural.IdentitiesValid c.source τ := by
    rcases hc_eq with rfl | rfl <;> rcases hτ_eq with rfl | rfl <;>
      exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩
  have hroot : ∀ t, τ.identities.root ∈ τ.live t := by
    rcases hτ_eq with rfl | rfl <;> intro t <;> simp [wordTrace_2_2, wordTrace_2_0, wordPool]
  have hpar : ∀ t x p, x ∈ τ.live t → τ.identities.parent x = some p → p ∈ τ.live t := by
    rcases hτ_eq with rfl | rfl <;> intro t x p _ hp
    · trivial
    · have : p = 0 := by
        dsimp only [wordTrace_2_0, wordPool] at hp
        fin_cases x <;> simp at hp <;> exact hp.symm
      subst this; exact Or.inl rfl
  have hstate0 : Structural.StateValid c.source τ 0 := by
    rcases hc_eq with rfl | rfl <;> rcases hτ_eq with rfl | rfl <;> refine
      ⟨by dsimp [Configuration.Typed, Trace.raw, Trace.ParentAt, wordTrace_2_2, wordTrace_2_0]; decide,
       by dsimp [Trace.raw, wordTrace_2_2, wordTrace_2_0]; decide,
       by dsimp [Trace.raw, wordTrace_2_2, wordTrace_2_0]; decide,
       by dsimp [Configuration.Inherits, Trace.raw, wordTrace_2_2, wordTrace_2_0]; decide,
       by dsimp [Structural.Abstracts, Trace.raw, wordTrace_2_2, wordTrace_2_0]; decide,
       by dsimp [Configuration.Parents, ExistsUnique, Trace.raw, Trace.ParentAt, wordTrace_2_2, wordTrace_2_0]; decide,
       by intro d b ref; fin_cases d <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source, MCS.ReferenceTo.target] at ref,
       by intro _ _ _ _ _ h; exact False.elim h,
       by intro d o hown; exfalso; cases hown with
          | declared href => fin_cases d <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at href
          | inherited _ hsup hown' =>
            cases hown' with
            | declared href => fin_cases d <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at hsup <;> subst hsup <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at href
            | inherited _ hsup2 _ => fin_cases d <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at hsup <;> subst hsup <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at hsup2,
       by intro d p hpar _ _
          fin_cases d <;> simp [monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at hpar ⊢ <;> exact word_inRange_unrestricted,
       by intro d _ _; exact word_inRange_unrestricted,
       by dsimp [Configuration.DeclarationDisjoint, Trace.raw, wordTrace_2_2, wordTrace_2_0]; decide,
       by intro x hx
          by_cases hx0 : x = 0
          · subst hx0; exact Relation.ReflTransGen.refl
          · refine Relation.ReflTransGen.single ⟨wordPool.directType x, ?_⟩
            fin_cases x <;> simp [wordTrace_2_2, wordTrace_2_0, Trace.raw, Trace.ParentAt, wordPool,
              monoWordCore, sharedWordCore, AbstractMultiplicity.Core.source] at hx hx0 ⊢ <;> decide⟩
  refine ⟨hident, hroot, hpar, fun t => ?_⟩
  have hraw : τ.raw c.source.toEffectiveCore t = τ.raw c.source.toEffectiveCore 0 := by
    simp only [Trace.raw, Trace.ParentAt, hlive_eq t, hderef_eq t]
  exact ⟨hraw ▸ hstate0.typed, hraw ▸ hstate0.root_head, hraw ▸ hstate0.root_separate,
    hraw ▸ hstate0.inherits,
    by simpa only [Structural.Abstracts, hraw] using hstate0.abstracts,
    hraw ▸ hstate0.parents,
    hraw ▸ hstate0.references, fun d e x y z h1 h2 => hstate0.coherent d e x y z (hderef_eq t ▸ h1) (hderef_eq t ▸ h2),
    by simpa only [Structural.Keys, hraw] using hstate0.keys,
    hraw ▸ hstate0.multiplicities,
    by simpa only [Structural.Groups, hraw] using hstate0.groups,
    hraw ▸ hstate0.disjoint,
    fun x hx => hraw ▸ hstate0.reachable x (hlive_eq t ▸ hx)⟩

private theorem inRange_12_of_card2 {S : Set (Fin 5)}
    (a b : Fin 5) (hab : a ≠ b) (hS : S = {a, b}) :
    InRange range12 {x : Fin 5 // x ∈ S} := by
  subst hS
  refine ⟨⟨⟨fun _ => ⟨a, Or.inl rfl⟩, fun i j _ => Fin.ext (by
    have hi := i.isLt; have hj := j.isLt; simp only [range12] at hi hj; omega)⟩⟩, ?_⟩
  refine ⟨⟨fun x => if x.val = a then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩⟩
  intro x y hxy
  rcases x.property with hxa | hxb <;> rcases y.property with hya | hyb
  · exact Subtype.ext (hxa.trans hya.symm)
  · rw [Set.mem_singleton_iff] at hyb
    simp [hxa, hyb, hab.symm] at hxy
  · rw [Set.mem_singleton_iff] at hxb
    simp only [hxb, hya, hab.symm, ↓reduceIte] at hxy
    simp at hxy
  · rw [Set.mem_singleton_iff] at hxb hyb
    exact Subtype.ext (hxb.trans hyb.symm)

private theorem not_inRange_12_of_card4 {S : Set (Fin 5)}
    (h1 : (1 : Fin 5) ∈ S) (h2 : (2 : Fin 5) ∈ S) (h3 : (3 : Fin 5) ∈ S) :
    ¬ InRange range12 {x : Fin 5 // x ∈ S} := by
  intro hr
  obtain ⟨_, ⟨f⟩⟩ := hr
  have h01 : f ⟨1, h1⟩ ≠ f ⟨2, h2⟩ := fun h => by
    have := f.injective h; simp at this
  have h02 : f ⟨1, h1⟩ ≠ f ⟨3, h3⟩ := fun h => by
    have := f.injective h; simp at this
  have h12 : f ⟨2, h2⟩ ≠ f ⟨3, h3⟩ := fun h => by
    have := f.injective h; simp at this
  have : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact this (f ⟨1, h1⟩) (f ⟨2, h2⟩) (f ⟨3, h3⟩) h01 h02 h12

private theorem not_inRange_12_of_empty {S : Set (Fin 5)} (hS : S = ∅) :
    ¬ InRange range12 {x : Fin 5 // x ∈ S} := by
  subst hS
  intro hr
  obtain ⟨⟨⟨f⟩⟩, _⟩ := hr
  exact (f ⟨0, by decide⟩).property

/-- Kernel-checked abstract-multiplicity boundary witness on monomorphization:
`abstract Word<N> 1..2` monomorphized to `Word_8 1..2` and `Word_16 1..2`
strictly differs from a single shared `Word 1..2` in BOTH directions:
- `wordTrace_2_2` (2 of `Word_8`, 2 of `Word_16`, total 4):
  `AbstractMultiplicity.Valid` under per-monomorph, REJECTED under shared;
- `wordTrace_2_0` (2 of `Word_8`, 0 of `Word_16`, total 2):
  `AbstractMultiplicity.Valid` under shared, REJECTED under per-monomorph! -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem monomorph_abstract_multiplicity_boundary :
    monoWordCore.source.WellFormed ∧
    sharedWordCore.source.WellFormed ∧
    AbstractMultiplicity.Valid monoWordCore wordTrace_2_2 ∧
    ¬ AbstractMultiplicity.Valid sharedWordCore wordTrace_2_2 ∧
    AbstractMultiplicity.Valid sharedWordCore wordTrace_2_0 ∧
    ¬ AbstractMultiplicity.Valid monoWordCore wordTrace_2_0 := by
  have hm22 : Structural.Valid monoWordCore.source wordTrace_2_2 :=
    word_structural_valid monoWordCore wordTrace_2_2 (Or.inl rfl) (Or.inl rfl)
  have hs20 : Structural.Valid sharedWordCore.source wordTrace_2_0 :=
    word_structural_valid sharedWordCore wordTrace_2_0 (Or.inr rfl) (Or.inr rfl)
  refine ⟨wordCore_mono_wf, wordCore_shared_wf, ?_, ?_, ?_, ?_⟩
  · rw [AbstractMultiplicity.valid_iff_global]
    refine ⟨hm22, fun t d hd _ => ?_⟩
    fin_cases d
    · simp [monoWordCore] at hd
    · change InRange range12 {x : Fin 5 // x ∈ (wordTrace_2_2.raw monoWordCore.source.toEffectiveCore t).head 1}
      have hhead : (wordTrace_2_2.raw monoWordCore.source.toEffectiveCore t).head 1 = {1, 2} := by
        ext x; fin_cases x <;>
          simp [Trace.raw, wordTrace_2_2, wordPool, monoWordCore, AbstractMultiplicity.Core.source] <;> decide
      exact inRange_12_of_card2 1 2 (by decide) hhead
    · change InRange range12 {x : Fin 5 // x ∈ (wordTrace_2_2.raw monoWordCore.source.toEffectiveCore t).head 2}
      have hhead : (wordTrace_2_2.raw monoWordCore.source.toEffectiveCore t).head 2 = {3, 4} := by
        ext x; fin_cases x <;>
          simp [Trace.raw, wordTrace_2_2, wordPool, monoWordCore, AbstractMultiplicity.Core.source] <;> decide
      exact inRange_12_of_card2 3 4 (by decide) hhead
    · simp [monoWordCore] at hd
    · simp [monoWordCore] at hd
  · intro hv
    rw [AbstractMultiplicity.valid_iff_global] at hv
    have hg := hv.2 0 1 (by decide) rfl
    change InRange range12 {x : Fin 5 // x ∈ (wordTrace_2_2.raw sharedWordCore.source.toEffectiveCore 0).head 1} at hg
    have h1 : (1 : Fin 5) ∈ (wordTrace_2_2.raw sharedWordCore.source.toEffectiveCore 0).head 1 := by
      refine ⟨trivial, ?_⟩
      change sharedWordCore.source.toEffectiveCore.Ancestor 3 1
      exact Relation.ReflTransGen.single rfl
    have h2 : (2 : Fin 5) ∈ (wordTrace_2_2.raw sharedWordCore.source.toEffectiveCore 0).head 1 := by
      refine ⟨trivial, ?_⟩
      change sharedWordCore.source.toEffectiveCore.Ancestor 3 1
      exact Relation.ReflTransGen.single rfl
    have h3 : (3 : Fin 5) ∈ (wordTrace_2_2.raw sharedWordCore.source.toEffectiveCore 0).head 1 := by
      refine ⟨trivial, ?_⟩
      change sharedWordCore.source.toEffectiveCore.Ancestor 4 1
      exact Relation.ReflTransGen.single rfl
    exact not_inRange_12_of_card4 h1 h2 h3 hg
  · rw [AbstractMultiplicity.valid_iff_global]
    refine ⟨hs20, fun t d hd _ => ?_⟩
    fin_cases d
    · simp [sharedWordCore] at hd
    · change InRange range12 {x : Fin 5 // x ∈ (wordTrace_2_0.raw sharedWordCore.source.toEffectiveCore t).head 1}
      have hhead : (wordTrace_2_0.raw sharedWordCore.source.toEffectiveCore t).head 1 = {1, 2} := by
        ext x; fin_cases x <;>
          simp [Trace.raw, wordTrace_2_0, wordPool, sharedWordCore, AbstractMultiplicity.Core.source] <;> decide
      exact inRange_12_of_card2 1 2 (by decide) hhead
    · exact word_inRange_unrestricted
    · simp [sharedWordCore] at hd
    · simp [sharedWordCore] at hd
  · intro hv
    rw [AbstractMultiplicity.valid_iff_global] at hv
    have hg := hv.2 0 2 (by decide) rfl
    change InRange range12 {x : Fin 5 // x ∈ (wordTrace_2_0.raw monoWordCore.source.toEffectiveCore 0).head 2} at hg
    have hhead : (wordTrace_2_0.raw monoWordCore.source.toEffectiveCore 0).head 2 = ∅ := by
      ext x; fin_cases x <;>
        simp [Trace.raw, wordTrace_2_0, wordPool, monoWordCore, AbstractMultiplicity.Core.source] <;> decide
    exact not_inRange_12_of_empty hhead hg

/-! ### 6b. Zero-length array non-instantiation vs. eager monomorph UNSAT boundary -/

/-- Gated model after lowering `Host` containing `arr[0] : Word<0>`:
`Shape.size [0] = 0` emits 0 slots and `MonoTable.requestIfNonEmpty` does NOT
instantiate `Word_0`, leaving only synthetic root (0) and concrete `Host` (1). -/
def zeroDimGatedCore : AbstractMultiplicity.Core 2 where
  family := {
    root := 0
    parent d := if d = 0 then none else some 0
    reference _ := .basic
    super _ := none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract _ := false
    name _ := ""
    multiplicity d := if d = 0 then unrestricted else ⟨1, .finite 1⟩ }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false
  authoredMultiplicity _ := none

/-- Eagerly monomorphized model for the SAME source `Host { arr[0] : Word<0> }`:
instantiating `Word<0>` despite 0 expanded slots introduces an unreferenced
parentless `abstract Word_0 1..2` (decl `2`) with 0 subtypes, making the model
globally UNSAT (0 admissible traces across every carrier `U`). -/
def zeroDimEagerCore : AbstractMultiplicity.Core 3 where
  family := {
    root := 0
    parent d := if d = 0 ∨ d = 2 then none else some 0
    reference _ := .basic
    super _ := none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract d := d == 2
    name _ := ""
    multiplicity d := if d = 1 then ⟨1, .finite 1⟩ else unrestricted }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract d := d == 2
  authoredMultiplicity d := if d = 2 then some range12 else none

def zeroDimGatedPool : Identities (Fin 2) (Fin 2) where
  root := 0
  directType x := x
  parent x := if x = 0 then none else some 0

def zeroDimGatedTrace : Trace (Fin 2) (Fin 2) where
  identities := zeroDimGatedPool
  live _ := Set.univ
  deref _ _ _ _ := False

private theorem zeroDimGatedCore_wf : zeroDimGatedCore.source.WellFormed := by
  constructor
  · decide
  · simp [zeroDimGatedCore, AbstractMultiplicity.Core.source]
  · intro d p h; fin_cases d <;> simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at h
  · intro d e p h; fin_cases d <;> simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at h
  · decide
  · decide
  · decide
  · intro d s o a b h; simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at h
  · exact ⟨fun d => if d = 0 then 0 else 1, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro d e h; exact Fin.ext (congrArg DeclId.value h)
  · intro d; fin_cases d <;>
      simp [zeroDimGatedCore, AbstractMultiplicity.Core.source, ValidRange, unrestricted]
  · intro d; trivial
  · decide

private theorem zeroDimEagerCore_wf : zeroDimEagerCore.source.WellFormed := by
  constructor
  · decide
  · simp [zeroDimEagerCore, AbstractMultiplicity.Core.source]
  · intro d p h; fin_cases d <;> simp [zeroDimEagerCore, AbstractMultiplicity.Core.source] at h
  · intro d e p h; fin_cases d <;> simp [zeroDimEagerCore, AbstractMultiplicity.Core.source] at h
  · decide
  · decide
  · decide
  · intro d s o a b h; simp [zeroDimEagerCore, AbstractMultiplicity.Core.source] at h
  · exact ⟨fun d => if d = 1 then 1 else 0, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro d e h; exact Fin.ext (congrArg DeclId.value h)
  · intro d; fin_cases d <;>
      simp [zeroDimEagerCore, AbstractMultiplicity.Core.source, Semantics.AbstractMultiplicity.range,
        range12, ValidRange, unrestricted]
  · intro d; trivial
  · decide

private theorem inRange_11_unique_zero {α : Type} {P : α → Prop} (a : α) (ha : P a)
    (huniq : ∀ x, P x → x = a) :
    InRange ⟨1, .finite 1⟩ {x : α // P x} := by
  refine ⟨⟨⟨fun _ => ⟨a, ha⟩, fun i j _ => Fin.ext (by
    have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega)⟩⟩,
    ⟨⟨fun _ => ⟨0, by decide⟩,
      fun x y _ => Subtype.ext ((huniq x.val x.property).trans (huniq y.val y.property).symm)⟩⟩⟩

private theorem zeroDimGatedTrace_valid :
    AbstractMultiplicity.Valid zeroDimGatedCore zeroDimGatedTrace := by
  rw [AbstractMultiplicity.valid_iff_global]
  refine ⟨?_, ?_⟩
  · have hident : Structural.IdentitiesValid zeroDimGatedCore.source zeroDimGatedTrace :=
      ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩
    have hstate : ∀ t, Structural.StateValid zeroDimGatedCore.source zeroDimGatedTrace t := fun t => by
      refine
        ⟨by dsimp [Configuration.Typed, Trace.raw, Trace.ParentAt, zeroDimGatedTrace]; decide,
         by dsimp [Trace.raw, zeroDimGatedTrace]; decide,
         by dsimp [Trace.raw, zeroDimGatedTrace]; decide,
         by dsimp [Configuration.Inherits, Trace.raw, zeroDimGatedTrace]; decide,
         by dsimp [Structural.Abstracts, Trace.raw, zeroDimGatedTrace]; decide,
         by dsimp [Configuration.Parents, ExistsUnique, Trace.raw, Trace.ParentAt, zeroDimGatedTrace]; decide,
         by intro d b ref; fin_cases d <;> simp [zeroDimGatedCore, AbstractMultiplicity.Core.source, MCS.ReferenceTo.target] at ref,
         by intro _ _ _ _ _ h; exact False.elim h,
         by intro d o hown; exfalso; cases hown with
            | declared href => fin_cases d <;> simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at href
            | inherited _ hsup _ => fin_cases d <;> simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at hsup,
         by intro d p hpar x hx
            fin_cases d
            · simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at hpar
            · have hp0 : p = 0 := by simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at hpar; exact hpar.symm
              subst hp0
              have hx0 : x = 0 := by
                cases hx.2 with
                | refl => rfl
                | tail _ hstep => simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at hstep
              subst hx0
              change InRange ⟨1, .finite 1⟩ {y : Fin 2 // (zeroDimGatedTrace.raw zeroDimGatedCore.source.toEffectiveCore t).contains 1 0 y}
              refine inRange_11_unique_zero 1 ⟨⟨trivial, trivial, by decide⟩, .refl, by decide⟩ ?_
              intro y hy
              cases hy.2.1 with
              | refl => rfl
              | tail _ hstep => simp [zeroDimGatedCore, AbstractMultiplicity.Core.source] at hstep,
         by intro d _ _; exact word_inRange_unrestricted,
         by dsimp [Configuration.DeclarationDisjoint, Trace.raw, zeroDimGatedTrace]; decide,
         by intro x _
            fin_cases x
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single ⟨1, ⟨trivial, trivial, rfl⟩, .refl, by decide⟩⟩
    exact ⟨hident, fun _ => trivial, fun _ _ _ _ _ => trivial, hstate⟩
  · intro t d hd
    fin_cases d <;> simp [zeroDimGatedCore] at hd

/-- Universe-polymorphic UNSAT proof for `zeroDimEagerCore`: eagerly emitting
an unreferenced `abstract Word_0 1..2` with 0 subtypes leaves 0 admissible
traces across EVERY carrier `U : Type u`. -/
theorem zeroDimEagerCore_unsat.{u} {U : Type u} (τ : Trace (Fin 3) U) :
    ¬ AbstractMultiplicity.Valid zeroDimEagerCore τ := by
  intro hv
  rw [AbstractMultiplicity.valid_iff_global] at hv
  have hglob := hv.2 0 2 (by decide) rfl
  obtain ⟨⟨⟨f⟩⟩, _⟩ := hglob
  have hx := (f ⟨0, by decide⟩).property
  have habs := ((hv.1.states 0).abstracts 2 (by decide)).1 (f ⟨0, by decide⟩).val hx
  obtain ⟨c, hsup, _⟩ := habs
  simp [zeroDimEagerCore, AbstractMultiplicity.Core.source] at hsup

/-- Kernel-checked soundness boundary witness for zero-length array
non-instantiation (`arr[0] : Word<0>`):
- `MonoTable.requestIfNonEmpty` skips requesting `Word<0>` when `0 ∈ dims`
  (and stops conditional recursion `child[if N > 0 then 2 else 0] : Tree<N - 1>` at `N = 0`);
- the gated model `zeroDimGatedCore` (without `Word_0`) is well-formed and
  SAT (`AbstractMultiplicity.Valid zeroDimGatedCore zeroDimGatedTrace`);
- eagerly emitting an unreferenced `abstract Word_0 1..2` with 0 subtypes
  (`zeroDimEagerCore`) is well-formed yet UNSAT (0 admissible traces across
  every carrier `U`). -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem zero_dim_eager_monomorph_unsat_boundary :
    let t0 : MonoTable String String := ⟨[]⟩
    let k0 : SpecKey String String := ⟨"Word", ["0"]⟩
    let kRec : SpecKey String String := ⟨"Tree", ["0"]⟩
    t0.requestIfNonEmpty mangleSpec [0] k0 = (t0, none) ∧
    expandIndexedRequest mangleSpec t0 [2, 0] k0 = (t0, none) ∧
    t0.requestIfNonEmpty mangleSpec (if (0 : Nat) > 0 then [2] else [0]) kRec = (t0, none) ∧
    zeroDimGatedCore.source.WellFormed ∧
    zeroDimEagerCore.source.WellFormed ∧
    AbstractMultiplicity.Valid zeroDimGatedCore zeroDimGatedTrace ∧
    (∀ (U : Type) (τ : Trace (Fin 3) U), ¬ AbstractMultiplicity.Valid zeroDimEagerCore τ) :=
  ⟨zero_dim_no_request mangleSpec ⟨[]⟩ (by simp) ⟨"Word", ["0"]⟩,
   expandIndexedRequest_zero_dim mangleSpec ⟨[]⟩ (by simp) ⟨"Word", ["0"]⟩,
   zero_dim_conditional_recursion_stops mangleSpec ⟨[]⟩ [2] ⟨"Tree", ["0"]⟩,
   zeroDimGatedCore_wf,
   zeroDimEagerCore_wf,
   zeroDimGatedTrace_valid,
   fun _ τ => zeroDimEagerCore_unsat τ⟩

/-! ## 7. Temporal preservation witness (`EverLive`, `WithinScope`, `initial`/`final`) -/

/-- A 2-slot expanded array `slot_0` (1) and `slot_1` (2) under synthetic root (0). -/
def arrayCore2 : Structural.Core 3 where
  family := {
    root := 0
    parent d := if d = 0 then none else some 0
    reference _ := .basic
    super _ := none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract _ := false
    name _ := ""
    multiplicity d := if d = 0 then unrestricted else ⟨1, .finite 1⟩ }
  id d := ⟨d.val⟩
  group _ := unrestricted
  authoredAbstract _ := false

def arraySlots2 : Fin 2 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

def arrayPool2 : Identities (Fin 3) (Fin 3) where
  root := 0
  directType x := x
  parent x := if x = 0 then none else some 0

def arrayTrace2 : Trace (Fin 3) (Fin 3) where
  identities := arrayPool2
  live _ := Set.univ
  deref _ _ _ _ := False

def arrayDeclared2 : Fin 3 → Set Modifiers.Modifier
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {.initial, .final}
  | ⟨2, _⟩ => {.initial, .final}

def arrayScopes2 : Fin 3 → Option Nat
  | ⟨0, _⟩ => some 1
  | ⟨1, _⟩ => some 1
  | ⟨2, _⟩ => some 1

private theorem inRange_11_of_unique {α : Type} {P : α → Prop} (a : α) (ha : P a)
    (huniq : ∀ x, P x → x = a) :
    InRange ⟨1, .finite 1⟩ {x : α // P x} := by
  refine ⟨⟨⟨fun _ => ⟨a, ha⟩, fun i j _ => Fin.ext (by
    have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega)⟩⟩,
    ⟨⟨fun _ => ⟨0, by decide⟩,
      fun x y _ => Subtype.ext ((huniq x.val x.property).trans (huniq y.val y.property).symm)⟩⟩⟩

theorem arrayCore2_wf : arrayCore2.WellFormed := by
  constructor
  · decide
  · simp [arrayCore2]
  · intro d p h; fin_cases d <;> simp [arrayCore2] at h
  · intro d e p h; fin_cases d <;> simp [arrayCore2] at h
  · decide
  · decide
  · decide
  · intro d s o a b h; simp [arrayCore2] at h
  · exact ⟨fun d => if d = 0 then 0 else 1, by decide⟩
  · exact ⟨fun _ => 0, by decide⟩
  · intro d e h; exact Fin.ext (congrArg DeclId.value h)
  · intro d; fin_cases d <;> simp [arrayCore2, ValidRange, unrestricted]
  · intro d; trivial
  · decide

theorem arrayTrace2_valid : Structural.Valid arrayCore2 arrayTrace2 := by
  have hident : Structural.IdentitiesValid arrayCore2 arrayTrace2 :=
    ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩
  have hstate : ∀ t, Structural.StateValid arrayCore2 arrayTrace2 t := fun t => by
    refine
      ⟨by dsimp [Configuration.Typed, Trace.raw, Trace.ParentAt, arrayTrace2]; decide,
       by dsimp [Trace.raw, arrayTrace2]; decide,
       by dsimp [Trace.raw, arrayTrace2]; decide,
       by dsimp [Configuration.Inherits, Trace.raw, arrayTrace2]; decide,
       by dsimp [Structural.Abstracts, Trace.raw, arrayTrace2]; decide,
       by dsimp [Configuration.Parents, ExistsUnique, Trace.raw, Trace.ParentAt, arrayTrace2]; decide,
       by intro d b ref; fin_cases d <;> simp [arrayCore2, MCS.ReferenceTo.target] at ref,
       by intro _ _ _ _ _ h; exact False.elim h,
       by intro d o hown; exfalso; cases hown with
          | declared href => fin_cases d <;> simp [arrayCore2] at href
          | inherited _ hsup _ => fin_cases d <;> simp [arrayCore2] at hsup,
       by intro d p hpar x hx
          fin_cases d
          · simp [arrayCore2] at hpar
          · have hp0 : p = 0 := by simp [arrayCore2] at hpar; exact hpar.symm
            subst hp0
            have hx0 : x = 0 := by
              cases hx.2 with
              | refl => rfl
              | tail _ hstep => simp [arrayCore2] at hstep
            subst hx0
            change InRange ⟨1, .finite 1⟩ {y : Fin 3 // (arrayTrace2.raw arrayCore2.toEffectiveCore t).contains 1 0 y}
            refine inRange_11_of_unique 1 ⟨⟨trivial, trivial, by decide⟩, .refl, by decide⟩ ?_
            intro y hy
            cases hy.2.1 with
            | refl => rfl
            | tail _ hstep => simp [arrayCore2] at hstep
          · have hp0 : p = 0 := by simp [arrayCore2] at hpar; exact hpar.symm
            subst hp0
            have hx0 : x = 0 := by
              cases hx.2 with
              | refl => rfl
              | tail _ hstep => simp [arrayCore2] at hstep
            subst hx0
            change InRange ⟨1, .finite 1⟩ {y : Fin 3 // (arrayTrace2.raw arrayCore2.toEffectiveCore t).contains 2 0 y}
            refine inRange_11_of_unique 2 ⟨⟨trivial, trivial, by decide⟩, .refl, by decide⟩ ?_
            intro y hy
            cases hy.2.1 with
            | refl => rfl
            | tail _ hstep => simp [arrayCore2] at hstep,
       by intro d _ _; exact word_inRange_unrestricted,
       by dsimp [Configuration.DeclarationDisjoint, Trace.raw, arrayTrace2]; decide,
       by intro x _
          fin_cases x
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨1, ⟨trivial, trivial, rfl⟩, .refl, by decide⟩
          · exact Relation.ReflTransGen.single ⟨2, ⟨trivial, trivial, rfl⟩, .refl, by decide⟩⟩
  exact ⟨hident, fun _ => trivial, fun _ _ _ _ _ => trivial, hstate⟩

theorem arrayDeclared2_holds : Modifiers.Holds arrayCore2 arrayTrace2 arrayDeclared2 := by
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heff t p hp _
    obtain ⟨a, hanc, ha⟩ := heff
    have had : a = d := by
      cases hanc with
      | refl => rfl
      | tail _ hstep => simp [arrayCore2] at hstep
    rw [had] at ha
    fin_cases d
    · simp [arrayDeclared2] at ha
    · obtain ⟨c, hpar, hpc⟩ := hp
      have hc : c = 0 := by simp [arrayCore2] at hpar; exact hpar.symm
      subst hc
      have hp0 : p = 0 := by
        cases hpc.2 with
        | refl => rfl
        | tail _ hstep => simp [arrayCore2] at hstep
      subst hp0
      exact ⟨1, ⟨trivial, trivial, by decide⟩, .refl, by decide⟩
    · obtain ⟨c, hpar, hpc⟩ := hp
      have hc : c = 0 := by simp [arrayCore2] at hpar; exact hpar.symm
      subst hc
      have hp0 : p = 0 := by
        cases hpc.2 with
        | refl => rfl
        | tail _ hstep => simp [arrayCore2] at hstep
      subst hp0
      exact ⟨2, ⟨trivial, trivial, by decide⟩, .refl, by decide⟩
  · intro _
    exact ⟨fun p => (Modifiers.stable_iff_adjacent _ _).mpr (fun _ _ _ => rfl),
      fun x _ => (Modifiers.stable_iff_adjacent _ _).mpr (fun _ _ _ => rfl)⟩
  · intro _ x _
    exact (Modifiers.stable_iff_adjacent _ _).mpr (fun _ _ _ => rfl)
  · intro _ p
    exact (Modifiers.stable_iff_adjacent _ _).mpr (fun _ _ _ => rfl)

-- [utest->req~behavioral-structural-compatibility~1]
theorem temporal_slice_witness :
    arrayCore2.WellFormed ∧
    Structural.Valid arrayCore2 arrayTrace2 ∧
    Modifiers.Holds arrayCore2 arrayTrace2 arrayDeclared2 ∧
    SlotLeaf arrayCore2.toEffectiveCore arraySlots2 ∧
    WithinScope arrayCore2.toEffectiveCore arrayTrace2 arrayScopes2 ∧
    (⋃ i : Fin 2, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 (arraySlots2 i)).encard = 2 ∧
    (⋃ i : Fin 2, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 (arraySlots2 i)).encard ≤ (2 * 1 : Nat) ∧
    (∀ p, Modifiers.Stable (fun t => p ∈ arrayTrace2.live t) (sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p)) ∧
    (∀ i ∈ sliceFinset 2 0 1, ∀ x,
      arrayCore2.toEffectiveCore.Ancestor (arrayTrace2.identities.directType x) (arraySlots2 i) →
      Modifiers.Stable (fun t => x ∈ arrayTrace2.live t) (sliceDeref arrayCore2 arrayTrace2 arraySlots2 0 1 x)) ∧
    (∀ p, {x | ∃ t, x ∈ sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p t} =
      sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p 0) ∧
    ((2 : Nat) : ENat) ≤ (sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 0 0).encard := by
  have hleaf : SlotLeaf arrayCore2.toEffectiveCore arraySlots2 := by
    refine ⟨?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [arraySlots2]
    · intro i c hanc
      cases hanc with
      | refl => rfl
      | tail _ hstep => simp [arrayCore2] at hstep
  have hdisj := hleaf.disjointSubtypes
  have hever : ∀ d : Fin 3, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 d = {d} := by
    intro d
    ext x
    simp only [TraceSystem.EverLive, arrayTrace2, arrayPool2, Set.mem_ofPred_eq, Set.mem_univ,
      exists_const, true_and, Set.mem_singleton_iff]
    constructor
    · intro hanc
      cases hanc with
      | refl => rfl
      | tail _ hstep => simp [arrayCore2] at hstep
    · rintro rfl; exact .refl
  have hws : WithinScope arrayCore2.toEffectiveCore arrayTrace2 arrayScopes2 := by
    intro d n hdn
    rw [hever d, Set.encard_singleton]
    fin_cases d <;> simp [arrayScopes2] at hdn <;> subst hdn <;> exact le_rfl
  have hcard : (⋃ i : Fin 2, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 (arraySlots2 i)).encard = 2 := by
    have hfull : sliceFinset 2 0 1 = Finset.univ := by decide
    have heq := everLive_slice_encard_eq_sum arrayCore2.toEffectiveCore arrayTrace2 arraySlots2 hdisj 0 1
    rw [everLive_slice_eq_iUnion, hfull] at heq
    simp only [Finset.mem_univ, Set.iUnion_true] at heq
    rw [heq]
    have hfin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hfin2]
    simp [hever, one_add_one_eq_two]
  have hbound := withinScope_array_uniform_bound arrayCore2.toEffectiveCore arrayTrace2 arrayScopes2 hws
    arraySlots2 hdisj 1 (fun i => by fin_cases i <;> rfl)
  have heff_fin : ∀ i ∈ sliceFinset 2 0 1,
      Modifiers.Effective arrayCore2.family arrayDeclared2 (arraySlots2 i) .final := by
    intro i _
    exact Modifiers.effective_own _ _ _ _ (by fin_cases i <;> simp [arraySlots2, arrayDeclared2])
  have heff_init : ∀ i ∈ sliceFinset 2 0 1,
      Modifiers.Effective arrayCore2.family arrayDeclared2 (arraySlots2 i) .initial := by
    intro i _
    exact Modifiers.effective_own _ _ _ _ (by fin_cases i <;> simp [arraySlots2, arrayDeclared2])
  have hfin : ∀ i ∈ sliceFinset 2 0 1, Modifiers.FinalHeads arrayCore2 arrayTrace2 (arraySlots2 i) :=
    fun i hi => ((arrayDeclared2_holds (arraySlots2 i)).2.1 (heff_fin i hi)).1
  have hfr : ∀ i ∈ sliceFinset 2 0 1, Modifiers.FinalRef arrayCore2 arrayTrace2 (arraySlots2 i) :=
    fun i hi => ((arrayDeclared2_holds (arraySlots2 i)).2.1 (heff_fin i hi)).2
  have hinit : ∀ i ∈ sliceFinset 2 0 1, Modifiers.Initial arrayCore2 arrayTrace2 (arraySlots2 i) :=
    fun i hi => (arrayDeclared2_holds (arraySlots2 i)).1 (heff_init i hi)
  have hcollapse : ∀ p, {x | ∃ t, x ∈ sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p t} =
      sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p 0 :=
    slice_final_staticParent_everLiveUnder_eq_zero arrayCore2 arrayTrace2 arrayDeclared2
      arrayTrace2_valid arrayDeclared2_holds arraySlots2 0 1 0
      (fun i => by fin_cases i <;> rfl) heff_fin StaticFinalChain.root
  have hbirth := slice_initial_at_birth arrayCore2 arrayTrace2 arraySlots2 0 1 0
    (fun i _ => by fin_cases i <;> rfl) hinit
    (t := 0) (p := 0) ⟨trivial, .refl⟩ ⟨trivial, Or.inl rfl⟩
  have hcard2 : (sliceFinset 2 0 1).card = 2 := by decide
  refine ⟨arrayCore2_wf, arrayTrace2_valid, arrayDeclared2_holds, hleaf, hws, hcard, hbound,
    slice_finalHeads_stable arrayCore2 arrayTrace2 arraySlots2 0 1 hfin,
    fun i hi x hx => slice_finalRef_stable arrayCore2 arrayTrace2 arraySlots2 hdisj 0 1 hfr hi hx,
    hcollapse, ?_⟩
  simpa [hcard2] using hbirth.2.2 hdisj

/-- Kernel-checked empty-slice neutral aggregate & `.dref` witness:
both reversed slices (`3..1` where `hi < lo`) and zero-length arrays (`n = 0`)
retain typed empty semantics:
- `Fold.sum.eval = some 0` and `Fold.product.eval = some 1` (even under an
  everywhere-undefined valuation `fun _ => none`), and
- `sliceDeref = ∅` rather than failing typechecking as untyped `noclafer`. -/
-- [utest->req~behavioral-integer-aggregates~1]
-- [utest->req~behavioral-structural-compatibility~1]
theorem empty_slice_neutral_and_dref_witness :
    let emptySlots : Fin 0 → Set Nat := Fin.elim0
    let emptyDeclSlots : Fin 0 → Fin 3 := Fin.elim0
    let undefVal : Nat → Option Int := fun _ => none
    Fold.sum.eval (balancedUnion (slice slotSet4 3 1)) valOfSlot = some 0 ∧
    Fold.product.eval (balancedUnion (slice slotSet4 3 1)) valOfSlot = some 1 ∧
    Fold.sum.eval (balancedUnion (slice emptySlots 0 2)) undefVal = some 0 ∧
    Fold.product.eval (balancedUnion (slice emptySlots 0 2)) undefVal = some 1 ∧
    sliceDeref arrayCore2 arrayTrace2 arraySlots2 3 1 1 0 = ∅ ∧
    sliceDeref arrayCore2 arrayTrace2 emptyDeclSlots 0 1 1 0 = ∅ :=
  ⟨empty_slice_fold_eq_identity .sum slotSet4 3 1 (Or.inl (by decide)) valOfSlot,
   empty_slice_fold_eq_identity .product slotSet4 3 1 (Or.inl (by decide)) valOfSlot,
   empty_slice_fold_eq_identity .sum Fin.elim0 0 2 (Or.inr rfl) (fun _ => none),
   empty_slice_fold_eq_identity .product Fin.elim0 0 2 (Or.inr rfl) (fun _ => none),
   empty_slice_dref_eq_empty arrayCore2 arrayTrace2 arraySlots2 3 1 (Or.inl (by decide)) 1 0,
   empty_slice_dref_eq_empty arrayCore2 arrayTrace2 Fin.elim0 0 1 (Or.inr rfl) 1 0⟩

end Clafer.Behavioral.IndexedSequenceExamples
