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
4. Static `for i in lo..hi` inclusive unrolling (including empty `lo > hi`).
5. Alpha-hygiene counterexample showing that checking only `ownNames` collides
   with an inherited `superScope` name (`"x_0"` from `Base`) and overwrites an
   unrelated declaration, contrasted with full `ownNames ∪ superNames` hygiene
   and demand-driven monomorphization memoization.
6. Full `AbstractMultiplicity.Valid` boundary witness proving per-monomorph
   independent multiplicity (`Word_8 1..2`, `Word_16 1..2`) and single shared
   abstract multiplicity (`Word 1..2`) separate in both directions (`2+2` and `2+0`).
7. Full `Structural.Valid` temporal witness for additive `EverLive`/`WithinScope`
   decomposition and per-slot `initial`/`final` slice preservation.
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
    rw [ncard_balancedUnion_slice slotSet4 slotSet4_disjoint hfin 0 2]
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

/-! ## 4. Static `for`-loop inclusive unrolling -/

-- [utest->req~behavioral-structural-compatibility~1]
theorem for_loop_unroll_witness :
    forRange 1 3 = [1, 2, 3] ∧
    forRange 3 1 = [] ∧
    unrollConj 1 3 (fun i => i < 4) ∧
    unrollConj 3 1 (fun _ => False) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [unrollConj_iff]; intro i hi; omega
  · rw [unrollConj_empty_of_gt (by decide)]; trivial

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

/-- Demand-driven monomorphization memoization witness: repeated requests for
`Word<8>` reuse the cached mangled name without duplicating entries, while
`Word<16>` allocates a distinct fresh name avoiding `subScopeEnv.visibleNames`. -/
-- [utest->req~behavioral-structural-compatibility~1]
theorem mono_memoization_witness :
    let mangle : SpecKey String String → String :=
      fun k => k.argKeys.foldl (fun acc a => acc ++ "_" ++ a) ("mono__" ++ k.template)
    let k8 : SpecKey String String := ⟨"Word", ["8"]⟩
    let k16 : SpecKey String String := ⟨"Word", ["16"]⟩
    let r1 := (MonoTable.mk ([] : List (SpecKey String String × String))).request mangle k8
    let r2 := r1.1.request mangle k8
    let r3 := r2.1.request mangle k16
    r1.2 = "mono__Word_8" ∧
    r2 = (r1.1, "mono__Word_8") ∧
    r3.2 = "mono__Word_16" ∧
    r3.1.entries.length = 2 ∧
    r1.2 ≠ r3.2 := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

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

-- [utest->req~behavioral-structural-compatibility~1]
theorem temporal_slice_witness :
    SlotLeaf arrayCore2.toEffectiveCore arraySlots2 ∧
    WithinScope arrayCore2.toEffectiveCore arrayTrace2 arrayScopes2 ∧
    (⋃ i : Fin 2, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 (arraySlots2 i)).encard = 2 ∧
    (⋃ i : Fin 2, TraceSystem.EverLive arrayCore2.toEffectiveCore arrayTrace2 (arraySlots2 i)).encard ≤ (2 * 1 : Nat) ∧
    (∀ p, Modifiers.Stable (fun t => p ∈ arrayTrace2.live t) (sliceHeads arrayCore2 arrayTrace2 arraySlots2 0 1 p)) ∧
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
  have hfin : ∀ i ∈ sliceFinset 2 0 1, Modifiers.FinalHeads arrayCore2 arrayTrace2 (arraySlots2 i) := by
    intro i _ p
    rw [Modifiers.stable_iff_adjacent]
    intro t _ _
    rfl
  have hinit : ∀ i ∈ sliceFinset 2 0 1, Modifiers.Initial arrayCore2 arrayTrace2 (arraySlots2 i) := by
    intro i _ t p hp _
    obtain ⟨c, hpar, hpc⟩ := hp
    have hc : c = 0 := by
      fin_cases i <;> simp [arraySlots2, arrayCore2] at hpar <;> exact hpar.symm
    subst hc
    have hp0 : p = 0 := by
      have hanc := hpc.2
      cases hanc with
      | refl => rfl
      | tail _ hstep => simp [arrayCore2] at hstep
    subst hp0
    refine ⟨arraySlots2 i, ?_⟩
    fin_cases i <;>
      refine ⟨⟨trivial, trivial, by decide⟩, .refl, by decide⟩
  have hbirth := slice_initial_at_birth arrayCore2 arrayTrace2 arraySlots2 0 1 0
    (fun i _ => by fin_cases i <;> rfl) hinit
    (t := 0) (p := 0) ⟨trivial, .refl⟩ ⟨trivial, Or.inl rfl⟩
  have hcard2 : (sliceFinset 2 0 1).card = 2 := by decide
  refine ⟨hleaf, hws, hcard, hbound, slice_finalHeads_stable arrayCore2 arrayTrace2 arraySlots2 0 1 hfin, ?_⟩
  simpa [hcard2] using hbirth.2.2 hdisj

end Clafer.Behavioral.IndexedSequenceExamples
