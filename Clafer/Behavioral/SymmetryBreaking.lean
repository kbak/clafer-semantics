module

public import Clafer.Behavioral.CapacityPoolRestriction
public import Clafer.Behavioral.Lasso
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Basic

/-!
# Symmetry breaking for shared `abstract` / `abstract final` clafers (#444)

Formalizes the two temporal symmetry-breaking mechanisms used for shared `abstract`
and `abstract final` child clafers under T1 fixed-parent `Identities`:

1. **Mechanism 1 — Static per-parent atom partitioning (`DisjointParentSlices`):**
   For a child declaration `d` under static parent blocks with per-parent upper bound
   `H` and total budget `∑ b, blockSize b * H ≤ poolSize`, contiguous disjoint slices
   of `Fin poolSize` allocate `blockSize b * H` atoms to each owner block (canonicalizing
   each child to a unique atom when `blockSize b = 1` and `H = 1`). Any valid trace
   whose per-parent `EverLiveUnder` counts fit `≤ H` (in particular any `final` child
   under a `StaticFinalChain` with `card.high ≤ H`) transports via a type- and
   parent-preserving bijection (`Equiv.Perm U`) and `CarrierEmbedding` into the
   disjoint-slice partitioned pool, preserving `Structural.Valid`, `Modifiers.Holds`,
   `WithinScope`, and `Properties.Model.Asserts` / `Model.Possible` for any
   `EmbeddingEquivariantObs` (instantiated for `Observation.sets`).
2. **Mechanism 2 — Temporal first-appearance sibling-slot ordering (`Releases` ↔ lex):**
   - Exact equivalence between pure-future weak LTL `Releases` and `WithTop Nat`
     `firstAppear` ordering (handling reappearance after death, never-alive atoms `⊤`,
     and finite-prefix equivalence on `Lasso` unfoldings):
     * Single parent:
       `Releases prevAlive (fun t => currAlive t → prevAlive t) ↔ firstAppear prevAlive ≤ firstAppear currAlive`.
     * Multiple ordered parents with time-invariant tie-breaker `ok`:
       `Releases (fun t => prevAlive t ∧ (currAlive t → ok)) (fun t => currAlive t → prevAlive t ∧ ok)`
       `↔ (firstAppear prevAlive < firstAppear currAlive) ∨ (firstAppear prevAlive = firstAppear currAlive ∧ (firstAppear currAlive ≠ ⊤ → ok))`,
       plus the simplification `Releases prevAlive (fun t => currAlive t → prevAlive t ∧ ok)`
       derived from the general non-strict `Releases` law `Releases (φ ∧ ψ) ψ ↔ Releases φ ψ`,
       and proof that unconditional `Releases (prevAlive ∧ ok) ...` is too strong.
   - Canonical representative existence: for any finite sibling pool `Fin m` with fixed
     ordered parents and `card.high ≤ 1`, there exists `π : Equiv.Perm (Fin m)` sorting
     siblings into lexicographic `(firstAppear, parentOrder)` order so every adjacent
     pair satisfies the multi-parent `Releases` predicate (and for arbitrary `card.high`,
     the non-strict `≤` variant still holds).
   - End-to-end `Model.Asserts` and `Model.Possible` preservation via `transportTrace`
     for both arbitrary `EmbeddingEquivariantObs` and concrete `Observation.sets`.
-/

@[expose] public section
namespace Clafer.Behavioral.SymmetryBreaking

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.CapacityBounds
open Clafer.Semantics

universe u v

/-! ## 1. Carrier permutations, identity transport, and slot permutations -/

section CarrierPermutations

-- [impl->req~behavioral-identities~1]
/-- Push an `Identities` pool forward along a carrier permutation `π : Equiv.Perm U`.
Preserves `IdentitiesValidPool`, and induces a full `PoolEmbedding` on `Set.univ`. -/
def permuteIdentities {k : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (π : Equiv.Perm U) : Identities (Fin k) U where
  root := π ids.root
  directType y := ids.directType (π.symm y)
  parent y := (ids.parent (π.symm y)).map π

-- [proof->req~behavioral-identities~1]
theorem permuteIdentities_valid {k : Nat} {U : Type u} {m : Structural.Core k}
    {ids : Identities (Fin k) U} (hids : IdentitiesValidPool m ids) (π : Equiv.Perm U) :
    IdentitiesValidPool m (permuteIdentities ids π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [toTrace, permuteIdentities] using hids.root_type
  · intro y hy
    simp only [toTrace, permuteIdentities] at hy
    have h := hids.root_only (π.symm y) hy
    simpa [toTrace, permuteIdentities] using congrArg π h
  · intro y
    simpa [toTrace, permuteIdentities] using hids.concrete (π.symm y)
  · have hrt : ids.parent ids.root = none := hids.root_parent
    simp [toTrace, permuteIdentities, hrt]
  · intro y hne
    have hne' : π.symm y ≠ ids.root := by
      intro h
      exact hne (by simpa [toTrace, permuteIdentities] using congrArg π h)
    obtain ⟨p, hp⟩ := hids.parent_exists (π.symm y) hne'
    have hp' : ids.parent (π.symm y) = some p := hp
    exact ⟨π p, by simp [toTrace, permuteIdentities, hp']⟩
  · intro y q hq
    simp only [toTrace, permuteIdentities, Option.map_eq_some_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simpa [toTrace, permuteIdentities] using hids.parent_typed (π.symm y) p hp

/-- Any carrier permutation `π` induces a full `PoolEmbedding` from `ids` into
`permuteIdentities ids π`. -/
def permuteIdentities_poolEmbedding {k : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (π : Equiv.Perm U) :
    PoolEmbedding ids (permuteIdentities ids π) where
  toFun := π
  root_mem := trivial
  injOn := π.injective.injOn
  map_root := rfl
  map_type x _ := by simp [permuteIdentities]
  map_parent x _ p hp := ⟨trivial, by simp [permuteIdentities, hp]⟩

theorem permuteIdentities_directType_eq {k : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (π : Equiv.Perm U)
    (htype : ∀ x, ids.directType (π x) = ids.directType x) :
    (permuteIdentities ids π).directType = ids.directType := by
  funext y
  simpa [permuteIdentities] using (htype (π.symm y)).symm

theorem permuteIdentities_eq_self {k : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (π : Equiv.Perm U)
    (hroot : π ids.root = ids.root)
    (htype : ∀ x, ids.directType (π x) = ids.directType x)
    (hpar : ∀ x, (ids.parent x).map π = ids.parent (π x)) :
    permuteIdentities ids π = ids := by
  cases ids with
  | mk r dt par =>
    simp only [permuteIdentities] at hroot htype hpar ⊢
    congr 1
    · funext y; simpa using (htype (π.symm y)).symm
    · funext y; simpa using hpar (π.symm y)

theorem transportTrace_perm_live_iff {k : Nat} {U : Type u}
    (ids₂ : Identities (Fin k) U) (π : Equiv.Perm U) (τ : Trace (Fin k) U)
    (t : Nat) (y : U) :
    y ∈ (transportTrace ids₂ π τ).live t ↔ π.symm y ∈ τ.live t := by
  constructor
  · rintro ⟨x, hxt, rfl⟩; simpa using hxt
  · intro hy; exact ⟨π.symm y, hy, π.apply_symm_apply y⟩

-- [impl->req~behavioral-identities~1]
/-- Lift a permutation `π : Equiv.Perm (Fin m)` of a finite embedded slot list
`slots : Fin m ↪ U` to a full carrier permutation `Equiv.Perm U` fixing every element
outside `Set.range slots`. -/
noncomputable def slotPerm {U : Type u} {m : Nat}
    (slots : Fin m ↪ U) (π : Equiv.Perm (Fin m)) : Equiv.Perm U := by
  classical
  let toF : U → U := fun x =>
    if h : ∃ i, slots i = x then slots (π (Classical.choose h)) else x
  let invF : U → U := fun x =>
    if h : ∃ i, slots i = x then slots (π.symm (Classical.choose h)) else x
  have hto_slot : ∀ i, toF (slots i) = slots (π i) := fun i => by
    have h : ∃ j, slots j = slots i := ⟨i, rfl⟩
    have hch : Classical.choose h = i := slots.injective (Classical.choose_spec h)
    simp only [toF, dite_eq_left_of_eq_true (eq_true h), hch]
  have hinv_slot : ∀ i, invF (slots i) = slots (π.symm i) := fun i => by
    have h : ∃ j, slots j = slots i := ⟨i, rfl⟩
    have hch : Classical.choose h = i := slots.injective (Classical.choose_spec h)
    simp only [invF, dite_eq_left_of_eq_true (eq_true h), hch]
  have hto_out : ∀ x, x ∉ Set.range slots → toF x = x := fun x hx => by
    have h : ¬ ∃ i, slots i = x := fun hi => hx hi
    simp only [toF, dite_eq_right_iff]
    exact fun hi => absurd hi h
  have hinv_out : ∀ x, x ∉ Set.range slots → invF x = x := fun x hx => by
    have h : ¬ ∃ i, slots i = x := fun hi => hx hi
    simp only [invF, dite_eq_right_iff]
    exact fun hi => absurd hi h
  refine ⟨toF, invF, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.range slots
    · obtain ⟨i, rfl⟩ := hx
      rw [hto_slot i, hinv_slot (π i), π.symm_apply_apply]
    · rw [hto_out x hx, hinv_out x hx]
  · intro x
    by_cases hx : x ∈ Set.range slots
    · obtain ⟨i, rfl⟩ := hx
      rw [hinv_slot i, hto_slot (π.symm i), π.apply_symm_apply]
    · rw [hinv_out x hx, hto_out x hx]

-- [proof->req~behavioral-identities~1]
@[simp] theorem slotPerm_apply_slot {U : Type u} {m : Nat}
    (slots : Fin m ↪ U) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    slotPerm slots π (slots i) = slots (π i) := by
  classical
  change (if h : ∃ j, slots j = slots i then slots (π (Classical.choose h)) else slots i) =
    slots (π i)
  have h : ∃ j, slots j = slots i := ⟨i, rfl⟩
  have hch : Classical.choose h = i := slots.injective (Classical.choose_spec h)
  simp only [dite_eq_left_of_eq_true (eq_true h), hch]

@[simp] theorem slotPerm_symm_apply_slot {U : Type u} {m : Nat}
    (slots : Fin m ↪ U) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (slotPerm slots π).symm (slots i) = slots (π.symm i) := by
  classical
  change (if h : ∃ j, slots j = slots i then slots (π.symm (Classical.choose h)) else slots i) =
    slots (π.symm i)
  have h : ∃ j, slots j = slots i := ⟨i, rfl⟩
  have hch : Classical.choose h = i := slots.injective (Classical.choose_spec h)
  simp only [dite_eq_left_of_eq_true (eq_true h), hch]

theorem slotPerm_apply_of_notMem {U : Type u} {m : Nat}
    (slots : Fin m ↪ U) (π : Equiv.Perm (Fin m)) {x : U} (hx : x ∉ Set.range slots) :
    slotPerm slots π x = x := by
  classical
  change (if h : ∃ j, slots j = x then slots (π (Classical.choose h)) else x) = x
  rw [dite_eq_right_iff]
  exact fun h => absurd h hx

theorem slotPerm_symm_apply_of_notMem {U : Type u} {m : Nat}
    (slots : Fin m ↪ U) (π : Equiv.Perm (Fin m)) {x : U} (hx : x ∉ Set.range slots) :
    (slotPerm slots π).symm x = x := by
  classical
  change (if h : ∃ j, slots j = x then slots (π.symm (Classical.choose h)) else x) = x
  rw [dite_eq_right_iff]
  exact fun h => absurd h hx

theorem slotPerm_preserves_directType {k m : Nat} {U : Type u}
    (ids : Identities (Fin k) U) (slots : Fin m ↪ U) (d : Fin k)
    (hd : ∀ i, ids.directType (slots i) = d) (π : Equiv.Perm (Fin m)) (x : U) :
    ids.directType (slotPerm slots π x) = ids.directType x := by
  by_cases hx : x ∈ Set.range slots
  · obtain ⟨i, rfl⟩ := hx
    rw [slotPerm_apply_slot, hd, hd]
  · rw [slotPerm_apply_of_notMem slots π hx]

end CarrierPermutations

/-! ## 2. Mechanism 1: Static per-parent atom partitioning (`DisjointParentSlices`) -/

section StaticPartitioning

-- [impl->req~behavioral-identities~1]
/-- Contiguous prefix-sum offset for block `b : Fin P` with slice lengths `len`. -/
def sliceOffset {P : Nat} (len : Fin P → Nat) (b : Fin P) : Nat :=
  ∑ i ∈ Finset.univ.filter (fun j : Fin P => j < b), len i

-- [proof->req~behavioral-identities~1]
theorem sliceOffset_add_le_offset {P : Nat} (len : Fin P → Nat) {b₁ b₂ : Fin P} (hlt : b₁ < b₂) :
    sliceOffset len b₁ + len b₁ ≤ sliceOffset len b₂ := by
  classical
  have hsub : insert b₁ (Finset.univ.filter (fun j : Fin P => j < b₁)) ⊆
      Finset.univ.filter (fun j : Fin P => j < b₂) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hjlt
    · exact hlt
    · exact lt_trans hjlt hlt
  have hnotmem : b₁ ∉ Finset.univ.filter (fun j : Fin P => j < b₁) := by
    simp
  calc sliceOffset len b₁ + len b₁
      = len b₁ + ∑ i ∈ Finset.univ.filter (fun j : Fin P => j < b₁), len i := Nat.add_comm _ _
    _ = ∑ i ∈ insert b₁ (Finset.univ.filter (fun j : Fin P => j < b₁)), len i :=
        (Finset.sum_insert hnotmem).symm
    _ ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin P => j < b₂), len i :=
        Finset.sum_le_sum_of_subset hsub

theorem sliceOffset_add_le_sum {P : Nat} (len : Fin P → Nat) (b : Fin P) :
    sliceOffset len b + len b ≤ ∑ i : Fin P, len i := by
  classical
  have hnotmem : b ∉ Finset.univ.filter (fun j : Fin P => j < b) := by simp
  calc sliceOffset len b + len b
      = len b + ∑ i ∈ Finset.univ.filter (fun j : Fin P => j < b), len i := Nat.add_comm _ _
    _ = ∑ i ∈ insert b (Finset.univ.filter (fun j : Fin P => j < b)), len i :=
        (Finset.sum_insert hnotmem).symm
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin P)), len i :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sliceOffset_const {P : Nat} (H : Nat) (b : Fin P) :
    sliceOffset (fun _ : Fin P => H) b = b.val * H := by
  classical
  have hcard : (Finset.univ.filter (fun j : Fin P => j < b)).card = b.val := by
    let f : Fin b.val ↪ Fin P :=
      ⟨fun i => ⟨i.val, lt_trans i.isLt b.isLt⟩,
       fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
    have heq : Finset.univ.filter (fun j : Fin P => j < b) = Finset.univ.map f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hlt
        exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.isLt
    rw [heq, Finset.card_map, Finset.card_fin]
  simp [sliceOffset, hcard]

-- [impl->req~behavioral-identities~1]
/-- Disjoint-slice partition of a flat child atom pool `Fin poolSize` across `P`
static parent blocks with sizes `blockSize : Fin P → Nat` and per-parent upper
bound `H`, valid whenever `∑ b, blockSize b * H ≤ poolSize`. -/
def DisjointParentSlices {P : Nat} (blockSize : Fin P → Nat) (H poolSize : Nat)
    (_hfit : ∑ b : Fin P, blockSize b * H ≤ poolSize) (b : Fin P) : Set (Fin poolSize) :=
  let len := fun i : Fin P => blockSize i * H
  {a : Fin poolSize | sliceOffset len b ≤ a.val ∧ a.val < sliceOffset len b + len b}

/-- Uniform singleton-block specialization (`blockSize b = 1`, `P * H ≤ poolSize`):
parent `b : Fin P` owns slice `[b * H, (b + 1) * H)` inside `Fin poolSize`. -/
def uniformParentSlices (P H poolSize : Nat) (hfit : P * H ≤ poolSize) (b : Fin P) :
    Set (Fin poolSize) :=
  DisjointParentSlices (fun _ => 1) H poolSize (by simpa using hfit) b

-- [proof->req~behavioral-identities~1]
theorem disjointParentSlices_pairwiseDisjoint {P : Nat} (blockSize : Fin P → Nat)
    (H poolSize : Nat) (hfit : ∑ b : Fin P, blockSize b * H ≤ poolSize)
    {b₁ b₂ : Fin P} (hne : b₁ ≠ b₂) :
    Disjoint (DisjointParentSlices blockSize H poolSize hfit b₁)
      (DisjointParentSlices blockSize H poolSize hfit b₂) := by
  rw [Set.disjoint_left]
  intro a ha₁ ha₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := sliceOffset_add_le_offset (fun i => blockSize i * H) hlt
    exact absurd (lt_of_lt_of_le ha₁.2 h) (not_lt_of_ge ha₂.1)
  · have h := sliceOffset_add_le_offset (fun i => blockSize i * H) hgt
    exact absurd (lt_of_lt_of_le ha₂.2 h) (not_lt_of_ge ha₁.1)

theorem disjointParentSlices_encard {P : Nat} (blockSize : Fin P → Nat)
    (H poolSize : Nat) (hfit : ∑ b : Fin P, blockSize b * H ≤ poolSize) (b : Fin P) :
    (DisjointParentSlices blockSize H poolSize hfit b).encard = ((blockSize b * H : Nat) : ENat) := by
  let len := fun i : Fin P => blockSize i * H
  have hbound : sliceOffset len b + len b ≤ poolSize :=
    le_trans (sliceOffset_add_le_sum len b) hfit
  let toF : Fin (len b) → {a : Fin poolSize // a ∈ DisjointParentSlices blockSize H poolSize hfit b} :=
    fun i => ⟨⟨sliceOffset len b + i.val, by omega⟩, ⟨Nat.le_add_right _ _, by
      change sliceOffset len b + i.val < sliceOffset len b + len b
      exact Nat.add_lt_add_left i.isLt _⟩⟩
  let invF : {a : Fin poolSize // a ∈ DisjointParentSlices blockSize H poolSize hfit b} → Fin (len b) :=
    fun a => ⟨a.val.val - sliceOffset len b, by
      have ha : sliceOffset len b ≤ a.val.val ∧ a.val.val < sliceOffset len b + len b := a.property
      omega⟩
  have heqv : {a : Fin poolSize // a ∈ DisjointParentSlices blockSize H poolSize hfit b} ≃ Fin (len b) :=
    ⟨invF, toF,
     fun a => Subtype.ext (Fin.ext (by
       have ha : sliceOffset len b ≤ a.val.val ∧ a.val.val < sliceOffset len b + len b := a.property
       dsimp [toF, invF]; omega)),
     fun i => Fin.ext (by dsimp [toF, invF]; omega)⟩
  rw [← ENat.card_coe_set_eq, ENat.card_congr heqv]
  simp [len]

theorem uniformParentSlices_mem_iff (P H poolSize : Nat) (hfit : P * H ≤ poolSize)
    (b : Fin P) (a : Fin poolSize) :
    a ∈ uniformParentSlices P H poolSize hfit b ↔ b.val * H ≤ a.val ∧ a.val < b.val * H + H := by
  simp only [uniformParentSlices, DisjointParentSlices, one_mul, Set.mem_ofPred_eq,
    sliceOffset_const]

theorem uniformParentSlices_encard (P H poolSize : Nat) (hfit : P * H ≤ poolSize) (b : Fin P) :
    (uniformParentSlices P H poolSize hfit b).encard = (H : ENat) := by
  unfold uniformParentSlices
  simpa using disjointParentSlices_encard (fun _ : Fin P => 1) H poolSize (by simpa using hfit) b

/-- When `blockSize b = 1` and `cardHigh = 1`, each parent block's slice is a
canonical singleton atom. -/
theorem uniformParentSlices_singleton_canonical (P poolSize : Nat) (hfit : P * 1 ≤ poolSize)
    (b : Fin P) :
    uniformParentSlices P 1 poolSize hfit b = {⟨b.val, by omega⟩} := by
  ext a
  rw [uniformParentSlices_mem_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Fin.ext (by change a.val = b.val; omega)
  · rintro rfl
    change b.val * 1 ≤ b.val ∧ b.val < b.val * 1 + 1
    omega

private theorem finset_sum_mul_right {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Nat) (H : Nat) :
    (∑ i ∈ s, f i) * H = ∑ i ∈ s, f i * H := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Nat.add_mul, ih, Finset.sum_insert ha]

theorem sliceOffset_mul_right {P : Nat} (len : Fin P → Nat) (H : Nat) (b : Fin P) :
    sliceOffset (fun i => len i * H) b = sliceOffset len b * H := by
  unfold sliceOffset
  exact (finset_sum_mul_right _ len H).symm

-- [impl->req~behavioral-identities~1]
/-- Flattened parent index in `Fin (∑ j, blockSize j)` for local index `i : Fin (blockSize b)`
within static parent block `b : Fin P`. -/
def flatBlockIndex {P : Nat} (blockSize : Fin P → Nat) (b : Fin P) (i : Fin (blockSize b)) :
    Fin (∑ j : Fin P, blockSize j) :=
  ⟨sliceOffset blockSize b + i.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (sliceOffset_add_le_sum blockSize b)⟩

-- [proof->req~behavioral-identities~1]
theorem flatBlockIndex_injective {P : Nat} (blockSize : Fin P → Nat) :
    Function.Injective (fun p : (b : Fin P) × Fin (blockSize b) =>
      flatBlockIndex blockSize p.1 p.2) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
  have hval : sliceOffset blockSize b₁ + i₁.val = sliceOffset blockSize b₂ + i₂.val :=
    congrArg Fin.val heq
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := sliceOffset_add_le_offset blockSize hlt
      have hi1 := i₁.isLt
      omega
    · have h := sliceOffset_add_le_offset blockSize hgt
      have hi2 := i₂.isLt
      omega
  subst hb
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  rfl

/-- Flattening bridge (containment): for each parent block `b` and local index
`i : Fin (blockSize b)`, the uniform `H`-atom sub-slice at flattened parent index
`flatBlockIndex blockSize b i` is contained in the weighted block slice
`DisjointParentSlices blockSize H poolSize hfit b`. -/
theorem uniformParentSlices_flatBlockIndex_subset {P : Nat} (blockSize : Fin P → Nat)
    (H poolSize : Nat) (hfit : ∑ j : Fin P, blockSize j * H ≤ poolSize)
    (b : Fin P) (i : Fin (blockSize b)) :
    uniformParentSlices (∑ j : Fin P, blockSize j) H poolSize
        (by rwa [finset_sum_mul_right]) (flatBlockIndex blockSize b i) ⊆
      DisjointParentSlices blockSize H poolSize hfit b := by
  intro a ha
  rw [uniformParentSlices_mem_iff] at ha
  rcases ha with ⟨hlo, hhi⟩
  change sliceOffset (fun j => blockSize j * H) b ≤ a.val ∧
    a.val < sliceOffset (fun j => blockSize j * H) b + blockSize b * H
  rw [sliceOffset_mul_right]
  have hflat : (flatBlockIndex blockSize b i).val = sliceOffset blockSize b + i.val := rfl
  rw [hflat, Nat.add_mul] at hlo hhi
  have hi_le : i.val * H + H ≤ blockSize b * H := by
    have h1 : (i.val + 1) * H ≤ blockSize b * H := Nat.mul_le_mul_right H i.isLt
    simpa [Nat.add_mul] using h1
  omega

/-- Flattening bridge (exact union): each weighted block slice
`DisjointParentSlices blockSize H poolSize hfit b` is the exact union of the
`uniformParentSlices (∑ j, blockSize j) H poolSize` sub-slices indexed by
`flatBlockIndex blockSize b i` for `i : Fin (blockSize b)`. -/
theorem disjointParentSlices_eq_iUnion_uniform {P : Nat} (blockSize : Fin P → Nat)
    (H poolSize : Nat) (hfit : ∑ j : Fin P, blockSize j * H ≤ poolSize) (b : Fin P) :
    DisjointParentSlices blockSize H poolSize hfit b =
      ⋃ i : Fin (blockSize b),
        uniformParentSlices (∑ j : Fin P, blockSize j) H poolSize
          (by rwa [finset_sum_mul_right]) (flatBlockIndex blockSize b i) := by
  apply Set.Subset.antisymm
  · intro a ha
    change sliceOffset (fun j => blockSize j * H) b ≤ a.val ∧
      a.val < sliceOffset (fun j => blockSize j * H) b + blockSize b * H at ha
    rw [sliceOffset_mul_right] at ha
    rcases ha with ⟨hlo, hhi⟩
    have hHpos : 0 < H := by
      rcases Nat.eq_zero_or_pos H with rfl | hpos
      · simp at hhi
      · exact hpos
    let off : Nat := a.val - sliceOffset blockSize b * H
    have hoff_lt : off < blockSize b * H := by omega
    have hq_lt : off / H < blockSize b := by
      have : off / H * H ≤ off := Nat.div_mul_le_self off H
      by_contra hge
      have hle : blockSize b ≤ off / H := Nat.le_of_not_lt hge
      have hmul : blockSize b * H ≤ off / H * H := Nat.mul_le_mul_right H hle
      omega
    refine Set.mem_iUnion.mpr ⟨⟨off / H, hq_lt⟩, ?_⟩
    rw [uniformParentSlices_mem_iff]
    have hflat : (flatBlockIndex blockSize b ⟨off / H, hq_lt⟩).val =
        sliceOffset blockSize b + off / H := rfl
    rw [hflat, Nat.add_mul]
    have hdivmod : H * (off / H) + off % H = off := Nat.div_add_mod off H
    have hmod_lt : off % H < H := Nat.mod_lt off hHpos
    have hcomm : off / H * H = H * (off / H) := Nat.mul_comm _ _
    omega
  · exact Set.iUnion_subset
      (fun i => uniformParentSlices_flatBlockIndex_subset blockSize H poolSize hfit b i)

/-- A static disjoint-slice parent partition for declaration `d` under `P` static
`c`-parents `parents : Fin P ↪ U` using a flat child atom pool `atoms : Fin poolSize ↪ U`
with `P * H ≤ poolSize`. Every atom in slice `b` has fixed parent `parents b` in `idsPart`. -/
structure DisjointSlicePool {k P poolSize : Nat} (U : Type u)
    (m : Structural.Core k) (d c : Fin k) (H : Nat) where
  parents : Fin P ↪ U
  atoms : Fin poolSize ↪ U
  hfit : P * H ≤ poolSize
  idsPart : Identities (Fin k) U
  validPart : IdentitiesValidPool m idsPart
  parent_eq : m.family.parent d = some c
  atoms_type : ∀ a : Fin poolSize, idsPart.directType (atoms a) = d
  slice_parent : ∀ (b : Fin P) (a : Fin poolSize),
    a ∈ uniformParentSlices P H poolSize hfit b →
    idsPart.parent (atoms a) = some (parents b)

private theorem extend_inj_fin_to_perm {n : Nat} {S : Finset (Fin n)}
    (g : {x // x ∈ S} → Fin n) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin n), ∀ (x : Fin n) (hx : x ∈ S), π x = g ⟨x, hx⟩ := by
  classical
  let T : Finset (Fin n) := S.attach.image g
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_attach]
  have hcomp_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hT_card]
  let eqComp : {x // x ∈ Finset.univ \ S} ≃ {y // y ∈ Finset.univ \ T} :=
    (Finset.equivFin (Finset.univ \ S)).trans
      ((Fin.castOrderIso hcomp_card).toEquiv.trans (Finset.equivFin (Finset.univ \ T)).symm)
  have hmemT : ∀ x (hx : x ∈ S), g ⟨x, hx⟩ ∈ T := fun x hx =>
    Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  let toF : Fin n → Fin n := fun x =>
    if hx : x ∈ S then g ⟨x, hx⟩
    else (eqComp ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val
  have hto_inj : Function.Injective toF := by
    intro x₁ x₂ heq
    by_cases h₁ : x₁ ∈ S <;> by_cases h₂ : x₂ ∈ S
    · simp only [toF, dite_eq_left_of_eq_true (eq_true h₁),
        dite_eq_left_of_eq_true (eq_true h₂)] at heq
      exact congrArg Subtype.val (hg heq)
    · exfalso
      simp only [toF, dite_eq_left_of_eq_true (eq_true h₁),
        dite_eq_right_of_eq_false (eq_false h₂)] at heq
      have h1T : g ⟨x₁, h₁⟩ ∈ T := hmemT x₁ h₁
      have h2nT : (eqComp ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂, h₂⟩⟩).val ∉ T :=
        (Finset.mem_sdiff.mp (eqComp ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂, h₂⟩⟩).property).2
      exact h2nT (heq ▸ h1T)
    · exfalso
      simp only [toF, dite_eq_right_of_eq_false (eq_false h₁),
        dite_eq_left_of_eq_true (eq_true h₂)] at heq
      have h2T : g ⟨x₂, h₂⟩ ∈ T := hmemT x₂ h₂
      have h1nT : (eqComp ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁, h₁⟩⟩).val ∉ T :=
        (Finset.mem_sdiff.mp (eqComp ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁, h₁⟩⟩).property).2
      exact h1nT (heq.symm ▸ h2T)
    · simp only [toF, dite_eq_right_of_eq_false (eq_false h₁),
        dite_eq_right_of_eq_false (eq_false h₂)] at heq
      exact congrArg Subtype.val (eqComp.injective (Subtype.ext heq))
  refine ⟨Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp hto_inj), ?_⟩
  intro x hx
  simp only [Equiv.ofBijective_apply, toF, dite_eq_left_of_eq_true (eq_true hx)]

/-- Mechanism 1 bijection & `CarrierEmbedding` theorem:
for any valid trace `τ` whose `identities` agree with a `DisjointSlicePool` `sp`
outside `sp.atoms` (assigning every ever-live `d`-atom a parent in `Set.range sp.parents`),
assuming no element of `sp.idsPart` has a parent inside `Set.range sp.atoms` (`hno_child`),
and whose per-parent `EverLiveUnder` counts fit `≤ H`, there exists a full carrier
bijection `π : Equiv.Perm U` fixing everything outside `sp.atoms` and yielding a
`CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart`. -/
-- [proof->req~behavioral-identities~1]
theorem exists_disjointSlice_bijection_of_cap {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H)
    (hno_child : ∀ x p, sp.idsPart.parent x = some p → p ∉ Set.range sp.atoms)
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    (hroot : τ.identities.root = sp.idsPart.root)
    (htype : τ.identities.directType = sp.idsPart.directType)
    (hpar_out : ∀ x, x ∉ Set.range sp.atoms → τ.identities.parent x = sp.idsPart.parent x)
    (hpar_in : ∀ a : Fin poolSize, sp.atoms a ∈ EverAlive τ →
      ∃ b : Fin P, τ.identities.parent (sp.atoms a) = some (sp.parents b))
    (hcap : ∀ b : Fin P, (EverLiveUnder m.toEffectiveCore τ d (sp.parents b)).encard ≤ H) :
    ∃ (π : Equiv.Perm U) (e : CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart),
      e.toFun = π ∧ (∀ x, x ∉ Set.range sp.atoms → π x = x) := by
  classical
  let liveAtoms : Finset (Fin poolSize) :=
    Finset.univ.filter (fun a => sp.atoms a ∈ EverAlive τ)
  have hslice_emb : ∀ b : Fin P,
      Nonempty ({a : Fin poolSize // a ∈ liveAtoms ∧
        τ.identities.parent (sp.atoms a) = some (sp.parents b)} ↪
        {a : Fin poolSize // a ∈ uniformParentSlices P H poolSize sp.hfit b}) := by
    intro b
    let S_b : Set (Fin poolSize) :=
      {a | a ∈ liveAtoms ∧ τ.identities.parent (sp.atoms a) = some (sp.parents b)}
    have hS_enc : S_b.encard ≤ (H : ENat) := by
      have hsub : sp.atoms '' S_b ⊆ EverLiveUnder m.toEffectiveCore τ d (sp.parents b) := by
        rintro _ ⟨a, ⟨ha_live, ha_par⟩, rfl⟩
        have hlive : sp.atoms a ∈ EverAlive τ := (Finset.mem_filter.mp ha_live).2
        have hdt : τ.identities.directType (sp.atoms a) = d := by
          rw [htype]; exact sp.atoms_type a
        exact ⟨⟨hlive, by rw [hdt]; exact Relation.ReflTransGen.refl⟩, ha_par⟩
      calc S_b.encard = (sp.atoms '' S_b).encard := (sp.atoms.injective.encard_image S_b).symm
        _ ≤ (EverLiveUnder m.toEffectiveCore τ d (sp.parents b)).encard := Set.encard_le_encard hsub
        _ ≤ H := hcap b
    have hT_enc : (H : ENat) ≤ (uniformParentSlices P H poolSize sp.hfit b).encard := by
      rw [uniformParentSlices_encard]
    have hS_fin : S_b.Finite := Set.toFinite S_b
    let FS : Finset (Fin poolSize) := hS_fin.toFinset
    have hFS_le : FS.card ≤ H := by
      have : (FS.card : ENat) ≤ H := by
        rw [← Set.encard_coe_eq_coe_finsetCard, show (FS : Set (Fin poolSize)) = S_b from hS_fin.coe_toFinset]
        exact hS_enc
      exact Nat.cast_le.mp this
    have hFS_le_T : (FS.card : ENat) ≤ (uniformParentSlices P H poolSize sp.hfit b).encard :=
      le_trans (Nat.cast_le.mpr hFS_le) hT_enc
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Set.exists_subset_encard_eq hFS_le_T
    have hT₀_fin : T₀.Finite := Set.finite_of_encard_eq_coe hT₀_card
    let FT : Finset (Fin poolSize) := hT₀_fin.toFinset
    have hFT_card : FT.card = FS.card := by
      have : (FT.card : ENat) = FS.card := by
        rw [← Set.encard_coe_eq_coe_finsetCard, show (FT : Set (Fin poolSize)) = T₀ from hT₀_fin.coe_toFinset]
        exact hT₀_card
      exact Nat.cast_injective this
    let eqA : {a // a ∈ S_b} ≃ Fin FS.card :=
      (Equiv.subtypeEquivRight (fun a => (hS_fin.mem_toFinset).symm)).trans FS.equivFin
    let eqB : Fin FS.card ≃ {a // a ∈ T₀} :=
      (Fin.castOrderIso hFT_card.symm).toEquiv.trans
        (FT.equivFin.symm.trans (Equiv.subtypeEquivRight (fun a => hT₀_fin.mem_toFinset)))
    exact ⟨(eqA.trans eqB).toEmbedding.trans
      (Function.Embedding.subtypeMap (Function.Embedding.refl _) hT₀_sub)⟩
  let embB (b : Fin P) := Classical.choice (hslice_emb b)
  let parIdx (a : {a : Fin poolSize // a ∈ liveAtoms}) : Fin P :=
    Classical.choose (hpar_in a.val (Finset.mem_filter.mp a.property).2)
  have hparIdx (a : {a : Fin poolSize // a ∈ liveAtoms}) :
      τ.identities.parent (sp.atoms a.val) = some (sp.parents (parIdx a)) :=
    Classical.choose_spec (hpar_in a.val (Finset.mem_filter.mp a.property).2)
  let g : {a : Fin poolSize // a ∈ liveAtoms} → Fin poolSize := fun a =>
    (embB (parIdx a) ⟨a.val, a.property, hparIdx a⟩).val
  have hg_slice : ∀ a : {a : Fin poolSize // a ∈ liveAtoms},
      g a ∈ uniformParentSlices P H poolSize sp.hfit (parIdx a) := fun a =>
    (embB (parIdx a) ⟨a.val, a.property, hparIdx a⟩).property
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ heq
    have hb : parIdx a₁ = parIdx a₂ := by
      by_contra hne
      have hdisj := disjointParentSlices_pairwiseDisjoint (fun _ => 1) H poolSize
        (by simpa using sp.hfit) hne
      exact Set.disjoint_left.mp hdisj (hg_slice a₁) (heq ▸ hg_slice a₂)
    have hval : ∀ {b₁ b₂ : Fin P} (hb : b₁ = b₂)
        (h₁ : a₁.val ∈ liveAtoms ∧ τ.identities.parent (sp.atoms a₁.val) = some (sp.parents b₁))
        (h₂ : a₂.val ∈ liveAtoms ∧ τ.identities.parent (sp.atoms a₂.val) = some (sp.parents b₂)),
        (embB b₁ ⟨a₁.val, h₁⟩).val = (embB b₂ ⟨a₂.val, h₂⟩).val → a₁ = a₂ := by
      rintro b₁ b₂ rfl h₁ h₂ h
      have hsub := (embB b₁).injective (Subtype.ext h)
      exact Subtype.ext (Subtype.mk.inj hsub)
    exact hval hb ⟨a₁.property, hparIdx a₁⟩ ⟨a₂.property, hparIdx a₂⟩ heq
  obtain ⟨πFin, hπFin⟩ := extend_inj_fin_to_perm g hg_inj
  let π : Equiv.Perm U := slotPerm sp.atoms πFin
  have hroot_not_atom : sp.idsPart.root ∉ Set.range sp.atoms := by
    rintro ⟨a, ha⟩
    have ha_rt : sp.atoms a = τ.identities.root := ha.trans hroot.symm
    have hdt_a : τ.identities.directType (sp.atoms a) = d := by rw [htype]; exact sp.atoms_type a
    have hrt_mem : τ.identities.root ∈ (τ.raw m.toEffectiveCore 0).head d := by
      refine ⟨hv.root_live 0, ?_⟩
      rw [← ha_rt, hdt_a]
      exact Relation.ReflTransGen.refl
    obtain ⟨p, hp, _⟩ := (hv.states 0).parents d c sp.parent_eq τ.identities.root hrt_mem
    have hpar_eq : τ.identities.parent τ.identities.root = some p := hp.1.2.2
    rw [hv.identities.root_parent] at hpar_eq
    cases hpar_eq
  refine ⟨π, ⟨π, ⟨0, hv.root_live 0⟩, π.injective.injOn, ?_, ?_, ?_⟩, rfl,
    fun x hx => slotPerm_apply_of_notMem sp.atoms πFin hx⟩
  · rw [hroot]
    exact slotPerm_apply_of_notMem sp.atoms πFin hroot_not_atom
  · intro x _
    rw [htype]
    exact slotPerm_preserves_directType sp.idsPart sp.atoms d sp.atoms_type πFin x
  · intro x hx p hp
    have hpW : p ∈ EverAlive τ := by
      obtain ⟨t, hxt⟩ := hx
      exact ⟨t, hv.parent_live t x p hxt hp⟩
    refine ⟨hpW, ?_⟩
    by_cases hxA : x ∈ Set.range sp.atoms
    · obtain ⟨a, rfl⟩ := hxA
      have ha_live : a ∈ liveAtoms := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hx⟩
      have hb_eq : sp.parents (parIdx ⟨a, ha_live⟩) = p :=
        Option.some.inj ((hparIdx ⟨a, ha_live⟩).symm.trans hp)
      have hH_pos : 0 < H := by
        have hdt_a : τ.identities.directType (sp.atoms a) = d := by
          rw [htype]; exact sp.atoms_type a
        have hmem : sp.atoms a ∈ EverLiveUnder m.toEffectiveCore τ d (sp.parents (parIdx ⟨a, ha_live⟩)) :=
          ⟨⟨hx, by rw [hdt_a]; exact Relation.ReflTransGen.refl⟩, hparIdx ⟨a, ha_live⟩⟩
        have h1 : (1 : ENat) ≤ (EverLiveUnder m.toEffectiveCore τ d (sp.parents (parIdx ⟨a, ha_live⟩))).encard := by
          calc (1 : ENat) = ({sp.atoms a} : Set U).encard := by simp
            _ ≤ _ := Set.encard_le_encard (Set.singleton_subset_iff.mpr hmem)
        have hle := le_trans h1 (hcap (parIdx ⟨a, ha_live⟩))
        exact Nat.cast_le.mp hle
      have hp_not_atom : p ∉ Set.range sp.atoms := by
        rw [← hb_eq]
        let b := parIdx ⟨a, ha_live⟩
        have hlt_pool : b.val * H < poolSize := by
          have h1 : (b.val + 1) * H ≤ P * H := Nat.mul_le_mul_right H b.isLt
          have h2 : b.val * H + H ≤ poolSize := le_trans (by simpa [Nat.add_mul] using h1) sp.hfit
          omega
        let a0 : Fin poolSize := ⟨b.val * H, hlt_pool⟩
        have ha0 : a0 ∈ uniformParentSlices P H poolSize sp.hfit b := by
          rw [uniformParentSlices_mem_iff]; exact ⟨le_rfl, Nat.lt_add_of_pos_right hH_pos⟩
        exact hno_child (sp.atoms a0) (sp.parents b) (sp.slice_parent b a0 ha0)
      rw [slotPerm_apply_slot, hπFin a ha_live, slotPerm_apply_of_notMem sp.atoms πFin hp_not_atom, ← hb_eq]
      exact sp.slice_parent (parIdx ⟨a, ha_live⟩) (g ⟨a, ha_live⟩) (hg_slice ⟨a, ha_live⟩)
    · rw [hpar_out x hxA] at hp
      have hp_not_atom : p ∉ Set.range sp.atoms := hno_child x p hp
      rw [slotPerm_apply_of_notMem sp.atoms πFin hxA,
          slotPerm_apply_of_notMem sp.atoms πFin hp_not_atom, hp]

/-- Family of `Identities` pools over `U` agreeing with `sp.idsPart` on `root`,
`directType`, and `parent` outside `sp.atoms`, while permitting arbitrary static
`parent` assignments from `sp.atoms` into `Set.range sp.parents`. -/
def UnpartitionedSliceIds {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H) :
    Set (Identities (Fin k) U) :=
  {ids | ids.root = sp.idsPart.root ∧
    ids.directType = sp.idsPart.directType ∧
    (∀ x, x ∉ Set.range sp.atoms → ids.parent x = sp.idsPart.parent x) ∧
    (∀ a : Fin poolSize, ∃ b : Fin P, ids.parent (sp.atoms a) = some (sp.parents b))}

/-- Unpartitioned `Observation.sets` model allowing any static parent assignment in
`UnpartitionedSliceIds sp`, versus the single fixed disjoint-slice pool `sp.idsPart`. -/
def unpartitionedSliceSetsModel {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)))) :
    Properties.Model (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U where
  admissible := {τ | τ.identities ∈ UnpartitionedSliceIds sp ∧ Structural.Valid m τ ∧
    Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
  observations τ := .ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ))
  constraints := ConstraintSpec.toConstraint m '' specs

/-- Mechanism 1 end-to-end `Model.Asserts` and `Model.Possible` equivalence for
`Observation.sets`: whenever every admissible trace in `unpartitionedSliceSetsModel`
satisfies per-parent `(EverLiveUnder d (sp.parents b)).encard ≤ H`, fixing the static
`parent` relation to the disjoint-slice pool `sp.idsPart` preserves `Asserts` and
`Possible` identically. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem disjointSlice_sets_asserts_and_possible_iff {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H)
    (hpart_mem : sp.idsPart ∈ UnpartitionedSliceIds sp)
    (hno_child : ∀ x p, sp.idsPart.parent x = some p → p ∉ Set.range sp.atoms)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (hcap : ∀ τ, τ.identities ∈ UnpartitionedSliceIds sp → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ b : Fin P, (EverLiveUnder m.toEffectiveCore τ d (sp.parents b)).encard ≤ H) :
    let mdlUnpart := unpartitionedSliceSetsModel sp declared scopes specs
    let mdlPart := scopedSetsModel m sp.idsPart declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdlUnpart.Asserts (a.toConstraint m) ↔ mdlPart.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdlUnpart.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdlPart.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  intro mdlUnpart mdlPart
  have hsub : ∀ τ, mdlPart.Satisfies τ → mdlUnpart.Satisfies τ := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    exact ⟨⟨hids ▸ hpart_mem, hv, hmod, hsc⟩, hcs⟩
  have hlift : ∀ τ, mdlUnpart.Satisfies τ →
      ∃ (e : CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart),
        mdlPart.Satisfies (transportTrace sp.idsPart e.toFun τ) := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    obtain ⟨hroot, htype, hpar_out, hpar_in⟩ := hids
    obtain ⟨_, e, _, _⟩ := exists_disjointSlice_bijection_of_cap sp hno_child hv hroot htype hpar_out
      (fun a _ => hpar_in a) (hcap τ ⟨hroot, htype, hpar_out, hpar_in⟩ hv hmod hsc)
    have hobs := transportTrace_sets_equivariantObs hv sp.validPart Set.Subset.rfl e
    refine ⟨e, ⟨⟨rfl, transportTrace_structuralValid hv sp.validPart Set.Subset.rfl e,
      transportTrace_modifiersHolds hv sp.validPart Set.Subset.rfl e hmod,
      transportTrace_withinScope Set.Subset.rfl e hsc⟩, ?_⟩⟩
    rintro _ ⟨cs, hcs_mem, rfl⟩
    have hctx : EmbeddingEquivariantContext (EverAlive τ) e.toFun
        ((cs.toConstraint m).contexts τ)
        ((cs.toConstraint m).contexts (transportTrace sp.idsPart e.toFun τ)) := by
      cases cs with
      | mk att body =>
        cases att with
        | root => exact transportTrace_root_context e body
        | nested e' => exact transportTrace_nested_context Set.Subset.rfl e e' body
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
      (cs.toConstraint m) (cs.toConstraint m) (by simp) hctx).mpr (hcs _ ⟨cs, hcs_mem, rfl⟩)
  constructor
  · intro a
    constructor
    · intro hU τ hsat
      exact hU τ (hsub τ hsat)
    · intro hP τ hsat
      obtain ⟨e, hsat'⟩ := hlift τ hsat
      have hv := hsat.1.2.1
      have hobs := transportTrace_sets_equivariantObs hv sp.validPart Set.Subset.rfl e
      have hctx : EmbeddingEquivariantContext (EverAlive τ) e.toFun
          ((a.toConstraint m).contexts τ)
          ((a.toConstraint m).contexts (transportTrace sp.idsPart e.toFun τ)) := by
        cases a with
        | mk att body =>
          cases att with
          | root => exact transportTrace_root_context e body
          | nested e' => exact transportTrace_nested_context Set.Subset.rfl e e' body
      exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
        (a.toConstraint m) (a.toConstraint m) (by simp) hctx).mp (hP _ hsat')
  · intro sc
    constructor
    · rintro ⟨τ, hsat, hsc⟩
      obtain ⟨e, hsat'⟩ := hlift τ hsat
      have hv := hsat.1.2.1
      have hobs := transportTrace_sets_equivariantObs hv sp.validPart Set.Subset.rfl e
      refine ⟨transportTrace sp.idsPart e.toFun τ, hsat', ?_⟩
      rintro _ ⟨cs, hcs_mem, rfl⟩
      have hctx : EmbeddingEquivariantContext (EverAlive τ) e.toFun
          ((cs.toConstraint m).contexts τ)
          ((cs.toConstraint m).contexts (transportTrace sp.idsPart e.toFun τ)) := by
        cases cs with
        | mk att body =>
          cases att with
          | root => exact transportTrace_root_context e body
          | nested e' => exact transportTrace_nested_context Set.Subset.rfl e e' body
      exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
        (cs.toConstraint m) (cs.toConstraint m) (by simp) hctx).mpr (hsc _ ⟨cs, hcs_mem, rfl⟩)
    · rintro ⟨τ, hsat, hsc⟩
      exact ⟨τ, hsub τ hsat, hsc⟩

/-- Direct Mechanism 1 corollary for `final` children under a `StaticFinalChain` parent
with `card.high d = H`: `final_staticParent_everLiveUnder_eq_heads_zero` and
`inRange_encard_le_upper` discharge the per-parent capacity bound directly without
requiring a finite global scope `scopes d = some S`. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem final_disjointSlice_sets_asserts_and_possible_iff {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H)
    (hpart_mem : sp.idsPart ∈ UnpartitionedSliceIds sp)
    (hno_child : ∀ x p, sp.idsPart.parent x = some p → p ∉ Set.range sp.atoms)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (hfin : Modifiers.Effective m.family declared d .final)
    (hchain : StaticFinalChain m declared c)
    (hhi : (m.family.multiplicity d).upper = .finite H) :
    let mdlUnpart := unpartitionedSliceSetsModel sp declared scopes specs
    let mdlPart := scopedSetsModel m sp.idsPart declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdlUnpart.Asserts (a.toConstraint m) ↔ mdlPart.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdlUnpart.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdlPart.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  refine disjointSlice_sets_asserts_and_possible_iff sp hpart_mem hno_child declared scopes specs ?_
  intro τ _ hv hmod _ b
  rw [final_staticParent_everLiveUnder_eq_heads_zero m τ declared hv hmod sp.parent_eq hfin hchain
    (sp.parents b)]
  by_cases hne : (ReferenceObservation.heads (Structural.current m τ 0) d (sp.parents b)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨_, c', hc', hpc'⟩ := (hv.states 0).typed.1 d (sp.parents b) x hx
    have hcc' : c = c' := Option.some.inj (sp.parent_eq.symm.trans hc')
    rcases hcc' with rfl
    exact inRange_encard_le_upper ((hv.states 0).multiplicities d c sp.parent_eq (sp.parents b) hpc') hhi
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.encard_empty]
    exact zero_le

/-- Every parent `sp.parents b` in a `DisjointSlicePool` owns at least `H` direct-type-`d`
slots in `sp.idsPart`, bridging Mechanism 1 directly to `HasPerParentSlots` in
`CapacityPoolRestriction.lean` (allowing arbitrary descendants under `d`). -/
-- [proof->req~behavioral-identities~1]
theorem disjointSlicePool_parent_slots_ge {k P poolSize H : Nat} {U : Type u}
    {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H) (b : Fin P) :
    (H : ENat) ≤ {y : U | sp.idsPart.directType y = d ∧ sp.idsPart.parent y = some (sp.parents b)}.encard := by
  have hsub : sp.atoms '' uniformParentSlices P H poolSize sp.hfit b ⊆
      {y : U | sp.idsPart.directType y = d ∧ sp.idsPart.parent y = some (sp.parents b)} := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨sp.atoms_type a, sp.slice_parent b a ha⟩
  calc (H : ENat)
      = (uniformParentSlices P H poolSize sp.hfit b).encard := (uniformParentSlices_encard P H poolSize sp.hfit b).symm
    _ = (sp.atoms '' uniformParentSlices P H poolSize sp.hfit b).encard :=
        (sp.atoms.injective.encard_image _).symm
    _ ≤ {y : U | sp.idsPart.directType y = d ∧ sp.idsPart.parent y = some (sp.parents b)}.encard :=
        Set.encard_le_encard hsub

/-- General Mechanism 1 equivalence for arbitrary `EmbeddingEquivariantObs` observations:
if every trace in `mdlUnpart` respects the per-parent cap `H`, and observations/contexts
are equivariant along the slice-partitioning carrier embedding, then fixing `sp.idsPart`
preserves `Model.Asserts` and `Model.Possible` identically. -/
-- [proof->req~behavioral-identities~1]
theorem disjointSlice_equivariant_asserts_and_possible_iff {k P poolSize H : Nat}
    {A D : Nat → Type} {U : Type u} {m : Structural.Core k} {d c : Fin k}
    (sp : DisjointSlicePool (P := P) (poolSize := poolSize) U m d c H)
    (hpart_mem : sp.idsPart ∈ UnpartitionedSliceIds sp)
    (hno_child : ∀ x p, sp.idsPart.parent x = some p → p ∉ Set.range sp.atoms)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (obs : Trace (Fin k) U → PartialObservation A D U)
    (constraints Target : Set (Properties.Constraint (Fin k) A D U))
    (hcap : ∀ τ, τ.identities ∈ UnpartitionedSliceIds sp → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ b : Fin P, (EverLiveUnder m.toEffectiveCore τ d (sp.parents b)).encard ≤ H)
    (hobs_eq : ∀ τ (e : CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart),
      Structural.Valid m τ →
      EmbeddingEquivariantObs (EverAlive τ) e.toFun (obs τ)
        (obs (transportTrace sp.idsPart e.toFun τ)))
    (hctx_eq : ∀ τ (e : CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart),
      Structural.Valid m τ → ∀ cs ∈ constraints ∪ Target,
      EmbeddingEquivariantContext (EverAlive τ) e.toFun (cs.contexts τ)
        (cs.contexts (transportTrace sp.idsPart e.toFun τ))) :
    let mdlUnpart : Properties.Model (Fin k) A D U :=
      ⟨{τ | τ.identities ∈ UnpartitionedSliceIds sp ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes},
       obs, constraints⟩
    let mdlPart : Properties.Model (Fin k) A D U :=
      ⟨{τ | τ.identities = sp.idsPart ∧ Structural.Valid m τ ∧
        Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes},
       obs, constraints⟩
    (∀ a ∈ Target, mdlUnpart.Asserts a ↔ mdlPart.Asserts a) ∧
    (∀ sc ⊆ Target, mdlUnpart.Possible sc ↔ mdlPart.Possible sc) := by
  intro mdlUnpart mdlPart
  have hsub : ∀ τ, mdlPart.Satisfies τ → mdlUnpart.Satisfies τ := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    exact ⟨⟨hids ▸ hpart_mem, hv, hmod, hsc⟩, hcs⟩
  have hlift : ∀ τ, mdlUnpart.Satisfies τ →
      ∃ e : CarrierEmbedding (EverAlive τ) τ.identities sp.idsPart,
        mdlPart.Satisfies (transportTrace sp.idsPart e.toFun τ) := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    obtain ⟨hroot, htype, hpar_out, hpar_in⟩ := hids
    obtain ⟨_, e, _, _⟩ := exists_disjointSlice_bijection_of_cap sp hno_child hv hroot htype hpar_out
      (fun a _ => hpar_in a) (hcap τ ⟨hroot, htype, hpar_out, hpar_in⟩ hv hmod hsc)
    refine ⟨e, ⟨⟨rfl, transportTrace_structuralValid hv sp.validPart Set.Subset.rfl e,
      transportTrace_modifiersHolds hv sp.validPart Set.Subset.rfl e hmod,
      transportTrace_withinScope Set.Subset.rfl e hsc⟩, fun cs hcs_mem => ?_⟩⟩
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e (hobs_eq τ e hv) cs cs rfl
      (hctx_eq τ e hv cs (Or.inl hcs_mem))).mpr (hcs cs hcs_mem)
  constructor
  · intro a ha
    refine ⟨fun hU τ hsat => hU τ (hsub τ hsat), fun hP τ hsat => ?_⟩
    obtain ⟨e, hsat'⟩ := hlift τ hsat
    have hv := hsat.1.2.1
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e (hobs_eq τ e hv) a a rfl
      (hctx_eq τ e hv a (Or.inr ha))).mp (hP _ hsat')
  · intro sc hsc_sub
    refine ⟨?_, fun ⟨τ, hsat, hsc⟩ => ⟨τ, hsub τ hsat, hsc⟩⟩
    rintro ⟨τ, hsat, hsc⟩
    obtain ⟨e, hsat'⟩ := hlift τ hsat
    have hv := hsat.1.2.1
    refine ⟨transportTrace sp.idsPart e.toFun τ, hsat', fun cs hcs_mem => ?_⟩
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e (hobs_eq τ e hv) cs cs rfl
      (hctx_eq τ e hv cs (Or.inr (hsc_sub hcs_mem)))).mpr (hsc cs hcs_mem)

end StaticPartitioning

/-! ## 3. Mechanism 2: Pure-future LTL `Releases` ↔ lexicographic `(firstAppear, ok)` -/

section TemporalReleases

-- [impl->req~behavioral-identities~1]
/-- Pure-future weak LTL Releases (`φ R ψ` at `t = 0`): `ψ` holds at every step `t`
until (and including) the first step at which `φ` holds (or forever if `φ` never holds). -/
def Releases (φ ψ : Signal) : Prop :=
  ∀ t : Nat, (∀ j < t, ¬ φ j) → ψ t

-- [proof->req~behavioral-identities~1]
/-- Standard disjunctive characterization of weak LTL `Releases`. -/
theorem releases_iff_standard (φ ψ : Signal) :
    Releases φ ψ ↔ (∀ t, ψ t) ∨ ∃ t₀, φ t₀ ∧ ∀ k ≤ t₀, ψ k := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ j, φ j
    · right
      let t₀ := Nat.find hex
      refine ⟨t₀, Nat.find_spec hex, fun k hk => h k (fun j hj => ?_)⟩
      exact Nat.find_min hex (lt_of_lt_of_le hj hk)
    · left
      intro t
      exact h t (fun j _ hφ => hex ⟨j, hφ⟩)
  · rintro (hall | ⟨t₀, hφ₀, hψ⟩) t hnone
    · exact hall t
    · have hle : t ≤ t₀ := by
        by_contra hgt
        exact hnone t₀ (Nat.lt_of_not_ge hgt) hφ₀
      exact hψ t hle

theorem releases_iff_weakUntil (φ ψ : Signal) :
    Releases φ ψ ↔ Temporal.weakUntil ψ (fun t => φ t ∧ ψ t) 0 := by
  rw [releases_iff_standard]
  simp only [Temporal.weakUntil, Temporal.always, Temporal.strongUntil, Nat.zero_le,
    forall_true_left, true_and]
  constructor
  · rintro (hall | ⟨t₀, hφ₀, hψ⟩)
    · exact Or.inl hall
    · exact Or.inr ⟨t₀, ⟨hφ₀, hψ t₀ le_rfl⟩, fun k hk => hψ k (le_of_lt hk)⟩
  · rintro (hall | ⟨t₀, ⟨hφ₀, hψ₀⟩, hψ⟩)
    · exact Or.inl hall
    · refine Or.inr ⟨t₀, hφ₀, fun k hk => ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hψ₀
      · exact hψ k hlt

theorem releases_iff_not_strongUntil (φ ψ : Signal) :
    Releases φ ψ ↔ ¬ Temporal.strongUntil (fun t => ¬ φ t) (fun t => ¬ ψ t) 0 := by
  classical
  simp only [Releases, Temporal.strongUntil, Nat.zero_le, true_and, forall_true_left,
    not_exists, not_and]
  constructor
  · intro h t hnotψ hbefore
    exact hnotψ (h t hbefore)
  · intro h t hbefore
    by_contra hnotψ
    exact h t hnotψ hbefore

/-- General non-strict LTL `Releases` absorption law: because `ψ` is also required at
the releasing step, `Releases (φ ∧ ψ) ψ` is logically equivalent to `Releases φ ψ`. -/
theorem releases_and_right_iff (φ ψ : Signal) :
    Releases (fun t => φ t ∧ ψ t) ψ ↔ Releases φ ψ := by
  constructor
  · intro h t hnone
    exact h t (fun j hj hboth => hnone j hj hboth.1)
  · intro h t hnone
    have hnone_φ : ∀ j < t, ¬ φ j := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hφj
        have hψj : ψ j := h j (fun k hk => ih k hk (lt_trans hk hj))
        exact hnone j hj ⟨hφj, hψj⟩
    exact h t hnone_φ

-- [impl->req~behavioral-identities~1]
/-- Earliest step `t : Nat` at which signal `a` holds, or `⊤ : ENat` (`WithTop Nat`) if `a`
never holds at any `t : Nat`. Handles reappearance after death seamlessly. -/
noncomputable def firstAppear (a : Signal) : ENat := by
  classical
  exact if h : ∃ t, a t then (Nat.find h : ENat) else ⊤

-- [proof->req~behavioral-identities~1]
theorem firstAppear_eq_top_iff (a : Signal) :
    firstAppear a = ⊤ ↔ ∀ t, ¬ a t := by
  classical
  simp only [firstAppear]
  split_ifs with h
  · constructor
    · intro heq; exact absurd heq (ENat.natCast_ne_top _)
    · intro hall; obtain ⟨t, ht⟩ := h; exact absurd ht (hall t)
  · simp [not_exists] at h
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem firstAppear_ne_top_iff (a : Signal) :
    firstAppear a ≠ ⊤ ↔ ∃ t, a t := by
  rw [ne_eq, firstAppear_eq_top_iff]
  push Not
  rfl

theorem firstAppear_eq_coe_iff (a : Signal) (t : Nat) :
    firstAppear a = (t : ENat) ↔ a t ∧ ∀ j < t, ¬ a j := by
  classical
  simp only [firstAppear]
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
    · rintro ⟨hat, hmin⟩
      exact le_antisymm (Nat.find_le hat) (le_of_not_gt fun hlt => hmin _ hlt (Nat.find_spec h))
  · constructor
    · intro heq; exact absurd heq.symm (ENat.natCast_ne_top t)
    · rintro ⟨hat, _⟩; exact absurd ⟨t, hat⟩ h

theorem firstAppear_le_of_holds {a : Signal} {t : Nat} (ht : a t) :
    firstAppear a ≤ (t : ENat) := by
  classical
  have h : ∃ j, a j := ⟨t, ht⟩
  simp only [firstAppear, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.cast_le.mpr (Nat.find_le ht)

theorem not_holds_of_lt_firstAppear {a : Signal} {t : Nat}
    (hlt : (t : ENat) < firstAppear a) : ¬ a t :=
  fun ht => not_lt_of_ge (firstAppear_le_of_holds ht) hlt

theorem holds_of_firstAppear_eq_coe {a : Signal} {t : Nat}
    (heq : firstAppear a = (t : ENat)) : a t :=
  ((firstAppear_eq_coe_iff a t).mp heq).1

theorem firstAppear_le_iff (a b : Signal) :
    firstAppear a ≤ firstAppear b ↔ ∀ t, b t → ∃ j ≤ t, a j := by
  constructor
  · intro hle t hbt
    have ha_le : firstAppear a ≤ (t : ENat) := le_trans hle (firstAppear_le_of_holds hbt)
    have ha_ne : firstAppear a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) ha_le
    cases ha : firstAppear a with
    | top => exact absurd ha ha_ne
    | coe j =>
      rw [ha] at ha_le
      exact ⟨j, Nat.cast_le.mp ha_le, holds_of_firstAppear_eq_coe ha⟩
  · intro h
    cases hb : firstAppear b with
    | top => exact le_top
    | coe t =>
      obtain ⟨j, hjt, haj⟩ := h t (holds_of_firstAppear_eq_coe hb)
      exact le_trans (firstAppear_le_of_holds haj) (Nat.cast_le.mpr hjt)

theorem firstAppear_lt_iff (a b : Signal) :
    firstAppear a < firstAppear b ↔ ∃ t, a t ∧ ∀ j ≤ t, ¬ b j := by
  constructor
  · intro hlt
    have ha_ne : firstAppear a ≠ ⊤ := ne_top_of_lt hlt
    cases ha : firstAppear a with
    | top => exact absurd ha ha_ne
    | coe t =>
      rw [ha] at hlt
      refine ⟨t, holds_of_firstAppear_eq_coe ha, fun j hjt => ?_⟩
      exact not_holds_of_lt_firstAppear (lt_of_le_of_lt (Nat.cast_le.mpr hjt) hlt)
  · rintro ⟨t, hat, hnb⟩
    have ha_le : firstAppear a ≤ (t : ENat) := firstAppear_le_of_holds hat
    have ht_lt : (t : ENat) < firstAppear b := by
      cases hb : firstAppear b with
      | top => exact ENat.natCast_lt_top t
      | coe j =>
        rw [Nat.cast_lt]
        by_contra hle
        exact hnb j (Nat.le_of_not_gt hle) (holds_of_firstAppear_eq_coe hb)
    exact lt_of_le_of_lt ha_le ht_lt

-- [impl->req~behavioral-identities~1]
/-- Single-parent pure-future LTL first-appearance symmetry-breaking predicate:
`prevAlive R (currAlive → prevAlive)`. -/
def FirstAppearRel (prevAlive currAlive : Signal) : Prop :=
  Releases prevAlive (fun t => currAlive t → prevAlive t)

-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
/-- Exact single-parent equivalence:
`Releases prevAlive (fun t => currAlive t → prevAlive t) ↔ firstAppear prevAlive ≤ firstAppear currAlive`.
Holds for all infinite signals, including reappearance after death and never-alive atoms (`⊤`). -/
theorem firstAppearRel_iff (prevAlive currAlive : Signal) :
    FirstAppearRel prevAlive currAlive ↔ firstAppear prevAlive ≤ firstAppear currAlive := by
  classical
  rw [firstAppear_le_iff]
  constructor
  · intro h t hc
    by_cases hex : ∃ j < t, prevAlive j
    · obtain ⟨j, hjt, hpj⟩ := hex
      exact ⟨j, le_of_lt hjt, hpj⟩
    · push Not at hex
      exact ⟨t, le_rfl, h t hex hc⟩
  · intro h t hnone hc
    obtain ⟨j, hjt, hpj⟩ := h t hc
    rcases eq_or_lt_of_le hjt with rfl | hlt
    · exact hpj
    · exact absurd hpj (hnone j hlt)

-- [impl->req~behavioral-identities~1]
/-- Multi-parent pure-future LTL first-appearance symmetry-breaking predicate with
time-invariant parent-order tie-breaker `ok`:
`(prevAlive ∧ (currAlive → ok)) R (currAlive → prevAlive ∧ ok)`. -/
def FirstAppearOrderedRel (prevAlive currAlive : Signal) (ok : Prop) : Prop :=
  Releases (fun t => prevAlive t ∧ (currAlive t → ok))
    (fun t => currAlive t → prevAlive t ∧ ok)

/-- Lexicographic `(firstAppear, ok)` ordering on two signals: either `prev` appears
strictly earlier than `curr`, or both first appear at the same step and (if that step
is finite, i.e., not both never alive) `ok` holds. -/
def LexFirstAppear (prevAlive currAlive : Signal) (ok : Prop) : Prop :=
  firstAppear prevAlive < firstAppear currAlive ∨
    (firstAppear prevAlive = firstAppear currAlive ∧ (firstAppear currAlive ≠ ⊤ → ok))

-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
/-- Exact multi-parent equivalence:
`Releases (fun t => prevAlive t ∧ (currAlive t → ok)) (fun t => currAlive t → prevAlive t ∧ ok)`
`↔ (firstAppear prevAlive < firstAppear currAlive) ∨ (firstAppear prevAlive = firstAppear currAlive ∧ (firstAppear currAlive ≠ ⊤ → ok))`.
Holds for all infinite signals, including reappearance, simultaneous births, and
never-alive atoms (`⊤`). -/
theorem firstAppearOrderedRel_iff (prevAlive currAlive : Signal) (ok : Prop) :
    FirstAppearOrderedRel prevAlive currAlive ok ↔ LexFirstAppear prevAlive currAlive ok := by
  constructor
  · intro h
    rcases lt_trichotomy (firstAppear prevAlive) (firstAppear currAlive) with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, fun hne => ?_⟩
      cases hc : firstAppear currAlive with
      | top => exact absurd hc hne
      | coe t =>
        have hpt : firstAppear prevAlive = (t : ENat) := heq.trans hc
        have hmin := ((firstAppear_eq_coe_iff prevAlive t).mp hpt).2
        have hres := h t (fun j hj hboth => hmin j hj hboth.1) (holds_of_firstAppear_eq_coe hc)
        exact hres.2
    · exfalso
      have hc_ne : firstAppear currAlive ≠ ⊤ := ne_top_of_lt hgt
      cases hc : firstAppear currAlive with
      | top => exact absurd hc hc_ne
      | coe t =>
        rw [hc] at hgt
        have hnp : ∀ j ≤ t, ¬ prevAlive j := fun j hjt =>
          not_holds_of_lt_firstAppear (lt_of_le_of_lt (Nat.cast_le.mpr hjt) hgt)
        have hres := h t (fun j hj hboth => hnp j (le_of_lt hj) hboth.1) (holds_of_firstAppear_eq_coe hc)
        exact hnp t le_rfl hres.1
  · rintro (hlt | ⟨heq, hok_imp⟩) t hbefore hct
    · exfalso
      have hc_le : firstAppear currAlive ≤ (t : ENat) := firstAppear_le_of_holds hct
      have hp_lt : firstAppear prevAlive < (t : ENat) := lt_of_lt_of_le hlt hc_le
      have hp_ne : firstAppear prevAlive ≠ ⊤ := ne_top_of_lt hp_lt
      cases hp : firstAppear prevAlive with
      | top => exact absurd hp hp_ne
      | coe j =>
        rw [hp] at hp_lt hlt
        have hj_lt_t : j < t := Nat.cast_lt.mp hp_lt
        have hncj : ¬ currAlive j := not_holds_of_lt_firstAppear hlt
        exact hbefore j hj_lt_t ⟨holds_of_firstAppear_eq_coe hp, fun hcj => absurd hcj hncj⟩
    · have hc_le : firstAppear currAlive ≤ (t : ENat) := firstAppear_le_of_holds hct
      have hc_ne : firstAppear currAlive ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hc_le
      have hok : ok := hok_imp hc_ne
      have hp_le : firstAppear prevAlive ≤ (t : ENat) := heq.symm ▸ hc_le
      cases hp : firstAppear prevAlive with
      | top => exact absurd (heq.symm.trans hp) hc_ne
      | coe j =>
        rw [hp] at hp_le
        have hjt : j ≤ t := Nat.cast_le.mp hp_le
        rcases eq_or_lt_of_le hjt with rfl | hlt
        · exact ⟨holds_of_firstAppear_eq_coe hp, hok⟩
        · exact absurd ⟨holds_of_firstAppear_eq_coe hp, fun _ => hok⟩ (hbefore j hlt)

/-- Equivalent simplified form of `FirstAppearOrderedRel` dropping the redundant
`(currAlive → ok)` clause on the LHS of `Releases` via `releases_and_right_iff`. -/
theorem firstAppearOrderedRel_iff_simple (prevAlive currAlive : Signal) (ok : Prop) :
    FirstAppearOrderedRel prevAlive currAlive ok ↔
      Releases prevAlive (fun t => currAlive t → prevAlive t ∧ ok) := by
  have hfn : (fun t => prevAlive t ∧ (currAlive t → ok)) =
      (fun t => prevAlive t ∧ (currAlive t → prevAlive t ∧ ok)) := by
    funext t
    exact propext ⟨fun ⟨hp, hco⟩ => ⟨hp, fun hc => ⟨hp, hco hc⟩⟩,
                   fun ⟨hp, h⟩ => ⟨hp, fun hc => (h hc).2⟩⟩
  rw [FirstAppearOrderedRel, hfn, releases_and_right_iff]

/-- If `prev` appears strictly before `curr`, `FirstAppearOrderedRel` holds regardless of
`ok` (even when `ok = False`), because `prevAlive ∧ (currAlive → ok)` discharges `R` early. -/
theorem firstAppearOrderedRel_of_lt {prevAlive currAlive : Signal} {ok : Prop}
    (hlt : firstAppear prevAlive < firstAppear currAlive) :
    FirstAppearOrderedRel prevAlive currAlive ok :=
  (firstAppearOrderedRel_iff prevAlive currAlive ok).mpr (Or.inl hlt)

/-- If both atoms are never alive, `FirstAppearOrderedRel` holds vacuously regardless of `ok`. -/
theorem firstAppearOrderedRel_of_both_never {prevAlive currAlive : Signal} {ok : Prop}
    (h1 : ∀ t, ¬ prevAlive t) (h2 : ∀ t, ¬ currAlive t) :
    FirstAppearOrderedRel prevAlive currAlive ok := by
  rw [firstAppearOrderedRel_iff]
  have hf1 : firstAppear prevAlive = ⊤ := (firstAppear_eq_top_iff _).mpr h1
  have hf2 : firstAppear currAlive = ⊤ := (firstAppear_eq_top_iff _).mpr h2
  exact Or.inr ⟨hf1.trans hf2.symm, fun hne => absurd hf2 hne⟩

/-- On simultaneous first appearance at step `t`, `FirstAppearOrderedRel` reduces to `ok`. -/
theorem firstAppearOrderedRel_simultaneous_iff {prevAlive currAlive : Signal} {ok : Prop} {t : Nat}
    (h1 : firstAppear prevAlive = (t : ENat))
    (h2 : firstAppear currAlive = (t : ENat)) :
    FirstAppearOrderedRel prevAlive currAlive ok ↔ ok := by
  rw [firstAppearOrderedRel_iff, LexFirstAppear, h1, h2]
  simp

/-- Unconditional LHS strengthening `Releases (prevAlive ∧ ok) (currAlive → prevAlive ∧ ok)`
is strictly stronger than `LexFirstAppear`: whenever `currAlive` holds at any step `t`, it
forces `ok` even if `firstAppear prevAlive < firstAppear currAlive`. -/
theorem unconditional_ok_forces_ok {prevAlive currAlive : Signal} {ok : Prop}
    (h : Releases (fun t => prevAlive t ∧ ok) (fun t => currAlive t → prevAlive t ∧ ok))
    {t : Nat} (hc : currAlive t) : ok := by
  by_contra hnok
  have hres := h t (fun j _ hboth => hnok hboth.2) hc
  exact hnok hres.2

/-! ### Exact finite-prefix equivalence on `Lasso` unfoldings -/

-- [proof->req~behavioral-identities~1]
theorem lasso_ever_live_iff_fin {C : Type} {size last : Nat}
    (L : Lasso C size last) (x : Fin size) :
    (∃ t : Nat, x ∈ L.unfold.live t) ↔ ∃ i : Fin (last + 1), L.live i x = true := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(L.clock t).1, ht⟩
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_⟩
    change L.live (L.clock i.val).1 x = true
    rw [L.clock_first i.val (Nat.le_of_lt_succ i.isLt)]
    exact hi

/-- On any `Lasso`, the earliest live time of `x` on the infinite unfolding `L.unfold`
coincides identically with its earliest live time within the finite prefix `0 .. last`. -/
theorem lasso_firstAppear_eq_prefix {C : Type} {size last : Nat}
    (L : Lasso C size last) (x : Fin size) :
    firstAppear (fun t => x ∈ L.unfold.live t) =
      firstAppear (fun t => ∃ h : t ≤ last, L.live ⟨t, Nat.lt_succ_of_le h⟩ x = true) := by
  let a : Signal := fun t => x ∈ L.unfold.live t
  let b : Signal := fun t => ∃ h : t ≤ last, L.live ⟨t, Nat.lt_succ_of_le h⟩ x = true
  have hle : ∀ t, b t → a t := by
    rintro t ⟨ht, hlive⟩
    change L.live (L.clock t).1 x = true
    rw [L.clock_first t ht]
    exact hlive
  cases hb : firstAppear b with
  | top =>
    have hnb : ∀ t, ¬ b t := (firstAppear_eq_top_iff b).mp hb
    have hna : ∀ t, ¬ a t := by
      intro t hat
      obtain ⟨i, hi⟩ := (lasso_ever_live_iff_fin L x).mp ⟨t, hat⟩
      exact hnb i.val ⟨Nat.le_of_lt_succ i.isLt, hi⟩
    exact (firstAppear_eq_top_iff a).mpr hna
  | coe t =>
    obtain ⟨⟨ht, hlive⟩, hmin⟩ := (firstAppear_eq_coe_iff b t).mp hb
    refine (firstAppear_eq_coe_iff a t).mpr ⟨hle t ⟨ht, hlive⟩, fun j hjt haj => ?_⟩
    have hjle : j ≤ last := le_trans (le_of_lt hjt) ht
    have hbj : b j := ⟨hjle, by
      change L.live (L.clock j).1 x = true at haj
      rwa [L.clock_first j hjle] at haj⟩
    exact hmin j hjt hbj

/-- Bounded-prefix characterization of `FirstAppearOrderedRel` on any `Lasso` unfolding:
infinite-time `Releases` holds on `L.unfold` iff it holds on the finite `0 .. last` prefix. -/
theorem lasso_firstAppearOrderedRel_iff_prefix {C : Type} {size last : Nat}
    (L : Lasso C size last) (x y : Fin size) (ok : Prop) :
    FirstAppearOrderedRel (fun t => x ∈ L.unfold.live t) (fun t => y ∈ L.unfold.live t) ok ↔
      FirstAppearOrderedRel
        (fun t => ∃ h : t ≤ last, L.live ⟨t, Nat.lt_succ_of_le h⟩ x = true)
        (fun t => ∃ h : t ≤ last, L.live ⟨t, Nat.lt_succ_of_le h⟩ y = true) ok := by
  rw [firstAppearOrderedRel_iff, firstAppearOrderedRel_iff,
    LexFirstAppear, LexFirstAppear,
    lasso_firstAppear_eq_prefix L x, lasso_firstAppear_eq_prefix L y]

end TemporalReleases

/-! ## 4. Canonical sibling sorting permutation and model equivalence -/

section CanonicalSorting

private theorem exists_min_of_total_trans {n : Nat} (R : Fin (n + 1) → Fin (n + 1) → Prop)
    (hrefl : ∀ i, R i i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (htotal : ∀ i j, R i j ∨ R j i) :
    ∃ k : Fin (n + 1), ∀ x : Fin (n + 1), R k x := by
  induction n with
  | zero =>
    refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Fin.ext (by omega)
    exact hx ▸ hrefl 0
  | succ m ih =>
    let R' : Fin (m + 1) → Fin (m + 1) → Prop := fun i j => R i.castSucc j.castSucc
    obtain ⟨k, hk⟩ := ih R' (fun i => hrefl i.castSucc)
      (fun i j l => htrans i.castSucc j.castSucc l.castSucc)
      (fun i j => htotal i.castSucc j.castSucc)
    let last : Fin (m + 2) := Fin.last (m + 1)
    rcases htotal k.castSucc last with hle | hge
    · refine ⟨k.castSucc, fun x => ?_⟩
      refine Fin.lastCases hle (fun i => hk i) x
    · refine ⟨last, fun x => ?_⟩
      refine Fin.lastCases (hrefl last) (fun i => htrans last k.castSucc i.castSucc hge (hk i)) x

private def liftFinPerm {m : Nat} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv x := by
    refine Fin.cases rfl (fun i => ?_) x
    simp
  right_inv x := by
    refine Fin.cases rfl (fun i => ?_) x
    simp

/-- Any reflexive, transitive, total relation on `Fin m` admits a sorting permutation
`π : Equiv.Perm (Fin m)` placing elements in monotone order. -/
-- [proof->req~behavioral-identities~1]
theorem exists_sorting_perm {m : Nat} (R : Fin m → Fin m → Prop)
    (hrefl : ∀ i, R i i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (htotal : ∀ i j, R i j ∨ R j i) :
    ∃ π : Equiv.Perm (Fin m), ∀ a b : Fin m, a ≤ b → R (π a) (π b) := by
  induction m with
  | zero => exact ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := exists_min_of_total_trans R hrefl htrans htotal
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    let R' : Fin n → Fin n → Prop := fun i j => R (sw i.succ) (sw j.succ)
    obtain ⟨π', hπ'⟩ := ih R' (fun i => hrefl _) (fun i j l => htrans _ _ _)
      (fun i j => htotal _ _)
    let π : Equiv.Perm (Fin (n + 1)) := (liftFinPerm π').trans sw
    refine ⟨π, fun a b hab => ?_⟩
    cases a using Fin.cases with
    | zero =>
      have h0 : π 0 = k := by simp [π, liftFinPerm, sw]
      rw [h0]
      exact hk (π b)
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        exfalso
        exact Nat.not_succ_le_zero i.val hab
      | succ j =>
        have hij : i ≤ j := Fin.succ_le_succ_iff.mp hab
        simpa [π, liftFinPerm, R'] using hπ' i j hij

/-- Single-parent canonical sibling sorting: any finite family of signals `Fin m → Signal`
admits a permutation `π : Equiv.Perm (Fin m)` satisfying `FirstAppearRel` on every
adjacent pair `i, i + 1`. -/
-- [proof->req~behavioral-identities~1]
theorem exists_perm_firstAppear_1p {m : Nat} (alive : Fin m → Signal) :
    ∃ π : Equiv.Perm (Fin m),
      ∀ (i : Nat) (hi : i + 1 < m),
        FirstAppearRel (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩)) (alive (π ⟨i + 1, hi⟩)) := by
  let R : Fin m → Fin m → Prop := fun i j => firstAppear (alive i) ≤ firstAppear (alive j)
  obtain ⟨π, hπ⟩ := exists_sorting_perm R (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun i j => le_total _ _)
  refine ⟨π, fun i hi => ?_⟩
  rw [firstAppearRel_iff]
  exact hπ ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i)

/-- Multi-parent canonical sibling sorting (non-strict `≤` parent tie-break, valid for
arbitrary `card.high`): sorting by lexicographic `(firstAppear, par)` satisfies
`FirstAppearOrderedRel` with `par prev ≤ par curr` on every adjacent pair. -/
theorem exists_perm_firstAppearOrdered_le {m : Nat} {P : Type*} [LinearOrder P]
    (alive : Fin m → Signal) (par : Fin m → P) :
    ∃ π : Equiv.Perm (Fin m),
      ∀ (i : Nat) (hi : i + 1 < m),
        FirstAppearOrderedRel
          (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩))
          (alive (π ⟨i + 1, hi⟩))
          (par (π ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ par (π ⟨i + 1, hi⟩)) := by
  let R : Fin m → Fin m → Prop := fun i j =>
    firstAppear (alive i) < firstAppear (alive j) ∨
      (firstAppear (alive i) = firstAppear (alive j) ∧ par i ≤ par j)
  have hrefl : ∀ i, R i i := fun _ => Or.inr ⟨rfl, le_rfl⟩
  have htrans : ∀ i j k, R i j → R j k → R i k := by
    rintro i j k (hlt₁ | ⟨heq₁, hp₁⟩) (hlt₂ | ⟨heq₂, hp₂⟩)
    · exact Or.inl (lt_trans hlt₁ hlt₂)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, le_trans hp₁ hp₂⟩
  have htotal : ∀ i j, R i j ∨ R j i := by
    intro i j
    rcases lt_trichotomy (firstAppear (alive i)) (firstAppear (alive j)) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (par i) (par j) with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)
  obtain ⟨π, hπ⟩ := exists_sorting_perm R hrefl htrans htotal
  refine ⟨π, fun i hi => ?_⟩
  rw [firstAppearOrderedRel_iff]
  rcases hπ ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i) with hlt | ⟨heq, hp⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, fun _ => hp⟩

/-- Multi-parent canonical sibling sorting (strict `<` parent tie-break, exact Mechanism 2
predicate under `card.high ≤ 1`): whenever no two distinct simultaneously live siblings
share a parent, there exists `π : Equiv.Perm (Fin m)` such that every adjacent pair
`i, i + 1` satisfies `FirstAppearOrderedRel` with strict `par (π i) < par (π (i + 1))`. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem exists_perm_firstAppearOrdered_lt {m : Nat} {P : Type*} [LinearOrder P]
    (alive : Fin m → Signal) (par : Fin m → P)
    (hcard1 : ∀ t i j, alive i t → alive j t → par i = par j → i = j) :
    ∃ π : Equiv.Perm (Fin m),
      ∀ (i : Nat) (hi : i + 1 < m),
        FirstAppearOrderedRel
          (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩))
          (alive (π ⟨i + 1, hi⟩))
          (par (π ⟨i, Nat.lt_of_succ_lt hi⟩) < par (π ⟨i + 1, hi⟩)) := by
  obtain ⟨π, hπ⟩ := exists_perm_firstAppearOrdered_le alive par
  refine ⟨π, fun i hi => ?_⟩
  have hle := (firstAppearOrderedRel_iff _ _ _).mp (hπ i hi)
  rw [firstAppearOrderedRel_iff]
  rcases hle with hlt | ⟨heq, hp_imp⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, fun hne => ?_⟩
    have hple := hp_imp hne
    refine lt_of_le_of_ne hple (fun hpeq => ?_)
    cases hfc : firstAppear (alive (π ⟨i + 1, hi⟩)) with
    | top => exact absurd hfc hne
    | coe t =>
      have hfp : firstAppear (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩)) = (t : ENat) :=
        heq.trans hfc
      have h1 : alive (π ⟨i, Nat.lt_of_succ_lt hi⟩) t := holds_of_firstAppear_eq_coe hfp
      have h2 : alive (π ⟨i + 1, hi⟩) t := holds_of_firstAppear_eq_coe hfc
      have hidx := π.injective (hcard1 t _ _ h1 h2 hpeq)
      have hval : i = i + 1 := congrArg Fin.val hidx
      omega

/-- Structural `card.high ≤ 1` bridge: in any structurally valid trace, if declaration `d`
has `parent d = some c` and `(multiplicity d).upper = .finite hi` with `hi ≤ 1`, then no
two distinct simultaneously live `d`-siblings can share a parent. -/
-- [proof->req~behavioral-identities~1]
theorem structuralValid_cardHigh_one_distinct_parents {k slotCount : Nat} {U : Type u}
    {m : Structural.Core k} {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    {d c : Fin k} (hpar : m.family.parent d = some c)
    {hi : Nat} (hhi : (m.family.multiplicity d).upper = .finite hi) (hle1 : hi ≤ 1)
    (slots : Fin slotCount ↪ U) (hd : ∀ i, τ.identities.directType (slots i) = d)
    (t : Nat) {i j : Fin slotCount}
    (hli : slots i ∈ τ.live t) (hlj : slots j ∈ τ.live t)
    (hpeq : τ.identities.parent (slots i) = τ.identities.parent (slots j)) :
    i = j := by
  have hne_rt : slots i ≠ τ.identities.root := by
    intro hrt
    have hst := (hv.states t).parents d c hpar (slots i) ⟨hli, by rw [hd i]; exact Relation.ReflTransGen.refl⟩
    obtain ⟨p, hp, _⟩ := hst
    have hp_par : τ.identities.parent (slots i) = some p := hp.1.2.2
    rw [hrt, hv.identities.root_parent] at hp_par
    cases hp_par
  obtain ⟨p, hpi⟩ := hv.identities.parent_exists (slots i) hne_rt
  have hpj : τ.identities.parent (slots j) = some p := hpeq.symm.trans hpi
  have hpar_ne : m.family.parent d ≠ none := by rw [hpar]; exact Option.some_ne_none _
  have hci : (τ.raw m.toEffectiveCore t).contains d p (slots i) :=
    ⟨⟨hv.parent_live t (slots i) p hli hpi, hli, hpi⟩, hd i ▸ Relation.ReflTransGen.refl, hpar_ne⟩
  have hcj : (τ.raw m.toEffectiveCore t).contains d p (slots j) :=
    ⟨⟨hv.parent_live t (slots j) p hlj hpj, hlj, hpj⟩, hd j ▸ Relation.ReflTransGen.refl, hpar_ne⟩
  obtain ⟨_, c', hc', hpc'⟩ := (hv.states t).typed.1 d p (slots i) hci
  have hcc' : c = c' := Option.some.inj (hpar.symm.trans hc')
  rcases hcc' with rfl
  have hmult := (hv.states t).multiplicities d c hpar p hpc'
  have henc : ({x : U | (τ.raw m.toEffectiveCore t).contains d p x}).encard ≤ 1 :=
    le_trans (inRange_encard_le_upper hmult hhi) (by simpa using (Nat.cast_le (α := ENat)).mpr hle1)
  have hss := Set.encard_le_one_iff_subsingleton.mp henc
  exact slots.injective (hss hci hcj)

/-! ### Trace-level predicates and `Model.Asserts` / `Model.Possible` equivalence -/

-- [impl->req~behavioral-identities~1]
/-- Single-parent temporal first-appearance symmetry-breaking predicate on a sibling slot
list `slots : Fin slotCount ↪ U`. -/
def SingleParentFirstAppearOrdered {k slotCount : Nat} {U : Type u}
    (slots : Fin slotCount ↪ U) (τ : Trace (Fin k) U) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < slotCount),
    FirstAppearRel
      (fun t => slots ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ τ.live t)
      (fun t => slots ⟨i + 1, hi⟩ ∈ τ.live t)

/-- Multi-parent temporal first-appearance symmetry-breaking predicate on a sibling slot
list `slots : Fin slotCount ↪ U` with strict parent order `parentLt : U → U → Prop`. -/
def MultiParentFirstAppearOrdered {k slotCount : Nat} {U : Type u}
    (slots : Fin slotCount ↪ U) (parentLt : U → U → Prop) (τ : Trace (Fin k) U) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < slotCount),
    let prev := slots ⟨i, Nat.lt_of_succ_lt hi⟩
    let curr := slots ⟨i + 1, hi⟩
    FirstAppearOrderedRel
      (fun t => prev ∈ τ.live t)
      (fun t => curr ∈ τ.live t)
      (∃ p₁ p₂, τ.identities.parent prev = some p₁ ∧
        τ.identities.parent curr = some p₂ ∧ parentLt p₁ p₂)

/-- Restrict any `Properties.Model` by conjoining a trace-level symmetry-breaking
predicate `SymPred : Trace C U → Prop` to `mdl.admissible`. -/
def restrictModel {C : Type} {A D : Nat → Type} {U : Type u}
    (mdl : Properties.Model C A D U) (SymPred : Trace C U → Prop) :
    Properties.Model C A D U :=
  { mdl with admissible := {τ | τ ∈ mdl.admissible ∧ SymPred τ} }

/-- General equivariant symmetry-breaking soundness lemma: if every admissible trace `τ`
of `mdl` admits a `PoolEmbedding` `e` whose transported trace `τ'` is admissible,
satisfies `SymPred`, and preserves `mdl.observations` and every constraint context in
`mdl.constraints ∪ Target`, then restricting `mdl` by `SymPred` preserves both
`Model.Asserts` and `Model.Possible` identically. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem symmetryBreaking_equivariant_asserts_and_possible_iff {k : Nat} {A D : Nat → Type}
    {U : Type u} {m : Structural.Core k}
    (mdl : Properties.Model (Fin k) A D U)
    (SymPred : Trace (Fin k) U → Prop)
    (Target : Set (Properties.Constraint (Fin k) A D U))
    (hvalid : ∀ τ ∈ mdl.admissible, Structural.Valid m τ)
    (hcanon : ∀ τ ∈ mdl.admissible,
      ∃ (ids' : Identities (Fin k) U) (e : PoolEmbedding τ.identities ids'),
        let τ' := transportTrace ids' e.toFun τ
        τ' ∈ mdl.admissible ∧ SymPred τ' ∧
        EmbeddingEquivariantObs Set.univ e.toFun (mdl.observations τ) (mdl.observations τ') ∧
        ∀ cs ∈ mdl.constraints ∪ Target,
          EmbeddingEquivariantContext Set.univ e.toFun (cs.contexts τ) (cs.contexts τ')) :
    let mdlSym := restrictModel mdl SymPred
    (∀ a ∈ Target, mdl.Asserts a ↔ mdlSym.Asserts a) ∧
    (∀ sc ⊆ Target, mdl.Possible sc ↔ mdlSym.Possible sc) := by
  intro mdlSym
  have hsub : ∀ τ, mdlSym.Satisfies τ → mdl.Satisfies τ := fun τ h => ⟨h.1.1, h.2⟩
  have hlift : ∀ τ, mdl.Satisfies τ →
      ∃ (ids' : Identities (Fin k) U) (e : PoolEmbedding τ.identities ids'),
        let τ' := transportTrace ids' e.toFun τ
        mdlSym.Satisfies τ' ∧
        EmbeddingEquivariantObs Set.univ e.toFun (mdl.observations τ) (mdl.observations τ') ∧
        ∀ cs ∈ mdl.constraints ∪ Target,
          EmbeddingEquivariantContext Set.univ e.toFun (cs.contexts τ) (cs.contexts τ') := by
    rintro τ ⟨hadm, hcs⟩
    obtain ⟨ids', e, hadm', hsym', hobs, hctx⟩ := hcanon τ hadm
    have hv := hvalid τ hadm
    refine ⟨ids', e, ⟨⟨hadm', hsym'⟩, ?_⟩, hobs, hctx⟩
    intro cs hcs_mem
    exact (transportTrace_constraint_holds_iff hv (Set.subset_univ _) e hobs cs cs rfl
      (hctx cs (Or.inl hcs_mem))).mpr (hcs cs hcs_mem)
  constructor
  · intro a ha
    constructor
    · intro hM τ hsat
      exact hM τ (hsub τ hsat)
    · intro hS τ hsat
      obtain ⟨ids', e, hsat', hobs, hctx⟩ := hlift τ hsat
      have hv := hvalid τ hsat.1
      exact (transportTrace_constraint_holds_iff hv (Set.subset_univ _) e hobs a a rfl
        (hctx a (Or.inr ha))).mp (hS _ hsat')
  · intro sc hsc_sub
    constructor
    · rintro ⟨τ, hsat, hsc⟩
      obtain ⟨ids', e, hsat', hobs, hctx⟩ := hlift τ hsat
      have hv := hvalid τ hsat.1
      refine ⟨transportTrace ids' e.toFun τ, hsat', fun cs hcs_mem => ?_⟩
      exact (transportTrace_constraint_holds_iff hv (Set.subset_univ _) e hobs cs cs rfl
        (hctx cs (Or.inr (hsc_sub hcs_mem)))).mpr (hsc cs hcs_mem)
    · rintro ⟨τ, hsat, hsc⟩
      exact ⟨τ, hsub τ hsat, hsc⟩

/-- Pool-family `Observation.sets` model over a collection `Pools` of `Identities` on `U`
(capturing static relations such as shared `abstract` child `parent` that remain constant
across time on each trace while varying across traces). -/
def poolFamilySetsModel {k : Nat} {U : Type u} (m : Structural.Core k)
    (Pools : Set (Identities (Fin k) U))
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)))) :
    Properties.Model (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U where
  admissible := {τ | τ.identities ∈ Pools ∧ Structural.Valid m τ ∧
    Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
  observations τ := .ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ))
  constraints := ConstraintSpec.toConstraint m '' specs

/-- A pool family `Pools` is closed under permuting sibling slots `slots`. -/
def PermClosedPools {k slotCount : Nat} {U : Type u}
    (slots : Fin slotCount ↪ U) (Pools : Set (Identities (Fin k) U)) : Prop :=
  ∀ ids ∈ Pools, ∀ π : Equiv.Perm (Fin slotCount),
    permuteIdentities ids (slotPerm slots π) ∈ Pools

/-- Non-recursive declaration condition: if `d` is not a subtype of its declared parent `c`,
then no `d`-slot's parent can lie inside `Set.range slots`. -/
theorem parent_not_in_slots_of_not_ancestor {k slotCount : Nat} {U : Type u}
    {m : Structural.Core k} {ids : Identities (Fin k) U}
    (hids : IdentitiesValidPool m ids) {d c : Fin k}
    (hpar : m.family.parent d = some c) (hnoanc : ¬ m.toEffectiveCore.Ancestor d c)
    (slots : Fin slotCount ↪ U) (hd : ∀ i, ids.directType (slots i) = d)
    (i : Fin slotCount) (p : U) (hp : ids.parent (slots i) = some p) :
    p ∉ Set.range slots := by
  rintro ⟨j, rfl⟩
  obtain ⟨c', hc', hanc⟩ := hids.parent_typed (slots i) (slots j) hp
  simp only [toTrace] at hc' hanc
  rw [hd i] at hc'
  have hcc' : c = c' := Option.some.inj (hpar.symm.trans hc')
  subst hcc'
  rw [hd j] at hanc
  exact hnoanc hanc

private theorem constraintSpec_univ_context {k : Nat} {A D : Nat → Type} {U : Type u}
    {m : Structural.Core k} {τ : Trace (Fin k) U} {ids₂ : Identities (Fin k) U}
    (e : PoolEmbedding τ.identities ids₂) (sp : ConstraintSpec k A D) :
    EmbeddingEquivariantContext Set.univ e.toFun
      ((sp.toConstraint m).contexts τ)
      ((sp.toConstraint m).contexts (transportTrace ids₂ e.toFun τ)) := by
  cases sp with
  | mk att body =>
    cases att with
    | root => exact transportTrace_root_context e body
    | nested d => exact transportTrace_nested_context (Set.subset_univ _) e d body

/-- Single-parent Mechanism 2 soundness on a fixed identity pool `ids`:
when all `slots` share one fixed parent `p₀` and have no children in `ids`, permuting
`slots` preserves `ids` identically (`permuteIdentities ids f = ids`), so restricting
`scopedSetsModel` by `SingleParentFirstAppearOrdered slots` preserves `Model.Asserts`
and `Model.Possible` identically for every `Observation.sets` `ConstraintSpec`. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem singleParent_symmetryBreaking_sets_asserts_and_possible_iff
    {k slotCount : Nat} {U : Type u}
    (m : Structural.Core k) (ids : Identities (Fin k) U)
    (hids : IdentitiesValidPool m ids)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (d : Fin k) (slots : Fin slotCount ↪ U)
    (hd : ∀ i, ids.directType (slots i) = d)
    (hroot_not : ids.root ∉ Set.range slots)
    (hsingle_par : ∃ p₀, ∀ i, ids.parent (slots i) = some p₀)
    (hno_child : ∀ x p, ids.parent x = some p → p ∉ Set.range slots) :
    let mdl := scopedSetsModel m ids declared scopes specs
    let mdlSym := restrictModel mdl (SingleParentFirstAppearOrdered slots)
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl.Asserts (a.toConstraint m) ↔ mdlSym.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdlSym.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  intro mdl mdlSym
  let Target : Set (Properties.Constraint (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U) :=
    Set.range (ConstraintSpec.toConstraint m)
  have hmain := symmetryBreaking_equivariant_asserts_and_possible_iff (m := m)
    mdl (SingleParentFirstAppearOrdered slots) Target
    (fun _ h => h.2.1) ?_
  · refine ⟨fun a => hmain.1 (a.toConstraint m) ⟨a, rfl⟩, fun sc => hmain.2 _ ?_⟩
    rintro _ ⟨sp, _, rfl⟩
    exact ⟨sp, rfl⟩
  · rintro τ ⟨hids_eq, hv, hmod, hsc⟩
    obtain ⟨π, hπ⟩ := exists_perm_firstAppear_1p (fun i t => slots i ∈ τ.live t)
    let f : Equiv.Perm U := slotPerm slots π.symm
    obtain ⟨p₀, hp₀⟩ := hsingle_par
    have hperm_eq : permuteIdentities ids f = ids := by
      refine permuteIdentities_eq_self ids f
        (slotPerm_apply_of_notMem slots π.symm hroot_not)
        (slotPerm_preserves_directType ids slots d hd π.symm) ?_
      intro x
      by_cases hx : x ∈ Set.range slots
      · obtain ⟨i, rfl⟩ := hx
        have hp₀_not : p₀ ∉ Set.range slots := hno_child (slots i) p₀ (hp₀ i)
        rw [slotPerm_apply_slot, hp₀ i, hp₀ (π.symm i), Option.map_some,
          slotPerm_apply_of_notMem slots π.symm hp₀_not]
      · rw [slotPerm_apply_of_notMem slots π.symm hx]
        cases hpx : ids.parent x with
        | none => rfl
        | some p =>
          rw [Option.map_some, slotPerm_apply_of_notMem slots π.symm (hno_child x p hpx)]
    let e0 : PoolEmbedding τ.identities (permuteIdentities τ.identities f) :=
      permuteIdentities_poolEmbedding τ.identities f
    have hids_perm : permuteIdentities τ.identities f = ids := by rw [hids_eq, hperm_eq]
    let e : PoolEmbedding τ.identities ids := hids_perm ▸ e0
    have he_toFun : e.toFun = f := by cases hids_perm; rfl
    have hW : EverAlive τ ⊆ Set.univ := Set.subset_univ _
    have hsym : SingleParentFirstAppearOrdered slots (transportTrace ids e.toFun τ) := by
      intro i hi
      rw [he_toFun]
      have h1 : (fun t => slots ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ (transportTrace ids f τ).live t) =
          (fun t => slots (π ⟨i, Nat.lt_of_succ_lt hi⟩) ∈ τ.live t) := by
        funext t
        rw [transportTrace_perm_live_iff]
        simp [f]
      have h2 : (fun t => slots ⟨i + 1, hi⟩ ∈ (transportTrace ids f τ).live t) =
          (fun t => slots (π ⟨i + 1, hi⟩) ∈ τ.live t) := by
        funext t
        rw [transportTrace_perm_live_iff]
        simp [f]
      rw [h1, h2]
      exact hπ i hi
    refine ⟨ids, e, ⟨rfl, transportTrace_structuralValid hv hids hW e,
      transportTrace_modifiersHolds hv hids hW e hmod,
      transportTrace_withinScope hW e hsc⟩, hsym,
      transportTrace_sets_equivariantObs hv hids hW e, ?_⟩
    rintro cs (⟨sp, _, rfl⟩ | ⟨sp, rfl⟩)
    · exact constraintSpec_univ_context e sp
    · exact constraintSpec_univ_context e sp

/-- Multi-parent Mechanism 2 trace canonicalization:
for any structurally valid trace `τ` with `card.high d ≤ 1` over a finite sibling pool
`slots : Fin slotCount ↪ U` whose parents are disjoint from `slots` and ordered by a
strict linear rank `rank : U → P`, there exists `π : Equiv.Perm (Fin slotCount)` such
that transporting `τ` along `slotPerm slots π.symm` yields a valid trace satisfying
`MultiParentFirstAppearOrdered slots (fun p₁ p₂ => rank p₁ < rank p₂)`. -/
-- [proof->req~behavioral-identities~1]
theorem exists_canonical_multiParent_transport {k slotCount : Nat} {U : Type u}
    {P : Type*} [LinearOrder P]
    {m : Structural.Core k} {τ : Trace (Fin k) U} (hv : Structural.Valid m τ)
    {d c : Fin k} (hpar : m.family.parent d = some c)
    {hi : Nat} (hhi : (m.family.multiplicity d).upper = .finite hi) (hle1 : hi ≤ 1)
    (slots : Fin slotCount ↪ U)
    (hd : ∀ i, τ.identities.directType (slots i) = d)
    (hdisj_par : ∀ i p, τ.identities.parent (slots i) = some p → p ∉ Set.range slots)
    (rank : U → P)
    (hrank_inj : ∀ i j p₁ p₂,
      τ.identities.parent (slots i) = some p₁ →
      τ.identities.parent (slots j) = some p₂ →
      rank p₁ = rank p₂ → p₁ = p₂) :
    ∃ π : Equiv.Perm (Fin slotCount),
      let f : Equiv.Perm U := slotPerm slots π.symm
      let ids' := permuteIdentities τ.identities f
      let τ' := transportTrace ids' f τ
      IdentitiesValidPool m ids' ∧
      Structural.Valid m τ' ∧
      MultiParentFirstAppearOrdered slots (fun p₁ p₂ => rank p₁ < rank p₂) τ' := by
  classical
  have hslot_ne_root : ∀ i : Fin slotCount, slots i ≠ τ.identities.root := by
    intro i hrt
    have hrt_mem : τ.identities.root ∈ (τ.raw m.toEffectiveCore 0).head d := by
      refine ⟨hv.root_live 0, ?_⟩
      rw [← hrt, hd i]
      exact Relation.ReflTransGen.refl
    obtain ⟨p, hp, _⟩ := (hv.states 0).parents d c hpar τ.identities.root hrt_mem
    have hp_par : τ.identities.parent τ.identities.root = some p := hp.1.2.2
    rw [hv.identities.root_parent] at hp_par
    cases hp_par
  have hpar_ex : ∀ i : Fin slotCount, ∃ p : U, τ.identities.parent (slots i) = some p :=
    fun i => hv.identities.parent_exists (slots i) (hslot_ne_root i)
  let parAtom (i : Fin slotCount) : U := Classical.choose (hpar_ex i)
  have hparAtom (i : Fin slotCount) : τ.identities.parent (slots i) = some (parAtom i) :=
    Classical.choose_spec (hpar_ex i)
  let parRank (i : Fin slotCount) : P := rank (parAtom i)
  have hcard1 : ∀ t (i j : Fin slotCount),
      slots i ∈ τ.live t → slots j ∈ τ.live t → parRank i = parRank j → i = j := by
    intro t i j hli hlj hr
    have hpeq_atom : parAtom i = parAtom j := hrank_inj i j _ _ (hparAtom i) (hparAtom j) hr
    have hpeq : τ.identities.parent (slots i) = τ.identities.parent (slots j) := by
      rw [hparAtom i, hparAtom j, hpeq_atom]
    exact structuralValid_cardHigh_one_distinct_parents hv hpar hhi hle1 slots hd t hli hlj hpeq
  obtain ⟨π, hπ⟩ := exists_perm_firstAppearOrdered_lt (fun i t => slots i ∈ τ.live t) parRank hcard1
  refine ⟨π, ?_⟩
  let f : Equiv.Perm U := slotPerm slots π.symm
  let ids' := permuteIdentities τ.identities f
  let τ' := transportTrace ids' f τ
  have hids_orig : IdentitiesValidPool m τ.identities :=
    ⟨hv.identities.root_type, hv.identities.root_only, hv.identities.concrete,
     hv.identities.root_parent, hv.identities.parent_exists, hv.identities.parent_typed⟩
  have hids' : IdentitiesValidPool m ids' := permuteIdentities_valid hids_orig f
  let e : PoolEmbedding τ.identities ids' := permuteIdentities_poolEmbedding τ.identities f
  have hv' : Structural.Valid m τ' :=
    transportTrace_structuralValid hv hids' (Set.subset_univ _) e
  refine ⟨hids', hv', ?_⟩
  intro i hilt
  let prevIdx : Fin slotCount := ⟨i, Nat.lt_of_succ_lt hilt⟩
  let currIdx : Fin slotCount := ⟨i + 1, hilt⟩
  have h1 : (fun t => slots prevIdx ∈ τ'.live t) = (fun t => slots (π prevIdx) ∈ τ.live t) := by
    funext t
    apply propext
    rw [transportTrace_perm_live_iff]
    simp [f]
  have h2 : (fun t => slots currIdx ∈ τ'.live t) = (fun t => slots (π currIdx) ∈ τ.live t) := by
    funext t
    apply propext
    rw [transportTrace_perm_live_iff]
    simp [f]
  have hp1 : ids'.parent (slots prevIdx) = some (parAtom (π prevIdx)) := by
    change (τ.identities.parent (f.symm (slots prevIdx))).map f = some (parAtom (π prevIdx))
    have hsym : f.symm (slots prevIdx) = slots (π prevIdx) := by simp [f]
    rw [hsym, hparAtom (π prevIdx), Option.map_some]
    congr 1
    exact slotPerm_apply_of_notMem slots π.symm
      (hdisj_par (π prevIdx) (parAtom (π prevIdx)) (hparAtom (π prevIdx)))
  have hp2 : ids'.parent (slots currIdx) = some (parAtom (π currIdx)) := by
    change (τ.identities.parent (f.symm (slots currIdx))).map f = some (parAtom (π currIdx))
    have hsym : f.symm (slots currIdx) = slots (π currIdx) := by simp [f]
    rw [hsym, hparAtom (π currIdx), Option.map_some]
    congr 1
    exact slotPerm_apply_of_notMem slots π.symm
      (hdisj_par (π currIdx) (parAtom (π currIdx)) (hparAtom (π currIdx)))
  have hok_iff :
      (∃ p₁ p₂, ids'.parent (slots prevIdx) = some p₁ ∧
        ids'.parent (slots currIdx) = some p₂ ∧ rank p₁ < rank p₂) ↔
      parRank (π prevIdx) < parRank (π currIdx) := by
    rw [hp1, hp2]
    simp [parRank]
  change FirstAppearOrderedRel (fun t => slots prevIdx ∈ τ'.live t)
    (fun t => slots currIdx ∈ τ'.live t)
    (∃ p₁ p₂, ids'.parent (slots prevIdx) = some p₁ ∧
      ids'.parent (slots currIdx) = some p₂ ∧ rank p₁ < rank p₂)
  rw [h1, h2, propext hok_iff]
  exact hπ i hilt

/-- Multi-parent Mechanism 2 end-to-end `Model.Asserts` and `Model.Possible` equivalence
for `Observation.sets`: restricting a slot-permutation-closed pool family by
`MultiParentFirstAppearOrdered` preserves all `Observation.sets` assertions and scenarios
identically whenever `card.high d ≤ 1`. -/
-- [proof->req~behavioral-identities~1]
-- [proof->req~behavioral-k-induction~1]
theorem multiParent_symmetryBreaking_sets_asserts_and_possible_iff
    {k slotCount : Nat} {U : Type u} {P : Type*} [LinearOrder P]
    (m : Structural.Core k) (Pools : Set (Identities (Fin k) U))
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    {d c : Fin k} (hpar : m.family.parent d = some c)
    {hi : Nat} (hhi : (m.family.multiplicity d).upper = .finite hi) (hle1 : hi ≤ 1)
    (slots : Fin slotCount ↪ U)
    (hclosed : PermClosedPools slots Pools)
    (hd : ∀ ids ∈ Pools, ∀ i, ids.directType (slots i) = d)
    (hdisj_par : ∀ ids ∈ Pools, ∀ i p, ids.parent (slots i) = some p → p ∉ Set.range slots)
    (rank : U → P)
    (hrank_inj : ∀ ids ∈ Pools, ∀ i j p₁ p₂,
      ids.parent (slots i) = some p₁ →
      ids.parent (slots j) = some p₂ →
      rank p₁ = rank p₂ → p₁ = p₂) :
    let mdl := poolFamilySetsModel m Pools declared scopes specs
    let mdlSym := restrictModel mdl (MultiParentFirstAppearOrdered slots (fun p₁ p₂ => rank p₁ < rank p₂))
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl.Asserts (a.toConstraint m) ↔ mdlSym.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdlSym.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  intro mdl mdlSym
  let Target : Set (Properties.Constraint (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U) :=
    Set.range (ConstraintSpec.toConstraint m)
  have hmain := symmetryBreaking_equivariant_asserts_and_possible_iff (m := m)
    mdl (MultiParentFirstAppearOrdered slots (fun p₁ p₂ => rank p₁ < rank p₂)) Target
    (fun _ h => h.2.1) ?_
  · refine ⟨fun a => hmain.1 (a.toConstraint m) ⟨a, rfl⟩, fun sc => hmain.2 _ ?_⟩
    rintro _ ⟨sp, _, rfl⟩
    exact ⟨sp, rfl⟩
  · rintro τ ⟨hpool, hv, hmod, hsc⟩
    obtain ⟨π, hids', hv', hsym⟩ := exists_canonical_multiParent_transport hv hpar hhi hle1 slots
      (hd τ.identities hpool) (hdisj_par τ.identities hpool) rank (hrank_inj τ.identities hpool)
    let f : Equiv.Perm U := slotPerm slots π.symm
    let ids' := permuteIdentities τ.identities f
    let e : PoolEmbedding τ.identities ids' := permuteIdentities_poolEmbedding τ.identities f
    have hW : EverAlive τ ⊆ Set.univ := Set.subset_univ _
    refine ⟨ids', e, ⟨hclosed τ.identities hpool π.symm, hv',
      transportTrace_modifiersHolds hv hids' hW e hmod,
      transportTrace_withinScope hW e hsc⟩, hsym,
      transportTrace_sets_equivariantObs hv hids' hW e, ?_⟩
    rintro cs (⟨sp, _, rfl⟩ | ⟨sp, rfl⟩)
    · exact constraintSpec_univ_context e sp
    · exact constraintSpec_univ_context e sp

end CanonicalSorting

end Clafer.Behavioral.SymmetryBreaking
