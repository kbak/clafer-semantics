module

public import Clafer.Behavioral.SymmetryBreaking
public import Mathlib.Tactic.FinCases

/-!
# Witnesses and soundness boundaries for symmetry breaking (#444)

Kernel-checked witnesses for:
1. **Mechanism 1 (`mech1_final_disjointSlice_equivalence`, `mech1_weighted_blocks_disjoint_and_card`):**
   Disjoint-slice partitioning of `final` child atoms under static `final` parents
   (singleton canonicalization at `H = 1`, weighted blocks `[2, 1] × H = 2`, and
   end-to-end `Model.Asserts`/`Model.Possible` equivalence).
2. **Mechanism 2 (`mech2_multiParent_sibModel_asserts_and_possible_iff`,
   `mech2_sibModel_trace_witnesses`):**
   2-parent (`par 0 < par 1`), 3-sibling mutable `0..1` model demonstrating simultaneous
   birth tie-breaking, delayed birth under a smaller parent (`firstAppear prev < firstAppear curr`
   with `ok = False`), reappearance after death, never-alive shared-parent atoms, failure
   of the too-strong unconditional LHS formula, and end-to-end `Model.Asserts`/`Model.Possible`
   equivalence for `Observation.sets`.
3. **Soundness Boundary 1 (`boundary1_nonEquivariant_false_unsat`):**
   A non-equivariant constraint directly observing named sibling `c1` at `t = 0` is
   satisfiable without symmetry breaking yet becomes false UNSAT under `FirstAppearRel`.
4. **Soundness Boundary 2 (`boundary2_cyclic_mutual_ref_false_unsat`):**
   A symmetric 2×2 mutual-reference `Structural.Core` model (`A -> B`, `B -> A`, `2..2`
   each, equivariant `Observation.sets` constraint `no (this.A.B & this)`) is satisfiable
   unbroken and under either single-direction symmetry breaker (`A -> B` or `B -> A`),
   yet becomes **false UNSAT** when both cyclic reference symmetry breakers are applied
   simultaneously (documenting why cyclic refs require `isBreakableRef`).
5. **Soundness Boundary 3 (`boundary3_cardHigh2_strict_lt_unsat`):**
   With `card.high = 2` (two children simultaneously born under the same parent `p₀`),
   no permutation of `Fin 2` satisfies strict `<` multi-parent `Releases`, whereas
   non-strict `≤` remains satisfiable.
-/

@[expose] public section
namespace Clafer.Behavioral.SymmetryBreakingExamples

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.CapacityBounds
open Clafer.Behavioral.SymmetryBreaking
open Clafer.Semantics

/-! ## 1. Mechanism 1: Static `final` disjoint-slice partitioning -/

/-- Minimal 2-owner, `final` `0..1` child model:
- `0`: synthetic `root`
- `1`: `Owner` (`2..2`, `final`)
- `2`: `Item` (`0..1` under `Owner`, `final`) -/
def partModel : Structural.Core 3 where
  family := {
    root := 0
    parent := fun
      | 0 => none
      | 1 => some 0
      | 2 => some 1
    reference := fun _ => .basic
    super := fun _ => none
    origin := fun
      | 0 => .syntheticRoot
      | _ => .user
    isAbstract := fun _ => false
    name := fun
      | 0 => "root"
      | 1 => "Owner"
      | 2 => "Item"
    multiplicity := fun
      | 0 => Clafer.one
      | 1 => ⟨2, .finite 2⟩
      | 2 => Clafer.optional
    group := fun _ => {} }
  id d := ⟨d.val⟩
  group _ := Clafer.unrestricted
  authoredAbstract _ := false

def partDeclared : Fin 3 → Set Modifiers.Modifier
  | 1 => {.final}
  | 2 => {.final}
  | _ => ∅

def partScopes : Fin 3 → Option Nat
  | 0 => some 1
  | _ => some 2

theorem partModel_ancestry (a b : Fin 3) :
    partModel.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h; induction h with
    | refl => rfl
    | tail _ e _ => cases e
  · rintro rfl; exact .refl

theorem partModel_wellFormed : partModel.WellFormed := by
  constructor
  · intro d; fin_cases d <;> simp [partModel]
  · simp [partModel]
  · intro d p hp; fin_cases d <;> simp [partModel] at hp
  · intro d e p hd; fin_cases d <;> simp [partModel] at hd
  · intro d hd; simp [partModel] at hd
  · intro d hp hne; fin_cases d <;> simp [partModel] at hp hne
  · intro d s p hs; cases hs
  · intro d s o a b hs; cases hs
  · refine ⟨fun d => d.val, fun d p hp => ?_⟩
    fin_cases d <;> simp [partModel] at hp <;> subst hp <;> decide
  · exact ⟨fun _ => 0, fun _ _ hs => by cases hs⟩
  · intro a b he; exact Fin.ext (congrArg Clafer.DeclId.value he)
  · intro d; fin_cases d <;> simp [partModel, Clafer.ValidRange, Clafer.one, Clafer.optional]
  · intro d; fin_cases d <;> simp [partModel, Clafer.ValidRange, Clafer.unrestricted]
  · intro d; fin_cases d <;> rfl

inductive PartObj where
  | root
  | owner (o : Fin 2)
  | item (a : Fin 2)
  deriving DecidableEq

def partIdsCanon : Identities (Fin 3) PartObj where
  root := .root
  directType
    | .root => 0
    | .owner _ => 1
    | .item _ => 2
  parent
    | .root => none
    | .owner _ => some .root
    | .item a => some (.owner a)

theorem partIdsCanon_valid : IdentitiesValidPool partModel partIdsCanon := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro x hx; cases x <;> simp [toTrace, partIdsCanon, partModel] at hx ⊢
  · intro x; cases x <;> rfl
  · intro x hx; cases x with
    | root => exact absurd rfl hx
    | owner _ => exact ⟨.root, rfl⟩
    | item a => exact ⟨.owner a, rfl⟩
  · intro x p hp; cases x with
    | root => simp [toTrace, partIdsCanon] at hp
    | owner _ =>
      simp [toTrace, partIdsCanon] at hp; subst hp
      exact ⟨0, rfl, Relation.ReflTransGen.refl⟩
    | item a =>
      simp [toTrace, partIdsCanon] at hp; subst hp
      exact ⟨1, rfl, Relation.ReflTransGen.refl⟩

def partSlicePool : DisjointSlicePool (P := 2) (poolSize := 2) PartObj partModel 2 1 1 where
  parents := ⟨PartObj.owner, fun _ _ h => PartObj.owner.inj h⟩
  atoms := ⟨PartObj.item, fun _ _ h => PartObj.item.inj h⟩
  hfit := by decide
  idsPart := partIdsCanon
  validPart := partIdsCanon_valid
  parent_eq := rfl
  atoms_type _ := rfl
  slice_parent b a ha := by
    rw [uniformParentSlices_singleton_canonical] at ha
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    rfl

theorem partSlicePool_no_child_of_atom :
    ∀ x p, partSlicePool.idsPart.parent x = some p → p ∉ Set.range partSlicePool.atoms := by
  intro x p hp
  cases x with
  | root => simp [partSlicePool, partIdsCanon] at hp
  | owner _ =>
    simp [partSlicePool, partIdsCanon] at hp; subst hp
    rintro ⟨a, ha⟩; cases ha
  | item a =>
    simp [partSlicePool, partIdsCanon] at hp; subst hp
    rintro ⟨b, hb⟩; cases hb

theorem partIdsCanon_mem_unpartitioned :
    partSlicePool.idsPart ∈ UnpartitionedSliceIds partSlicePool := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun a => ⟨a, rfl⟩⟩

-- [utest->req~behavioral-identities~1]
-- [utest->req~behavioral-k-induction~1]
/-- Mechanism 1 kernel-checked witness:
1. Each singleton owner block's slice at `H = 1` is a canonical singleton (`item 0`, `item 1`),
2. Fixing static parents to `partSlicePool.idsPart` preserves `Model.Asserts` and
   `Model.Possible` identically for every `Observation.sets` specification. -/
theorem mech1_final_disjointSlice_equivalence
    (specs : Set (ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3)))) :
    uniformParentSlices 2 1 2 (by decide) 0 = {0} ∧
    uniformParentSlices 2 1 2 (by decide) 1 = {1} ∧
    (∀ a : ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3)),
      (unpartitionedSliceSetsModel partSlicePool partDeclared partScopes specs).Asserts (a.toConstraint partModel) ↔
      (scopedSetsModel partModel partSlicePool.idsPart partDeclared partScopes specs).Asserts (a.toConstraint partModel)) ∧
    (∀ sc : Set (ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3))),
      (unpartitionedSliceSetsModel partSlicePool partDeclared partScopes specs).Possible
        (ConstraintSpec.toConstraint partModel '' sc) ↔
      (scopedSetsModel partModel partSlicePool.idsPart partDeclared partScopes specs).Possible
        (ConstraintSpec.toConstraint partModel '' sc)) := by
  have hchain : StaticFinalChain partModel partDeclared 1 :=
    .concrete (Modifiers.effective_own _ _ 1 .final (by simp [partDeclared])) rfl .root
  have hfin : Modifiers.Effective partModel.family partDeclared 2 .final :=
    Modifiers.effective_own _ _ 2 .final (by simp [partDeclared])
  have heq := final_disjointSlice_sets_asserts_and_possible_iff partSlicePool
    partIdsCanon_mem_unpartitioned partSlicePool_no_child_of_atom
    partDeclared partScopes specs hfin hchain rfl
  exact ⟨uniformParentSlices_singleton_canonical 2 2 (by decide) 0,
         uniformParentSlices_singleton_canonical 2 2 (by decide) 1,
         heq.1, heq.2⟩

-- [utest->req~behavioral-identities~1]
/-- Weighted parent-block witness (`blockSize = ![2, 1]`, `H = 2`, `poolSize = 6`):
blocks receive disjoint contiguous slices of exact cardinalities `4` and `2`. -/
theorem mech1_weighted_blocks_disjoint_and_card :
    let bs : Fin 2 → Nat := fun | 0 => 2 | 1 => 1
    let hfit : ∑ b : Fin 2, bs b * 2 ≤ 6 := by decide
    Disjoint (DisjointParentSlices bs 2 6 hfit 0) (DisjointParentSlices bs 2 6 hfit 1) ∧
    (DisjointParentSlices bs 2 6 hfit 0).encard = 4 ∧
    (DisjointParentSlices bs 2 6 hfit 1).encard = 2 := by
  intro bs hfit
  exact ⟨disjointParentSlices_pairwiseDisjoint bs 2 6 hfit (by decide),
         disjointParentSlices_encard bs 2 6 hfit 0,
         disjointParentSlices_encard bs 2 6 hfit 1⟩

/-! ## 2. Mechanism 2: Multi-parent first-appearance `Releases` ordering -/

/-- 2-parent, mutable `0..1` child model:
- `0`: synthetic `root`
- `1`: `Parent` (`2..2`, `final`)
- `2`: `Child` (`0..1` under `Parent`, mutable — NOT `final`) -/
def sibModel : Structural.Core 3 := partModel

def sibDeclared : Fin 3 → Set Modifiers.Modifier
  | 1 => {.final}
  | _ => ∅

def sibScopes : Fin 3 → Option Nat
  | 0 => some 1
  | 1 => some 2
  | 2 => some 3

inductive SibObj where
  | root
  | par (p : Fin 2)
  | child (c : Fin 3)
  deriving DecidableEq

def sibSlots : Fin 3 ↪ SibObj :=
  ⟨SibObj.child, fun _ _ h => SibObj.child.inj h⟩

@[simp] theorem sibSlots_apply (i : Fin 3) : sibSlots i = .child i := rfl

def sibRank : SibObj → Nat
  | .root => 0
  | .par p => p.val + 1
  | .child c => c.val + 10

def sibDirectType : SibObj → Fin 3
  | .root => 0
  | .par _ => 1
  | .child _ => 2

def sibPools : Set (Identities (Fin 3) SibObj) :=
  {ids | ids.root = .root ∧
    ids.directType = sibDirectType ∧
    ids.parent .root = none ∧
    (∀ p : Fin 2, ids.parent (.par p) = some .root) ∧
    (∀ c : Fin 3, ∃ p : Fin 2, ids.parent (.child c) = some (.par p))}

theorem sibPools_permClosed : PermClosedPools sibSlots sibPools := by
  rintro ids ⟨hrt, hdt, hpr, hpp, hpc⟩ π
  have hrt_not : SibObj.root ∉ Set.range sibSlots := by rintro ⟨i, hi⟩; cases hi
  have hpar_not : ∀ p : Fin 2, SibObj.par p ∉ Set.range sibSlots := by
    intro p; rintro ⟨i, hi⟩; cases hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change slotPerm sibSlots π ids.root = .root
    rw [hrt, slotPerm_apply_of_notMem sibSlots π hrt_not]
  · rw [permuteIdentities_directType_eq ids (slotPerm sibSlots π)
      (slotPerm_preserves_directType ids sibSlots 2 (fun i => by rw [hdt]; rfl) π), hdt]
  · change (ids.parent ((slotPerm sibSlots π).symm .root)).map (slotPerm sibSlots π) = none
    rw [slotPerm_symm_apply_of_notMem sibSlots π hrt_not, hpr]; rfl
  · intro p
    change (ids.parent ((slotPerm sibSlots π).symm (.par p))).map (slotPerm sibSlots π) = some .root
    rw [slotPerm_symm_apply_of_notMem sibSlots π (hpar_not p), hpp p, Option.map_some,
      slotPerm_apply_of_notMem sibSlots π hrt_not]
  · intro c
    obtain ⟨p, hp⟩ := hpc (π.symm c)
    refine ⟨p, ?_⟩
    change (ids.parent ((slotPerm sibSlots π).symm (sibSlots c))).map (slotPerm sibSlots π) =
      some (.par p)
    rw [slotPerm_symm_apply_slot, sibSlots_apply, hp, Option.map_some,
      slotPerm_apply_of_notMem sibSlots π (hpar_not p)]

-- [utest->req~behavioral-identities~1]
-- [utest->req~behavioral-k-induction~1]
/-- Mechanism 2 end-to-end equivalence on `sibModel`: restricting `sibPools` by
`MultiParentFirstAppearOrdered sibSlots (fun p₁ p₂ => sibRank p₁ < sibRank p₂)`
preserves `Model.Asserts` and `Model.Possible` identically for every `Observation.sets`
`ConstraintSpec`. -/
theorem mech2_multiParent_sibModel_asserts_and_possible_iff
    (specs : Set (ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3)))) :
    let mdl := poolFamilySetsModel sibModel sibPools sibDeclared sibScopes specs
    let mdlSym := restrictModel mdl
      (MultiParentFirstAppearOrdered sibSlots (fun p₁ p₂ => sibRank p₁ < sibRank p₂))
    (∀ a : ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3)),
      mdl.Asserts (a.toConstraint sibModel) ↔ mdlSym.Asserts (a.toConstraint sibModel)) ∧
    (∀ sc : Set (ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3))),
      mdl.Possible (ConstraintSpec.toConstraint sibModel '' sc) ↔
      mdlSym.Possible (ConstraintSpec.toConstraint sibModel '' sc)) := by
  refine multiParent_symmetryBreaking_sets_asserts_and_possible_iff
    sibModel sibPools sibDeclared sibScopes specs (d := 2) (c := 1) rfl rfl le_rfl
    sibSlots sibPools_permClosed ?_ ?_ sibRank ?_
  · rintro ids ⟨_, hdt, _⟩ i; rw [hdt]; rfl
  · rintro ids ⟨_, _, _, _, hpc⟩ i p hp
    obtain ⟨q, hq⟩ := hpc i
    have hpq : p = .par q := Option.some.inj (hp.symm.trans hq)
    subst hpq; rintro ⟨j, hj⟩; cases hj
  · rintro ids ⟨_, _, _, _, hpc⟩ i j p₁ p₂ hp₁ hp₂ hr
    obtain ⟨q₁, hq₁⟩ := hpc i
    obtain ⟨q₂, hq₂⟩ := hpc j
    have h1 : p₁ = .par q₁ := Option.some.inj (hp₁.symm.trans hq₁)
    have h2 : p₂ = .par q₂ := Option.some.inj (hp₂.symm.trans hq₂)
    subst h1; subst h2
    simp only [sibRank] at hr
    exact congrArg SibObj.par (Fin.ext (by omega))

/-- Concrete 3-sibling trace with simultaneous birth at `t = 0` (`child 0` under `par 1`,
`child 1` under `par 0` — out of parent order), death at `t = 1`/`t = 2`, delayed birth
of `child 2` under `par 0` at `t = 2`, and reappearance of `child 0` at `t ≥ 3`. -/
def sibUnsortedIds : Identities (Fin 3) SibObj where
  root := .root
  directType := sibDirectType
  parent
    | .root => none
    | .par _ => some .root
    | .child 0 => some (.par 1)
    | .child 1 => some (.par 0)
    | .child 2 => some (.par 0)

def sibUnsortedTrace : Trace (Fin 3) SibObj where
  identities := sibUnsortedIds
  live
    | 0 => {.root, .par 0, .par 1, .child 0, .child 1}
    | 1 => {.root, .par 0, .par 1, .child 0}
    | 2 => {.root, .par 0, .par 1, .child 2}
    | _ => {.root, .par 0, .par 1, .child 0, .child 2}
  deref _ _ _ _ := False

/-- Canonical sorted counterpart obtained by swapping `child 0 ↔ child 1`:
`child 0` (under `par 0`) born at `t = 0`, `child 1` (under `par 1`) born at `t = 0` and
reappears at `t ≥ 3`, `child 2` (under `par 0`, smaller parent than `par 1`!) born at `t = 2`. -/
def sibSortedIds : Identities (Fin 3) SibObj where
  root := .root
  directType := sibDirectType
  parent
    | .root => none
    | .par _ => some .root
    | .child 0 => some (.par 0)
    | .child 1 => some (.par 1)
    | .child 2 => some (.par 0)

def sibSortedTrace : Trace (Fin 3) SibObj where
  identities := sibSortedIds
  live
    | 0 => {.root, .par 0, .par 1, .child 1, .child 0}
    | 1 => {.root, .par 0, .par 1, .child 1}
    | 2 => {.root, .par 0, .par 1, .child 2}
    | _ => {.root, .par 0, .par 1, .child 1, .child 2}
  deref _ _ _ _ := False

/-- Trace where `child 1` and `child 2` are both never alive yet share the same static
parent `par 0` (`ok = False`), verifying vacuous satisfaction of `MultiParentFirstAppearOrdered`. -/
def sibNeverAliveIds : Identities (Fin 3) SibObj where
  root := .root
  directType := sibDirectType
  parent
    | .root => none
    | .par _ => some .root
    | .child _ => some (.par 0)

def sibNeverAliveTrace : Trace (Fin 3) SibObj where
  identities := sibNeverAliveIds
  live _ := {.root, .par 0, .par 1, .child 0}
  deref _ _ _ _ := False

-- [utest->req~behavioral-identities~1]
/-- Kernel-checked trace witnesses for Mechanism 2:
1. `sibUnsortedTrace` fails `MultiParentFirstAppearOrdered` at `(0, 1)` (simultaneous
   birth at `t = 0` with `par 1 > par 0`),
2. `sibSortedTrace` satisfies `MultiParentFirstAppearOrdered` across both `(0, 1)`
   (simultaneous birth with `par 0 < par 1`) and `(1, 2)` (`firstAppear child 1 = 0 < 2 =
   firstAppear child 2` despite `par 1 > par 0` and reappearance of `child 1` at `t = 3`),
3. The too-strong unconditional LHS formula `Releases (prevAlive ∧ ok) (currAlive → prevAlive ∧ ok)`
   falsely rejects `sibSortedTrace` at `(1, 2)`,
4. `sibNeverAliveTrace` satisfies `MultiParentFirstAppearOrdered` even though dead slots
   `child 1` and `child 2` share parent `par 0`. -/
theorem mech2_sibModel_trace_witnesses :
    ¬ MultiParentFirstAppearOrdered sibSlots (fun p₁ p₂ => sibRank p₁ < sibRank p₂) sibUnsortedTrace ∧
    MultiParentFirstAppearOrdered sibSlots (fun p₁ p₂ => sibRank p₁ < sibRank p₂) sibSortedTrace ∧
    ¬ Releases
        (fun t => SibObj.child 1 ∈ sibSortedTrace.live t ∧ sibRank (.par 1) < sibRank (.par 0))
        (fun t => SibObj.child 2 ∈ sibSortedTrace.live t →
          SibObj.child 1 ∈ sibSortedTrace.live t ∧ sibRank (.par 1) < sibRank (.par 0)) ∧
    MultiParentFirstAppearOrdered sibSlots (fun p₁ p₂ => sibRank p₁ < sibRank p₂) sibNeverAliveTrace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := h 0 (by decide)
    have hres := h01 0 (fun j hj => by omega) (by simp [sibUnsortedTrace])
    obtain ⟨p₁, p₂, hp₁, hp₂, hlt⟩ := hres.2
    simp only [sibUnsortedTrace, sibUnsortedIds, sibSlots_apply] at hp₁ hp₂
    change some (SibObj.par 1) = some p₁ at hp₁
    change some (SibObj.par 0) = some p₂ at hp₂
    cases hp₁; cases hp₂
    simp [sibRank] at hlt
  · intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rw [firstAppearOrderedRel_iff]
      have hf0 : firstAppear (fun t => sibSlots ⟨0, by omega⟩ ∈ sibSortedTrace.live t) = (0 : ENat) :=
        (firstAppear_eq_coe_iff _ 0).mpr ⟨by simp [sibSortedTrace], fun j hj => by omega⟩
      have hf1 : firstAppear (fun t => sibSlots ⟨0 + 1, hi⟩ ∈ sibSortedTrace.live t) = (0 : ENat) :=
        (firstAppear_eq_coe_iff _ 0).mpr ⟨by simp [sibSortedTrace], fun j hj => by omega⟩
      refine Or.inr ⟨hf0.trans hf1.symm, fun _ => ⟨.par 0, .par 1, rfl, rfl, by decide⟩⟩
    · rw [firstAppearOrderedRel_iff]
      have hf1 : firstAppear (fun t => sibSlots ⟨1, by omega⟩ ∈ sibSortedTrace.live t) = (0 : ENat) :=
        (firstAppear_eq_coe_iff _ 0).mpr ⟨by simp [sibSortedTrace], fun j hj => by omega⟩
      have hf2 : firstAppear (fun t => sibSlots ⟨1 + 1, hi⟩ ∈ sibSortedTrace.live t) = (2 : ENat) :=
        (firstAppear_eq_coe_iff _ 2).mpr ⟨by simp [sibSortedTrace], fun j hj => by
          have hj_cases : j = 0 ∨ j = 1 := by omega
          rcases hj_cases with rfl | rfl <;> simp [sibSortedTrace]⟩
      exact Or.inl (by rw [hf1, hf2]; exact Nat.cast_lt.mpr (by decide))
  · intro h
    have hok := unconditional_ok_forces_ok h (t := 2) (by simp [sibSortedTrace])
    simp [sibRank] at hok
  · intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · apply firstAppearOrderedRel_of_lt
      have hf0 : firstAppear (fun t => sibSlots ⟨0, by omega⟩ ∈ sibNeverAliveTrace.live t) = (0 : ENat) :=
        (firstAppear_eq_coe_iff _ 0).mpr ⟨by simp [sibNeverAliveTrace], fun j hj => by omega⟩
      have hf1 : firstAppear (fun t => sibSlots ⟨0 + 1, hi⟩ ∈ sibNeverAliveTrace.live t) = ⊤ :=
        (firstAppear_eq_top_iff _).mpr (fun t => by simp [sibNeverAliveTrace])
      rw [hf0, hf1]
      exact ENat.natCast_lt_top 0
    · exact firstAppearOrderedRel_of_both_never
        (fun t => by simp [sibNeverAliveTrace])
        (fun t => by simp [sibNeverAliveTrace])

/-! ## 3. Soundness Boundary 1: Non-equivariant constraint breaks `Model.Possible` -/

/-- Single-parent `0..1` mutable child model (`root`, `Parent 1..1`, `Child 0..1`). -/
def sp1Model : Structural.Core 3 where
  family := {
    root := 0
    parent := fun
      | 0 => none
      | 1 => some 0
      | 2 => some 1
    reference := fun _ => .basic
    super := fun _ => none
    origin := fun
      | 0 => .syntheticRoot
      | _ => .user
    isAbstract := fun _ => false
    name := fun
      | 0 => "root"
      | 1 => "Parent"
      | 2 => "Child"
    multiplicity := fun
      | 0 => Clafer.one
      | 1 => Clafer.one
      | 2 => Clafer.optional
    group := fun _ => {} }
  id d := ⟨d.val⟩
  group _ := Clafer.unrestricted
  authoredAbstract _ := false

theorem sp1Model_ancestry (a b : Fin 3) :
    sp1Model.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h; induction h with
    | refl => rfl
    | tail _ e _ => cases e
  · rintro rfl; exact .refl

inductive Sp1Obj where
  | root
  | p0
  | c0
  | c1
  deriving DecidableEq

def sp1Ids : Identities (Fin 3) Sp1Obj where
  root := .root
  directType
    | .root => 0
    | .p0 => 1
    | .c0 => 2
    | .c1 => 2
  parent
    | .root => none
    | .p0 => some .root
    | .c0 => some .p0
    | .c1 => some .p0

def sp1Slots : Fin 2 ↪ Sp1Obj :=
  ⟨fun | 0 => .c0 | 1 => .c1, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Non-equivariant observation directly naming sibling identity `c1` vs `c0`. -/
def nonEquivObs (τ : Trace (Fin 3) Sp1Obj) :
    PartialObservation (fun _ => Unit) (fun _ => Empty) Sp1Obj where
  atom _ _ t := some (Sp1Obj.c1 ∈ τ.live t ∧ Sp1Obj.c0 ∉ τ.live t)
  domain d _ _ := Empty.elim d

def nonEquivConstraint : Properties.Constraint (Fin 3) (fun _ => Unit) (fun _ => Empty) Sp1Obj :=
  Properties.Constraint.root (.initially (.atom ()))

def onlyC1At0Trace : Trace (Fin 3) Sp1Obj where
  identities := sp1Ids
  live _ := {.root, .p0, .c1}
  deref _ _ _ _ := False

theorem onlyC1At0Trace_valid : Structural.Valid sp1Model onlyC1At0Trace := by
  refine ⟨⟨rfl, ?_, ?_, rfl, ?_, ?_⟩, fun _ => by simp [onlyC1At0Trace, sp1Ids], ?_, fun t => ?_⟩
  · intro x hx; cases x <;> simp [onlyC1At0Trace, sp1Ids, sp1Model] at hx ⊢
  · intro x; cases x <;> rfl
  · intro x hx; cases x with
    | root => exact absurd rfl hx
    | p0 => exact ⟨.root, rfl⟩
    | c0 => exact ⟨.p0, rfl⟩
    | c1 => exact ⟨.p0, rfl⟩
  · intro x p hp; cases x with
    | root => simp [onlyC1At0Trace, sp1Ids] at hp
    | p0 => simp [onlyC1At0Trace, sp1Ids] at hp; subst hp; exact ⟨0, rfl, .refl⟩
    | c0 => simp [onlyC1At0Trace, sp1Ids] at hp; subst hp; exact ⟨1, rfl, .refl⟩
    | c1 => simp [onlyC1At0Trace, sp1Ids] at hp; subst hp; exact ⟨1, rfl, .refl⟩
  · intro t x p hx hp
    cases x <;> simp [onlyC1At0Trace, sp1Ids] at hx hp <;> subst hp <;> simp [onlyC1At0Trace]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun d p x hcont => ?_, fun d x y hl => False.elim hl⟩
      obtain ⟨⟨hp, hx, hpar⟩, hanc, hpar_d⟩ := hcont
      have hdx : sp1Ids.directType x = d := (sp1Model_ancestry _ _).mp hanc
      cases x with
      | root => simp [onlyC1At0Trace, sp1Ids] at hpar
      | p0 =>
        simp [onlyC1At0Trace, sp1Ids] at hpar; subst hpar; subst hdx
        exact ⟨⟨hx, .refl⟩, 0, rfl, ⟨hp, .refl⟩⟩
      | c0 => simp [onlyC1At0Trace] at hx
      | c1 =>
        simp [onlyC1At0Trace, sp1Ids] at hpar; subst hpar; subst hdx
        exact ⟨⟨hx, .refl⟩, 1, rfl, ⟨hp, .refl⟩⟩
    · intro x
      simp only [Trace.raw, onlyC1At0Trace, sp1Ids, Set.mem_ofPred_eq, sp1Model_ancestry]
      cases x <;> simp [sp1Model]
    · intro d hd ⟨hx, hanc⟩
      have := (sp1Model_ancestry _ _).mp hanc
      exact hd this.symm
    · intro d c hsup; cases hsup
    · intro d habs; simp [sp1Model] at habs
    · intro d c hpar x ⟨hx, hanc⟩
      have hdx : sp1Ids.directType x = d := (sp1Model_ancestry _ _).mp hanc
      cases x with
      | root =>
        have : d = 0 := hdx.symm
        subst this; simp [sp1Model] at hpar
      | p0 =>
        have : d = 1 := hdx.symm
        subst this
        refine ⟨.root, ⟨⟨by simp [onlyC1At0Trace], hx, rfl⟩, .refl, by simp [sp1Model]⟩, ?_⟩
        intro q hq; exact Option.some.inj hq.1.2.2.symm
      | c0 => simp [onlyC1At0Trace] at hx
      | c1 =>
        have : d = 2 := hdx.symm
        subst this
        refine ⟨.p0, ⟨⟨by simp [onlyC1At0Trace], hx, rfl⟩, .refl, by simp [sp1Model]⟩, ?_⟩
        intro q hq; exact Option.some.inj hq.1.2.2.symm
    · intro d c href; fin_cases d <;> simp [sp1Model, MCS.ReferenceTo.target] at href
    · intro _ _ _ _ _ hl; exact False.elim hl
    · intro _ _ _ _ _ _ _ _ _ hl; exact False.elim hl.choose_spec.2.2
    · intro d c hpar p ⟨hp, hanc⟩
      have hdp : sp1Ids.directType p = c := (sp1Model_ancestry _ _).mp hanc
      fin_cases d <;> simp [sp1Model] at hpar
      · subst hpar
        cases p with
        | root =>
          refine ⟨⟨⟨fun _ => ⟨.p0, ⟨⟨hp, by simp [onlyC1At0Trace], rfl⟩, .refl, by simp [sp1Model]⟩⟩,
            fun i j _ => Fin.ext (by
              have hi : i.val < 1 := i.isLt
              have hj : j.val < 1 := j.isLt
              omega)⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => ?_⟩⟩⟩
          obtain ⟨⟨_, hx, hxp⟩, hxa, _⟩ := x.property
          obtain ⟨⟨_, hy, hyp⟩, hya, _⟩ := y.property
          have hdx := (sp1Model_ancestry _ _).mp hxa
          have hdy := (sp1Model_ancestry _ _).mp hya
          cases xval : x.val <;> cases yval : y.val <;>
            simp_all [onlyC1At0Trace, sp1Ids]; exact Subtype.ext (by rw [xval, yval])
        | p0 | c0 | c1 => simp [sp1Ids] at hdp
      · subst hpar
        cases p with
        | p0 =>
          refine ⟨⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => ?_⟩⟩⟩
          obtain ⟨⟨_, hx, _⟩, hxa, _⟩ := x.property
          obtain ⟨⟨_, hy, _⟩, hya, _⟩ := y.property
          have hdx := (sp1Model_ancestry _ _).mp hxa
          have hdy := (sp1Model_ancestry _ _).mp hya
          cases xval : x.val <;> cases yval : y.val <;>
            simp_all [onlyC1At0Trace, sp1Ids]; exact Subtype.ext (by rw [xval, yval])
        | root | c0 | c1 => simp [sp1Ids] at hdp
    · intro d _ _
      exact ⟨⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩, trivial⟩
    · intro d₁ d₂ x ⟨_, h1⟩ ⟨_, h2⟩
      exact Or.inl ((sp1Model_ancestry _ _).mp h1 ▸ (sp1Model_ancestry _ _).mp h2 ▸ .refl)
    · intro x hx
      cases x with
      | root => exact Relation.ReflTransGen.refl
      | p0 =>
        exact Relation.ReflTransGen.single ⟨1, ⟨by simp [Trace.raw, onlyC1At0Trace, sp1Ids], hx, rfl⟩, .refl, by simp [sp1Model]⟩
      | c0 => simp [onlyC1At0Trace] at hx
      | c1 =>
        exact (Relation.ReflTransGen.single
            ⟨1, ⟨by simp [Trace.raw, onlyC1At0Trace, sp1Ids], by simp [onlyC1At0Trace], rfl⟩, .refl, by simp [sp1Model]⟩).tail
          ⟨2, ⟨by simp [onlyC1At0Trace], hx, rfl⟩, .refl, by simp [sp1Model]⟩

-- [utest->req~behavioral-identities~1]
/-- Soundness Boundary 1 (non-equivariant constraint):
1. `nonEquivObs` is NOT `EmbeddingEquivariantObs` under swapping `c0 ↔ c1`,
2. Without symmetry breaking, `nonEquivConstraint` is satisfiable (`Model.Possible`),
3. With `SingleParentFirstAppearOrdered sp1Slots`, `nonEquivConstraint` becomes
   UNSATISFIABLE (`¬ Model.Possible` — false UNSAT). -/
theorem boundary1_nonEquivariant_false_unsat :
    let mdl : Properties.Model (Fin 3) (fun _ => Unit) (fun _ => Empty) Sp1Obj :=
      ⟨{τ | τ.identities = sp1Ids ∧ Structural.Valid sp1Model τ}, nonEquivObs, ∅⟩
    let mdlSym := restrictModel mdl (SingleParentFirstAppearOrdered sp1Slots)
    let swapC : Equiv.Perm Sp1Obj := slotPerm sp1Slots (Equiv.swap 0 1)
    ¬ EmbeddingEquivariantObs Set.univ swapC (nonEquivObs onlyC1At0Trace)
        (nonEquivObs (transportTrace sp1Ids swapC onlyC1At0Trace)) ∧
    mdl.Possible {nonEquivConstraint} ∧
    ¬ mdlSym.Possible {nonEquivConstraint} := by
  intro mdl mdlSym swapC
  refine ⟨?_, ?_, ?_⟩
  · intro hobs
    have heq := hobs.atom_eq () (.closed .root) 0 ⟨trivial, fun i => Fin.elim0 i⟩
    have h1 : Sp1Obj.c1 ∈ onlyC1At0Trace.live 0 ∧ Sp1Obj.c0 ∉ onlyC1At0Trace.live 0 := by
      simp [onlyC1At0Trace]
    have h2 : ¬ (Sp1Obj.c1 ∈ (transportTrace sp1Ids swapC onlyC1At0Trace).live 0 ∧
        Sp1Obj.c0 ∉ (transportTrace sp1Ids swapC onlyC1At0Trace).live 0) := by
      rintro ⟨hc1, _⟩
      rw [transportTrace_perm_live_iff] at hc1
      have hsym : swapC.symm .c1 = .c0 := by
        change (slotPerm sp1Slots (Equiv.swap 0 1)).symm (sp1Slots 1) = sp1Slots 0
        rw [slotPerm_symm_apply_slot]
        simp
      rw [hsym] at hc1
      simp [onlyC1At0Trace] at hc1
    simp only [nonEquivObs, Option.some.injEq, eq_iff_iff] at heq
    exact h2 (heq.mpr h1)
  · refine ⟨onlyC1At0Trace, ⟨⟨rfl, onlyC1At0Trace_valid⟩, fun _ h => h.elim⟩, ?_⟩
    rintro _ rfl
    unfold nonEquivConstraint
    rw [Properties.Constraint.root_holds _ _ _ onlyC1At0Trace_valid.root_live]
    intro t
    cases t with
    | zero =>
      refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
      simp [mdl, nonEquivObs, Formula.denote, polarity, PartialObservation.canonical,
        PartialObservation.complete, onlyC1At0Trace]
    | succ t =>
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · rcases hs.2 with h0 | ⟨k, _, hnot⟩
        · cases h0
        · exact absurd (by simp [Environment.closed, onlyC1At0Trace, sp1Ids]) hnot
      · rcases hs.2 with h0 | ⟨k, _, hnot⟩
        · cases h0
        · exact absurd (by simp [Environment.closed, onlyC1At0Trace, sp1Ids]) hnot
  · rintro ⟨τ, ⟨⟨⟨hids, hv⟩, hsym⟩, _⟩, hsc⟩
    have hhold := hsc nonEquivConstraint rfl
    unfold nonEquivConstraint at hhold
    rw [Properties.Constraint.root_holds _ _ _ hv.root_live] at hhold
    have hsat0 := hhold 0
    have hst0 : τ.Starts 0 τ.identities.root := (τ.starts_zero _).mpr (hv.root_live 0)
    have hden0 := hsat0.2 hst0
    simp only [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
      ite_true] at hden0
    change (Sp1Obj.c1 ∈ τ.live 0 ∧ Sp1Obj.c0 ∉ τ.live 0) at hden0
    have h01 := hsym 0 (by decide)
    have hc0 : Sp1Obj.c0 ∈ τ.live 0 := h01 0 (fun j hj => by omega) hden0.1
    exact hden0.2 hc0

/-! ## 4. Soundness Boundary 2: Cyclic mutual-reference symmetry breaking (`A ↔ B`) -/

/-- Symmetric 2×2 mutual-reference model (`A 2..2 -> B`, `B 2..2 -> A`, both set references):
- `0`: synthetic `root`
- `1`: `A` (`2..2` under `root`, `.referenceSet` targeting `2`)
- `2`: `B` (`2..2` under `root`, `.referenceSet` targeting `1`) -/
def cycModel : Structural.Core 3 where
  family := {
    root := 0
    parent := fun
      | 0 => none
      | 1 => some 0
      | 2 => some 0
    reference := fun
      | 0 => .basic
      | 1 => .set 2
      | 2 => .set 1
    super := fun _ => none
    origin := fun
      | 0 => .syntheticRoot
      | _ => .user
    isAbstract := fun _ => false
    name := fun
      | 0 => "root"
      | 1 => "A"
      | 2 => "B"
    multiplicity := fun
      | 0 => Clafer.one
      | 1 => ⟨2, .finite 2⟩
      | 2 => ⟨2, .finite 2⟩
    group := fun _ => {} }
  id d := ⟨d.val⟩
  group _ := Clafer.unrestricted
  authoredAbstract _ := false

theorem cycModel_ancestry (a b : Fin 3) :
    cycModel.toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h; induction h with
    | refl => rfl
    | tail _ e _ => cases e
  · rintro rfl; exact .refl

theorem cycModel_wellFormed : cycModel.WellFormed := by
  constructor
  · intro d; fin_cases d <;> simp [cycModel]
  · simp [cycModel]
  · intro d p hp; fin_cases d <;> simp [cycModel] at hp
  · intro d e p hd; fin_cases d <;> simp [cycModel] at hd
  · intro d hd; simp [cycModel] at hd
  · intro d hp hne; fin_cases d <;> simp [cycModel] at hp hne
  · intro d s p hs; cases hs
  · intro d s o a b hs; cases hs
  · refine ⟨fun | 0 => 0 | _ => 1, fun d p hp => ?_⟩
    fin_cases d <;> simp [cycModel] at hp <;> subst hp <;> decide
  · exact ⟨fun _ => 0, fun _ _ hs => by cases hs⟩
  · intro a b he; exact Fin.ext (congrArg Clafer.DeclId.value he)
  · intro d; fin_cases d <;> simp [cycModel, Clafer.ValidRange, Clafer.one]
  · intro d; fin_cases d <;> simp [cycModel, Clafer.ValidRange, Clafer.unrestricted]
  · intro d; fin_cases d <;> rfl

inductive CycObj where
  | root
  | a (i : Fin 2)
  | b (i : Fin 2)
  deriving DecidableEq

def cycIds : Identities (Fin 3) CycObj where
  root := .root
  directType
    | .root => 0
    | .a _ => 1
    | .b _ => 2
  parent
    | .root => none
    | .a _ => some .root
    | .b _ => some .root

/-- Equivariant `Observation.sets` constraint attached at `A` (`nested cycModel 1`):
`no (this.A.B ∩ this)` — i.e., `s (r x) ≠ x` (the mutual reference composition has
no fixed points). -/
def cycNoFixedPointSpec : ConstraintSpec 3 (SetAtom (Fin 3)) (SetExpr (Fin 3)) where
  attachment := .nested 1
  body := .not (.atom (.inhabited (.inter (.step (.deref 2) (.thisStep (.deref 1))) .this)))

/-- Independent symmetry breaker for `A → B` (`A₀ ↦ B₀, A₁ ↦ B₁` at `t = 0`). -/
def breakAB (τ : Trace (Fin 3) CycObj) : Prop :=
  τ.deref 0 1 (.a 0) (.b 0) ∧ τ.deref 0 1 (.a 1) (.b 1)

/-- Independent symmetry breaker for `B → A` (`B₀ ↦ A₀, B₁ ↦ A₁` at `t = 0`). -/
def breakBA (τ : Trace (Fin 3) CycObj) : Prop :=
  τ.deref 0 2 (.b 0) (.a 0) ∧ τ.deref 0 2 (.b 1) (.a 1)

/-- Construct a constant trace on `cycIds` from two permutations `r, s : Fin 2 → Fin 2`
representing `A → B` and `B → A`. -/
def mkCycTrace (r s : Equiv.Perm (Fin 2)) : Trace (Fin 3) CycObj where
  identities := cycIds
  live _ := Set.univ
  deref _ d x y :=
    (d = 1 ∧ ∃ i : Fin 2, x = .a i ∧ y = .b (r i)) ∨
    (d = 2 ∧ ∃ j : Fin 2, x = .b j ∧ y = .a (s j))

private theorem mkCycTrace_valid (r s : Equiv.Perm (Fin 2)) :
    Structural.Valid cycModel (mkCycTrace r s) := by
  refine ⟨⟨rfl, ?_, ?_, rfl, ?_, ?_⟩, fun _ => trivial, fun _ _ _ _ _ => trivial, fun t => ?_⟩
  · intro x hx; cases x <;> simp [mkCycTrace, cycIds, cycModel] at hx ⊢
  · intro x; cases x <;> rfl
  · intro x hx; cases x with
    | root => exact absurd rfl hx
    | a _ => exact ⟨.root, rfl⟩
    | b _ => exact ⟨.root, rfl⟩
  · intro x p hp; cases x with
    | root => simp [mkCycTrace, cycIds] at hp
    | a _ => simp [mkCycTrace, cycIds] at hp; subst hp; exact ⟨0, rfl, .refl⟩
    | b _ => simp [mkCycTrace, cycIds] at hp; subst hp; exact ⟨0, rfl, .refl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro d p x ⟨⟨hp, hx, hpar⟩, hanc, _⟩
        have hdx : cycIds.directType x = d := (cycModel_ancestry _ _).mp hanc
        cases x with
        | root => simp [mkCycTrace, cycIds] at hpar
        | a _ => simp [mkCycTrace, cycIds] at hpar; subst hpar; subst hdx; exact ⟨⟨hx, .refl⟩, 0, rfl, ⟨hp, .refl⟩⟩
        | b _ => simp [mkCycTrace, cycIds] at hpar; subst hpar; subst hdx; exact ⟨⟨hx, .refl⟩, 0, rfl, ⟨hp, .refl⟩⟩
      · rintro d x y (⟨rfl, i, rfl, rfl⟩ | ⟨rfl, j, rfl, rfl⟩)
        · exact ⟨⟨trivial, .refl⟩, 2, rfl, ⟨trivial, .refl⟩⟩
        · exact ⟨⟨trivial, .refl⟩, 1, rfl, ⟨trivial, .refl⟩⟩
    · intro x
      simp only [Trace.raw, mkCycTrace, cycIds, Set.mem_ofPred_eq, cycModel_ancestry]
      cases x <;> simp [cycModel]
    · intro d hd ⟨_, hanc⟩
      exact hd ((cycModel_ancestry _ _).mp hanc).symm
    · intro d c hsup; cases hsup
    · intro d habs; simp [cycModel] at habs
    · intro d c hpar x ⟨_, hanc⟩
      have hdx := (cycModel_ancestry _ _).mp hanc
      cases x with
      | root => subst hdx; simp [mkCycTrace, cycIds, cycModel] at hpar
      | a _ =>
        subst hdx
        refine ⟨.root, ⟨⟨trivial, trivial, rfl⟩, .refl, by simp [mkCycTrace, cycIds, cycModel]⟩, ?_⟩
        intro q hq; exact Option.some.inj hq.1.2.2.symm
      | b _ =>
        subst hdx
        refine ⟨.root, ⟨⟨trivial, trivial, rfl⟩, .refl, by simp [mkCycTrace, cycIds, cycModel]⟩, ?_⟩
        intro q hq; exact Option.some.inj hq.1.2.2.symm
    · intro d c href x ⟨_, hanc⟩
      have hdx := (cycModel_ancestry _ _).mp hanc
      fin_cases d <;> simp [cycModel, MCS.ReferenceTo.target] at href
      · subst href
        cases x with
        | a i =>
          refine ⟨.b (r i), Or.inl ⟨rfl, i, rfl, rfl⟩, ?_⟩
          rintro z (⟨_, i', hi, rfl⟩ | ⟨h2, _⟩)
          · cases hi; rfl
          · cases h2
        | root | b _ => simp [mkCycTrace, cycIds] at hdx
      · subst href
        cases x with
        | b j =>
          refine ⟨.a (s j), Or.inr ⟨rfl, j, rfl, rfl⟩, ?_⟩
          rintro z (⟨h1, _⟩ | ⟨_, j', hj, rfl⟩)
          · cases h1
          · cases hj; rfl
        | root | a _ => simp [mkCycTrace, cycIds] at hdx
    · rintro d₁ d₂ x y z (⟨rfl, i, rfl, rfl⟩ | ⟨rfl, j, rfl, rfl⟩)
        (⟨_, i', hi, rfl⟩ | ⟨_, j', hj, rfl⟩)
      · cases hi; rfl
      · cases hj
      · cases hi
      · cases hj; rfl
    · intro d o hown _ p y x z _ ⟨o₁, ho₁, _, hl₁⟩ _ ⟨o₂, ho₂, _, hl₂⟩
      have h1 : o₁ = o := InheritedReference.Owner.unique ho₁ hown
      have h2 : o₂ = o := InheritedReference.Owner.unique ho₂ hown
      subst h1; subst h2
      rcases hl₁ with (⟨rfl, i₁, rfl, rfl⟩ | ⟨rfl, j₁, rfl, rfl⟩) <;>
        rcases hl₂ with (⟨h12, i₂, rfl, hy⟩ | ⟨h12, j₂, rfl, hy⟩)
      · exact congrArg CycObj.a (r.injective (CycObj.b.inj hy))
      · cases h12
      · cases h12
      · exact congrArg CycObj.b (s.injective (CycObj.a.inj hy))
    · intro d c hpar p ⟨_, hanc⟩
      have hdp := (cycModel_ancestry _ _).mp hanc
      fin_cases d <;> simp [cycModel] at hpar
      · subst hpar
        cases p with
        | root =>
          refine ⟨⟨⟨fun i => ⟨.a i, ⟨⟨trivial, trivial, rfl⟩, .refl, by simp [cycModel]⟩⟩,
            fun i j h => CycObj.a.inj (congrArg Subtype.val h)⟩⟩,
            ⟨⟨fun x => match x.val with | .a i => i | _ => 0, fun x y hxy => ?_⟩⟩⟩
          have hx := (cycModel_ancestry _ _).mp x.property.2.1
          have hy := (cycModel_ancestry _ _).mp y.property.2.1
          cases xval : x.val with
          | a i =>
            cases yval : y.val with
            | a j =>
              simp only [xval, yval] at hxy
              exact Subtype.ext (by rw [xval, yval, hxy])
            | root | b _ => rw [yval] at hy; simp [mkCycTrace, cycIds] at hy
          | root | b _ => rw [xval] at hx; simp [mkCycTrace, cycIds] at hx
        | a _ | b _ => simp [mkCycTrace, cycIds] at hdp
      · subst hpar
        cases p with
        | root =>
          refine ⟨⟨⟨fun j => ⟨.b j, ⟨⟨trivial, trivial, rfl⟩, .refl, by simp [cycModel]⟩⟩,
            fun i j h => CycObj.b.inj (congrArg Subtype.val h)⟩⟩,
            ⟨⟨fun x => match x.val with | .b j => j | _ => 0, fun x y hxy => ?_⟩⟩⟩
          have hx := (cycModel_ancestry _ _).mp x.property.2.1
          have hy := (cycModel_ancestry _ _).mp y.property.2.1
          cases xval : x.val with
          | b i =>
            cases yval : y.val with
            | b j =>
              simp only [xval, yval] at hxy
              exact Subtype.ext (by rw [xval, yval, hxy])
            | root | a _ => rw [yval] at hy; simp [mkCycTrace, cycIds] at hy
          | root | a _ => rw [xval] at hx; simp [mkCycTrace, cycIds] at hx
        | a _ | b _ => simp [mkCycTrace, cycIds] at hdp
    · intro d _ _
      exact ⟨⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩, trivial⟩
    · intro d₁ d₂ x ⟨_, h1⟩ ⟨_, h2⟩
      exact Or.inl ((cycModel_ancestry _ _).mp h1 ▸ (cycModel_ancestry _ _).mp h2 ▸ .refl)
    · intro x _
      cases x with
      | root => exact .refl
      | a _ => exact Relation.ReflTransGen.single ⟨1, ⟨trivial, trivial, rfl⟩, .refl, by simp [cycModel]⟩
      | b _ => exact Relation.ReflTransGen.single ⟨2, ⟨trivial, trivial, rfl⟩, .refl, by simp [cycModel]⟩

private theorem mkCycTrace_noFixedPoint (r s : Equiv.Perm (Fin 2))
    (hnf : ∀ i : Fin 2, s (r i) ≠ i) :
    (cycNoFixedPointSpec.toConstraint cycModel).Holds (mkCycTrace r s)
      (.ofTotal (Observation.sets cycModel.toEffectiveCore
        (Structural.observed cycModel (mkCycTrace r s)))) := by
  have hv := mkCycTrace_valid r s
  simp only [ConstraintSpec.toConstraint, cycNoFixedPointSpec]
  rw [Properties.Constraint.nested_holds]
  intro t x ⟨_, hanc⟩
  have hdx := (cycModel_ancestry _ _).mp hanc
  cases x with
  | root | b _ => simp [mkCycTrace, cycIds] at hdx
  | a i =>
    refine ⟨Formula.total_defined _ _ _ _ _, ?_⟩
    simp only [Formula.denote, polarity, PartialObservation.canonical,
      PartialObservation.complete, PartialObservation.ofTotal, Observation.sets, Option.getD_some]
    rintro ⟨y, hy_step, hy_this⟩
    have hyi : y = .a i := hy_this.1
    subst hyi
    obtain ⟨z, ⟨w, hw_this, hlink1⟩, hlink2⟩ := hy_step
    have hwi : w = .a i := hw_this
    subst hwi
    rw [Structural.observed_deref cycModel (mkCycTrace r s) hv t 1] at hlink1
    rw [Structural.observed_deref cycModel (mkCycTrace r s) hv t 2] at hlink2
    obtain ⟨o₁, ho₁, _, hl₁⟩ := hlink1
    obtain ⟨o₂, ho₂, _, hl₂⟩ := hlink2
    have hown1 : InheritedReference.Owner cycModel.family 1 1 :=
      .declared (by simp [cycModel])
    have hown2 : InheritedReference.Owner cycModel.family 2 2 :=
      .declared (by simp [cycModel])
    have ho1 : o₁ = 1 := InheritedReference.Owner.unique ho₁ hown1
    have ho2 : o₂ = 2 := InheritedReference.Owner.unique ho₂ hown2
    subst ho1; subst ho2
    rcases hl₁ with ⟨_, i', hi', rfl⟩ | ⟨h2, _⟩
    · cases hi'
      rcases hl₂ with ⟨h1, _⟩ | ⟨_, j', hj', hya⟩
      · cases h1
      · cases hj'
        exact hnf i (CycObj.a.inj hya.symm)
    · cases h2

-- [utest->req~behavioral-identities~1]
/-- Soundness Boundary 2 (cyclic mutual-reference symmetry breaking produces false UNSAT):
On the symmetric 2×2 mutual-reference model `cycModel` with equivariant `Observation.sets`
constraint `no (this.A.B ∩ this)`:
1. The unbroken model is satisfiable (`Possible ∅`),
2. Breaking symmetry on `A → B` alone is satisfiable (`Possible ∅`),
3. Breaking symmetry on `B → A` alone is satisfiable (`Possible ∅`),
4. Breaking BOTH `A → B` and `B → A` simultaneously is UNSATISFIABLE (`¬ Possible ∅` —
   false UNSAT, showing why cyclic reference pairs require `isBreakableRef`). -/
theorem boundary2_cyclic_mutual_ref_false_unsat :
    let cycScopes : Fin 3 → Option Nat := fun _ => none
    let mdl := scopedSetsModel cycModel cycIds (fun _ => ∅) cycScopes {cycNoFixedPointSpec}
    cycModel.WellFormed ∧
    mdl.Possible ∅ ∧
    (restrictModel mdl breakAB).Possible ∅ ∧
    (restrictModel mdl breakBA).Possible ∅ ∧
    ¬ (restrictModel mdl (fun τ => breakAB τ ∧ breakBA τ)).Possible ∅ := by
  intro cycScopes mdl
  let τ1 := mkCycTrace (Equiv.refl _) (Equiv.swap 0 1)
  let τ2 := mkCycTrace (Equiv.swap 0 1) (Equiv.refl _)
  have hmod_empty : ∀ (τ : Trace (Fin 3) CycObj), Modifiers.Holds cycModel τ (fun _ => ∅) := fun _ _ =>
    ⟨fun ⟨_, _, hm⟩ => hm.elim,
     fun ⟨_, _, hm⟩ => hm.elim,
     fun ⟨_, _, hm⟩ => hm.elim,
     fun ⟨_, _, hm⟩ => hm.elim⟩
  have hsc_none : ∀ (τ : Trace (Fin 3) CycObj), WithinScope cycModel.toEffectiveCore τ cycScopes :=
    fun _ _ _ h => by simp [cycScopes] at h
  have hsat1 : mdl.Satisfies τ1 := by
    refine ⟨⟨rfl, mkCycTrace_valid _ _, hmod_empty _, hsc_none _⟩, ?_⟩
    rintro _ ⟨sp, rfl, rfl⟩
    exact mkCycTrace_noFixedPoint _ _ (fun i => by fin_cases i <;> decide)
  have hsat2 : mdl.Satisfies τ2 := by
    refine ⟨⟨rfl, mkCycTrace_valid _ _, hmod_empty _, hsc_none _⟩, ?_⟩
    rintro _ ⟨sp, rfl, rfl⟩
    exact mkCycTrace_noFixedPoint _ _ (fun i => by fin_cases i <;> decide)
  refine ⟨cycModel_wellFormed,
    ⟨τ1, hsat1, fun _ h => h.elim⟩,
    ⟨τ1, ⟨⟨hsat1.1, ⟨Or.inl ⟨rfl, 0, rfl, rfl⟩, Or.inl ⟨rfl, 1, rfl, rfl⟩⟩⟩, hsat1.2⟩, fun _ h => h.elim⟩,
    ⟨τ2, ⟨⟨hsat2.1, ⟨Or.inr ⟨rfl, 0, rfl, rfl⟩, Or.inr ⟨rfl, 1, rfl, rfl⟩⟩⟩, hsat2.2⟩, fun _ h => h.elim⟩,
    ?_⟩
  rintro ⟨τ, ⟨⟨⟨hids, hv, _, _⟩, ⟨⟨hAB0, _⟩, ⟨hBA0, _⟩⟩⟩, hcs⟩, _⟩
  have hhold := hcs _ ⟨cycNoFixedPointSpec, rfl, rfl⟩
  simp only [ConstraintSpec.toConstraint, cycNoFixedPointSpec] at hhold
  rw [Properties.Constraint.nested_holds] at hhold
  obtain ⟨ha0_typed, _, _, hb0_typed⟩ := (hv.states 0).typed.2 1 (.a 0) (.b 0) hAB0
  have ha0_live : CycObj.a 0 ∈ τ.live 0 := ha0_typed.1
  have hb0_live : CycObj.b 0 ∈ τ.live 0 := hb0_typed.1
  have ha0_head : CycObj.a 0 ∈ (τ.raw cycModel.toEffectiveCore 0).head 1 := by
    refine ⟨ha0_live, ?_⟩
    rw [hids]; exact .refl
  have hb0_head : CycObj.b 0 ∈ (τ.raw cycModel.toEffectiveCore 0).head 2 := by
    refine ⟨hb0_live, ?_⟩
    rw [hids]; exact .refl
  have hsat := (hhold 0 (.a 0) ha0_head).2
  change ¬ (Structural.eval cycModel τ
    (.inter (.step (.deref 2) (.thisStep (.deref 1))) .this) (.closed (.a 0)) 0).Nonempty at hsat
  apply hsat
  refine ⟨.a 0, ?_, ⟨rfl, ha0_live⟩⟩
  refine ⟨.b 0, ⟨.a 0, rfl, ?_⟩, ?_⟩
  · rw [Structural.observed_deref cycModel τ hv 0 1]
    exact ⟨1, .declared (by simp [cycModel]), ha0_head, hAB0⟩
  · rw [Structural.observed_deref cycModel τ hv 0 2]
    exact ⟨2, .declared (by simp [cycModel]), hb0_head, hBA0⟩

/-! ## 5. Soundness Boundary 3: `card.high = 2` with strict `<` parent tie-break -/

-- [utest->req~behavioral-identities~1]
/-- When `card.high ≥ 2`, two sibling atoms can both be born at `t = 0` under the SAME
parent `p₀`. No permutation `π : Equiv.Perm (Fin 2)` satisfies strict `<` multi-parent
`Releases` on them (false UNSAT), whereas non-strict `≤` holds. -/
theorem boundary3_cardHigh2_strict_lt_unsat :
    let alive : Fin 2 → Signal := fun _ t => t = 0
    let par : Fin 2 → Nat := fun _ => 0
    (∀ π : Equiv.Perm (Fin 2),
      ¬ FirstAppearOrderedRel (alive (π 0)) (alive (π 1)) (par (π 0) < par (π 1))) ∧
    (∃ π : Equiv.Perm (Fin 2),
      FirstAppearOrderedRel (alive (π 0)) (alive (π 1)) (par (π 0) ≤ par (π 1))) := by
  intro alive par
  constructor
  · intro π h
    have h0 : firstAppear (alive (π 0)) = (0 : ENat) :=
      (firstAppear_eq_coe_iff _ 0).mpr ⟨rfl, fun j hj => by omega⟩
    have h1 : firstAppear (alive (π 1)) = (0 : ENat) :=
      (firstAppear_eq_coe_iff _ 0).mpr ⟨rfl, fun j hj => by omega⟩
    have hlt := (firstAppearOrderedRel_simultaneous_iff h0 h1).mp h
    simp [par] at hlt
  · refine ⟨Equiv.refl _, ?_⟩
    have h0 : firstAppear (alive 0) = (0 : ENat) :=
      (firstAppear_eq_coe_iff _ 0).mpr ⟨rfl, fun j hj => by omega⟩
    have h1 : firstAppear (alive 1) = (0 : ENat) :=
      (firstAppear_eq_coe_iff _ 0).mpr ⟨rfl, fun j hj => by omega⟩
    exact (firstAppearOrderedRel_simultaneous_iff h0 h1).mpr le_rfl

end Clafer.Behavioral.SymmetryBreakingExamples
