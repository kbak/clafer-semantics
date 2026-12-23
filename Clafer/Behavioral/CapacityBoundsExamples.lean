module

public import Clafer.Behavioral.CapacityBounds
public import Clafer.Behavioral.CapacityPoolRestriction
public import Clafer.Behavioral.LeafQuotient
public import Mathlib.Tactic.FinCases

/-!
# Witnesses and soundness boundaries for temporal per-parent capacity bounds (#432)

Kernel-checked witnesses for:
- Theorem 1 (`ads5_static_lane_capacity_one`): static `final` `lane` under 5 `final`
  vehicles has per-parent capacity `≤ 1` and `EverLiveUnder = heads 0`.
- Theorem 2 (`ads5_pigeonhole_phase_saturated_and_fixed`, `ads5_pigeonhole_slack_and_initial`):
  pigeonhole saturation (`scope(phase) = 5 → cap = 1`, statically fixed containment) and
  slack / `initial`-modifier bounds via the general initial-parent constructors.
- Pool-restriction soundness (`ads5_reduced_pool_asserts_and_possible_iff`): exact
  `Asserts` and `Possible` equivalence between the unreduced 5-vehicle ADS slot pool
  (`5` `lane` + `5` `phase` slots per vehicle) and the reduced pool (`1` `lane` + `1`
  `phase` slot per vehicle) via renaming invariance.
- Theorem 3 syntactic bridges (`cap2_leaf_quotient_sets_and_primitives_witness`): direct
  `Asserts` and `Possible` equivalence for real `Observation.sets` (`some this.waiting`,
  `some this.active`) and `PartialObservation.primitives` (`#waiting ≤ 2`, `#(ph.waiting) ≤ 1`)
  formulas without any abstract `LeafUnobservableObs` assumption.
- Soundness Boundary A (`cap2_leaf_collapse_and_identity_observability_boundary`):
  one canonical slot per parent plus the global `WithinScope` check on `d` is always sound
  for leaf-unobservable formulas (and redundant when `K ≤ S`); equivalence fails when a
  formula directly observes leaf identities (`obsTwoDistinctWaitsFormula`, using `letSet`
  on `this.waiting`).
- Soundness Boundary B (`cap2_drop_global_scope_unsound_when_K_gt_S`): dropping the global
  `WithinScope` check on `waiting` when `K = 2 > 1 = S` admits invalid canonical traces.
-/

@[expose] public section
namespace Clafer.Behavioral.CapacityBoundsExamples

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Behavioral.CapacityBounds
open Clafer.Semantics

/-- Parameterized ADS-style multi-vehicle fleet structural model (`N` vehicles):
- `0`: synthetic `root`
- `1`: `Vehicle` (`N..N`, declared `final`)
- `2`: `lane` (`0..1` under `Vehicle`, declared `final`)
- `3`: `phase` (`1..1` under `Vehicle`, `xor` group `1..1`, NOT `final`)
- `4`: `waiting` (`0..1` single leaf under `phase`)
- `5`: `active` (`0..1` single leaf under `phase`) -/
def capModel (N : Nat) : Structural.Core 6 where
  family := {
    root := 0
    parent := fun
      | 0 => none
      | 1 => some 0
      | 2 => some 1
      | 3 => some 1
      | 4 => some 3
      | 5 => some 3
    reference := fun _ => .basic
    super := fun _ => none
    origin := fun
      | 0 => .syntheticRoot
      | _ => .user
    isAbstract := fun _ => false
    name := fun
      | 0 => "root"
      | 1 => "Vehicle"
      | 2 => "lane"
      | 3 => "phase"
      | 4 => "waiting"
      | 5 => "active"
    multiplicity := fun
      | 0 => Clafer.one
      | 1 => ⟨N, .finite N⟩
      | 2 => Clafer.optional
      | 3 => Clafer.one
      | 4 => Clafer.optional
      | 5 => Clafer.optional
    group := fun
      | 3 => { authored := some .xor, effective := .xor }
      | _ => {} }
  id d := ⟨d.val⟩
  group := fun
    | 3 => Clafer.one
    | _ => Clafer.unrestricted
  authoredAbstract _ := false

def capDeclared : Fin 6 → Set Modifiers.Modifier
  | 1 => {.final}
  | 2 => {.final}
  | _ => ∅

theorem capModel_ancestry (N : Nat) (a b : Fin 6) :
    (capModel N).toEffectiveCore.Ancestor a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ edge _ => cases edge
  · rintro rfl; exact .refl

theorem capModel_groups_ancestry (N : Nat) (a b : Fin 6) :
    Semantics.Groups.Ancestor (capModel N).family a b ↔ a = b :=
  capModel_ancestry N a b

theorem capModel_wellFormed (N : Nat) : (capModel N).WellFormed := by
  constructor
  · intro d; fin_cases d <;> simp [capModel]
  · simp [capModel]
  · intro d p hp; fin_cases d <;> simp [capModel] at hp
  · intro d e p hd; fin_cases d <;> simp [capModel] at hd
  · intro d hd; simp [capModel] at hd
  · intro d hp hne; fin_cases d <;> simp [capModel] at hp hne
  · intro d s p hs; cases hs
  · intro d s o a b hs; cases hs
  · refine ⟨fun d => d.val, fun d p hp => ?_⟩
    fin_cases d <;> simp [capModel] at hp <;> subst hp <;> decide
  · exact ⟨fun _ => 0, fun _ _ hs => by cases hs⟩
  · intro a b he; exact Fin.ext (congrArg Clafer.DeclId.value he)
  · intro d; fin_cases d <;> simp [capModel, Clafer.ValidRange, Clafer.one, Clafer.optional]
  · intro d; fin_cases d <;> simp [capModel, Clafer.ValidRange, Clafer.one, Clafer.unrestricted]
  · intro d; fin_cases d <;> rfl

theorem capVehicle_staticFinalChain (N : Nat) :
    StaticFinalChain (capModel N) capDeclared 1 :=
  .concrete (Modifiers.effective_own _ _ 1 .final (by simp [capDeclared])) rfl .root

theorem capWaiting_singleLeaf (N : Nat) :
    SingleLeaf (capModel N) 4 3 where
  parent_eq := rfl
  not_root := by simp [capModel]
  concrete := rfl
  no_subtypes := fun a h => (capModel_ancestry N a 4).mp h
  no_children := fun e a h => by
    have ha : a = 4 := ((capModel_ancestry N 4 a).mp h).symm
    subst ha
    fin_cases e <;> simp [capModel]
  no_outgoing_ref := fun _ _ => rfl
  no_incoming_ref := fun e _ _ => by simp [capModel, MCS.ReferenceTo.target]
  upper_le_one := ⟨1, rfl, le_rfl⟩

/-! ## 1. Theorems 1 & 2 witnesses on 5-vehicle ADS -/

-- [utest->req~behavioral-k-induction~1]
/-- Theorem 1 witness on a 5-vehicle ADS model (`capModel 5`):
because `Vehicle` has a `StaticFinalChain` and `lane` (`0..1`) is `final`, every
parent `p` owns at most `min 5 1 = 1` `lane` identity across all `t : Nat` and
every `lane` ever live under `p` is live at `t = 0`. -/
theorem ads5_static_lane_capacity_one {U : Type}
    (τ : Trace (Fin 6) U) (scopes : Fin 6 → Option Nat)
    (hv : Structural.Valid (capModel 5) τ)
    (hmod : Modifiers.Holds (capModel 5) τ capDeclared)
    (hs : WithinScope (capModel 5).toEffectiveCore τ scopes)
    (hscope_lane : scopes 2 = some 5) (p : U) :
    EverLiveUnder (capModel 5).toEffectiveCore τ 2 p =
      ReferenceObservation.heads (Structural.current (capModel 5) τ 0) 2 p ∧
    (EverLiveUnder (capModel 5).toEffectiveCore τ 2 p).encard ≤ 1 := by
  have hfin : Modifiers.Effective (capModel 5).family capDeclared 2 .final :=
    Modifiers.effective_own _ _ 2 .final (by simp [capDeclared])
  have heq := final_staticParent_everLiveUnder_eq_heads_zero (capModel 5) τ capDeclared
    hv hmod rfl hfin (capVehicle_staticFinalChain 5) p
  have hle := final_staticParent_capacity_le (capModel 5) τ capDeclared scopes
    hv hmod hs rfl hfin (capVehicle_staticFinalChain 5) hscope_lane rfl p
  exact ⟨heq, by simpa using hle⟩

-- [utest->req~behavioral-k-induction~1]
/-- Theorem 2 exact-saturation witness on a 5-vehicle ADS model (`capModel 5`),
discharged directly via `pigeonhole_saturated_fixed_of_lower_parents`. -/
theorem ads5_pigeonhole_phase_saturated_and_fixed {U : Type}
    (τ : Trace (Fin 6) U) (scopes : Fin 6 → Option Nat)
    (hv : Structural.Valid (capModel 5) τ)
    (hs : WithinScope (capModel 5).toEffectiveCore τ scopes)
    (hscope_phase : scopes 3 = some 5) :
    ∃ P₀ : Finset U, P₀.card = 5 ∧
      (∀ v ∈ P₀, EverLiveUnder (capModel 5).toEffectiveCore τ 3 v =
        ReferenceObservation.heads (Structural.current (capModel 5) τ 0) 3 v ∧
        (EverLiveUnder (capModel 5).toEffectiveCore τ 3 v).encard = 1 ∧
        ∀ t, v ∈ τ.live t →
          ReferenceObservation.heads (Structural.current (capModel 5) τ t) 3 v =
          ReferenceObservation.heads (Structural.current (capModel 5) τ 0) 3 v) ∧
      (∀ p ∉ P₀, EverLiveUnder (capModel 5).toEffectiveCore τ 3 p = ∅) :=
  pigeonhole_saturated_fixed_of_lower_parents (capModel 5) τ scopes hv hs
    (d := 3) (c := 1) (g := 0) rfl rfl (((hv.states 0).root_head _).mpr rfl)
    le_rfl le_rfl hscope_phase

-- [utest->req~behavioral-k-induction~1]
/-- Theorem 2 slack + `initial`-modifier witness (discharged directly via
`pigeonhole_capacity_le_of_lower_parents` and `pigeonhole_capacity_le`, without any
redundant `M * l ≤ S` hypothesis). -/
theorem ads5_pigeonhole_slack_and_initial {U : Type}
    (τ : Trace (Fin 6) U) (scopes : Fin 6 → Option Nat)
    (hv : Structural.Valid (capModel 5) τ)
    (hs : WithinScope (capModel 5).toEffectiveCore τ scopes) :
    (scopes 3 = some 7 → ∀ p, (EverLiveUnder (capModel 5).toEffectiveCore τ 3 p).encard ≤ 3) ∧
    (∀ (declInit : Fin 6 → Set Modifiers.Modifier) (P₀ : Finset U) (S : Nat),
      Modifiers.Holds (capModel 5) τ declInit →
      Modifiers.Effective (capModel 5).family declInit 4 .initial →
      scopes 4 = some S →
      (∀ ph ∈ P₀, ph ∈ (τ.raw (capModel 5).toEffectiveCore 0).head 3) →
      ∀ p, (EverLiveUnder (capModel 5).toEffectiveCore τ 4 p).encard ≤
        ((S - (P₀.card - 1) : Nat) : ENat)) := by
  constructor
  · intro hscope7 p
    have hbound := pigeonhole_capacity_le_of_lower_parents (capModel 5) τ scopes hv hs
      (d := 3) (c := 1) (g := 0) rfl rfl (((hv.states 0).root_head _).mpr rfl)
      (M := 5) (l := 1) le_rfl le_rfl hscope7 p
    simpa using hbound
  · intro declInit P₀ S hmod hinit_mod hscopeS hph p
    have hinit : ∀ ph ∈ P₀, (1 : ENat) ≤
        (ReferenceObservation.heads (Structural.current (capModel 5) τ 0) 4 ph).encard :=
      fun ph hmem => heads_encard_ge_one_of_initial (capModel 5) τ declInit hmod rfl hinit_mod (hph ph hmem)
    have hbound := pigeonhole_capacity_le (capModel 5) τ scopes hs hscopeS P₀ hinit p
    simpa using hbound

/-! ## 2. Pool-restriction soundness witness on 5-vehicle ADS (`Ads5Obj 5 5` → `Ads5Obj 1 1`) -/

/-- Parameterized 5-vehicle ADS slot pool with `laneCap` lane slots per vehicle and
`phaseCap` phase slots per vehicle (`Ads5Obj 5 5` has 306 total slots; `Ads5Obj 1 1`
has 66 total slots after applying Theorems 1 and 2). -/
inductive Ads5Obj (laneCap phaseCap : Nat) where
  | root
  | veh (v : Fin 5)
  | lane (v : Fin 5) (l : Fin laneCap)
  | ph (v : Fin 5) (p : Fin phaseCap)
  | wait (v : Fin 5) (p : Fin phaseCap) (w : Fin 5)
  | act (v : Fin 5) (p : Fin phaseCap) (a : Fin 5)
  deriving DecidableEq

def ads5Pool (laneCap phaseCap : Nat) : Identities (Fin 6) (Ads5Obj laneCap phaseCap) where
  root := .root
  directType
    | .root => 0
    | .veh _ => 1
    | .lane _ _ => 2
    | .ph _ _ => 3
    | .wait _ _ _ => 4
    | .act _ _ _ => 5
  parent
    | .root => none
    | .veh _ => some .root
    | .lane v _ => some (.veh v)
    | .ph v _ => some (.veh v)
    | .wait v p _ => some (.ph v p)
    | .act v p _ => some (.ph v p)

def ads5Scopes : Fin 6 → Option Nat
  | 0 => some 1
  | _ => some 5

def ads5ReducedCap : Fin 6 → Option Nat
  | 0 => some 1
  | 1 => some 5
  | 2 => some 1
  | 3 => some 1
  | 4 => some 5
  | 5 => some 5

private theorem ads5Pool_valid (laneCap phaseCap : Nat) :
    IdentitiesValidPool (capModel 5) (ads5Pool laneCap phaseCap) := by
  refine ⟨rfl, ?_, fun _ => rfl, rfl, ?_, ?_⟩
  · intro x hx; cases x <;> simp [toTrace, ads5Pool, capModel] at hx ⊢
  · intro x hx; cases x with
    | root => exact (hx rfl).elim
    | veh _ => exact ⟨.root, rfl⟩
    | lane v _ => exact ⟨.veh v, rfl⟩
    | ph v _ => exact ⟨.veh v, rfl⟩
    | wait v p _ => exact ⟨.ph v p, rfl⟩
    | act v p _ => exact ⟨.ph v p, rfl⟩
  · intro x p hp; cases x <;> simp [toTrace, ads5Pool] at hp <;> subst hp
    · exact ⟨0, rfl, Relation.ReflTransGen.refl⟩
    · exact ⟨1, rfl, Relation.ReflTransGen.refl⟩
    · exact ⟨1, rfl, Relation.ReflTransGen.refl⟩
    · exact ⟨3, rfl, Relation.ReflTransGen.refl⟩
    · exact ⟨3, rfl, Relation.ReflTransGen.refl⟩

/-- Sub-pool embedding of the reduced `Ads5Obj 1 1` pool into the unreduced `Ads5Obj 5 5` pool. -/
def ads5ReducedToFull : PoolEmbedding (ads5Pool 1 1) (ads5Pool 5 5) where
  toFun
    | .root => .root
    | .veh v => .veh v
    | .lane v l => .lane v ⟨l.val, by omega⟩
    | .ph v p => .ph v ⟨p.val, by omega⟩
    | .wait v p w => .wait v ⟨p.val, by omega⟩ w
    | .act v p a => .act v ⟨p.val, by omega⟩ a
  root_mem := Set.mem_univ _
  injOn := fun x _ y _ h => by
    cases x <;> cases y <;> simp at h
    · rfl
    · subst h; rfl
    · subst h; exact congrArg (Ads5Obj.lane _) (Subsingleton.elim _ _)
    · subst h; exact congrArg (Ads5Obj.ph _) (Subsingleton.elim _ _)
    · obtain ⟨rfl, rfl⟩ := h
      exact congrArg (fun p => Ads5Obj.wait _ p _) (Subsingleton.elim _ _)
    · obtain ⟨rfl, rfl⟩ := h
      exact congrArg (fun p => Ads5Obj.act _ p _) (Subsingleton.elim _ _)
  map_root := rfl
  map_type x _ := by cases x <;> rfl
  map_parent x _ p hp := by
    refine ⟨Set.mem_univ _, ?_⟩
    cases x <;> simp [ads5Pool] at hp <;> subst hp <;> rfl

private theorem card_ge_of_inj {V : Type} {S : Set V} {n : Nat}
    (f : Fin n → V) (hf_mem : ∀ i, f i ∈ S) (hf_inj : Function.Injective f) :
    (n : ENat) ≤ S.encard := by
  have h1 : (n : ENat) = ENat.card (Fin n) := by simp
  rw [h1, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective (f := fun i => ⟨f i, hf_mem i⟩)
    (fun i j h => hf_inj (congrArg Subtype.val h))

private theorem ads5ReducedPool_hasSlots :
    HasPerParentSlots (capModel 5) (ads5Pool 1 1) ads5ReducedCap := by
  intro d c n hpar _ hcap q hanc
  have hqd : (ads5Pool 1 1).directType q = c := (capModel_ancestry 5 _ _).mp hanc
  fin_cases d <;> simp [capModel] at hpar <;> subst hpar <;>
    simp [ads5ReducedCap] at hcap <;> subst hcap
  · cases q <;> simp [ads5Pool] at hqd
    exact card_ge_of_inj (fun i : Fin 5 => Ads5Obj.veh i)
      (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => Ads5Obj.veh.inj h)
  · cases q with
    | veh v =>
      exact card_ge_of_inj (fun i : Fin 1 => Ads5Obj.lane v i)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => (Ads5Obj.lane.inj h).2)
    | _ => simp [ads5Pool] at hqd
  · cases q with
    | veh v =>
      exact card_ge_of_inj (fun i : Fin 1 => Ads5Obj.ph v i)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => (Ads5Obj.ph.inj h).2)
    | _ => simp [ads5Pool] at hqd
  · cases q with
    | ph v p =>
      exact card_ge_of_inj (fun i : Fin 5 => Ads5Obj.wait v p i)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => (Ads5Obj.wait.inj h).2.2)
    | _ => simp [ads5Pool] at hqd
  · cases q with
    | ph v p =>
      exact card_ge_of_inj (fun i : Fin 5 => Ads5Obj.act v p i)
        (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => (Ads5Obj.act.inj h).2.2)
    | _ => simp [ads5Pool] at hqd

-- [utest->req~behavioral-k-induction~1]
/-- End-to-end ADS-5 pool-restriction soundness witness: combining Theorem 1 (`lane` → 1
slot/vehicle) and Theorem 2 (`phase` → 1 slot/vehicle) simultaneously via
`sets_pool_restriction_asserts_and_possible_iff`, the reduced `Ads5Obj 1 1` pool (66 slots)
gives the EXACT same `Asserts` and `Possible` results as the unreduced `Ads5Obj 5 5` pool
(306 slots) for every `Observation.sets` model specification, assertion, and scenario. -/
theorem ads5_reduced_pool_asserts_and_possible_iff
    (specs : Set (ConstraintSpec 6 (SetAtom (Fin 6)) (SetExpr (Fin 6)))) :
    let mdlFull := scopedSetsModel (capModel 5) (ads5Pool 5 5) capDeclared ads5Scopes specs
    let mdlRed := scopedSetsModel (capModel 5) (ads5Pool 1 1) capDeclared ads5Scopes specs
    (∀ a : ConstraintSpec 6 (SetAtom (Fin 6)) (SetExpr (Fin 6)),
      mdlFull.Asserts (a.toConstraint (capModel 5)) ↔
      mdlRed.Asserts (a.toConstraint (capModel 5))) ∧
    (∀ sc : Set (ConstraintSpec 6 (SetAtom (Fin 6)) (SetExpr (Fin 6))),
      mdlFull.Possible (ConstraintSpec.toConstraint (capModel 5) '' sc) ↔
      mdlRed.Possible (ConstraintSpec.toConstraint (capModel 5) '' sc)) := by
  refine sets_pool_restriction_asserts_and_possible_iff (capModel 5)
    (ads5Pool 5 5) (ads5Pool 1 1) (ads5Pool_valid 5 5) (ads5Pool_valid 1 1)
    ads5ReducedToFull capDeclared ads5Scopes specs ads5ReducedCap ?_ ads5ReducedPool_hasSlots ?_
  · intro τ _ hv hmod hsc d n hdn p
    fin_cases d <;> simp [ads5ReducedCap] at hdn <;> subst hdn
    · exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive _ τ 0 p)) (hsc 0 1 rfl)
    · exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive _ τ 1 p)) (hsc 1 5 rfl)
    · exact (ads5_static_lane_capacity_one τ ads5Scopes hv hmod hsc rfl p).2
    · have hbound := pigeonhole_capacity_le_of_lower_parents (capModel 5) τ ads5Scopes hv hsc
        (d := 3) (c := 1) (g := 0) rfl rfl (((hv.states 0).root_head _).mpr rfl)
        (M := 5) (l := 1) le_rfl le_rfl rfl p
      simpa using hbound
    · exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive _ τ 4 p)) (hsc 4 5 rfl)
    · exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive _ τ 5 p)) (hsc 5 5 rfl)
  · intro d _ _ _ hnone; fin_cases d <;> simp [ads5ReducedCap] at hnone

/-! ## 3. Theorem 3 syntactic witnesses and exact soundness boundaries (A & B) -/

/-- Finite identity pool for 2-vehicle ADS single-leaf witnesses:
each `phase` (`ph i`) has two distinct candidate `waiting` slots (`wait i 0`, `wait i 1`)
and one `active` slot (`act i`), enabling both fresh-atom replacement and multi-parent
shared-scope witnesses. -/
inductive CapObj where
  | root
  | veh (i : Fin 2)
  | ph (i : Fin 2)
  | wait (i : Fin 2) (slot : Fin 2)
  | act (i : Fin 2)
  deriving DecidableEq

def capPool2 : Identities (Fin 6) CapObj where
  root := .root
  directType
    | .root => 0
    | .veh _ => 1
    | .ph _ => 3
    | .wait _ _ => 4
    | .act _ => 5
  parent
    | .root => none
    | .veh _ => some .root
    | .ph i => some (.veh i)
    | .wait i _ => some (.ph i)
    | .act i => some (.ph i)

def capCanon2 : LeafCanon (capModel 2) capPool2 4 3 where
  slot
    | .ph i => .wait i 0
    | _ => .wait 0 0
  slot_type p hpc := by
    have hp3 : capPool2.directType p = 3 := (capModel_ancestry 2 _ _).mp hpc
    cases p <;> simp [capPool2] at hp3 ⊢
  slot_parent p hpc := by
    have hp3 : capPool2.directType p = 3 := (capModel_ancestry 2 _ _).mp hpc
    cases p <;> simp [capPool2] at hp3 ⊢

/-- Concrete syntactic `Observation.sets` specification attached to `phase`:
`G (some this.waiting ∨ some this.active)`. -/
def setsWaitingPresenceSpec : ConstraintSpec 6 (SetAtom (Fin 6)) (SetExpr (Fin 6)) where
  attachment := .nested 3
  body := .always (.or (.atom (.inhabited (.thisStep (.child 4))))
    (.atom (.inhabited (.thisStep (.child 5)))))

/-- Concrete syntactic `PartialObservation.primitives` specification attached to `root`:
`G (#waiting < 3 ∧ ∀ ph : phase, #(ph.waiting) < 2)` (combining global `#d` and
per-parent `#(ph.d)` cardinality checks). -/
def primWaitingCountSpec :
    ConstraintSpec 6 (PrimitiveExpression.Atom (Fin 6)) (CollectionExpr (Fin 6)) where
  attachment := .root
  body := .always (.and
    (.atom (.less (.cardinality (.set (.extent 4))) (.literal 3)))
    (.quant .all (.set (.extent 3))
      (.atom (.less (.cardinality (.set (.step (.child 4) (.var 0)))) (.literal 2)))))

-- [utest->req~behavioral-k-induction~1]
/-- Syntactic Theorem 3 witness connecting `SingleLeaf` collapse directly to real
`Observation.sets` and `PartialObservation.primitives` formulas without any abstract
`LeafUnobservableObs` assumption: both `setsWaitingPresenceSpec` (`some p.waiting`) and
`primWaitingCountSpec` (`#waiting < 3` and `∀ ph : phase, #(ph.waiting) < 2`) satisfy the
syntactic predicates, yielding exact `Asserts` equivalence between full T1-scoped traces
and 1-slot-per-parent (`SingleSlotCap`/`CanonicalLeaf`) traces. -/
theorem cap2_leaf_quotient_sets_and_primitives_witness
    {U : Type} (ids : Identities (Fin 6) U) (canon : LeafCanon (capModel 2) ids 4 3)
    (R : Constraints.IntegerRealization U) (hR : ∀ x ∈ R.domain, ids.directType x ≠ 4)
    (scopes : Fin 6 → Option Nat) :
    let adm : Set (Trace (Fin 6) U) :=
      {τ | τ.identities = ids ∧ Structural.Valid (capModel 2) τ ∧
        Modifiers.Holds (capModel 2) τ capDeclared ∧
        WithinScope (capModel 2).toEffectiveCore τ scopes}
    let admCap : Set (Trace (Fin 6) U) :=
      {τ | τ ∈ adm ∧ SingleSlotCap (capModel 2).toEffectiveCore τ 4 ∧
        ∃ h : τ.identities = ids, CanonicalLeaf τ (h ▸ canon)}
    let mdlSets : Properties.Model (Fin 6) (SetAtom (Fin 6)) (SetExpr (Fin 6)) U :=
      ⟨adm, fun τ => .ofTotal (Observation.sets (capModel 2).toEffectiveCore (Structural.observed (capModel 2) τ)), ∅⟩
    let mdlSetsCap : Properties.Model (Fin 6) (SetAtom (Fin 6)) (SetExpr (Fin 6)) U :=
      ⟨admCap, fun τ => .ofTotal (Observation.sets (capModel 2).toEffectiveCore (Structural.observed (capModel 2) τ)), ∅⟩
    let mdlPrim : Properties.Model (Fin 6) (PrimitiveExpression.Atom (Fin 6)) (CollectionExpr (Fin 6)) U :=
      ⟨adm, fun τ => PartialObservation.primitives (capModel 2) τ R, ∅⟩
    let mdlPrimCap : Properties.Model (Fin 6) (PrimitiveExpression.Atom (Fin 6)) (CollectionExpr (Fin 6)) U :=
      ⟨admCap, fun τ => PartialObservation.primitives (capModel 2) τ R, ∅⟩
    (mdlSets.Asserts (setsWaitingPresenceSpec.toConstraint (capModel 2)) ↔
      mdlSetsCap.Asserts (setsWaitingPresenceSpec.toConstraint (capModel 2))) ∧
    (mdlPrim.Asserts (primWaitingCountSpec.toConstraint (capModel 2)) ↔
      mdlPrimCap.Asserts (primWaitingCountSpec.toConstraint (capModel 2))) := by
  have hleaf := capWaiting_singleLeaf 2
  have hne43 : ¬ (capModel 2).toEffectiveCore.Ancestor 4 3 := by
    rw [capModel_ancestry]; decide
  have hsets_form : LeafUnobservableSetFormula (capModel 2) 4 setsWaitingPresenceSpec.body :=
    ⟨.inhabited (.thisStep_child 4), .inhabited (.thisStep_child 5)⟩
  have hprim_form : LeafUnobservablePrimFormula (capModel 2) 4 primWaitingCountSpec.body :=
    ⟨.less (.cardinality_countable (.extent 4)) (.literal 3),
     .set (.extent hne43),
     .less (.cardinality_countable (.step_child 4 (.var 0))) (.literal 2)⟩
  obtain ⟨hA_sets, _⟩ := leaf_quotient_sets_asserts_and_possible_iff hleaf ids canon
    capDeclared scopes ∅ (fun _ h => h.elim)
  obtain ⟨hA_prim, _⟩ := leaf_quotient_primitives_asserts_and_possible_iff hleaf ids canon
    R hR capDeclared scopes ∅ (fun _ h => h.elim)
  exact ⟨by simpa only [Set.image_empty] using hA_sets setsWaitingPresenceSpec hne43 hsets_form,
         by simpa only [Set.image_empty] using hA_prim primWaitingCountSpec trivial hprim_form⟩

/-- Shared helper defining a 2-vehicle trace over `capPool2` where `root`, `veh 0/1`,
and `ph 0/1` are always live, no `lane` is live, and at each step `t` each `ph i`
has exactly one live child chosen from `{wait i 0, wait i 1, act i}` (`child t i`). -/
def mkCap2Trace (child : Nat → Fin 2 → CapObj) : Trace (Fin 6) CapObj where
  identities := capPool2
  live t := {.root, .veh 0, .veh 1, .ph 0, .ph 1, child t 0, child t 1}
  deref _ _ _ _ := False

private def ValidCap2Child (i : Fin 2) (x : CapObj) : Prop :=
  x = .wait i 0 ∨ x = .wait i 1 ∨ x = .act i

private theorem validCap2Child_parent {i : Fin 2} {x : CapObj} (h : ValidCap2Child i x) :
    capPool2.parent x = some (.ph i) := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem validCap2Child_type {i : Fin 2} {x : CapObj} (h : ValidCap2Child i x) :
    capPool2.directType x = 4 ∨ capPool2.directType x = 5 := by
  rcases h with rfl | rfl | rfl <;> simp [capPool2]

private theorem mkCap2Trace_valid (child : Nat → Fin 2 → CapObj)
    (hchild : ∀ t i, ValidCap2Child i (child t i)) :
    Structural.Valid (capModel 2) (mkCap2Trace child) ∧
    Modifiers.Holds (capModel 2) (mkCap2Trace child) capDeclared := by
  let τ := mkCap2Trace child
  have hids : Structural.IdentitiesValid (capModel 2) τ := by
    refine ⟨rfl, ?_, fun _ => rfl, rfl, ?_, ?_⟩
    · intro x hx; cases x <;> simp [τ, mkCap2Trace, capPool2, capModel] at hx ⊢
    · intro x hx; cases x with
      | root => exact (hx rfl).elim
      | veh _ => exact ⟨.root, rfl⟩
      | ph i => exact ⟨.veh i, rfl⟩
      | wait i _ => exact ⟨.ph i, rfl⟩
      | act i => exact ⟨.ph i, rfl⟩
    · intro x p hp; cases x <;> simp [τ, mkCap2Trace, capPool2] at hp <;> subst hp
      · exact ⟨0, rfl, Relation.ReflTransGen.refl⟩
      · exact ⟨1, rfl, Relation.ReflTransGen.refl⟩
      · exact ⟨3, rfl, Relation.ReflTransGen.refl⟩
      · exact ⟨3, rfl, Relation.ReflTransGen.refl⟩
  have hbase_live : ∀ t, CapObj.root ∈ τ.live t ∧
      CapObj.veh 0 ∈ τ.live t ∧ CapObj.veh 1 ∈ τ.live t ∧
      CapObj.ph 0 ∈ τ.live t ∧ CapObj.ph 1 ∈ τ.live t := fun _ => by
    simp [τ, mkCap2Trace]
  have hparent_live : ∀ t x p, x ∈ τ.live t → τ.identities.parent x = some p → p ∈ τ.live t := by
    intro t x p hxt hp
    rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hp
    · simp [τ, mkCap2Trace, capPool2] at hp; subst hp; exact (hbase_live t).1
    · simp [τ, mkCap2Trace, capPool2] at hp; subst hp; exact (hbase_live t).1
    · simp [τ, mkCap2Trace, capPool2] at hp; subst hp; exact (hbase_live t).2.1
    · simp [τ, mkCap2Trace, capPool2] at hp; subst hp; exact (hbase_live t).2.2.1
    · have hp0 := validCap2Child_parent (hchild t 0)
      have heq : p = .ph 0 := Option.some.inj (hp.symm.trans hp0)
      subst heq; exact (hbase_live t).2.2.2.1
    · have hp1 := validCap2Child_parent (hchild t 1)
      have heq : p = .ph 1 := Option.some.inj (hp.symm.trans hp1)
      subst heq; exact (hbase_live t).2.2.2.2
  have hmem_head_iff : ∀ t d x,
      x ∈ (τ.raw (capModel 2).toEffectiveCore t).head d ↔ x ∈ τ.live t ∧ capPool2.directType x = d := by
    intro t d x
    simp [Trace.raw, capModel_ancestry, τ, mkCap2Trace]
  have hmem_cont_iff : ∀ t d p x,
      (τ.raw (capModel 2).toEffectiveCore t).contains d p x ↔
        p ∈ τ.live t ∧ x ∈ τ.live t ∧ capPool2.parent x = some p ∧
          capPool2.directType x = d ∧ d ≠ 0 := by
    intro t d p x
    have hpar_ne : (capModel 2).family.parent d ≠ none ↔ d ≠ 0 := by
      fin_cases d <;> decide
    simp [Trace.raw, Trace.ParentAt, capModel_ancestry, hpar_ne, τ, mkCap2Trace, and_assoc]
  have hvalid : Structural.Valid (capModel 2) τ := by
    refine ⟨hids, fun t => (hbase_live t).1, hparent_live, fun t => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. typed
    · constructor
      · intro d p x hcont
        rw [hmem_cont_iff] at hcont
        obtain ⟨hpt, hxt, hp, hxd, hd0⟩ := hcont
        refine ⟨(hmem_head_iff t d x).mpr ⟨hxt, hxd⟩, ?_⟩
        obtain ⟨c', hc', hanc⟩ := hids.parent_typed x p hp
        change (capModel 2).family.parent (capPool2.directType x) = some c' at hc'
        rw [hxd] at hc'
        exact ⟨c', hc', (hmem_head_iff t c' p).mpr ⟨hpt, (capModel_ancestry 2 _ _).mp hanc⟩⟩
      · intro _ _ _ h; cases h
    -- 2. root_head
    · intro x
      rw [hmem_head_iff]
      constructor
      · rintro ⟨_, hx0⟩; exact hids.root_only x hx0
      · rintro rfl; exact ⟨(hbase_live t).1, rfl⟩
    -- 3. root_separate
    · intro d hd hr
      rw [hmem_head_iff] at hr
      exact hd hr.2.symm
    -- 4. inherits
    · intro d c hsup; cases hsup
    -- 5. abstracts
    · intro d habs; simp [capModel] at habs
    -- 6. parents
    · intro d c hpar x hx
      rw [hmem_head_iff] at hx
      have hne_root : x ≠ .root := by
        intro hrt; subst hrt
        have hd0 : (0 : Fin 6) = d := hx.2
        subst hd0; simp [capModel] at hpar
      obtain ⟨p, hp⟩ := hids.parent_exists x hne_root
      have hd0 : d ≠ 0 := by intro h0; subst h0; simp [capModel] at hpar
      refine ⟨p, (hmem_cont_iff t d p x).mpr ⟨hparent_live t x p hx.1 hp, hx.1, hp, hx.2, hd0⟩, ?_⟩
      intro q hq
      rw [hmem_cont_iff] at hq
      exact Option.some.inj (hq.2.2.1.symm.trans hp)
    -- 7. references
    · intro d c href; fin_cases d <;> simp [capModel, MCS.ReferenceTo.target] at href
    -- 8. coherent
    · intro _ _ _ _ _ h; cases h
    -- 9. keys
    · intro d o hown
      have : (capModel 2).family.reference o = .basic := rfl
      exact (hown.has_reference this).elim
    -- 10. multiplicities
    · intro d c hpar p hp
      rw [hmem_head_iff] at hp
      fin_cases d
      · simp [capModel] at hpar
      · have hc0 : c = 0 := Option.some.inj hpar.symm
        subst hc0
        have hpr : p = .root := hids.root_only p hp.2
        subst hpr
        have hfib : ∀ x, (τ.raw (capModel 2).toEffectiveCore t).contains 1 .root x ↔
            x = .veh 0 ∨ x = .veh 1 := by
          intro x; rw [hmem_cont_iff]
          constructor
          · rintro ⟨_, hxt, _, hx1, _⟩
            rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · cases hx1
            · exact Or.inl rfl
            · exact Or.inr rfl
            · cases hx1
            · cases hx1
            · rcases validCap2Child_type (hchild t 0) with h | h <;> rw [h] at hx1 <;> cases hx1
            · rcases validCap2Child_type (hchild t 1) with h | h <;> rw [h] at hx1 <;> cases hx1
          · rintro (rfl | rfl)
            · exact ⟨(hbase_live t).1, (hbase_live t).2.1, rfl, rfl, by decide⟩
            · exact ⟨(hbase_live t).1, (hbase_live t).2.2.1, rfl, rfl, by decide⟩
        refine ⟨⟨⟨fun i => ⟨.veh i, (hfib (.veh i)).mpr (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl])⟩,
          fun i j hij => CapObj.veh.inj (congrArg Subtype.val hij)⟩⟩,
          ⟨⟨fun x => if x.val = .veh 0 then 0 else 1, fun x y hxy => by
            rcases (hfib x.val).mp x.property with hx | hx <;>
            rcases (hfib y.val).mp y.property with hy | hy <;>
            simp [hx, hy] at hxy ⊢ <;> exact Subtype.ext (hx.trans hy.symm)⟩⟩⟩
      · refine ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, ⟨⟨fun _ => 0, fun x _ _ => by
          exfalso
          rcases x with ⟨xv, hxv⟩
          have hx := (hmem_cont_iff t 2 p xv).mp hxv
          cases xv <;> simp [capPool2] at hx⟩⟩⟩
      · have hc1 : c = 1 := Option.some.inj hpar.symm
        subst hc1
        cases p with
        | veh i =>
          have hfib : ∀ x, (τ.raw (capModel 2).toEffectiveCore t).contains 3 (.veh i) x ↔
              x = .ph i := by
            intro x; rw [hmem_cont_iff]
            constructor
            · rintro ⟨_, _, hpx, hx3, _⟩
              cases x <;> simp [capPool2] at hx3 hpx
              exact congrArg CapObj.ph hpx
            · rintro rfl
              fin_cases i
              · exact ⟨(hbase_live t).2.1, (hbase_live t).2.2.2.1, rfl, rfl, by decide⟩
              · exact ⟨(hbase_live t).2.2.1, (hbase_live t).2.2.2.2, rfl, rfl, by decide⟩
          refine ⟨⟨⟨fun _ => ⟨.ph i, (hfib (.ph i)).mpr rfl⟩,
            fun a b _ => by dsimp only [capModel, Clafer.one] at a b; exact Subsingleton.elim a b⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => Subtype.ext (((hfib x.val).mp x.property).trans
              ((hfib y.val).mp y.property).symm)⟩⟩⟩
        | _ => simp [capPool2] at hp
      · have hc3 : c = 3 := Option.some.inj hpar.symm
        subst hc3
        cases p with
        | ph i =>
          have hss : ∀ x y, (τ.raw (capModel 2).toEffectiveCore t).contains 4 (.ph i) x →
              (τ.raw (capModel 2).toEffectiveCore t).contains 4 (.ph i) y → x = y := by
            intro x y hx hy
            rw [hmem_cont_iff] at hx hy
            have hmem : ∀ z, z ∈ τ.live t → capPool2.parent z = some (.ph i) → z = child t i := by
              intro z hzt hpz
              rcases hzt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · cases hpz
              · cases hpz
              · cases hpz
              · cases hpz
              · cases hpz
              · have hp0 := validCap2Child_parent (hchild t 0)
                have hi0 : i = 0 := CapObj.ph.inj (Option.some.inj (hpz.symm.trans hp0))
                subst hi0; rfl
              · have hp1 := validCap2Child_parent (hchild t 1)
                have hi1 : i = 1 := CapObj.ph.inj (Option.some.inj (hpz.symm.trans hp1))
                subst hi1; rfl
            exact (hmem x hx.2.1 hx.2.2.1).trans (hmem y hy.2.1 hy.2.2.1).symm
          exact ⟨⟨⟨Fin.elim0, fun j => Fin.elim0 j⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => Subtype.ext (hss x.val y.val x.property y.property)⟩⟩⟩
        | _ => simp [capPool2] at hp
      · have hc3 : c = 3 := Option.some.inj hpar.symm
        subst hc3
        cases p with
        | ph i =>
          have hss : ∀ x y, (τ.raw (capModel 2).toEffectiveCore t).contains 5 (.ph i) x →
              (τ.raw (capModel 2).toEffectiveCore t).contains 5 (.ph i) y → x = y := by
            intro x y hx hy
            rw [hmem_cont_iff] at hx hy
            have hmem : ∀ z, z ∈ τ.live t → capPool2.parent z = some (.ph i) → z = child t i := by
              intro z hzt hpz
              rcases hzt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · cases hpz
              · cases hpz
              · cases hpz
              · cases hpz
              · cases hpz
              · have hp0 := validCap2Child_parent (hchild t 0)
                have hi0 : i = 0 := CapObj.ph.inj (Option.some.inj (hpz.symm.trans hp0))
                subst hi0; rfl
              · have hp1 := validCap2Child_parent (hchild t 1)
                have hi1 : i = 1 := CapObj.ph.inj (Option.some.inj (hpz.symm.trans hp1))
                subst hi1; rfl
            exact (hmem x hx.2.1 hx.2.2.1).trans (hmem y hy.2.1 hy.2.2.1).symm
          exact ⟨⟨⟨Fin.elim0, fun j => Fin.elim0 j⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => Subtype.ext (hss x.val y.val x.property y.property)⟩⟩⟩
        | _ => simp [capPool2] at hp
    -- 11. groups (`xor` 1..1 on `phase = 3`; unrestricted elsewhere)
    · intro d _ ⟨p, hpt, hanc⟩
      have hpd : capPool2.directType p = d := (capModel_ancestry 2 _ _).mp hanc
      fin_cases d
      · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
      · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
      · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
      · cases p with
        | ph i =>
          have hch_in : Semantics.Groups.ChildObjects (capModel 2).family
              (τ.raw (capModel 2).toEffectiveCore t) 3 (.ph i) (child t i) := by
            have hct : child t i ∈ τ.live t := by
              fin_cases i <;> simp [τ, mkCap2Trace]
            rcases validCap2Child_type (hchild t i) with h4 | h5
            · exact ⟨3, Relation.ReflTransGen.refl, 4, rfl,
                (hmem_cont_iff t 4 (.ph i) (child t i)).mpr
                  ⟨hpt, hct, validCap2Child_parent (hchild t i), h4, by decide⟩⟩
            · exact ⟨3, Relation.ReflTransGen.refl, 5, rfl,
                (hmem_cont_iff t 5 (.ph i) (child t i)).mpr
                  ⟨hpt, hct, validCap2Child_parent (hchild t i), h5, by decide⟩⟩
          have hch_uniq : ∀ y, Semantics.Groups.ChildObjects (capModel 2).family
              (τ.raw (capModel 2).toEffectiveCore t) 3 (.ph i) y → y = child t i := by
            rintro y ⟨a, ha, c', hc', hyc⟩
            rw [hmem_cont_iff] at hyc
            rcases hyc.2.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · cases hyc.2.2.1
            · cases hyc.2.2.1
            · cases hyc.2.2.1
            · cases hyc.2.2.1
            · cases hyc.2.2.1
            · have hi0 : i = 0 := CapObj.ph.inj (Option.some.inj
                (hyc.2.2.1.symm.trans (validCap2Child_parent (hchild t 0))))
              subst hi0; rfl
            · have hi1 : i = 1 := CapObj.ph.inj (Option.some.inj
                (hyc.2.2.1.symm.trans (validCap2Child_parent (hchild t 1))))
              subst hi1; rfl
          exact ⟨⟨⟨fun _ => ⟨child t i, hch_in⟩,
            fun a b _ => Fin.ext (by
              have ha := a.isLt
              have hb := b.isLt
              change a.val < 1 at ha
              change b.val < 1 at hb
              omega)⟩⟩,
            ⟨⟨fun _ => 0, fun x y _ => Subtype.ext ((hch_uniq x.val x.property).trans
              (hch_uniq y.val y.property).symm)⟩⟩⟩
        | _ => simp [capPool2] at hpd
      · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
      · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
    -- 12. disjoint
    · intro d e x hd he
      rw [hmem_head_iff] at hd he
      have hde : d = e := hd.2.symm.trans he.2
      subst hde; exact Or.inl Relation.ReflTransGen.refl
    -- 13. reachable
    · intro x hxt
      have hveh_r : ∀ i : Fin 2, (τ.raw (capModel 2).toEffectiveCore t).Reaches (.veh i) := fun i =>
        Relation.ReflTransGen.single ⟨1, (hmem_cont_iff t 1 .root (.veh i)).mpr
          ⟨(hbase_live t).1, by fin_cases i <;> simp [τ, mkCap2Trace], rfl, rfl, by decide⟩⟩
      have hph_r : ∀ i : Fin 2, (τ.raw (capModel 2).toEffectiveCore t).Reaches (.ph i) := fun i =>
        (hveh_r i).tail ⟨3, (hmem_cont_iff t 3 (.veh i) (.ph i)).mpr
          ⟨by fin_cases i <;> simp [τ, mkCap2Trace],
           by fin_cases i <;> simp [τ, mkCap2Trace], rfl, rfl, by decide⟩⟩
      rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact hveh_r 0
      · exact hveh_r 1
      · exact hph_r 0
      · exact hph_r 1
      · rcases validCap2Child_type (hchild t 0) with h4 | h5
        · exact (hph_r 0).tail ⟨4, (hmem_cont_iff t 4 (.ph 0) (child t 0)).mpr
            ⟨(hbase_live t).2.2.2.1, by simp [τ, mkCap2Trace],
             validCap2Child_parent (hchild t 0), h4, by decide⟩⟩
        · exact (hph_r 0).tail ⟨5, (hmem_cont_iff t 5 (.ph 0) (child t 0)).mpr
            ⟨(hbase_live t).2.2.2.1, by simp [τ, mkCap2Trace],
             validCap2Child_parent (hchild t 0), h5, by decide⟩⟩
      · rcases validCap2Child_type (hchild t 1) with h4 | h5
        · exact (hph_r 1).tail ⟨4, (hmem_cont_iff t 4 (.ph 1) (child t 1)).mpr
            ⟨(hbase_live t).2.2.2.2, by simp [τ, mkCap2Trace],
             validCap2Child_parent (hchild t 1), h4, by decide⟩⟩
        · exact (hph_r 1).tail ⟨5, (hmem_cont_iff t 5 (.ph 1) (child t 1)).mpr
            ⟨(hbase_live t).2.2.2.2, by simp [τ, mkCap2Trace],
             validCap2Child_parent (hchild t 1), h5, by decide⟩⟩
  have hmod : Modifiers.Holds (capModel 2) τ capDeclared := by
    intro d
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hinit
      obtain ⟨a, ha, hmem⟩ := hinit
      have had : d = a := (capModel_ancestry 2 d a).mp ha
      rcases had with rfl; fin_cases d <;> simp [capDeclared] at hmem
    · intro hfin
      obtain ⟨a, ha, hmem⟩ := hfin
      have had : d = a := (capModel_ancestry 2 d a).mp ha
      rcases had with rfl
      refine ⟨fun p => (Modifiers.stable_iff_adjacent _ _).mpr fun t _ _ => ?_,
              fun x _ => (Modifiers.stable_iff_adjacent _ _).mpr fun t _ _ => by
                ext y
                simp only [Set.mem_ofPred_eq]
                constructor <;> rintro ⟨_, _, _, hlink⟩ <;> cases hlink⟩
      fin_cases d <;> simp [capDeclared] at hmem
      · ext x; simp only [ReferenceObservation.heads, Structural.current,
          Structural.observed_contains, hmem_cont_iff]
        constructor <;> rintro ⟨hpt, hxt, hpx, hx1, _⟩
        · cases x with
          | veh i =>
            simp [capPool2] at hpx; subst hpx
            exact ⟨(hbase_live (t + 1)).1, by fin_cases i <;> simp [τ, mkCap2Trace], rfl, rfl, by decide⟩
          | _ => simp [capPool2] at hx1
        · cases x with
          | veh i =>
            simp [capPool2] at hpx; subst hpx
            exact ⟨(hbase_live t).1, by fin_cases i <;> simp [τ, mkCap2Trace], rfl, rfl, by decide⟩
          | _ => simp [capPool2] at hx1
      · ext x; simp only [ReferenceObservation.heads, Structural.current,
          Structural.observed_contains, hmem_cont_iff]
        constructor <;> rintro ⟨_, _, _, hx2, _⟩ <;> cases x <;> simp [capPool2] at hx2
    · intro hfr
      obtain ⟨a, ha, hmem⟩ := hfr
      have had : d = a := (capModel_ancestry 2 d a).mp ha
      rcases had with rfl; fin_cases d <;> simp [capDeclared] at hmem
    · intro hft
      obtain ⟨a, ha, hmem⟩ := hft
      have had : d = a := (capModel_ancestry 2 d a).mp ha
      rcases had with rfl; fin_cases d <;> simp [capDeclared] at hmem
  exact ⟨hvalid, hmod⟩

/-- Trace where `ph 0` births `wait 0 0` at `t = 0`, moves to `act 0` at `t = 1`, and
births fresh `wait 0 1` at `t = 2`, while `ph 1` stays in `act 1` forever.
Demonstrates both:
- positively, `collapseLeaf twoWaitTrace capCanon2` stays `WithinScope` and preserves all
  leaf-unobservable formulas even when one parent exhausts the global scope;
- negatively (Boundary A), an identity-observing formula (`obsTwoDistinctWaitsFormula`)
  distinguishes `twoWaitTrace` from every `SingleSlotCap` trace. -/
def twoWaitChild : Nat → Fin 2 → CapObj
  | 0, 0 => .wait 0 0
  | 1, 0 => .act 0
  | _ + 2, 0 => .wait 0 1
  | _, 1 => .act 1

def twoWaitTrace : Trace (Fin 6) CapObj := mkCap2Trace twoWaitChild

def capScopes2 (waitScope : Nat) : Fin 6 → Option Nat
  | 0 => some 1
  | 1 => some 2
  | 2 => some 2
  | 3 => some 2
  | 4 => some waitScope
  | 5 => some 2

/-- Identity-observing Clafer `Observation.sets` formula attached to `phase`:
`let w := this.waiting in some w ∧ X (X (some this.waiting ∧ ¬ (w = this.waiting)))`.
Violates `LeafFreeSetExpr` in `letSet` and `equal`, witnessing Boundary A directly on
the canonical `Observation.sets` semantics. -/
def obsTwoDistinctWaitsFormula : Formula (SetAtom (Fin 6)) (SetExpr (Fin 6)) 0 :=
  .letSet (.thisStep (.child 4))
    (.and (.atom (.inhabited (.var 0)))
      (.next (.next (.and (.atom (.inhabited (.thisStep (.child 4))))
        (.not (.atom (.equal (.var 0) (.thisStep (.child 4)))))))))

-- [utest->req~behavioral-k-induction~1]
/-- Theorem 3 positive witness + Soundness Boundary A (identity observability on
`capModel 2`, `scope(waiting) = 2`):
1. `twoWaitTrace` is valid, modifier-satisfying, and `WithinScope` (`scope(waiting) = 2`),
   births two distinct `waiting` atoms (`wait 0 0 ≠ wait 0 1`) under `ph 0`, leaves
   `EverLiveUnder ... 4 (.ph 1) = ∅`, and satisfies `obsTwoDistinctWaitsFormula` at
   `ph 0`, `t = 0`.
2. `collapseLeaf twoWaitTrace capCanon2` preserves `Structural.Valid` (including
   `xor phase`), `Modifiers.Holds`, and `WithinScope`, enforces `SingleSlotCap` and
   `CanonicalLeaf`, and allows dropping the `waiting` global scope check because
   `K = 2 ≤ 2 = S`. (Thus scope exhaustion / starvation does NOT break equivalence while
   the global `WithinScope` check is retained.)
3. No `SingleSlotCap` trace over `capPool2` with `veh 0` live at `t = 0, 1, 2` can satisfy
   `obsTwoDistinctWaitsFormula` at `ph 0`, `t = 0` (nor birth two distinct `waiting` atoms
   under `ph 0`) — proving that equivalence fails under Boundary A specifically because
   leaf identities are observable. -/
theorem cap2_leaf_collapse_and_identity_observability_boundary :
    let sc := capScopes2 2
    let obsOf := fun τ => PartialObservation.ofTotal
      (Observation.sets (capModel 2).toEffectiveCore (Structural.observed (capModel 2) τ))
    Structural.Valid (capModel 2) twoWaitTrace ∧
    Modifiers.Holds (capModel 2) twoWaitTrace capDeclared ∧
    WithinScope (capModel 2).toEffectiveCore twoWaitTrace sc ∧
    obsTwoDistinctWaitsFormula.Satisfies twoWaitTrace (obsOf twoWaitTrace) true (.closed (.ph 0)) 0 ∧
    EverLiveUnder (capModel 2).toEffectiveCore twoWaitTrace 4 (.ph 1) = ∅ ∧
    Structural.Valid (capModel 2) (collapseLeaf twoWaitTrace capCanon2) ∧
    Modifiers.Holds (capModel 2) (collapseLeaf twoWaitTrace capCanon2) capDeclared ∧
    WithinScope (capModel 2).toEffectiveCore (collapseLeaf twoWaitTrace capCanon2) sc ∧
    SingleSlotCap (capModel 2).toEffectiveCore (collapseLeaf twoWaitTrace capCanon2) 4 ∧
    CanonicalLeaf (collapseLeaf twoWaitTrace capCanon2) capCanon2 ∧
    (WithinScope (capModel 2).toEffectiveCore (collapseLeaf twoWaitTrace capCanon2) sc ↔
      WithinScope (capModel 2).toEffectiveCore (collapseLeaf twoWaitTrace capCanon2) (Function.update sc 4 none)) ∧
    (∀ τ₁ : Trace (Fin 6) CapObj,
      τ₁.identities = capPool2 →
      SingleSlotCap (capModel 2).toEffectiveCore τ₁ 4 →
      CapObj.veh 0 ∈ τ₁.live 1 → CapObj.veh 0 ∈ τ₁.live 2 →
      ¬ obsTwoDistinctWaitsFormula.Satisfies τ₁ (obsOf τ₁) true (.closed (.ph 0)) 0) := by
  have hchild : ∀ t i, ValidCap2Child i (twoWaitChild t i) := fun t i => by
    fin_cases i
    · rcases t with _ | _ | t <;> simp [twoWaitChild, ValidCap2Child]
    · simp [twoWaitChild, ValidCap2Child]
  obtain ⟨hv, hmod⟩ := mkCap2Trace_valid twoWaitChild hchild
  have hsc : WithinScope (capModel 2).toEffectiveCore twoWaitTrace (capScopes2 2) := by
    intro d n hdn
    fin_cases d <;> simp [capScopes2] at hdn <;> subst hdn
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 0 ⊆ {.root} := by
        rintro x ⟨_, hanc⟩
        have h0 := (capModel_ancestry 2 _ _).mp hanc
        cases x <;> simp [twoWaitTrace, mkCap2Trace, capPool2] at h0 ⊢
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 1 ⊆ {.veh 0, .veh 1} := by
        rintro x ⟨_, hanc⟩
        have h1 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | veh i => fin_cases i <;> simp
        | _ => simp [twoWaitTrace, mkCap2Trace, capPool2] at h1
      calc (EverLive (capModel 2).toEffectiveCore twoWaitTrace 1).encard
          ≤ ({CapObj.veh 0, CapObj.veh 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 2 ⊆ ∅ := by
        rintro x ⟨_, hanc⟩
        have h2 := (capModel_ancestry 2 _ _).mp hanc
        cases x <;> simp [twoWaitTrace, mkCap2Trace, capPool2] at h2
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 3 ⊆ {.ph 0, .ph 1} := by
        rintro x ⟨_, hanc⟩
        have h3 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | ph i => fin_cases i <;> simp
        | _ => simp [twoWaitTrace, mkCap2Trace, capPool2] at h3
      calc (EverLive (capModel 2).toEffectiveCore twoWaitTrace 3).encard
          ≤ ({CapObj.ph 0, CapObj.ph 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 4 ⊆ {.wait 0 0, .wait 0 1} := by
        rintro x ⟨⟨t, hxt⟩, hanc⟩
        have h4 := (capModel_ancestry 2 _ _).mp hanc
        rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [twoWaitTrace, mkCap2Trace, capPool2] at h4
        · rcases t with _ | _ | t <;> simp [twoWaitChild] at h4 ⊢
        · simp [twoWaitChild] at h4
      calc (EverLive (capModel 2).toEffectiveCore twoWaitTrace 4).encard
          ≤ ({CapObj.wait 0 0, CapObj.wait 0 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
    · have hsub : EverLive (capModel 2).toEffectiveCore twoWaitTrace 5 ⊆ {.act 0, .act 1} := by
        rintro x ⟨_, hanc⟩
        have h5 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | act i => fin_cases i <;> simp
        | _ => simp [twoWaitTrace, mkCap2Trace, capPool2] at h5
      calc (EverLive (capModel 2).toEffectiveCore twoWaitTrace 5).encard
          ≤ ({CapObj.act 0, CapObj.act 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
  have hleaf := capWaiting_singleLeaf 2
  have hv' := collapseLeaf_structuralValid hleaf hv capCanon2
  have hmod' := collapseLeaf_modifiersHolds hleaf hv capCanon2 hmod
  have hsc' := collapseLeaf_withinScope hleaf hv capCanon2 hsc
  have hcap' := collapseLeaf_singleSlotCap hleaf hv capCanon2
  have hcan' := collapseLeaf_canonical hleaf hv capCanon2
  have hdrop := canonicalLeaf_drop_leaf_scope_iff hleaf hv' capCanon2 hcan' (capScopes2 2) rfl rfl le_rfl
  -- Helper: on any trace, `thisStep (.child 4)` on `.closed (.ph 0)` evaluates to `heads ... 4 (.ph 0)`.
  have heval_w : ∀ (τ₁ : Trace (Fin 6) CapObj) (n : Nat) (ρ : Environment CapObj n) (t : Nat),
      ρ.this = .ph 0 →
      (SetExpr.thisStep (.child 4)).eval (capModel 2).toEffectiveCore
        (Structural.observed (capModel 2) τ₁) ρ t =
      ReferenceObservation.heads (Structural.current (capModel 2) τ₁ t) 4 (.ph 0) := by
    intro τ₁ n ρ t hth
    ext x
    simp [SetExpr.eval, Step.image, Step.relation, hth, ReferenceObservation.heads,
      Structural.current, Structural.observed_contains]
  have hdenote_iff : ∀ (τ₁ : Trace (Fin 6) CapObj),
      Formula.denote τ₁
        (Observation.sets (capModel 2).toEffectiveCore (Structural.observed (capModel 2) τ₁))
        obsTwoDistinctWaitsFormula true (Environment.closed (CapObj.ph 0)) 0 ↔
      (ReferenceObservation.heads (Structural.current (capModel 2) τ₁ 0) 4 (.ph 0)).Nonempty ∧
      (τ₁.ParentPresent (.ph 0) 1 → τ₁.ParentPresent (.ph 0) 2 →
        (ReferenceObservation.heads (Structural.current (capModel 2) τ₁ 2) 4 (.ph 0)).Nonempty ∧
        ReferenceObservation.heads (Structural.current (capModel 2) τ₁ 0) 4 (.ph 0) ≠
        ReferenceObservation.heads (Structural.current (capModel 2) τ₁ 2) 4 (.ph 0)) := by
    intro τ₁
    simp only [obsTwoDistinctWaitsFormula, Formula.denote, ↓reduceIte, Observation.sets,
      SetAtom.eval, polarity, Lifetime.next, Environment.push_this, Bool.not_true,
      Bool.false_eq_true]
    have hvar : ∀ (t : Nat) (S : Set CapObj),
        (SetExpr.var (0 : Fin 1)).eval (capModel 2).toEffectiveCore
          (Structural.observed (capModel 2) τ₁) ((Environment.closed (.ph 0)).push S) t = S := by
      intro t S
      simp [SetExpr.eval]
    rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
      show τ₁.ParentPresent (Environment.closed (CapObj.ph 0)).this (0 + 1) =
        τ₁.ParentPresent (.ph 0) 1 from rfl,
      show τ₁.ParentPresent (Environment.closed (CapObj.ph 0)).this 2 =
        τ₁.ParentPresent (.ph 0) 2 from rfl,
      hvar 0, hvar 2, heval_w τ₁ 0 _ 0 rfl, heval_w τ₁ 1 _ 2 rfl]
    simp only [Set.ofPred_mem_eq, ne_eq]
  refine ⟨hv, hmod, hsc, ?_, ?_, hv', hmod', hsc', hcap', hcan', hdrop, ?_⟩
  · -- `twoWaitTrace` satisfies `obsTwoDistinctWaitsFormula` at `.ph 0`, `t = 0`.
    rw [Formula.total_agrees, hdenote_iff]
    have h0_mem : CapObj.wait 0 0 ∈
        ReferenceObservation.heads (Structural.current (capModel 2) twoWaitTrace 0) 4 (.ph 0) :=
      ⟨⟨by simp [Structural.observed, twoWaitTrace, mkCap2Trace],
        by simp [Structural.observed, twoWaitTrace, mkCap2Trace, twoWaitChild], rfl⟩,
       Relation.ReflTransGen.refl, by decide⟩
    have h2_mem : CapObj.wait 0 1 ∈
        ReferenceObservation.heads (Structural.current (capModel 2) twoWaitTrace 2) 4 (.ph 0) :=
      ⟨⟨by simp [Structural.observed, twoWaitTrace, mkCap2Trace],
        by simp [Structural.observed, twoWaitTrace, mkCap2Trace, twoWaitChild], rfl⟩,
       Relation.ReflTransGen.refl, by decide⟩
    have h0_not_w1 : CapObj.wait 0 1 ∉
        ReferenceObservation.heads (Structural.current (capModel 2) twoWaitTrace 0) 4 (.ph 0) := by
      intro h
      have hlive := h.1.2.1
      simp [Structural.observed, twoWaitTrace, mkCap2Trace, twoWaitChild] at hlive
    refine ⟨⟨.wait 0 0, h0_mem⟩, fun _ _ => ⟨⟨.wait 0 1, h2_mem⟩, ?_⟩⟩
    intro heq
    exact h0_not_w1 (heq ▸ h2_mem)
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨t, hxt⟩, hanc⟩, hpx⟩
    have h4 := (capModel_ancestry 2 _ _).mp hanc
    rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [twoWaitTrace, mkCap2Trace, capPool2] at h4
    · rcases t with _ | _ | t <;> simp [twoWaitChild, twoWaitTrace, mkCap2Trace, capPool2] at h4 hpx
    · simp [twoWaitChild] at h4
  · -- No `SingleSlotCap` trace with `veh 0` live at `t = 1, 2` can satisfy `obsTwoDistinctWaitsFormula`.
    intro τ₁ hids₁ hcap hveh1 hveh2 hsat
    rw [Formula.total_agrees, hdenote_iff] at hsat
    have hp1 : τ₁.ParentPresent (.ph 0) 1 := Or.inr ⟨.veh 0, by rw [hids₁]; rfl, hveh1⟩
    have hp2 : τ₁.ParentPresent (.ph 0) 2 := Or.inr ⟨.veh 0, by rw [hids₁]; rfl, hveh2⟩
    obtain ⟨⟨x₀, hx₀⟩, hnext⟩ := hsat
    obtain ⟨⟨x₂, hx₂⟩, hneq⟩ := hnext hp1 hp2
    have hss := Set.encard_le_one_iff_subsingleton.mp (hcap (.ph 0))
    have hsub0 := heads_subset_everLiveUnder (capModel 2) τ₁ 0 4 (.ph 0)
    have hsub2 := heads_subset_everLiveUnder (capModel 2) τ₁ 2 4 (.ph 0)
    apply hneq
    ext z
    constructor
    · intro hz
      have hzx₂ : z = x₂ := hss (hsub0 hz) (hsub2 hx₂)
      exact hzx₂ ▸ hx₂
    · intro hz
      have hzx₀ : z = x₀ := hss (hsub2 hz) (hsub0 hx₀)
      exact hzx₀ ▸ hx₀

/-- Trace for Soundness Boundary B (`K = 2 > 1 = scope(waiting)`):
`ph 0` activates its canonical slot `wait 0 0` at `t = 0` and `ph 1` activates its
canonical slot `wait 1 0` at `t = 1`. Uses at most 1 slot per parent (`CanonicalLeaf`),
yet consumes 2 total `waiting` identities globally. -/
def overScopeChild : Nat → Fin 2 → CapObj
  | 0, 0 => .wait 0 0
  | 0, 1 => .act 1
  | _ + 1, 0 => .act 0
  | _ + 1, 1 => .wait 1 0

def overScopeTrace : Trace (Fin 6) CapObj := mkCap2Trace overScopeChild

-- [utest->req~behavioral-k-induction~1]
/-- Soundness Boundary B: dropping the global `WithinScope` check on `waiting` when
`scope(phase) = 2 > 1 = scope(waiting)` is UNSOUND even on `CanonicalLeaf` / `SingleSlotCap`
traces (`overScopeTrace` passes every other scope and `SingleSlotCap`, yet fails
`WithinScope ... (capScopes2 1)` because `|EverLive waiting| = 2 > 1`). -/
theorem cap2_drop_global_scope_unsound_when_K_gt_S :
    let sc := capScopes2 1
    Structural.Valid (capModel 2) overScopeTrace ∧
    Modifiers.Holds (capModel 2) overScopeTrace capDeclared ∧
    SingleSlotCap (capModel 2).toEffectiveCore overScopeTrace 4 ∧
    CanonicalLeaf overScopeTrace capCanon2 ∧
    WithinScope (capModel 2).toEffectiveCore overScopeTrace (Function.update sc 4 none) ∧
    ¬ WithinScope (capModel 2).toEffectiveCore overScopeTrace sc := by
  have hchild : ∀ t i, ValidCap2Child i (overScopeChild t i) := fun t i => by
    fin_cases i <;> rcases t with _ | t <;> simp [overScopeChild, ValidCap2Child]
  obtain ⟨hv, hmod⟩ := mkCap2Trace_valid overScopeChild hchild
  have hcan : CanonicalLeaf overScopeTrace capCanon2 := by
    intro t x hxt hxd
    rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [overScopeTrace, mkCap2Trace, capPool2] at hxd
    · rcases t with _ | t <;> simp [overScopeChild] at hxd
      exact ⟨.ph 0, rfl, rfl⟩
    · rcases t with _ | t <;> simp [overScopeChild] at hxd
      exact ⟨.ph 1, rfl, rfl⟩
  have hcap : SingleSlotCap (capModel 2).toEffectiveCore overScopeTrace 4 := by
    intro p
    have hsub : EverLiveUnder (capModel 2).toEffectiveCore overScopeTrace 4 p ⊆ {capCanon2.slot p} := by
      rintro x ⟨⟨⟨t, hxt⟩, hanc⟩, hpx⟩
      have h4 := (capModel_ancestry 2 _ _).mp hanc
      obtain ⟨p', rfl, hp'⟩ := hcan t x hxt h4
      have hpp' : p' = p := Option.some.inj (hp'.symm.trans hpx)
      subst hpp'; exact Set.mem_singleton _
    exact le_trans (Set.encard_le_encard hsub) (by simp)
  have hsc_drop : WithinScope (capModel 2).toEffectiveCore overScopeTrace
      (Function.update (capScopes2 1) 4 none) := by
    intro d n hdn
    fin_cases d <;> simp [Function.update, capScopes2] at hdn <;> subst hdn
    · have hsub : EverLive (capModel 2).toEffectiveCore overScopeTrace 0 ⊆ {.root} := by
        rintro x ⟨_, hanc⟩
        have h0 := (capModel_ancestry 2 _ _).mp hanc
        cases x <;> simp [overScopeTrace, mkCap2Trace, capPool2] at h0 ⊢
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    · have hsub : EverLive (capModel 2).toEffectiveCore overScopeTrace 1 ⊆ {.veh 0, .veh 1} := by
        rintro x ⟨_, hanc⟩
        have h1 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | veh i => fin_cases i <;> simp
        | _ => simp [overScopeTrace, mkCap2Trace, capPool2] at h1
      calc (EverLive (capModel 2).toEffectiveCore overScopeTrace 1).encard
          ≤ ({CapObj.veh 0, CapObj.veh 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
    · have hsub : EverLive (capModel 2).toEffectiveCore overScopeTrace 2 ⊆ ∅ := by
        rintro x ⟨_, hanc⟩
        have h2 := (capModel_ancestry 2 _ _).mp hanc
        cases x <;> simp [overScopeTrace, mkCap2Trace, capPool2] at h2
      exact le_trans (Set.encard_le_encard hsub) (by simp)
    · have hsub : EverLive (capModel 2).toEffectiveCore overScopeTrace 3 ⊆ {.ph 0, .ph 1} := by
        rintro x ⟨_, hanc⟩
        have h3 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | ph i => fin_cases i <;> simp
        | _ => simp [overScopeTrace, mkCap2Trace, capPool2] at h3
      calc (EverLive (capModel 2).toEffectiveCore overScopeTrace 3).encard
          ≤ ({CapObj.ph 0, CapObj.ph 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
    · have hsub : EverLive (capModel 2).toEffectiveCore overScopeTrace 5 ⊆ {.act 0, .act 1} := by
        rintro x ⟨_, hanc⟩
        have h5 := (capModel_ancestry 2 _ _).mp hanc
        cases x with
        | act i => fin_cases i <;> simp
        | _ => simp [overScopeTrace, mkCap2Trace, capPool2] at h5
      calc (EverLive (capModel 2).toEffectiveCore overScopeTrace 5).encard
          ≤ ({CapObj.act 0, CapObj.act 1} : Set CapObj).encard := Set.encard_le_encard hsub
        _ ≤ 2 := by rw [Set.encard_pair (by decide)]
  have hnot_sc : ¬ WithinScope (capModel 2).toEffectiveCore overScopeTrace (capScopes2 1) := by
    intro hsc
    have hle1 : (EverLive (capModel 2).toEffectiveCore overScopeTrace 4).encard ≤ 1 :=
      hsc 4 1 rfl
    have hpair : ({CapObj.wait 0 0, CapObj.wait 1 0} : Set CapObj) ⊆
        EverLive (capModel 2).toEffectiveCore overScopeTrace 4 := by
      rintro x (rfl | rfl)
      · exact ⟨⟨0, by simp [overScopeTrace, mkCap2Trace, overScopeChild]⟩, Relation.ReflTransGen.refl⟩
      · exact ⟨⟨1, by simp [overScopeTrace, mkCap2Trace, overScopeChild]⟩, Relation.ReflTransGen.refl⟩
    have hge2 : (2 : ENat) ≤ (EverLive (capModel 2).toEffectiveCore overScopeTrace 4).encard := by
      calc (2 : ENat) = ({CapObj.wait 0 0, CapObj.wait 1 0} : Set CapObj).encard :=
            (Set.encard_pair (by decide)).symm
        _ ≤ (EverLive (capModel 2).toEffectiveCore overScopeTrace 4).encard :=
            Set.encard_le_encard hpair
    have h21 : (2 : ENat) ≤ 1 := le_trans hge2 hle1
    exact absurd h21 (by decide)
  exact ⟨hv, hmod, hcap, hcan, hsc_drop, hnot_sc⟩

end Clafer.Behavioral.CapacityBoundsExamples
