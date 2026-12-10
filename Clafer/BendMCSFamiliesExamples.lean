module
public import Clafer.MCS.Laws

/-! Independent ordinary Table 6/7 examples. The owner carrier is Nat, not a
finite inventory. The cyclic references are intentional; parent and super
ranks remain strictly decreasing. -/
@[expose] public section
namespace Clafer.BendMCSFamiliesExamples
open CategoryTheory DPGraph FormalCD Clafer.Roles

def family : MCS.Family Nat where
  root := 0
  parent c := if c = 0 then none else some 0
  reference c := if c = 1 then .set 2 else if c = 2 then .set 1 else .basic
  super c := if c = 2 then some 1 else none
  origin c := if c = 0 then .syntheticRoot else .user
  isAbstract _ := false
  name _ := "same"
  multiplicity _ := one
  group _ := ⟨some .opt,.opt⟩

-- [proof->req~clafer-mcs-disciplines~1]
theorem family_valid : family.WellFormed where
  root_origin c := by by_cases h : c = 0 <;> simp [family,h]
  root_shape := ⟨rfl,rfl,rfl,rfl⟩
  primitive_shape c d h := by
    change (if c = 0 then Origin.syntheticRoot else .user) = .primitive d at h
    split at h <;> cases h
  unique_primitive c _ d h _ := by
    change (if c = 0 then Origin.syntheticRoot else .user) = .primitive d at h
    split at h <;> cases h
  parentless_abstract c h hn := by
    change (if c = 0 then none else some 0) = none at h
    split at h
    · exact False.elim (hn (by assumption))
    · cases h
  nested_abstract _ _ _ h := by cases h
  inheritance_kind c s hs := by
    change (if c = 2 then some 1 else none) = some s at hs
    split at hs
    · subst c;cases hs;simp [family,MCS.ReferenceTo.kind,Kind.CanExtend]
    · cases hs
  inheritance_parent c s hs _ := by
    change (if c = 2 then some 1 else none) = some s at hs
    split at hs
    · subst c;cases hs;rfl
    · cases hs
  parent_rank := ⟨id,by
    intro c p h
    change (if c = 0 then none else some 0) = some p at h
    split at h
    · cases h
    · cases h;exact Nat.pos_of_ne_zero (by assumption)⟩
  super_rank := ⟨id,by
    intro c s h
    change (if c = 2 then some 1 else none) = some s at h
    split at h
    · subst c;cases h;decide
    · cases h⟩
  valid_bounds _ := Nat.le_refl 1

def roles : MCS.Roles Nat Nat family := family.canonicalRoles
-- [proof->req~clafer-mcs-disciplines~1]
theorem canonical_valid : roles.Cojoining := family.canonical_cojoining
-- [proof->req~clafer-mcs-disciplines~1]
theorem references_cycle : (family.reference 1).target = some 2 ∧ (family.reference 2).target = some 1 := ⟨rfl,rfl⟩
-- [proof->req~clafer-compile-group-data~1]
theorem group_provenance (c : Nat) : (family.group c).authored = some .opt ∧ (family.group c).effective = .opt := ⟨rfl,rfl⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem all_heads (c : Nat) : roles.head c = c := rfl

def sharedHead : Shape.SharedClass (family.shape 2) (family.shape 1) := Shape.headInclusion _ _
def sharedSource : Shape.SharedClass (family.shape 2) (family.shape 1) := ⟨.source,by decide,by decide⟩
def sharedTarget : Shape.SharedClass (family.shape 2) (family.shape 1) := ⟨.target,by decide,by decide⟩
def included (r : Shape.SharedClass (family.shape 2) (family.shape 1)) : family.MapId := .inclusion ⟨2,1,r,rfl⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem actual_inclusion_endpoints :
    roles.source (included sharedHead) = 2 ∧ roles.target (included sharedHead) = 1 ∧
    roles.source (included sharedSource) = 0 ∧ roles.target (included sharedSource) = 0 ∧
    roles.source (included sharedTarget) = 1 ∧ roles.target (included sharedTarget) = 2 := by decide
-- [proof->req~clafer-mcs-metamodel~1]
theorem included_owner_mode (r : Shape.SharedClass (family.shape 2) (family.shape 1)) :
    (included r).owner = 2 ∧ (included r).mode = .inclusion := ⟨rfl,rfl⟩

def headMap (c : Nat) (h : c ≠ 0) : family.MapId :=
  .ordinary c ⟨.head,by simp [MCS.Family.shape,family,h,mapPresent]⟩
def targetOne : family.MapId := .ordinary 1 ⟨.target,by decide⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem equal_endpoints_distinct_owners :
    roles.source targetOne = roles.source (headMap 2 (by decide)) ∧
    roles.target targetOne = roles.target (headMap 2 (by decide)) ∧
    targetOne ≠ headMap 2 (by decide) := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have q := congrArg MCS.Family.MapId.owner h
  cases q

/-- The mutation changes the actual source-slot assignment. Every map remains
an original role occurrence with typed incidence and complete local binding. -/
def candidate (moved : Bool) : MCS.Roles Nat Nat family where
  vertex c slot := match slot.val with
    | .head => c
    | .source => if moved then c else (family.parent c).getD c
    | .target => (family.reference c).target.getD c
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_original : candidate false = roles := by
  apply congrArg MCS.Roles.mk
  funext c slot
  cases slot with | mk tag valid => cases tag <;> rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_cojoining : (candidate false).Cojoining := by rw [candidate_original];exact canonical_valid
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_moved_rejected : ¬ (candidate true).Cojoining := by
  intro h
  have bad := h.parent 1 0 rfl
  change 1 = 0 at bad
  cases bad
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_exact (moved : Bool) : (candidate moved).Cojoining ↔ moved = false := by
  cases moved
  · exact ⟨fun _ => rfl,fun _ => candidate_cojoining⟩
  · exact ⟨fun h => False.elim (candidate_moved_rejected h),fun h => by cases h⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_incidence (moved : Bool) {a b : (candidate moved).graph} (m : a ⟶ b) :
    (candidate moved).source m.val = a ∧ (candidate moved).target m.val = b := m.property
-- [proof->req~clafer-mcs-disciplines~1]
theorem candidate_identity (moved : Bool) (c : Nat) {a b : (family.shape c).carrier} (m : a ⟶ b) :
    ((candidate moved).binding c |>.map m).val = .ordinary c ⟨m.val,m.property.1⟩ := rfl

/-- A raw family can have a selected super without matching optional slots;
only its shared head is available. Canonical cojoining still holds. -/
def guarded : MCS.Family Bool where
  root := false
  parent c := if c then some false else none
  reference c := if c then .set false else .basic
  super c := if c then none else some true
  origin _ := .user
  isAbstract _ := false
  name _ := "same"
  multiplicity _ := one
-- [proof->req~clafer-mcs-disciplines~1]
theorem guarded_cojoining : guarded.canonicalRoles.Cojoining := guarded.canonical_cojoining
-- [proof->req~clafer-mcs-disciplines~1]
theorem guarded_only_head (r : Shape.SharedClass (guarded.shape false) (guarded.shape true)) : r.val = .head := by
  rcases r with ⟨tag,first,_⟩
  cases tag
  · rfl
  · cases first
  · cases first

def verified {P : Prop} (_proof : P) : Nat := 1
def modeCode : MapMode → Nat | .ordinary => 0 | .inclusion => 1 | .bag => 2
-- [itest->req~clafer-mcs-disciplines~1]
-- [itest->req~clafer-mcs-metamodel~1]
def observations (moved : Bool := false) : List Nat :=
  [verified family_valid,verified canonical_valid,roles.head 25,
   roles.source (included sharedHead),roles.target (included sharedHead),
   roles.source (included sharedSource),roles.target (included sharedSource),
   roles.source (included sharedTarget),roles.target (included sharedTarget),
   (included sharedHead).owner,modeCode (included sharedHead).mode,
   (candidate moved).source (headMap 1 (by decide))]
-- [proof->req~clafer-mcs-disciplines~1]
theorem observations_exact : observations = [1,1,25,2,1,0,0,1,2,2,1,0] := by decide
-- [proof->req~clafer-mcs-disciplines~1]
theorem mutation_exact : observations true = [1,1,25,2,1,0,0,1,2,2,1,1] := by decide
end Clafer.BendMCSFamiliesExamples
