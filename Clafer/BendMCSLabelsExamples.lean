module
public import Clafer.MCS.Laws

/-! Independent ordinary Table 8 witnesses. Unicode names repeat while original
class/map roles and their separately wrapped referents remain distinct. -/
@[expose] public section
namespace Clafer.BendMCSLabelsExamples
open CategoryTheory DPGraph FormalCD Clafer.Roles
inductive Owner where
  | root | intOwner | stringOwner | boolOwner | basicOwner | setOwner | bagOwner | derivedOwner
  deriving DecidableEq
open Owner

def name : Owner → String
  | .root => "Sing" | .intOwner => "int" | .stringOwner => "string" | .boolOwner => "bool"
  | .basicOwner | .setOwner | .bagOwner | .derivedOwner => "相机📷"
def origin : Owner → Origin
  | .root => .syntheticRoot | .intOwner => .primitive .int | .stringOwner => .primitive .string | .boolOwner => .primitive .bool
  | .basicOwner | .setOwner | .bagOwner | .derivedOwner => .user
def parent : Owner → Option Owner
  | .root => none | _ => some .root
def reference : Owner → MCS.ReferenceTo Owner
  | .setOwner => .set .basicOwner | .bagOwner => .bag .setOwner | .derivedOwner => .set .basicOwner | _ => .basic
def super : Owner → Option Owner
  | .derivedOwner => some .setOwner | _ => none

def family : MCS.Family Owner where
  parent := parent
  reference := reference
  super := super
  origin := origin
  isAbstract _ := false
  name := name
  multiplicity _ := one
  root := root
  group _ := ⟨none,.bounds unrestricted⟩
def roles : MCS.Roles Owner Owner family := family.canonicalRoles

structure ClassRef where
  id : Owner
structure MapRef where
  id : family.MapId

def mapName (moved : Bool) : family.MapId → String
  | .ordinary c r => match r.val with
    | .head => name c
    | .parent => if moved then "dref" else "parent"
    | .dereference => "dref"
    | .target => name c ++ "*"
  | .inclusion _ => "isA"
def labels (moved : Bool) : MCS.Labels (V := Owner) family where
  ClassRef := ClassRef
  MapRef := MapRef
  classReferent c := ⟨c⟩
  mapReferent m := ⟨m⟩
  className := name
  mapName := mapName moved

-- [proof->req~clafer-mcs-disciplines~1]
theorem naming : (labels false).WellFormed roles where
  head_name _ := rfl
  ordinary_name c m := by cases m with | mk tag valid => cases tag <;> rfl
  inclusion_name _ := rfl
  sing_iff c := by change origin c = .syntheticRoot ↔ name c = "Sing";cases c <;> decide
  primitive_iff c d := by change origin c = .primitive d ↔ name c = d.name;cases c <;> cases d <;> decide

-- [proof->req~clafer-mcs-disciplines~1]
theorem original_reserved :
    (labels false).className (roles.head intOwner) = "int" ∧
    (labels false).className (roles.head stringOwner) = "string" ∧
    (labels false).className (roles.head boolOwner) = "bool" := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem user_excluded (c : Owner) (h : origin c = .user) :
    (labels false).className (roles.head c) ≠ "Sing" ∧
    ∀ d : PrimitiveDomain,(labels false).className (roles.head c) ≠ d.name := MCS.reserved_names_exclude_users naming h

/-- Every named witness is an actual guarded occurrence in the original family. -/
def basicParent : family.MapId := .ordinary basicOwner ⟨.parent,by decide⟩
def setParent : family.MapId := .ordinary setOwner ⟨.parent,by decide⟩
def setDref : family.MapId := .ordinary setOwner ⟨.dereference,by decide⟩
def bagDref : family.MapId := .ordinary bagOwner ⟨.dereference,by decide⟩
def setHead : family.MapId := .ordinary setOwner ⟨.head,by decide⟩
def setTarget : family.MapId := .ordinary setOwner ⟨.target,by decide⟩
def inclusionHead : family.MapId := .inclusion ⟨derivedOwner,setOwner,Shape.headInclusion _ _,rfl⟩
def inclusionTarget : family.MapId := .inclusion ⟨derivedOwner,setOwner,⟨.target,by decide,by decide⟩,rfl⟩

-- [proof->req~clafer-mcs-disciplines~1]
theorem repeated_names :
    (labels false).mapName basicParent = (labels false).mapName setParent ∧
    (labels false).mapName setDref = (labels false).mapName bagDref ∧
    (labels false).mapName inclusionHead = (labels false).mapName inclusionTarget := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem parent_distinct : basicParent ≠ setParent := by
  intro h;have owner := congrArg MCS.Family.MapId.owner h;cases owner
-- [proof->req~clafer-mcs-metamodel~1]
theorem dref_distinct : setDref ≠ bagDref := by
  intro h;have owner := congrArg MCS.Family.MapId.owner h;cases owner
-- [proof->req~clafer-mcs-metamodel~1]
theorem inclusion_distinct : inclusionHead ≠ inclusionTarget := by
  intro h
  have roles : (⟨derivedOwner,setOwner,Shape.headInclusion _ _,rfl⟩ : family.InclusionSlot) =
      ⟨derivedOwner,setOwner,⟨.target,by decide,by decide⟩,rfl⟩ := MCS.Family.MapId.inclusion.inj h
  have tags := congrArg (fun i : family.InclusionSlot => i.2.2.val.val) roles
  cases tags
-- [proof->req~clafer-mcs-disciplines~1]
theorem repeated_referents_distinct :
    (labels false).mapReferent basicParent ≠ (labels false).mapReferent setParent ∧
    (labels false).mapReferent setDref ≠ (labels false).mapReferent bagDref ∧
    (labels false).mapReferent inclusionHead ≠ (labels false).mapReferent inclusionTarget := by
  exact ⟨fun h => parent_distinct (congrArg MapRef.id h),fun h => dref_distinct (congrArg MapRef.id h),fun h => inclusion_distinct (congrArg MapRef.id h)⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem repeated_classes_distinct :
    (labels false).className basicOwner = (labels false).className setOwner ∧
    basicOwner ≠ setOwner ∧ (labels false).classReferent basicOwner ≠ (labels false).classReferent setOwner := by
  refine ⟨rfl,(by decide),?_⟩
  intro h;cases congrArg ClassRef.id h

-- [proof->req~clafer-mcs-disciplines~1]
theorem actual_target_head : (labels false).mapName setTarget = (labels false).mapName setHead ++ "*" :=
  MCS.target_name_via_head naming setOwner rfl (by decide)
-- [proof->req~clafer-mcs-disciplines~1]
theorem actual_unicode : (labels false).mapName setTarget = "相机📷*" := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem role_disjoint : (Sum.inl setOwner : MCS.Role Owner Owner family) ≠ Sum.inr setTarget := MCS.role_disjoint _ _

-- [proof->req~clafer-mcs-disciplines~1]
theorem moved_rejected : ¬ (labels true).WellFormed roles := by
  intro h
  have bad := h.ordinary_name basicOwner (⟨.parent,by decide⟩ : Clafer.Roles.Map (family.shape basicOwner).kind (family.shape basicOwner).hasParent)
  change "dref" = "parent" at bad
  exact (by decide : "dref" ≠ "parent") bad
-- [proof->req~clafer-mcs-disciplines~1]
theorem naming_exact (moved : Bool) : (labels moved).WellFormed roles ↔ moved = false := by
  cases moved
  · exact ⟨fun _ => rfl,fun _ => naming⟩
  · exact ⟨fun h => False.elim (moved_rejected h),fun h => by cases h⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem mutation_referents (c : Owner) (m : family.MapId) :
    (labels true).classReferent c = (labels false).classReferent c ∧
    (labels true).mapReferent m = (labels false).mapReferent m ∧
    (labels true).className c = (labels false).className c := ⟨rfl,rfl,rfl⟩

def verified {P : Prop} (_proof : P) : Nat := 1
def bit (b : Bool) : Nat := if b then 1 else 0
-- [itest->req~clafer-mcs-disciplines~1]
-- [itest->req~clafer-mcs-metamodel~1]
def observations (moved : Bool := false) : List Nat :=
  [verified naming,
   ((labels false).className (roles.head root)).length,
   ((labels false).className (roles.head intOwner)).length,
   ((labels false).className (roles.head stringOwner)).length,
   ((labels false).className (roles.head boolOwner)).length,
   bit ((labels false).mapName basicParent == (labels false).mapName setParent),
   bit ((labels false).mapName setDref == (labels false).mapName bagDref),
   bit ((labels false).mapName inclusionHead == (labels false).mapName inclusionTarget),
   bit ((labels false).mapName setTarget == "相机📷*"),
   bit ((labels moved).mapName basicParent == "dref")]
-- [proof->req~clafer-mcs-disciplines~1]
theorem observations_exact : observations = [1,4,3,6,4,1,1,1,1,0] := by decide
-- [proof->req~clafer-mcs-disciplines~1]
theorem mutation_exact : observations true = [1,4,3,6,4,1,1,1,1,1] := by decide
end Clafer.BendMCSLabelsExamples
