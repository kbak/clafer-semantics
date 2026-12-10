module
public import Clafer.BendMCSOrigins
public import Clafer.BendMCSDescentExamples
public import Clafer.BendMCSFormulasExamples

/-! Independent ordinary witnesses for SoSyM §6.1, Table 8 and §6.2.5.
Semantic origins determine Sing and primitive annotations; reserved spellings
on user origins never create predefined annotations; compatibility and
effective defaults remain separate obligations. -/
@[expose] public section
namespace Clafer.BendMCSOriginsExamples
open CategoryTheory DPGraph FormalCD

namespace ThreeOwner
open MCS.Gluing.Examples

-- [proof->req~clafer-gluing-examples~1]
theorem annotations_eq :
    MCS.Gluing.annotations (BendMCSDescentExamples.source_valid true).cojoining =
      fun v => MCS.Gluing.originAnnotation (family.origin v) := by
  funext v
  exact MCS.Gluing.annotations_head (BendMCSDescentExamples.source_valid true).cojoining v

-- [proof->req~clafer-gluing-examples~1]
theorem compatible :
    MCS.Gluing.Compatible roles BendMCSDescentExamples.labels
      (MCS.Gluing.annotations (BendMCSDescentExamples.source_valid true).cojoining) where
  source := BendMCSGluingExamples.incidence.source
  target := BendMCSGluingExamples.incidence.target
  class_name v w h := by cases v <;> cases w <;> cases h <;> rfl
  map_name m n h := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> cases h <;> rfl
  predefined v w h := by rw [annotations_eq]; cases v <;> cases w <;> cases h <;> rfl
  mode m n _ := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> rfl

-- [impl->req~clafer-gluing-examples~1]
noncomputable def glued : CDOver Vocabulary.builtins MCS.Gluing.registry :=
  MCS.Gluing.ofValid (BendMCSDescentExamples.source_valid true) compatible BendMCSDescentExamples.defaults

-- [proof->req~clafer-gluing-examples~1]
theorem glued_valid : glued.toRawOver.WellFormed := glued.wellFormed

-- [proof->req~clafer-gluing-examples~1]
theorem missing_defaults_still_rejected :
    ¬ (MCS.Gluing.raw (W := Vocabulary.builtins) roles BendMCSDescentExamples.labels
        (MCS.Gluing.annotations (BendMCSDescentExamples.source_valid false).cojoining)
        compatible (BendMCSDescentExamples.bank false)).WellFormed := by
  intro h
  exact BendMCSDescentExamples.missing_default (h.ordinary_decl
    ((MCS.Gluing.label roles BendMCSDescentExamples.labels compatible.toIncidence).map (MCS.Gluing.roleArrow roles rightParent))
    (MCS.Gluing.mode_label (W := Vocabulary.builtins)
      compatible (BendMCSDescentExamples.bank false)
      (MCS.Gluing.roleArrow roles rightParent)))
end ThreeOwner

namespace Rich
open BendMCSLabelsExamples

-- [proof->req~clafer-gluing-examples~1]
theorem valid : MCS.Valid (labels false) BendMCSDescentExamples.Rich.policyBank :=
  ⟨BendMCSFormulasExamples.family_valid, family.canonical_cojoining, naming,
   BendMCSDescentExamples.Rich.policy_valid⟩

-- [proof->req~clafer-gluing-examples~1]
theorem derived_naming :
    MCS.Gluing.Naming (labels false) (MCS.Gluing.annotations valid.cojoining) :=
  MCS.Gluing.naming_of_valid valid

noncomputable def annotationAt (c : Owner) : Option MCS.Gluing.Predefined :=
  MCS.Gluing.annotations valid.cojoining c

-- [proof->req~clafer-gluing-examples~1]
theorem annotation_values :
    annotationAt .root = some .sing ∧
    annotationAt .intOwner = some (.primitive .int) ∧
    annotationAt .stringOwner = some (.primitive .string) ∧
    annotationAt .boolOwner = some (.primitive .bool) ∧
    annotationAt .basicOwner = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact MCS.Gluing.annotations_head valid.cojoining _
end Rich

namespace Spelling
def rawFamily (text : String) : MCS.Family Unit where
  parent _ := none
  reference _ := .basic
  super _ := none
  origin _ := .user
  isAbstract _ := false
  name _ := text
  multiplicity _ := one
  root := ()
  group _ := ⟨none, .bounds unrestricted⟩

-- [proof->req~clafer-gluing-examples~1]
theorem ignores_name (text : String) :
    MCS.Gluing.annotations (rawFamily text).canonical_cojoining () = none :=
  MCS.Gluing.annotations_head (rawFamily text).canonical_cojoining ()
end Spelling

namespace Candidate
open BendMCSLabelsExamples

def promote : Option MCS.Gluing.Predefined → Option MCS.Gluing.Predefined
  | none => some .sing
  | some id => some id

noncomputable def codeAt (keep : Bool) (v : Owner) : Option MCS.Gluing.Predefined :=
  if keep then Rich.annotationAt v else promote (Rich.annotationAt v)

-- [proof->req~clafer-gluing-examples~1]
theorem original_exact : codeAt true = Rich.annotationAt := rfl

-- [proof->req~clafer-gluing-examples~1]
theorem changed_origin_rejected : codeAt false ≠ Rich.annotationAt := by
  intro same
  have atBasic := congrFun same .basicOwner
  simp [codeAt, promote, Rich.annotation_values.2.2.2.2] at atBasic

-- [proof->req~clafer-gluing-examples~1]
theorem changed_naming_rejected :
    ¬ MCS.Gluing.Naming (R := MCS.Gluing.registry) (labels false) (codeAt false) := by
  intro nam
  have hBasic : codeAt false .basicOwner = some .sing := by
    simp [codeAt, promote, Rich.annotation_values.2.2.2.2]
  have bad := nam.predefined_name .basicOwner .sing hBasic
  exact (by decide : "相机📷" ≠ "Sing") bad
end Candidate

def annotationIndex : Option MCS.Gluing.Predefined → Nat
  | none => 0
  | some .sing => 1
  | some (.primitive .int) => 2
  | some (.primitive .string) => 3
  | some (.primitive .bool) => 4

def accepted {P : Prop} (_ : P) : Nat := 1
def rejected {P : Prop} (_ : ¬P) : Nat := 0

-- [itest->req~clafer-gluing-examples~1]
noncomputable def observations (keep : Bool) : List Nat :=
  [accepted ThreeOwner.glued_valid,
   accepted Rich.derived_naming,
   annotationIndex (Rich.annotationAt .root),
   annotationIndex (Rich.annotationAt .intOwner),
   annotationIndex (Rich.annotationAt .stringOwner),
   annotationIndex (Rich.annotationAt .boolOwner),
   annotationIndex (Rich.annotationAt .basicOwner),
   annotationIndex (MCS.Gluing.annotations (Spelling.rawFamily "Sing").canonical_cojoining ()),
   annotationIndex (MCS.Gluing.annotations (Spelling.rawFamily "int").canonical_cojoining ()),
   rejected Candidate.changed_origin_rejected,
   rejected Candidate.changed_naming_rejected,
   annotationIndex (Candidate.codeAt keep .basicOwner)]

def observationValues (keep : Bool) : List Nat :=
  [1, 1, 1, 2, 3, 4, 0, 0, 0, 0, 0, if keep then 0 else 1]

-- [proof->req~clafer-gluing-examples~1]
theorem observations_eq (keep : Bool) : observations keep = observationValues keep := by
  rcases Rich.annotation_values with ⟨h0, h1, h2, h3, h4⟩
  cases keep <;>
    simp [observations, observationValues, accepted, rejected, Candidate.codeAt,
      Candidate.promote, h0, h1, h2, h3, h4, Spelling.ignores_name, annotationIndex]

-- [proof->req~clafer-gluing-examples~1]
theorem original_observations : observations true = [1, 1, 1, 2, 3, 4, 0, 0, 0, 0, 0, 0] :=
  observations_eq true

-- [proof->req~clafer-gluing-examples~1]
theorem mutated_observations : observations false = [1, 1, 1, 2, 3, 4, 0, 0, 0, 0, 0, 1] :=
  observations_eq false

end Clafer.BendMCSOriginsExamples
