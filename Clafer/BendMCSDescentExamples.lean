module
public import Clafer.BendMCSGluingExamples
public import Clafer.BendMCSLabelsExamples

/-! Independent ordinary witnesses for SoSyM §6.2.5. Full declaration images
and structural MCS validity do not supply missing effective defaults. -/
@[expose] public section
namespace Clafer.BendMCSDescentExamples
open CategoryTheory DPGraph FormalCD
open MCS.Gluing.Examples
abbrev labels := BendMCSGluingExamples.labels
abbrev MapRef := BendMCSGluingExamples.MapRef

def registry : Registry := ⟨Unit,fun _ => "Sing",fun _ => .singleton⟩
def predef : Owner → Option registry.Id | .root => some () | _ => none

-- [proof->req~clafer-gluing-examples~1]
theorem compatible : MCS.Gluing.Compatible roles labels predef where
  source := BendMCSGluingExamples.incidence.source
  target := BendMCSGluingExamples.incidence.target
  class_name v w h := by cases v <;> cases w <;> cases h <;> rfl
  map_name m n h := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> cases h <;> rfl
  predefined v w h := by cases v <;> cases w <;> cases h <;> rfl
  mode m n _ := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> rfl

-- [proof->req~clafer-gluing-examples~1]
theorem naming : MCS.Gluing.Naming labels predef where
  predefined_name v i h := by cases v <;> cases h;rfl
  user_name v h := by
    cases v
    · cases h
    · rintro ⟨i,hi⟩;exact (by decide : "Sing" ≠ "item") hi
    · rintro ⟨i,hi⟩;exact (by decide : "Sing" ≠ "item") hi
  unique_predefined v w i hv hw := by cases v <;> cases hv;cases w <;> cases hw;rfl
  inclusion_name m h := by rcases maps_cases m with rfl | rfl | rfl | rfl <;> cases h

def rightParentFlag : family.MapId → Bool
  | .ordinary .right ⟨.parent,_⟩ => true
  | _ => false

def hasDefault (keep : Bool) (m : family.MapId) : Bool := keep || !rightParentFlag m

def totalFormula {G : Quiv.{0,0}} {a b : G} (e : a ⟶ b) : Formula Predicates.signature G :=
  ⟨.total,arrowBinding e⟩
def selectedFormula (present : Bool) (m : family.MapId) : Formula Predicates.signature roles.graph :=
  if present then setValuedFormula (MCS.Gluing.roleArrow roles m)
  else totalFormula (MCS.Gluing.roleArrow roles m)
def bank (keep : Bool) : MCS.Formulas roles Predicates.signature where
  Id := family.MapId
  owner := MCS.Family.MapId.owner
  formula m := selectedFormula (hasDefault keep m) m

def selectedArgument (present : Bool) (m : family.MapId) :
    Metamodel.ArrowData (Predicates.signature.arity (selectedFormula present m).symbol) := by
  cases present <;> exact ⟨.source,.target,.arrow⟩
def argument (keep : Bool) (m : family.MapId) : (bank keep).Arg m := selectedArgument (hasDefault keep m) m
-- [proof->req~clafer-gluing-examples~1]
theorem selected_argument_id (present : Bool) (m : family.MapId)
    (a : Metamodel.ArrowData (Predicates.signature.arity (selectedFormula present m).symbol)) :
    ((selectedFormula present m).binding.map a.2.2).val = m := by
  cases present <;> rcases a with ⟨a,b,e⟩ <;> cases e <;> rfl
-- [proof->req~clafer-gluing-examples~1]
theorem argument_id (keep : Bool) (m : family.MapId) (a : (bank keep).Arg m) :
    ((bank keep).argument m a).2.2.val = m := selected_argument_id _ _ _
-- [proof->req~clafer-gluing-examples~1]
theorem bank_valid (keep : Bool) : (bank keep).WellFormed where
  total_args m := ⟨argument keep m⟩
  literal_key i j _ bag := by
    obtain ⟨e,h⟩ := (MCS.Formulas.sameBag_iff_map_roles _ i j).mp bag
    exact (argument_id keep i (argument keep i)).symm.trans
      ((h (argument keep i)).symm.trans (argument_id keep j (e (argument keep i))))
-- [proof->req~clafer-gluing-examples~1]
theorem source_valid (keep : Bool) : MCS.Valid labels (bank keep) :=
  ⟨family_valid,family.canonical_cojoining,BendMCSGluingExamples.naming,bank_valid keep⟩
def sourceModel (keep : Bool) : MCS.Model Owner Owner Predicates.signature :=
  ⟨family,roles,labels,bank keep,source_valid keep⟩

-- [proof->req~clafer-gluing-examples~1]
theorem defaults : MCS.Gluing.Defaults (W := Vocabulary.builtins) roles (bank true) where
  inclusion m h := by rcases maps_cases m with rfl | rfl | rfl | rfl <;> cases h
  ordinary m _ := ⟨m,rfl⟩
noncomputable def glued : CDOver Vocabulary.builtins registry :=
  MCS.Gluing.cd compatible (bank true) naming defaults
noncomputable def output (keep : Bool) : RawOver Vocabulary.builtins registry :=
  MCS.Gluing.raw roles labels predef compatible (bank keep)
-- [proof->req~clafer-gluing-examples~1]
theorem output_valid : (output true).WellFormed := glued.wellFormed

/-- A fixed-symbol equality retains the complete unary binding, hence its actual
used map identity. This is not a test of symbols alone. -/
theorem fixed_binding {G : Quiv.{0,0}} {p : Predicates.Symbol}
    {a b : Predicates.signature.arity p ⥤q G}
    (same : Formula.mk (σ := Predicates.signature) p a = Formula.mk p b) : a = b := by
  cases same;rfl
noncomputable def label := MCS.Gluing.label roles labels compatible.toIncidence
-- [proof->req~clafer-gluing-examples~1]
theorem set_translation_identity (m n : family.MapId)
    (same : (setValuedFormula (MCS.Gluing.roleArrow roles m)).translate label =
      setValuedFormula (label.map (MCS.Gluing.roleArrow roles n))) :
    labels.mapReferent m = labels.mapReferent n := by
  have binding := fixed_binding same
  exact congrArg (fun b : Predicates.Arity.unary ⥤q MCS.Gluing.graph roles labels =>
    (b.map Predicates.Arity.UnaryEdge.arrow).val.val) binding

-- [proof->req~clafer-gluing-examples~1]
theorem missing_default : setValuedFormula (label.map (MCS.Gluing.roleArrow roles rightParent)) ∉
    (output false).declarations := by
  rintro ⟨m,hm⟩
  rcases maps_cases m with rfl | rfl | rfl | rfl
  · have h := set_translation_identity leftHead rightParent hm;cases h
  · have h := set_translation_identity rightHead rightParent hm;cases h
  · have h := set_translation_identity leftParent rightParent hm;cases h
  · have h := congrArg Formula.symbol hm;cases h
-- [proof->req~clafer-gluing-examples~1]
theorem mutation_rejected : ¬(output false).WellFormed := by
  intro h
  exact missing_default (h.ordinary_decl (label.map (MCS.Gluing.roleArrow roles rightParent))
    (MCS.Gluing.mode_label (W := Vocabulary.builtins) compatible (bank false) (MCS.Gluing.roleArrow roles rightParent)))
-- [proof->req~clafer-gluing-examples~1]
theorem image_exact (keep : Bool) (q : Formula Predicates.signature (MCS.Gluing.graph roles labels)) :
    q ∈ (output keep).declarations ↔ ∃ m,((bank keep).formula m).translate label = q := Iff.rfl
noncomputable def preservedHom (keep : Bool) := MCS.Gluing.labelHom roles labels compatible.toIncidence (bank keep)

-- [proof->req~clafer-gluing-examples~1]
theorem unchanged_metadata (keep : Bool) :
    (output keep).className = (output true).className ∧
    (output keep).predefined = (output true).predefined ∧
    (∀ a b (e : a ⟶ b),(output keep).mapName e = (output true).mapName e) ∧
    (∀ a b (e : a ⟶ b),(output keep).mode e = (output true).mode e) :=
  ⟨rfl,rfl,(fun _ _ _ => rfl),(fun _ _ _ => rfl)⟩
-- [proof->req~clafer-gluing-examples~1]
theorem actual_annotation : glued.predefined (MCS.Gluing.classLabel labels .root) = some () :=
  MCS.Gluing.predefined_label (W := Vocabulary.builtins) compatible (bank true) .root
-- [proof->req~clafer-gluing-examples~1]
theorem actual_repeated_names : glued.className (MCS.Gluing.classLabel labels .left) = "item" ∧
    glued.mapName (label.map (MCS.Gluing.roleArrow roles leftParent)) = "parent" ∧
    glued.mapName (label.map (MCS.Gluing.roleArrow roles rightParent)) = "parent" :=
  ⟨MCS.Gluing.className_label (W := Vocabulary.builtins) compatible (bank true) .left,
    MCS.Gluing.mapName_label (W := Vocabulary.builtins) compatible (bank true) (MCS.Gluing.roleArrow roles leftParent),
    MCS.Gluing.mapName_label (W := Vocabulary.builtins) compatible (bank true) (MCS.Gluing.roleArrow roles rightParent)⟩

namespace Conflict

def classLabels : MCS.Labels (V := Owner) family :=
  { labels with className := fun v => match v with | .root => "Sing" | .left => "left" | .right => "right" }
def mapLabels : MCS.Labels (V := Owner) family :=
  { labels with mapName := fun m => match m with
      | .ordinary .left ⟨.head,_⟩ => "first"
      | .ordinary .right ⟨.head,_⟩ => "second"
      | _ => "parent" }
def optional : Owner → Option registry.Id | .left => some () | _ => none
def distinct : Owner → Option Bool | .root => none | .left => some false | .right => some true
def distinctRegistry : Registry := ⟨Bool,fun _ => "item",fun b => if b then .primitive else .singleton⟩
-- [proof->req~clafer-gluing-examples~1]
theorem class_name_rejected : ¬MCS.Gluing.Compatible roles classLabels (R := registry) (fun _ => none) := by
  intro h
  exact (by decide : "left" ≠ "right") (h.class_name .left .right rfl)
-- [proof->req~clafer-gluing-examples~1]
theorem map_name_rejected : ¬MCS.Gluing.Compatible roles mapLabels (R := registry) (fun _ => none) := by
  intro h
  exact (by decide : "first" ≠ "second") (h.map_name leftHead rightHead rfl)
-- [proof->req~clafer-gluing-examples~1]
theorem optional_rejected : ¬MCS.Gluing.Compatible roles labels optional := by
  intro h;have contradiction := h.predefined .left .right rfl;cases contradiction
-- [proof->req~clafer-gluing-examples~1]
theorem identity_rejected : ¬MCS.Gluing.Compatible roles labels (R := distinctRegistry) distinct := by
  intro h;have contradiction := h.predefined .left .right rfl;cases contradiction
-- [proof->req~clafer-gluing-examples~1]
theorem same_display_distinct_kinds : distinctRegistry.name false = distinctRegistry.name true ∧
    distinctRegistry.kind false ≠ distinctRegistry.kind true := ⟨rfl,by decide⟩

def modeLabels : MCS.Labels (V := BendMCSLabelsExamples.Owner) BendMCSLabelsExamples.family where
  ClassRef := Unit
  MapRef := Unit
  classReferent _ := ()
  mapReferent _ := ()
  className _ := "item"
  mapName _ := "map"
def bagTarget : BendMCSLabelsExamples.family.MapId := .ordinary .bagOwner ⟨.target,by decide⟩
-- [proof->req~clafer-gluing-examples~1]
theorem mode_incidence : MCS.Gluing.Incidence BendMCSLabelsExamples.roles modeLabels :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
-- [proof->req~clafer-gluing-examples~1]
theorem mode_rejected : ¬MCS.Gluing.Compatible BendMCSLabelsExamples.roles modeLabels
    (R := registry) (fun _ => none) := by
  intro h;have contradiction := h.mode BendMCSLabelsExamples.basicParent bagTarget rfl;cases contradiction
end Conflict

namespace Rich
open BendMCSLabelsExamples

def policyFormula (mode : MapMode) (m : BendMCSLabelsExamples.family.MapId) :
    Formula Predicates.signature BendMCSLabelsExamples.roles.graph := match mode with
  | .ordinary => setValuedFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles m)
  | .inclusion => inclusionFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles m)
  | .bag => totalFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles m)
def policyBank : MCS.Formulas BendMCSLabelsExamples.roles Predicates.signature where
  Id := BendMCSLabelsExamples.family.MapId
  owner := MCS.Family.MapId.owner
  formula m := policyFormula m.mode m
def policyArgument (mode : MapMode) (m : BendMCSLabelsExamples.family.MapId) :
    Metamodel.ArrowData (Predicates.signature.arity (policyFormula mode m).symbol) := by
  cases mode <;> exact ⟨.source,.target,.arrow⟩
-- [proof->req~clafer-gluing-examples~1]
theorem policy_argument_id (mode : MapMode) (m : BendMCSLabelsExamples.family.MapId)
    (a : Metamodel.ArrowData (Predicates.signature.arity (policyFormula mode m).symbol)) :
    ((policyFormula mode m).binding.map a.2.2).val = m := by
  cases mode <;> rcases a with ⟨a,b,e⟩ <;> cases e <;> rfl
-- [proof->req~clafer-gluing-examples~1]
theorem policy_valid : policyBank.WellFormed where
  total_args m := ⟨policyArgument m.mode m⟩
  literal_key i j _ bag := by
    obtain ⟨e,h⟩ := (MCS.Formulas.sameBag_iff_map_roles _ i j).mp bag
    exact (policy_argument_id i.mode i (policyArgument i.mode i)).symm.trans
      ((h (policyArgument i.mode i)).symm.trans (policy_argument_id j.mode j (e (policyArgument i.mode i))))
-- [proof->req~clafer-gluing-examples~1]
theorem defaults : MCS.Gluing.Defaults (W := Vocabulary.builtins) BendMCSLabelsExamples.roles policyBank where
  inclusion m hm := by
    refine ⟨m,?_⟩
    change policyFormula m.mode m = inclusionFormula _
    rw [hm];rfl
  ordinary m hm := by
    refine ⟨m,?_⟩
    change policyFormula m.mode m = setValuedFormula _
    rw [hm];rfl
-- [proof->req~clafer-gluing-examples~1]
theorem inclusion_declared : inclusionFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles inclusionHead) ∈ policyBank.diagram.declarations := ⟨inclusionHead,rfl⟩
-- [proof->req~clafer-gluing-examples~1]
theorem bag_total : totalFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles Conflict.bagTarget) ∈ policyBank.diagram.declarations := ⟨Conflict.bagTarget,rfl⟩
-- [proof->req~clafer-gluing-examples~1]
theorem bag_no_setValued : setValuedFormula (MCS.Gluing.roleArrow BendMCSLabelsExamples.roles Conflict.bagTarget) ∉ policyBank.diagram.declarations := by
  rintro ⟨m,hm⟩
  change policyFormula m.mode m = setValuedFormula _ at hm
  cases hmode : m.mode
  case ordinary =>
    rw [hmode] at hm
    have same := congrArg (fun b : Predicates.Arity.unary ⥤q BendMCSLabelsExamples.roles.graph =>
      (b.map Predicates.Arity.UnaryEdge.arrow).val) (fixed_binding hm)
    change m = Conflict.bagTarget at same
    subst m;cases hmode
  case bag => rw [hmode] at hm;cases congrArg Formula.symbol hm
  case inclusion => rw [hmode] at hm;cases congrArg Formula.symbol hm
end Rich

/-- Executable inventory covers exactly the four original map/formula identities. -/
def formulas : List family.MapId := [leftHead,rightHead,leftParent,rightParent]
def usedMaps : List MapRef := [.head,.leftParent,.rightParent]
-- [proof->req~clafer-gluing-examples~1]
theorem formulas_complete (m : family.MapId) : m ∈ formulas := by
  rcases maps_cases m with rfl | rfl | rfl | rfl <;> simp [formulas]
-- [proof->req~clafer-gluing-examples~1]
theorem used_complete (m : MapRef) : m ∈ usedMaps := by cases m <;> simp [usedMaps]

def accepted {P : Prop} (_ : P) : Nat := 1
def rejected {P : Prop} (_ : ¬P) : Nat := 0
def modeCode : MapMode → Nat | .ordinary => 0 | .inclusion => 1 | .bag => 2
def defaultCode : Predicates.Symbol → Nat | .setValued => 1 | _ => 0
-- [proof->req~clafer-gluing-examples~1]
theorem candidate_observes_actual_translation (keep : Bool) :
    defaultCode ((bank keep).formula rightParent).symbol =
      defaultCode (((bank keep).formula rightParent).translate label).symbol := rfl
-- [itest->req~clafer-gluing-examples~1]
def observations (keep : Bool) : List Nat :=
  [accepted output_valid,accepted (source_valid false),formulas.length,usedMaps.length,
   rejected mutation_rejected,rejected Conflict.class_name_rejected,rejected Conflict.map_name_rejected,
   rejected Conflict.optional_rejected,rejected Conflict.identity_rejected,rejected Conflict.mode_rejected,
   accepted Rich.inclusion_declared,accepted Rich.bag_no_setValued,
   modeCode Conflict.bagTarget.mode,defaultCode ((bank keep).formula rightParent).symbol]
-- [proof->req~clafer-gluing-examples~1]
theorem original_observations : observations true = [1,1,4,3,0,0,0,0,0,0,1,1,2,1] := rfl
-- [proof->req~clafer-gluing-examples~1]
theorem mutated_observations : observations false = [1,1,4,3,0,0,0,0,0,0,1,1,2,0] := rfl
end Clafer.BendMCSDescentExamples
