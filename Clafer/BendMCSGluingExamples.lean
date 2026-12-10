module
public import Clafer.MCS.Gluing.Examples

/-! Independent ordinary gluing witnesses (SoSyM §6.2.5). The source bank
retains two distinct occurrences and an isolated vertex in every formula. -/
@[expose] public section
namespace Clafer.BendMCSGluingExamples
open CategoryTheory DPGraph FormalCD
open MCS.Gluing.Examples

inductive MapRef where | head | leftParent | rightParent deriving DecidableEq

def referent : family.MapId → MapRef
  | .ordinary _ ⟨.head,_⟩ => .head
  | .ordinary .right ⟨.parent,_⟩ => .rightParent
  | _ => .leftParent

def labels : MCS.Labels (V := Owner) family where
  ClassRef := Bool
  MapRef := MapRef
  classReferent | .root => false | _ => true
  mapReferent := referent
  className := family.name
  mapName | .ordinary _ ⟨.head,_⟩ => "item" | _ => "parent"

-- [proof->req~clafer-gluing-examples~1]
theorem incidence : MCS.Gluing.Incidence roles labels where
  source m n same := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> cases same <;> rfl
  target m n same := by
    rcases maps_cases m with rfl | rfl | rfl | rfl <;>
      rcases maps_cases n with rfl | rfl | rfl | rfl <;> cases same <;> rfl
-- [proof->req~clafer-gluing-examples~1]
theorem naming : labels.WellFormed roles where
  head_name := MCS.Gluing.Examples.labels_valid.head_name
  ordinary_name := MCS.Gluing.Examples.labels_valid.ordinary_name
  inclusion_name := MCS.Gluing.Examples.labels_valid.inclusion_name
  sing_iff := MCS.Gluing.Examples.labels_valid.sing_iff
  primitive_iff := MCS.Gluing.Examples.labels_valid.primitive_iff

inductive Node where | source | target | isolated deriving DecidableEq
def arity : Quiv := @Quiv.of Node ⟨fun a b => {_e : Bool // a = .source ∧ b = .target}⟩
def signature : Signature := ⟨Unit,fun _ => arity⟩
def binding (m : family.MapId) : arity ⥤q roles.graph where
  obj n := match n with | .source => roles.source m | .target => roles.target m | .isolated => m.owner
  map e := by
    rcases e with ⟨flag,hs,ht⟩
    cases hs;cases ht
    exact MCS.Gluing.roleArrow roles m
abbrev bank : MCS.Formulas roles signature where
  Id := family.MapId
  owner := MCS.Family.MapId.owner
  formula m := ⟨(),binding m⟩
def occurrence (flag : Bool) : Metamodel.ArrowData arity := ⟨.source,.target,flag,rfl,rfl⟩
def occurrences : Bool ≃ Metamodel.ArrowData arity where
  toFun := occurrence
  invFun x := x.2.2.val
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a,b,flag,hs,ht⟩;cases hs;cases ht;rfl
-- [proof->req~clafer-gluing-examples~1]
theorem argument_identity (m : family.MapId) (a : bank.Arg m) : (bank.argument m a).2.2.val = m := by
  rcases a with ⟨a,b,flag,hs,ht⟩;cases hs;cases ht;rfl
-- [proof->req~clafer-gluing-examples~1]
theorem repeated (m : family.MapId) : occurrence false ≠ occurrence true ∧
    bank.argument m (occurrence false) = bank.argument m (occurrence true) :=
  ⟨fun same => Bool.false_ne_true (occurrences.injective same),rfl⟩
-- [proof->req~clafer-gluing-examples~1]
theorem bank_valid : bank.WellFormed where
  total_args _ := ⟨occurrence false⟩
  literal_key i j _ bag := by
    obtain ⟨e,h⟩ := (MCS.Formulas.sameBag_iff_map_roles _ i j).mp bag
    exact (argument_identity i (occurrence false)).symm.trans
      ((h (occurrence false)).symm.trans (argument_identity j (e (occurrence false))))
-- [proof->req~clafer-gluing-examples~1]
theorem source_valid : MCS.Valid labels bank := ⟨family_valid,family.canonical_cojoining,naming,bank_valid⟩
def sourceModel : MCS.Model Owner Owner signature := ⟨family,roles,labels,bank,source_valid⟩

/-- The altered map is an admitted map into the *fixed original* used graph;
it is not claimed to present the exact image of the altered referent function. -/
def chosen (preserve : Bool) : family.MapId → family.MapId
  | .ordinary .right ⟨.parent,_⟩ => if preserve then rightParent else leftParent
  | m => m
-- [proof->req~clafer-gluing-examples~1]
theorem chosen_source (preserve : Bool) (m : family.MapId) :
    labels.classReferent (roles.source (chosen preserve m)) = labels.classReferent (roles.source m) := by
  rcases maps_cases m with rfl | rfl | rfl | rfl <;> cases preserve <;> rfl
-- [proof->req~clafer-gluing-examples~1]
theorem chosen_target (preserve : Bool) (m : family.MapId) :
    labels.classReferent (roles.target (chosen preserve m)) = labels.classReferent (roles.target m) := by
  rcases maps_cases m with rfl | rfl | rfl | rfl <;> cases preserve <;> rfl

def candidate (preserve : Bool) : roles.graph ⥤q MCS.Gluing.graph roles labels where
  obj := MCS.Gluing.classLabel labels
  map m := ⟨MCS.Gluing.mapLabel labels (chosen preserve m.val),
    (MCS.Gluing.source_label incidence _).trans ((Subtype.ext (chosen_source preserve m.val)).trans (congrArg (MCS.Gluing.classLabel labels) m.property.1)),
    (MCS.Gluing.target_label incidence _).trans ((Subtype.ext (chosen_target preserve m.val)).trans (congrArg (MCS.Gluing.classLabel labels) m.property.2))⟩
-- [proof->req~clafer-gluing-examples~1]
theorem candidate_original : candidate true = MCS.Gluing.label roles labels incidence := by
  apply Prefunctor.ext' (F := candidate true) (G := MCS.Gluing.label roles labels incidence) (fun _ => rfl)
  rintro a b ⟨m,hs,ht⟩
  apply Subtype.ext
  rcases maps_cases m with rfl | rfl | rfl | rfl <;> rfl

noncomputable def translated (preserve : Bool) (m : family.MapId) : Formula signature (MCS.Gluing.graph roles labels) := (bank.formula m).translate (candidate preserve)
-- [proof->req~clafer-gluing-examples~1]
theorem isolated_preserved (preserve : Bool) (m : family.MapId) :
    (translated preserve m).binding.obj Node.isolated = MCS.Gluing.classLabel labels m.owner := rfl
-- [proof->req~clafer-gluing-examples~1]
theorem head_collision : translated true leftHead = translated true rightHead := by
  change Formula.mk (σ := signature) () ((binding leftHead).comp (candidate true)) = Formula.mk () ((binding rightHead).comp (candidate true))
  apply congrArg (Formula.mk (σ := signature) ())
  apply Prefunctor.ext' (F := (binding leftHead).comp (candidate true)) (G := (binding rightHead).comp (candidate true)) (fun n => by cases n <;> rfl)
  rintro a b ⟨flag,hs,ht⟩
  cases hs;cases ht
  rfl
-- [proof->req~clafer-gluing-examples~1]
theorem original_heads_distinct : bank.formula leftHead ≠ bank.formula rightHead := by
  intro h
  have q : leftHead = rightHead := bank.formula_injective bank_valid h
  cases q

noncomputable def argumentImage (m : family.MapId) (a : Metamodel.ArrowData arity) :
    Metamodel.ArrowData (MCS.Gluing.graph roles labels) :=
  ⟨(translated true m).binding.obj a.1,(translated true m).binding.obj a.2.1,(translated true m).binding.map a.2.2⟩
/-- A key cannot be inferred for the translated image indexed by original IDs. -/
def TranslatedKey : Prop := ∀ i j : family.MapId,
  (translated true i).symbol = (translated true j).symbol →
  (∃ e : Metamodel.ArrowData arity ≃ Metamodel.ArrowData arity,
    ∀ a, argumentImage j (e a) = argumentImage i a) → i = j
-- [proof->req~clafer-gluing-examples~1]
theorem translated_key_rejected : ¬TranslatedKey := by
  intro h
  have q := h leftHead rightHead rfl ⟨Equiv.refl _,fun a => by unfold argumentImage;rw [head_collision];rfl⟩
  cases q
-- [proof->req~clafer-gluing-examples~1]
theorem parallel_parents :
    labels.mapName leftParent = labels.mapName rightParent ∧
    MCS.Gluing.labeledArrow roles labels incidence leftParent ≠ MCS.Gluing.labeledArrow roles labels incidence rightParent := by
  refine ⟨rfl,fun h => ?_⟩
  have q := (MCS.Gluing.labeledArrow_eq_iff _ _ _ _ _).mp h
  cases q

def badLabels : MCS.Labels (V := Owner) family := { labels with mapReferent := fun _ => MapRef.head }
-- [proof->req~clafer-gluing-examples~1]
theorem source_conflict : ¬MCS.Gluing.Incidence roles badLabels := by
  intro h;have q := h.source leftHead leftParent rfl;cases q
-- [proof->req~clafer-gluing-examples~1]
theorem target_conflict : ¬MCS.Gluing.Incidence roles badLabels := by
  intro h;have q := h.target leftHead leftParent rfl;cases q
noncomputable def hom := MCS.Gluing.labelHom roles labels incidence bank
-- [proof->req~clafer-gluing-examples~1]
theorem declaration_image (m : family.MapId) : translated true m ∈ (MCS.Gluing.diagram roles labels incidence bank).declarations := by
  apply (MCS.Gluing.declared_iff roles labels incidence bank _).mpr
  exact ⟨m,congrArg (fun f => (bank.formula m).translate f) candidate_original.symm⟩

def refCode : MapRef → Nat | .head => 0 | .leftParent => 1 | .rightParent => 2
def actualTarget (preserve : Bool) : MapRef :=
  ((candidate preserve).map (MCS.Gluing.roleArrow roles rightParent)).val.val
-- [proof->req~clafer-gluing-examples~1]
theorem candidate_changed : actualTarget false ≠ actualTarget true := by decide
-- [proof->req~clafer-gluing-examples~1]
theorem candidate_identity : actualTarget true = labels.mapReferent rightParent := rfl


-- [proof->req~clafer-gluing-examples~1]
theorem actualTarget_action (preserve : Bool) : actualTarget preserve =
    ((translated preserve rightParent).binding.map (occurrence false).2.2).val.val := rfl

def Reflects (preserve : Bool) : Prop := ∀ m n : family.MapId,
  ((candidate preserve).map (MCS.Gluing.roleArrow roles m)).val =
    ((candidate preserve).map (MCS.Gluing.roleArrow roles n)).val → labels.mapReferent m = labels.mapReferent n
-- [proof->req~clafer-gluing-examples~1]
theorem original_reflects : Reflects true := by
  intro m n h
  rw [candidate_original] at h
  exact congrArg Subtype.val h
-- [proof->req~clafer-gluing-examples~1]
theorem mutation_breaks_identity : ¬Reflects false := by
  intro h
  have bad := h leftParent rightParent rfl
  cases bad

def verified {P : Prop} (_ : P) : Nat := 1
def bit (b : Bool) : Nat := if b then 1 else 0
-- [itest->req~clafer-gluing-examples~1]
def observations (preserve : Bool := true) : List Nat :=
  [verified source_valid,bit (labels.classReferent .left),bit (labels.classReferent .right),
   refCode (labels.mapReferent leftHead),refCode (labels.mapReferent rightHead),
   refCode (labels.mapReferent leftParent),refCode (labels.mapReferent rightParent),
   ([occurrence false,occurrence true] : List (bank.Arg rightHead)).length,
   bit ((candidate true).obj ((binding rightHead).obj Node.isolated)).val,verified head_collision,
   1-verified source_conflict,1-verified target_conflict,verified (declaration_image rightParent),refCode (actualTarget preserve)]
-- [proof->req~clafer-gluing-examples~1]
theorem observations_exact : observations = [1,1,1,0,0,1,2,2,1,1,0,0,1,2] := by decide
-- [proof->req~clafer-gluing-examples~1]
theorem mutation_exact : observations false = [1,1,1,0,0,1,2,2,1,1,0,0,1,1] := by decide
end Clafer.BendMCSGluingExamples
