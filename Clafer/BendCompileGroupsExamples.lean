module

public import Clafer.Compile.GroupExamples
public import Clafer.Compile.GroupOverlapExamples
public import Clafer.Compile.EmptyGroupExamples

/-!
# Group compilation, gluing and semantics witnesses

Independent Lean oracle mirroring `bend/Clafer/compile_groups/`:
the 7-declaration group witness AST (`Sing`, `B : A`, `child -> Target`,
`Target`, `A`, inherited `child -> Target`), augmented `Compile` emission,
forgetfulness recovering `Compile.compile`, glued diagram membership,
abstract non-emission, compiled and glued `xor` / `opt` / `or` / `mux` /
numeric `2..3` verdicts (own, inherited, override, and multiple instances of
one declaration), individual `0..1` child optionality in `xor` boundary cases,
overlapping own + inherited head visibility over `Objects 2` (shared ambient
identity accepted vs distinct ambient objects rejected while individual
optional fibers hold), and the 1-declaration zero-arrow empty-group family.
-/

@[expose] public section

namespace Clafer.BendCompileGroupsExamples
open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics
open Clafer.Compile.GroupExamples

/-! ## Bounds & child-distribution helpers (`Source.bend`, `Candidate.bend`) -/

def range00 : Range := ⟨0, .finite 0⟩
def range23 : Range := ⟨2, .finite 3⟩

theorem validXor : ValidRange ((none : Option GroupCard).getD .xor).range := by decide
theorem validOpt : ValidRange ((some GroupCard.opt).getD .xor).range := by decide
theorem validOr : ValidRange ((some GroupCard.or).getD .xor).range := by decide
theorem validMux : ValidRange ((some GroupCard.mux).getD .xor).range := by decide
theorem valid23 : ValidRange ((some (GroupCard.bounds range23)).getD GroupCard.xor).range := by decide

def which0 : Fin 0 → Fin 3 := @spread 0
def which1Own : Fin 1 → Fin 3 := @spread 1
def which1Inh : Fin 1 → Fin 3 := fun _ => 2
def which2Spread : Fin 2 → Fin 3 := @spread 2
def which2SameDecl : Fin 2 → Fin 3 := fun _ => 0
def which3Spread : Fin 3 → Fin 3 := @spread 3
def which4Spread : Fin 4 → Fin 3 := @spread 4

/-- Individual `0..1` child-head multiplicity at the concrete context object `.inl 1`. -/
def AllChildrenOptional {k : Nat} (s : Configuration (Fin 7) (Objects k)) : Prop :=
  ∀ c : Fin 7, c = 2 ∨ c = 3 ∨ c = 6 →
    InRange optional {x : Objects k // s.contains c (.inl 1) x}

/-! ## Structural emission, gluing, forgetfulness & abstract non-emission -/

theorem emitted_in_complete :
    generatedGroup (GroupExamples.input none validXor) (parentId none validXor) ∈
      (compileAugmented (GroupExamples.input none validXor)).complete.diagram.declarations :=
  GroupExamples.emitted none validXor

theorem glued_emitted_in_diagram :
    (generatedGroup (GroupExamples.input none validXor) (parentId none validXor)).translate
        (groupLabel (GroupExamples.input none validXor)) ∈
      (gluedGroups (GroupExamples.input none validXor)).declarations :=
  GroupExamples.glued_emitted none validXor

theorem forget_recovers_compile :
    (compileAugmented (GroupExamples.input none validXor)).structural =
      compile (GroupExamples.input none validXor) :=
  Compile.forget_augmented (GroupExamples.input none validXor)

theorem abstract_has_no_group :
    ¬ ∃ p : Groups.Id (family (GroupExamples.input none validXor)), p.val = 5 :=
  GroupExamples.abstract_has_no_group none validXor

/-! ## Compiled & glued group bounds on the 7-declaration witness family -/

noncomputable abbrev CompiledSat (g : Option GroupCard) (valid : ValidRange (g.getD .xor).range)
    (k : Nat) (which : Fin k → Fin 3) : Prop :=
  (groupInterpretation (GroupExamples.input g valid) (Objects k)
      (GroupExamples.authored g valid _)).Satisfies
    ((GroupExamples.config which).interpret (GroupExamples.core g valid))
    (generatedGroup (GroupExamples.input g valid) (parentId g valid))

noncomputable abbrev GluedSat (g : Option GroupCard) (valid : ValidRange (g.getD .xor).range)
    (k : Nat) (which : Fin k → Fin 3) : Prop :=
  (groupInterpretation (GroupExamples.input g valid) (Objects k)
      (GroupExamples.authored g valid _)).Satisfies
    (descendGroups (GroupExamples.input g valid) (GroupExamples.config which))
    ((generatedGroup (GroupExamples.input g valid) (parentId g valid)).translate
      (groupLabel (GroupExamples.input g valid)))

theorem xor_1_own_compiled : CompiledSat none validXor 1 which1Own :=
  (GroupExamples.compiled_count none validXor which1Own).mpr (by decide)

theorem xor_1_own_glued : GluedSat none validXor 1 which1Own :=
  (GroupExamples.glued_count none validXor which1Own).mpr (by decide)

theorem xor_1_inh_glued : GluedSat none validXor 1 which1Inh :=
  (GroupExamples.glued_count none validXor which1Inh).mpr (by decide)

theorem xor_0_glued_rejected : ¬ GluedSat none validXor 0 which0 := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem xor_2_glued_rejected : ¬ GluedSat none validXor 2 which2Spread := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem xor_0_all_optional : AllChildrenOptional (GroupExamples.config which0) :=
  GroupExamples.xor_individually_optional ⟨0, by decide⟩

theorem xor_1_all_optional : AllChildrenOptional (GroupExamples.config which1Own) :=
  GroupExamples.xor_individually_optional ⟨1, by decide⟩

theorem xor_2_all_optional : AllChildrenOptional (GroupExamples.config which2Spread) :=
  GroupExamples.xor_individually_optional ⟨2, by decide⟩

theorem override_opt_2_glued : GluedSat (some .opt) validOpt 2 which2Spread :=
  (GroupExamples.glued_count (some .opt) validOpt which2Spread).mpr (by decide)

theorem numeric_2_glued : GluedSat (some (.bounds range23)) valid23 2 which2Spread :=
  (GroupExamples.glued_count (some (.bounds range23)) valid23 which2Spread).mpr (by decide)

theorem numeric_3_glued : GluedSat (some (.bounds range23)) valid23 3 which3Spread :=
  (GroupExamples.glued_count (some (.bounds range23)) valid23 which3Spread).mpr (by decide)

theorem numeric_1_glued_rejected : ¬ GluedSat (some (.bounds range23)) valid23 1 which1Own := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem numeric_4_glued_rejected : ¬ GluedSat (some (.bounds range23)) valid23 4 which4Spread := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem keyword_or_2_glued : GluedSat (some .or) validOr 2 which2Spread :=
  (GroupExamples.glued_count (some .or) validOr which2Spread).mpr (by decide)

theorem keyword_or_0_glued_rejected : ¬ GluedSat (some .or) validOr 0 which0 := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem keyword_mux_0_glued : GluedSat (some .mux) validMux 0 which0 :=
  (GroupExamples.glued_count (some .mux) validMux which0).mpr (by decide)

theorem keyword_mux_1_glued : GluedSat (some .mux) validMux 1 which1Own :=
  (GroupExamples.glued_count (some .mux) validMux which1Own).mpr (by decide)

theorem keyword_mux_2_glued_rejected : ¬ GluedSat (some .mux) validMux 2 which2Spread := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

theorem keyword_opt_0_glued : GluedSat (some .opt) validOpt 0 which0 :=
  (GroupExamples.glued_count (some .opt) validOpt which0).mpr (by decide)

theorem one_decl_two_objects_2_3_glued :
    GluedSat (some (.bounds range23)) valid23 2 which2SameDecl :=
  (GroupExamples.glued_count (some (.bounds range23)) valid23 which2SameDecl).mpr (by decide)

theorem one_decl_two_objects_xor_rejected :
    ¬ GluedSat none validXor 2 which2SameDecl := by
  unfold GluedSat
  rw [GroupExamples.glued_count]
  decide

/-! ## Parametric overlap configuration over `Objects 2` (`Candidate.bend`) -/

def overlapInhObj (shareIdentity : Bool) : Objects 2 :=
  if shareIdentity then .inr 0 else .inr 1

/-- Own `child` (`2`) holds `.inr 0` while inherited `child` (`6`) holds either
the same ambient object `.inr 0` (`shareIdentity = true`) or the distinct
ambient object `.inr 1` (`shareIdentity = false`). Both dereference `.inl 2`. -/
def overlapConfig (shareIdentity : Bool) : Configuration (Fin 7) (Objects 2) where
  root := .inl 0
  head
    | ⟨0, _⟩ => {.inl 0}
    | ⟨1, _⟩ => {.inl 1}
    | ⟨2, _⟩ => {.inr 0}
    | ⟨3, _⟩ => ∅
    | ⟨4, _⟩ => {.inl 2}
    | ⟨5, _⟩ => {.inl 1}
    | ⟨6, _⟩ => {overlapInhObj shareIdentity}
  contains
    | ⟨0, _⟩, _, _ => False
    | ⟨1, _⟩, p, x => p = .inl 0 ∧ x = .inl 1
    | ⟨2, _⟩, p, x => p = .inl 1 ∧ x = .inr 0
    | ⟨3, _⟩, _, _ => False
    | ⟨4, _⟩, p, x => p = .inl 0 ∧ x = .inl 2
    | ⟨5, _⟩, _, _ => False
    | ⟨6, _⟩, p, x => p = .inl 1 ∧ x = overlapInhObj shareIdentity
  deref
    | ⟨2, _⟩, x, t => x = .inr 0 ∧ t = .inl 2
    | ⟨6, _⟩, x, t => x = overlapInhObj shareIdentity ∧ t = .inl 2
    | _, _, _ => False

instance overlapContainsDecidable (share : Bool) (d : Fin 7) (p x : Objects 2) :
    Decidable ((overlapConfig share).contains d p x) := by
  rcases d with ⟨n, hn⟩
  match n with
  | 0 => exact isFalse (by simp [overlapConfig])
  | 1 => dsimp [overlapConfig]; infer_instance
  | 2 => dsimp [overlapConfig]; infer_instance
  | 3 => exact isFalse (by simp [overlapConfig])
  | 4 => dsimp [overlapConfig]; infer_instance
  | 5 => exact isFalse (by simp [overlapConfig])
  | 6 => dsimp [overlapConfig]; infer_instance

theorem overlapConfig_typed (share : Bool) :
    (overlapConfig share).Typed (GroupExamples.core none validXor) := by
  constructor
  · intro d p x h
    fin_cases d <;> simp [overlapConfig] at h
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 0, rfl, by simp [overlapConfig]⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 1, rfl, by simp [overlapConfig]⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 0, rfl, by simp [overlapConfig]⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 5, rfl, by simp [overlapConfig]⟩
  · intro d x t h
    fin_cases d <;> simp [overlapConfig] at h
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 4, rfl, by simp [overlapConfig]⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp [overlapConfig], 4, rfl, by simp [overlapConfig]⟩

theorem overlap_two_head_paths_one_object :
    (overlapConfig true).contains 2 (.inl 1) (.inr 0) ∧
    (overlapConfig true).contains 6 (.inl 1) (.inr 0) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem overlap_distinct_paths_shared_target :
    (overlapConfig false).contains 2 (.inl 1) (.inr 0) ∧
    (overlapConfig false).contains 6 (.inl 1) (.inr 1) ∧
    (overlapConfig false).deref 2 (.inr 0) (.inl 2) ∧
    (overlapConfig false).deref 6 (.inr 1) (.inl 2) ∧
    (Sum.inr (0 : Fin 2) : Objects 2) ≠ .inr 1 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by decide⟩

-- [itest->req~clafer-compile-groups~1]
theorem overlap_optional_fibers_hold (share : Bool) :
    AllChildrenOptional (overlapConfig share) := by
  intro c hc
  cases share
  all_goals rcases hc with rfl | rfl | rfl
  all_goals
    rw [DPGraph.Predicates.inRange_card]
    decide

private theorem overlap_true_child_objects (y : Objects 2) :
    Groups.ChildObjects (GroupExamples.core none validXor).family
      (overlapConfig true) 1 (.inl 1) y ↔ y = .inr 0 := by
  simp only [Groups.ChildObjects, GroupExamples.ancestor_iff]
  constructor
  · rintro ⟨a, ha, c, hc, h⟩
    fin_cases c <;> simp [overlapConfig, overlapInhObj] at h
    · exact h
    · exact h
  · rintro rfl
    exact ⟨1, Or.inl rfl, 2, rfl, ⟨rfl, rfl⟩⟩

private theorem overlap_false_child_objects (y : Objects 2) :
    Groups.ChildObjects (GroupExamples.core none validXor).family
      (overlapConfig false) 1 (.inl 1) y ↔ y = .inr 0 ∨ y = .inr 1 := by
  simp only [Groups.ChildObjects, GroupExamples.ancestor_iff]
  constructor
  · rintro ⟨a, ha, c, hc, h⟩
    fin_cases c <;> simp [overlapConfig, overlapInhObj] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, 2, rfl, ⟨rfl, rfl⟩⟩
    · exact ⟨5, Or.inr ⟨trivial, rfl⟩, 6, rfl, ⟨rfl, rfl⟩⟩

private def overlapTrueEquiv :
    {y : Objects 2 // Groups.ChildObjects (GroupExamples.core none validXor).family
      (overlapConfig true) 1 (.inl 1) y} ≃ Fin 1 where
  toFun _ := ⟨0, by decide⟩
  invFun _ := ⟨.inr 0, (overlap_true_child_objects (.inr 0)).mpr rfl⟩
  left_inv y := Subtype.ext ((overlap_true_child_objects y.val).mp y.property).symm
  right_inv i := Fin.ext (by omega)

private def overlapFalseEquiv :
    {y : Objects 2 // Groups.ChildObjects (GroupExamples.core none validXor).family
      (overlapConfig false) 1 (.inl 1) y} ≃ Fin 2 where
  toFun y :=
    match hy : y.val with
    | .inl _ => False.elim (by
        have h := (overlap_false_child_objects y.val).mp y.property
        simp [hy] at h)
    | .inr j => j
  invFun j := ⟨.inr j, (overlap_false_child_objects (.inr j)).mpr (by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl)⟩
  left_inv y := by
    rcases y with ⟨val, prop⟩
    have h := (overlap_false_child_objects val).mp prop
    rcases h with rfl | rfl <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem overlap_true_holds :
    Groups.Holds (GroupExamples.core none validXor).family (overlapConfig true) 1 := by
  intro x
  have hx : x.val = .inl 1 := by simpa [overlapConfig] using x.property
  change InRange one _
  rw [hx, inRange_iff one overlapTrueEquiv, inRange_card]
  decide

theorem overlap_false_holds_rejected :
    ¬ Groups.Holds (GroupExamples.core none validXor).family (overlapConfig false) 1 := by
  intro h
  have h1 := h ⟨.inl 1, by simp [overlapConfig]⟩
  change InRange one _ at h1
  rw [inRange_iff one overlapFalseEquiv, inRange_card] at h1
  simp [CountInRange, one] at h1

noncomputable abbrev OverlapCompiledSat (share : Bool) : Prop :=
  (groupInterpretation (GroupExamples.input none validXor) (Objects 2)
      (GroupExamples.authored none validXor _)).Satisfies
    ((overlapConfig share).interpret (GroupExamples.core none validXor))
    (generatedGroup (GroupExamples.input none validXor) (parentId none validXor))

noncomputable abbrev OverlapGluedSat (share : Bool) : Prop :=
  (groupInterpretation (GroupExamples.input none validXor) (Objects 2)
      (GroupExamples.authored none validXor _)).Satisfies
    (descendGroups (GroupExamples.input none validXor) (overlapConfig share))
    ((generatedGroup (GroupExamples.input none validXor) (parentId none validXor)).translate
      (groupLabel (GroupExamples.input none validXor)))

-- [itest->req~clafer-compile-groups~1]
theorem overlap_true_compiled : OverlapCompiledSat true :=
  (generated_group_iff _ _ _ (overlapConfig_typed true) _).mpr overlap_true_holds

-- [itest->req~clafer-compile-groups~1]
theorem overlap_true_glued : OverlapGluedSat true :=
  (descended_group_iff _ _ _ (overlapConfig_typed true) _).mpr overlap_true_holds

-- [itest->req~clafer-compile-groups~1]
theorem overlap_false_glued_rejected : ¬ OverlapGluedSat false := by
  intro h
  exact overlap_false_holds_rejected
    ((descended_group_iff _ _ _ (overlapConfig_typed false) _).mp h)

theorem overlap_selected_iff (share : Bool) : OverlapGluedSat share ↔ share = true := by
  cases share
  · exact ⟨fun h => (overlap_false_glued_rejected h).elim, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => overlap_true_glued⟩

/-- Cross-check against the canonical 1-object overlap witness. -/
theorem canonical_overlap_correspondence :
    (groupInterpretation (GroupExamples.input none validXor) (Objects 1)
        (GroupExamples.authored none validXor _)).Satisfies
      (GroupOverlapExamples.overlap.interpret (GroupExamples.core none validXor))
      (generatedGroup (GroupExamples.input none validXor) (parentId none validXor)) ∧
    (groupInterpretation (GroupExamples.input none validXor) (Objects 1)
        (GroupExamples.authored none validXor _)).Satisfies
      (descendGroups (GroupExamples.input none validXor) GroupOverlapExamples.overlap)
      ((generatedGroup (GroupExamples.input none validXor) (parentId none validXor)).translate
        (groupLabel (GroupExamples.input none validXor))) :=
  ⟨GroupOverlapExamples.compiled_overlap_xor, GroupOverlapExamples.glued_overlap_xor⟩

/-! ## Zero-arrow empty-group witnesses (`EmptyGroupExamples`) -/

theorem empty_context_xor_glued : EmptyGroupExamples.Accepted .xor (by decide) false :=
  EmptyGroupExamples.empty_context_positive

theorem inhabited_context_xor_glued_rejected :
    ¬ EmptyGroupExamples.Accepted .xor (by decide) true :=
  EmptyGroupExamples.inhabited_context_positive_rejected

theorem inhabited_context_opt_glued : EmptyGroupExamples.Accepted .opt (by decide) true :=
  EmptyGroupExamples.inhabited_zero_bounds.1

theorem inhabited_context_mux_glued : EmptyGroupExamples.Accepted .mux (by decide) true :=
  EmptyGroupExamples.inhabited_zero_bounds.2.1

theorem inhabited_context_zero_glued :
    EmptyGroupExamples.Accepted (.bounds range00) (by decide) true :=
  EmptyGroupExamples.inhabited_zero_bounds.2.2

/-! ## Executable 35-element comparison vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

def preserveSharedIdentity : Bool := true

-- [itest->req~clafer-compile-groups~1]
def observations : List Nat :=
  [accept emitted_in_complete,
   accept glued_emitted_in_diagram,
   accept forget_recovers_compile,
   reject abstract_has_no_group,
   accept xor_1_own_compiled,
   accept xor_1_own_glued,
   accept xor_1_inh_glued,
   reject xor_0_glued_rejected,
   reject xor_2_glued_rejected,
   accept xor_0_all_optional,
   accept xor_1_all_optional,
   accept xor_2_all_optional,
   accept override_opt_2_glued,
   accept numeric_2_glued,
   accept numeric_3_glued,
   reject numeric_1_glued_rejected,
   reject numeric_4_glued_rejected,
   accept keyword_or_2_glued,
   reject keyword_or_0_glued_rejected,
   accept keyword_mux_0_glued,
   accept keyword_mux_1_glued,
   reject keyword_mux_2_glued_rejected,
   accept keyword_opt_0_glued,
   accept one_decl_two_objects_2_3_glued,
   reject one_decl_two_objects_xor_rejected,
   accept overlap_true_compiled,
   accept overlap_true_glued,
   reject overlap_false_glued_rejected,
   accept empty_context_xor_glued,
   reject inhabited_context_xor_glued_rejected,
   accept inhabited_context_opt_glued,
   accept inhabited_context_mux_glued,
   accept inhabited_context_zero_glued,
   accept (overlap_optional_fibers_hold preserveSharedIdentity),
   if preserveSharedIdentity then 1 else 0]

theorem observations_exact :
    observations =
      [1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0,
       1, 1, 0, 1, 0, 1, 1, 1, 1, 1] := rfl

end Clafer.BendCompileGroupsExamples
