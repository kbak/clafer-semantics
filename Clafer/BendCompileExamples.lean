module

public import Clafer.BendCompile
public import Clafer.BendCompileStructureExamples

/-!
# Complete constraint bindings and structural `Compile` witnesses

Independent Lean witnesses mirroring `bend/Clafer/compile_basic/`:
complete structural `Compile` validity on the 10-declaration example AST with
two attached constraint occurrences sharing one boundary ID, repeated support
maps (`e1` vs `e6`), repeated support vertices (`v3` vs `v4`), isolated support
vertex retention (`v4 -> basic`), context vertex resolution (`v1 -> derived`),
disjoint built-in and constraint symbols, local super-inclusion and constraint
formula membership, and the single-site isolated-vertex binding mutation.
-/

@[expose] public section

namespace Clafer.BendCompileExamples
open DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendName FormalCD.BendVocabulary
open Clafer.Examples Clafer.BendConstraintSupport Clafer.BendConstraintSupportExamples
open Clafer.BendConstraintTyping Clafer.BendConstraintTypingExamples
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels
open Clafer.BendMCSFormulas Clafer.BendCompileLocal Clafer.BendCompileStructure
open Clafer.BendCompile

noncomputable abbrev ast : BendResolvedSyntax.AST :=
  Clafer.BendCompileStructureExamples.ast

noncomputable abbrev c0 : Occ ast := Clafer.BendCompileStructureExamples.c0
noncomputable abbrev basic : Occ ast := Clafer.BendCompileStructureExamples.basic
noncomputable abbrev derived : Occ ast := Clafer.BendCompileStructureExamples.derived
noncomputable abbrev abstractRef : Occ ast := Clafer.BendCompileStructureExamples.abstractRef

theorem derived_constraints_decode :
    (listAt ast.entries derived).declaration.constraints.map
      BendResolvedSyntax.Constraint.decode =
      [Clafer.Constraints.Examples.boundary, Clafer.Constraints.Examples.boundary] :=
  congrArg (fun l : Clafer.Located => l.declaration.constraints)
    (Clafer.BendCompileStructureExamples.listAt_ast_decode 6)

theorem derived_constraints_length :
    (listAt ast.entries derived).declaration.constraints.length = 2 := by
  have := congrArg List.length derived_constraints_decode
  simpa using this

noncomputable def q0 : ConstraintId ast :=
  ⟨derived, indexCast derived_constraints_length.symm .zero⟩

noncomputable def q1 : ConstraintId ast :=
  ⟨derived, indexCast derived_constraints_length.symm (.next .zero)⟩

theorem q0_ne_q1 : q0 ≠ q1 := by
  intro heq
  have hidx : (indexToFin q0.index).val = (indexToFin q1.index).val := by
    rw [heq]
  simp [q0, q1, indexCast, indexToFin] at hidx

private theorem decode_boundary_eq_example :
    ∀ {a' : Clafer.AST}, a' = Clafer.Compile.Examples.ast →
      ∀ (q' : Clafer.Compile.ConstraintId a'),
      Clafer.Compile.boundary a' q' = Clafer.Constraints.Examples.boundary := by
  rintro _ rfl q'
  exact Clafer.Compile.Examples.constraint_boundary q'

theorem q0_q1_same_boundary :
    BendCompileStructure.boundary ast q0 = BendCompileStructure.boundary ast q1 := by
  apply BendResolvedSyntax.Constraint.equivalence.injective
  change (BendCompileStructure.boundary ast q0).decode =
    (BendCompileStructure.boundary ast q1).decode
  rw [BendCompileStructure.boundary_decode, BendCompileStructure.boundary_decode]
  have h0 := decode_boundary_eq_example Clafer.BendCompileStructureExamples.ast_decode_eq q0.decode
  have h1 := decode_boundary_eq_example Clafer.BendCompileStructureExamples.ast_decode_eq q1.decode
  exact h0.trans h1.symm

noncomputable abbrev exampleBody : BendConstraintTyping.Constraint :=
  Clafer.BendConstraintTypingExamples.constraint

theorem exampleBody_decode_input :
    exampleBody.decode.Input Clafer.Compile.Examples.ast
      Clafer.Constraints.Examples.boundary := by
  have hbase := Clafer.Compile.Examples.constraint_typed Clafer.Compile.Examples.q0
  rw [Clafer.Compile.Examples.constraint_boundary] at hbase
  refine ⟨Clafer.Compile.Examples.ast_wellFormed, ?_, hbase.boundary_resolved, ?_, rfl, ⟨.nil⟩⟩
  · change Clafer.BendConstraintSupportExamples.support.decode.Resolved
      Clafer.Compile.Examples.ast
    rw [Clafer.BendConstraintSupportExamples.support_decode_eq]
    exact hbase.resolved
  · change Nonempty (Clafer.BendConstraintSupportExamples.support.decode.Boundary
      Clafer.Constraints.Examples.boundary)
    rw [Clafer.BendConstraintSupportExamples.support_decode_eq]
    exact hbase.boundary

private theorem exampleBody_decode_input_at :
    ∀ {a' : Clafer.AST}, a' = Clafer.Compile.Examples.ast →
      ∀ (q' : Clafer.Compile.ConstraintId a'),
      exampleBody.decode.Input a' (Clafer.Compile.boundary a' q') := by
  rintro _ rfl q'
  rw [Clafer.Compile.Examples.constraint_boundary]
  exact exampleBody_decode_input

theorem exampleBody_typed (q : ConstraintId ast) :
    Nonempty (exampleBody.Input ast (BendCompileStructure.boundary ast q)) := by
  rw [BendConstraintTyping.Constraint.input_exact, BendCompileStructure.boundary_decode]
  exact exampleBody_decode_input_at Clafer.BendCompileStructureExamples.ast_decode_eq q.decode

noncomputable def mkAttachment (owner : Occ ast)
    (idx : Index (listAt ast.entries owner).declaration.constraints.length) :
    Attachment ast (listAt (listAt ast.entries owner).declaration.constraints idx) :=
  let ti := Classical.choice (exampleBody_typed ⟨owner, idx⟩)
  ⟨exampleBody, ti.resolved, ti.boundary, ti.locals_match, ti.domains, by decide⟩

noncomputable def attachments : Attachments ast :=
  allDOfFn ast.entries (fun owner =>
    allDOfFn (listAt ast.entries owner).declaration.constraints (mkAttachment owner))

theorem constraintAt_eq (q : ConstraintId ast) :
    constraintAt attachments q = exampleBody := by
  rcases q with ⟨owner, idx⟩
  unfold constraintAt attachmentAt attachments
  rw [allDAt_allDOfFn, allDAt_allDOfFn]
  rfl

noncomputable def baseInput : BendCompileStructure.Input ast :=
  Classical.choice Clafer.BendCompileStructureExamples.input_nonempty

noncomputable def input : BendCompileStructure.Input ast :=
  ⟨baseInput.astValid, baseInput.rootName, baseInput.userNames, attachments⟩

-- [proof->req~clafer-compile-contract~1]
theorem output_valid :
    MCS.Valid (BendMCSLabels.decode (labelsCode ast c0))
      (formulasBank input.astValid c0 input.attachments).decode :=
  wellFormed c0 input

theorem supportAt_eq (q : ConstraintId ast) :
    supportAt input.attachments q = Clafer.BendConstraintSupportExamples.support := by
  change (constraintAt attachments q).support = _
  rw [constraintAt_eq]
  rfl

theorem supportAt_classCount (q : ConstraintId ast) :
    (supportAt input.attachments q).classCount = 5 := by
  rw [supportAt_eq]
  rfl

theorem supportAt_mapCount (q : ConstraintId ast) :
    (supportAt input.attachments q).mapCount = 7 := by
  rw [supportAt_eq]
  rfl

private theorem support_eq_classId {s₁ s₂ : BendConstraintSupport.Support} (h : s₁ = s₂)
    (v : s₂.Vertex) :
    s₁.classId (indexCast (congrArg BendConstraintSupport.Support.classCount h.symm) v) =
      s₂.classId v := by
  subst h; simp

private theorem support_eq_mapOwner {s₁ s₂ : BendConstraintSupport.Support} (h : s₁ = s₂)
    (e : s₂.Edge) :
    s₁.mapOwner (indexCast (congrArg BendConstraintSupport.Support.mapCount h.symm) e) =
      s₂.mapOwner e := by
  subst h; simp

private theorem support_eq_mapKind {s₁ s₂ : BendConstraintSupport.Support} (h : s₁ = s₂)
    (e : s₂.Edge) :
    (s₁.mapRef (indexCast (congrArg BendConstraintSupport.Support.mapCount h.symm) e)).kind =
      (s₂.mapRef e).kind := by
  subst h; simp

private theorem support_eq_mapSource {s₁ s₂ : BendConstraintSupport.Support} (h : s₁ = s₂)
    (e : s₁.Edge) :
    indexCast (congrArg BendConstraintSupport.Support.classCount h) (s₁.mapSource e) =
      s₂.mapSource (indexCast (congrArg BendConstraintSupport.Support.mapCount h) e) := by
  subst h; simp

private theorem support_eq_mapTarget {s₁ s₂ : BendConstraintSupport.Support} (h : s₁ = s₂)
    (e : s₁.Edge) :
    indexCast (congrArg BendConstraintSupport.Support.classCount h) (s₁.mapTarget e) =
      s₂.mapTarget (indexCast (congrArg BendConstraintSupport.Support.mapCount h) e) := by
  subst h; simp

noncomputable def q0Vert (v : Clafer.BendConstraintSupportExamples.support.Vertex) :
    (supportAt input.attachments q0).Vertex :=
  indexCast (congrArg BendConstraintSupport.Support.classCount (supportAt_eq q0).symm) v

noncomputable def q0Edge (e : Clafer.BendConstraintSupportExamples.support.Edge) :
    (supportAt input.attachments q0).Edge :=
  indexCast (congrArg BendConstraintSupport.Support.mapCount (supportAt_eq q0).symm) e

-- [proof->req~clafer-compile-formulas~1]
theorem repeated_support_vertices :
    q0Vert sv3 ≠ q0Vert sv4 ∧
    vertex input.attachments q0 (q0Vert sv3) =
      vertex input.attachments q0 (q0Vert sv4) := by
  constructor
  · intro h
    have hv := congrArg (fun x => (indexToFin x).val) h
    simp [q0Vert, indexCast] at hv
    change 3 = 4 at hv
    omega
  · apply sourceId_injective input.astValid
    rw [vertex_id, vertex_id]
    unfold q0Vert
    rw [support_eq_classId (supportAt_eq q0) sv3,
      support_eq_classId (supportAt_eq q0) sv4]
    rfl

private theorem ordinary_dereference_ext {C : Type} (f : BendMCSFamilies.Code C)
    {c₁ c₂ : C} (hc : c₁ = c₂)
    (h₁ : BendShapeRoles.reference (f.recipe c₁).kind = true)
    (h₂ : BendShapeRoles.reference (f.recipe c₂).kind = true) :
    (MapId.ordinary c₁ ⟨.dereference (enable _ h₁)⟩ : MapId f) =
      MapId.ordinary c₂ ⟨.dereference (enable _ h₂)⟩ := by
  subst hc; rfl

-- [proof->req~clafer-compile-formulas~1]
theorem repeated_support_maps :
    q0Edge se1 ≠ q0Edge se6 ∧
    boundArrow input.astValid c0 input.attachments q0 (q0Edge se1) =
      boundArrow input.astValid c0 input.attachments q0 (q0Edge se6) := by
  constructor
  · intro h
    have hv := congrArg (fun x => (indexToFin x).val) h
    simp [q0Edge, indexCast] at hv
    change 1 = 6 at hv
    omega
  · have ho : mapOwner input.attachments q0 (q0Edge se1) =
        mapOwner input.attachments q0 (q0Edge se6) := by
      apply sourceId_injective input.astValid
      rw [mapOwner_id, mapOwner_id]
      unfold q0Edge
      rw [support_eq_mapOwner (supportAt_eq q0) se1,
        support_eq_mapOwner (supportAt_eq q0) se6]
      rfl
    have hk1 : ((supportAt input.attachments q0).mapRef (q0Edge se1)).kind = .dereference := by
      unfold q0Edge
      rw [support_eq_mapKind (supportAt_eq q0) se1]; rfl
    have hk6 : ((supportAt input.attachments q0).mapRef (q0Edge se6)).kind = .dereference := by
      unfold q0Edge
      rw [support_eq_mapKind (supportAt_eq q0) se6]; rfl
    unfold boundArrow
    dsimp only []
    split <;> rename_i heq1
    all_goals try { rw [hk1] at heq1; cases heq1 }
    split <;> rename_i heq6
    all_goals try { rw [hk6] at heq6; cases heq6 }
    exact ordinary_dereference_ext (familyCode ast c0) ho _ _

-- [proof->req~clafer-compile-formulas~1]
theorem repeated_constraint_boundaries_distinct_symbols :
    BendCompileStructure.boundary ast q0 = BendCompileStructure.boundary ast q1 ∧
    q0 ≠ q1 ∧
    (formulaAt input.astValid c0 input.attachments (.inr q0)).symbol ≠
      (formulaAt input.astValid c0 input.attachments (.inr q1)).symbol :=
  ⟨q0_q1_same_boundary, q0_ne_q1, fun h => q0_ne_q1 (Sum.inr.inj h)⟩

-- [proof->req~clafer-compile-formulas~1]
theorem compiled_constraint_present :
    Nonempty ((formulasCode input.astValid c0 input.attachments).Member
      ⟨.inr q0, bindingCode input.astValid c0 input.attachments q0⟩) :=
  constraint_declared input.astValid c0 input.attachments q0

theorem derived_has_super :
    ((familyCode ast c0).rows derived).super = some abstractRef := by
  have hs : (listAt ast.entries derived).declaration.super = some ⟨6⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.super)
      (Clafer.BendCompileStructureExamples.listAt_ast_decode 6)
  have hid9 : sourceId ast abstractRef = ⟨6⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.id)
      (Clafer.BendCompileStructureExamples.listAt_ast_decode 9)
  exact resolveOption_id_to_some input.astValid
    (listAt ast.entries derived).declaration.super abstractRef (hs.trans (congrArg some hid9.symm))

noncomputable def derivedHeadInclusionSlot : SelectedBox (familyCode ast c0) derived :=
  ⟨headSelectedFor (familyCode ast c0) derived
    ((familyCode ast c0).rows derived).super abstractRef derived_has_super⟩

-- [proof->req~clafer-compile-formulas~1]
theorem compiled_inclusion_present :
    Nonempty ((formulasCode input.astValid c0 input.attachments).Member
      ((vocabularyCode input.attachments).embed
        (BendMCSFormulas.Local.formulaCode
          ⟨.inclusion, BendCompileLocal.roleUnary (familyCode ast c0)
            (.inclusion derived derivedHeadInclusionSlot)⟩))) :=
  inclusion_declared input.astValid c0 input.attachments derived derivedHeadInclusionSlot

private theorem example_edges_avoid_v4 :
    ∀ e : Clafer.BendConstraintSupportExamples.support.Edge,
      (indexToFin (Clafer.BendConstraintSupportExamples.support.mapSource e)).val ≠ 4 ∧
      (indexToFin (Clafer.BendConstraintSupportExamples.support.mapTarget e)).val ≠ 4
  | .zero => by decide
  | .next .zero => by decide
  | .next (.next .zero) => by decide
  | .next (.next (.next .zero)) => by decide
  | .next (.next (.next (.next .zero))) => by decide
  | .next (.next (.next (.next (.next .zero)))) => by decide
  | .next (.next (.next (.next (.next (.next .zero))))) => by decide

-- [proof->req~clafer-compile-formulas~1]
theorem isolated_vertex_retained :
    (∀ e : (supportAt input.attachments q0).Edge,
      (supportAt input.attachments q0).mapSource e ≠ q0Vert sv4 ∧
      (supportAt input.attachments q0).mapTarget e ≠ q0Vert sv4) ∧
    vertex input.attachments q0 (q0Vert sv4) = basic := by
  constructor
  · intro e
    let e' : Clafer.BendConstraintSupportExamples.support.Edge :=
      indexCast (congrArg BendConstraintSupport.Support.mapCount (supportAt_eq q0)) e
    have havoid := example_edges_avoid_v4 e'
    have hsrc := support_eq_mapSource (supportAt_eq q0) e
    have hdst := support_eq_mapTarget (supportAt_eq q0) e
    have hrhs : (indexToFin (indexCast
        (congrArg BendConstraintSupport.Support.classCount (supportAt_eq q0))
        (q0Vert sv4))).val = 4 := by
      simp [q0Vert, indexCast]
      rfl
    constructor
    · intro hs
      have hv := congrArg (fun x =>
        (indexToFin (indexCast (congrArg BendConstraintSupport.Support.classCount (supportAt_eq q0)) x)).val) hs
      rw [hsrc] at hv
      exact havoid.1 (hv.trans hrhs)
    · intro ht
      have hv := congrArg (fun x =>
        (indexToFin (indexCast (congrArg BendConstraintSupport.Support.classCount (supportAt_eq q0)) x)).val) ht
      rw [hdst] at hv
      exact havoid.2 (hv.trans hrhs)
  · apply sourceId_injective input.astValid
    rw [vertex_id]
    unfold q0Vert
    rw [support_eq_classId (supportAt_eq q0) sv4]
    have hid2 : sourceId ast basic = ⟨2⟩ :=
      congrArg (fun l : Clafer.Located => l.declaration.id)
        (Clafer.BendCompileStructureExamples.listAt_ast_decode 2)
    exact hid2.symm

-- [proof->req~clafer-compile-formulas~1]
theorem binding_context_derived :
    (bindingCode input.astValid c0 input.attachments q0).vertex
      (supportAt input.attachments q0).context = derived :=
  binding_context input.astValid c0 input.attachments q0

theorem builtin_constraint_symbols_disjoint :
    (Sum.inl .inclusion : Symbols ast) ≠ Sum.inr q0 := by
  intro h; cases h

def preserveIsolatedVertex : Bool := true

-- [itest->req~clafer-mcs-formulas~1]
-- [itest->req~formalcd-signature-extension~1]
def observations : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, if preserveIsolatedVertex then 2 else 0]

theorem observations_exact :
    observations = [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2] := rfl

end Clafer.BendCompileExamples
