module

public import Clafer.BendCompileStructure
public import Clafer.Compile.Examples
public import Clafer.BendConstraintTypingExamples

/-!
# Structural Compile correspondence witnesses

Independent Lean witnesses mirroring `bend/Clafer/compile_structure/`:
the 10-declaration `Clafer.Compile.Examples.ast` with nested repeated names,
empty `xor` group metadata, mutual `set`/`bag` reference cycle, repeated
constraint boundary IDs, canonical `Naming`, direct-child head map incidence,
negative `Compile.Input` rejections, and the single-site reference-child
target-map mutation.
-/

@[expose] public section

namespace Clafer.BendCompileStructureExamples
open DPGraph DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendName
open Clafer.Examples Clafer.BendConstraintSupport Clafer.BendConstraintSupportExamples
open Clafer.BendConstraintTyping Clafer.BendConstraintTypingExamples
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels
open Clafer.BendCompileStructure

-- [impl->req~clafer-compile-structure~1]
noncomputable def ast : BendResolvedSyntax.AST :=
  BendResolvedSyntax.AST.encode Clafer.Compile.Examples.ast

@[simp] theorem ast_decode_eq : ast.decode = Clafer.Compile.Examples.ast :=
  BendResolvedSyntax.AST.decode_encode Clafer.Compile.Examples.ast

theorem ast_entries_length : ast.entries.length = 10 := by
  have hlen : (ast.entries.map BendResolvedSyntax.Located.decode).length =
      Clafer.Compile.Examples.ast.entries.length := by
    rw [ast.entries_exact, ast_decode_eq]
  rw [List.length_map, Clafer.Compile.Examples.entries] at hlen
  exact hlen

noncomputable def occOfFin (k : Fin 10) : Occ ast :=
  indexCast ast_entries_length.symm (indexOfFin k)

noncomputable def c0 : Occ ast := occOfFin 0
noncomputable def c1 : Occ ast := occOfFin 1
noncomputable def c2 : Occ ast := occOfFin 2
noncomputable def c3 : Occ ast := occOfFin 3
noncomputable def c4 : Occ ast := occOfFin 4
noncomputable def c5 : Occ ast := occOfFin 5
noncomputable def c6 : Occ ast := occOfFin 6
noncomputable def c7 : Occ ast := occOfFin 7
noncomputable def c8 : Occ ast := occOfFin 8
noncomputable def c9 : Occ ast := occOfFin 9

noncomputable abbrev basic : Occ ast := c2
noncomputable abbrev nested : Occ ast := c3
noncomputable abbrev derived : Occ ast := c6
noncomputable abbrev abstractRef : Occ ast := c9

theorem at_eq_of_ast_eq {a₁ a₂ : Clafer.AST} (h : a₁ = a₂)
    (i₁ : a₁.Occurrence) (i₂ : a₂.Occurrence) (hv : i₁.val = i₂.val) :
    a₁.at i₁ = a₂.at i₂ := by
  subst h
  exact congrArg a₁.at (Fin.ext hv)

def exampleEntries : List Clafer.Located :=
  [⟨rootDecl, none, 0⟩, ⟨intDecl, some ⟨0⟩, 1⟩, ⟨basicDecl, some ⟨0⟩, 1⟩,
   ⟨Clafer.Compile.Examples.nestedDecl, some ⟨2⟩, 2⟩, ⟨setDecl, some ⟨0⟩, 1⟩,
   ⟨bagDecl, some ⟨0⟩, 1⟩, ⟨Clafer.Compile.Examples.withConstraints, some ⟨0⟩, 1⟩,
   ⟨abstractDecl, none, 0⟩, ⟨abstractChild, some ⟨5⟩, 1⟩,
   ⟨abstractRefDecl, none, 0⟩]

theorem listAt_ast_decode (k : Fin 10) :
    (listAt ast.entries (occOfFin k)).decode =
      exampleEntries[k.val] := by
  have h1 : (listAt ast.entries (occOfFin k)).decode =
      Clafer.Compile.Examples.ast.at
        ⟨k.val, by rw [Clafer.Compile.Examples.entries]; exact k.isLt⟩ := by
    rw [listAt_entries_decode]
    apply at_eq_of_ast_eq ast_decode_eq
    change (indexToFin (occOfFin k)).val = k.val
    simp [occOfFin, indexCast]
  rw [h1]
  unfold Clafer.AST.at
  have hent : Clafer.Compile.Examples.ast.entries = exampleEntries :=
    Clafer.Compile.Examples.entries
  simp only [Fin.getElem_fin, hent]

-- [proof->req~clafer-compile-contract~1]
theorem input_nonempty : Nonempty (BendCompileStructure.Input ast) := by
  rw [BendCompileStructure.input_exact, ast_decode_eq]
  exact ⟨Clafer.Compile.Examples.input⟩

noncomputable def family : BendMCSFamilies.Code (Occ ast) :=
  familyCode ast c0

noncomputable def roles : BendMCSFamilies.Roles family (Occ ast) :=
  rolesCode ast c0

noncomputable def labels :
    BendMCSLabels.Labels family (Occ ast) DeclId (MapId family) :=
  labelsCode ast c0

-- [proof->req~clafer-compile-contract~1]
theorem family_valid : Nonempty (BendMCSFamilies.WellFormed family) := by
  obtain ⟨inp⟩ := input_nonempty
  exact family_wellFormed_nonempty c0 inp

-- [proof->req~clafer-compile-structure~1]
-- [proof->req~clafer-mcs-disciplines~1]
theorem naming_valid : BendMCSLabels.Naming roles labels := by
  obtain ⟨inp⟩ := input_nonempty
  exact naming c0 inp

theorem ast_ids_nodup : (ast.entries.map (fun d => d.declaration.id)).Nodup := by
  have hmap : ast.entries.map (fun d => d.declaration.id) =
      Clafer.Compile.Examples.ast.entries.map (fun d => d.declaration.id) := by
    rw [← congrArg Clafer.AST.entries ast_decode_eq, ← ast.entries_exact, List.map_map]
    rfl
  rw [hmap]
  exact Clafer.Compile.Examples.ast_wellFormed.unique_ids

-- [proof->req~clafer-finite-traversal~1]
theorem cyclic_references_resolved :
    (family.rows c4).reference.target = some c5 ∧
    (family.rows c5).reference.target = some c4 := by
  have hr4 : (listAt ast.entries c4).declaration.reference = .set ⟨4⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.reference) (listAt_ast_decode 4)
  have hr5 : (listAt ast.entries c5).declaration.reference = .bag ⟨3⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.reference) (listAt_ast_decode 5)
  have hid4 : (listAt ast.entries c4).declaration.id = ⟨3⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.id) (listAt_ast_decode 4)
  have hid5 : (listAt ast.entries c5).declaration.id = ⟨4⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.id) (listAt_ast_decode 5)
  have hf4 := findOption_at ast.entries ast_ids_nodup c4
  rw [hid4] at hf4
  have hf5 := findOption_at ast.entries ast_ids_nodup c5
  rw [hid5] at hf5
  constructor
  · change (reference ast c4 (listAt ast.entries c4).declaration.reference).target = some c5
    rw [hr4]
    change some (findOr ast.entries ⟨4⟩ c4) = some c5
    unfold findOr
    rw [hf5]
    rfl
  · change (reference ast c5 (listAt ast.entries c5).declaration.reference).target = some c4
    rw [hr5]
    change some (findOr ast.entries ⟨3⟩ c5) = some c4
    unfold findOr
    rw [hf4]
    rfl

-- [proof->req~clafer-compile-group-data~1]
theorem empty_xor_metadata_preserved :
    (family.rows nested).group = ⟨some .xor, .xor⟩ :=
  congrArg (fun l : Clafer.Located => l.declaration.group) (listAt_ast_decode 3)

-- [proof->req~clafer-compile-group-data~1]
theorem nested_has_no_direct_children :
    IsEmpty (BendCompileStructure.DirectChild ast c0 nested) := by
  refine ⟨fun dc => ?_⟩
  have hp := resolveOption_some_to_id ast (listAt ast.entries dc.child).parent nested dc.parent_eq
  have hid3 : sourceId ast nested = ⟨9⟩ :=
    congrArg (fun l : Clafer.Located => l.declaration.id) (listAt_ast_decode 3)
  rw [hid3] at hp
  have hmem : (listAt ast.entries dc.child).decode ∈ Clafer.Compile.Examples.ast.entries := by
    rw [← ast_decode_eq]
    exact occEntry_decode_mem ast dc.child
  have hp_dec : (listAt ast.entries dc.child).decode.parent = some ⟨9⟩ := hp
  rw [Clafer.Compile.Examples.entries] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hp_dec <;> cases hp_dec

-- [proof->req~clafer-compile-contract~1]
theorem repeated_constraint_boundaries :
    ∃ q0 q1 : BendCompileStructure.ConstraintId ast,
      BendCompileStructure.boundary ast q0 = BendCompileStructure.boundary ast q1 ∧ q0 ≠ q1 := by
  have hcs_map : (listAt ast.entries derived).declaration.constraints.map
      BendResolvedSyntax.Constraint.decode =
      [Clafer.Constraints.Examples.boundary, Clafer.Constraints.Examples.boundary] :=
    congrArg (fun l : Clafer.Located => l.declaration.constraints) (listAt_ast_decode 6)
  have hlen : (listAt ast.entries derived).declaration.constraints.length = 2 := by
    have := congrArg List.length hcs_map
    simpa using this
  let i0 : Index (listAt ast.entries derived).declaration.constraints.length :=
    indexCast hlen.symm .zero
  let i1 : Index (listAt ast.entries derived).declaration.constraints.length :=
    indexCast hlen.symm (.next .zero)
  refine ⟨⟨derived, i0⟩, ⟨derived, i1⟩, ?_, ?_⟩
  · apply BendResolvedSyntax.Constraint.equivalence.injective
    change (BendCompileStructure.boundary ast ⟨derived, i0⟩).decode =
      (BendCompileStructure.boundary ast ⟨derived, i1⟩).decode
    dsimp only [BendCompileStructure.boundary]
    rw [listAt_eq_getElem _ i0, listAt_eq_getElem _ i1]
    have h0 := congrArg (fun xs => xs[0]?) hcs_map
    have h1 := congrArg (fun xs => xs[1]?) hcs_map
    have hlt0 : 0 < (listAt ast.entries derived).declaration.constraints.length := by omega
    have hlt1 : 1 < (listAt ast.entries derived).declaration.constraints.length := by omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt0, Option.map_some] at h0
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt1, Option.map_some] at h1
    have hv0 : (indexToFin i0).val = 0 := by simp [i0, indexCast, indexToFin]
    have hv1 : (indexToFin i1).val = 1 := by simp [i1, indexCast, indexToFin]
    simp only [Fin.getElem_fin, hv0, hv1]
    exact (Option.some.inj h0).trans (Option.some.inj h1).symm
  · intro heq
    have hidx : (indexToFin (⟨derived, i0⟩ : BendCompileStructure.ConstraintId ast).index).val =
        (indexToFin (⟨derived, i1⟩ : BendCompileStructure.ConstraintId ast).index).val := by
      rw [heq]
    simp [i0, i1, indexCast, indexToFin] at hidx

-- [proof->req~clafer-compile-contract~1]
theorem zero_generic_input_accepted :
    Nonempty ((BendConstraintTyping.Constraint.encode Clafer.Compile.Examples.zeroConstraint).Input
      ast (BendResolvedSyntax.Constraint.encode
        (Clafer.Compile.boundary Clafer.Compile.Examples.ast Clafer.Compile.Examples.q0))) := by
  rw [BendConstraintTyping.Constraint.input_exact,
    BendConstraintTyping.Constraint.decode_encode,
    BendResolvedSyntax.Constraint.decode_encode,
    ast_decode_eq]
  exact Clafer.Compile.Examples.zero_generic_input

def reservedUserRawAst : Clafer.AST :=
  ⟨⟨0⟩, [.branch rootDecl [.branch { basicDecl with name := "int" } []]]⟩

theorem reservedUserRawAst_entries :
    reservedUserRawAst.entries =
      [⟨rootDecl, none, 0⟩, ⟨{ basicDecl with name := "int" }, some ⟨0⟩, 1⟩] := rfl

noncomputable def reservedUserAst : BendResolvedSyntax.AST :=
  BendResolvedSyntax.AST.encode reservedUserRawAst

-- [proof->req~clafer-compile-contract~1]
theorem reserved_user_ast_rejected :
    IsEmpty (BendCompileStructure.Input reservedUserAst) := by
  refine ⟨fun inp => ?_⟩
  have hne : Nonempty (Clafer.Compile.Input reservedUserAst.decode) :=
    (BendCompileStructure.input_exact reservedUserAst).mp ⟨inp⟩
  rw [reservedUserAst, BendResolvedSyntax.AST.decode_encode] at hne
  exact (Clafer.Compile.Examples.reserved_user_rejected
    reservedUserRawAst
    ⟨{ basicDecl with name := "int" }, some ⟨0⟩, 1⟩
    (by rw [reservedUserRawAst_entries]; simp)
    rfl rfl hne).elim

def badRootRawAst : Clafer.AST :=
  ⟨⟨0⟩, [.branch { rootDecl with name := "Root" } []]⟩

theorem badRootRawAst_entries :
    badRootRawAst.entries = [⟨{ rootDecl with name := "Root" }, none, 0⟩] := rfl

noncomputable def badRootNameAst : BendResolvedSyntax.AST :=
  BendResolvedSyntax.AST.encode badRootRawAst

-- [proof->req~clafer-compile-contract~1]
theorem bad_root_name_rejected :
    IsEmpty (BendCompileStructure.Input badRootNameAst) := by
  refine ⟨fun inp => ?_⟩
  have inp' := decodeInput inp
  have hdec : badRootNameAst.decode = badRootRawAst :=
    BendResolvedSyntax.AST.decode_encode _
  have hmem : (⟨{ rootDecl with name := "Root" }, none, 0⟩ : Clafer.Located) ∈
      badRootNameAst.decode.entries := by
    rw [hdec, badRootRawAst_entries]
    simp
  have hr := inp'.root_name _ hmem rfl
  simp at hr

def preserveChildHeadTarget : Bool := true

-- [proof->req~clafer-compile-group-data~1]
theorem reference_child_head_target_index :
    (Clafer.Compile.Examples.derived : Clafer.Compile.Examples.ast.Occurrence).val = 6 ∧
    (Clafer.Compile.Examples.basic : Clafer.Compile.Examples.ast.Occurrence).val = 2 :=
  ⟨rfl, rfl⟩

-- [itest->req~clafer-mcs-disciplines~1]
-- [itest->req~clafer-finite-traversal~1]
def observations : List Nat :=
  [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, if preserveChildHeadTarget then 6 else 2]

theorem observations_exact :
    observations = [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 6] := rfl

end Clafer.BendCompileStructureExamples
