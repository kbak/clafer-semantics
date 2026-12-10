module

public import Clafer.BendConstraintTyping
public import Clafer.BendConstraintSupportExamples

/-!
# Typed resolved core constraint witnesses

Independent Lean witnesses mirroring `bend/Clafer/constraint_typing/`:
navigation, inherited navigation and join, duplicate-ID and empty-collection
typing, integer-primitive `integerOf`, shadowed display names with fresh binder
IDs, multi-step path navigation, external binder-domain chains, compiler input
validation, full-graph DP-formula identity bindings, negative rejections, and
the single-site shadowed-binder capture mutation.
-/

@[expose] public section

namespace Clafer.BendConstraintTypingExamples
open DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendInteger FormalCD.BendVocabulary
open Clafer.Examples Clafer.BendConstraintSupport Clafer.BendConstraintSupportExamples
open Clafer.BendConstraintTyping

abbrev sv0 : support.Vertex := v0
abbrev sv1 : support.Vertex := v1
abbrev sv2 : support.Vertex := v2
abbrev sv3 : support.Vertex := v3
abbrev sv4 : support.Vertex := v4

abbrev se0 : support.Edge := e0
abbrev se1 : support.Edge := e1
abbrev se2 : support.Edge := e2
abbrev se4 : support.Edge := .next (.next (.next (.next .zero)))
abbrev se6 : support.Edge := e6

noncomputable def navigation {Γ : List (Local support)} :
    Expr support Γ (.collection (.objects sv3)) :=
  .image .this (.map se1)

noncomputable def inheritedNavigation {Γ : List (Local support)} :
    Expr support Γ (.collection (.objects sv3)) :=
  .image (.widenObjects inheritedWiden .this) (.map se2)

noncomputable def composed :
    Expr support [] (.collection (.relation sv0 sv3)) :=
  .join (.map se0) (.map se1)

noncomputable def inheritedJoin :
    Expr support [] (.collection (.relation sv0 sv3)) :=
  .join (.widenRelation (Widen.refl support sv0) inheritedWiden (.map se0)) (.map se2)

noncomputable def compatibleUnion :
    Expr support [] (.collection (.relation sv2 sv3)) :=
  .setOp .union (.widenRelation inheritedWiden (Widen.refl support sv3) (.map se1)) (.map se2)

noncomputable def duplicateIdentity :
    Expr support [] (.collection (.objects sv4)) :=
  .widenObjects duplicateIdWiden navigation

noncomputable def emptyObjects :
    Expr support [] (.collection (.objects sv4)) :=
  .empty (.objects sv4)

noncomputable def globalExtent :
    Expr support [] (.collection (.objects sv2)) :=
  .extent sv2

abbrev intV1 : intSupport.Vertex := .next .zero

-- [impl->req~clafer-integer-extraction~1]
noncomputable def integerExtraction : Expr intSupport [] .integer :=
  .integerOf (x := intV1) rfl (.extent intV1)

def binderB : Local support := ⟨⟨10⟩, BendName.encode "x", sv3⟩
def binderInner : Local support := ⟨⟨11⟩, BendName.encode "x", sv3⟩

def nestedCtx : List (Local support) := [binderInner, binderB]

def innerVar : Var nestedCtx sv3 := .here
def outerVar : Var nestedCtx sv3 := .there .here

noncomputable def quantified : Expr support [] .boolean :=
  .all binderB rfl navigation (.subset (.var .here) navigation)

noncomputable def nestedWithRhs (rhs : Var nestedCtx sv3) : Expr support [] .boolean :=
  .all binderB rfl navigation
    (.all binderInner rfl (.var .here)
      (.equal (.var innerVar) (.var rhs)))

noncomputable def nested : Expr support [] .boolean :=
  nestedWithRhs outerVar

noncomputable def numericConstraint : Expr support [] .boolean :=
  .and (.less (.arithmetic .add (.cardinality navigation) (.integer (.nonnegative 1)))
         (.integer (.nonnegative 3)))
    (.equal (.arithmetic .subtract (.integer (.nonnegative 3)) (.integer (.nonnegative 1)))
       (.integer (.nonnegative 2)))

noncomputable def collectionConstraint : Expr support [] .boolean :=
  .and (Expr.some (.setOp .intersection navigation navigation))
    (.and (Expr.no (.setOp .difference navigation navigation))
      (.and (Expr.one navigation)
        (Expr.lone (.setOp .union navigation navigation))))

noncomputable def relationConstraint : Expr support [] .boolean :=
  .and (.subset (.setOp .intersection (.map se1) (.map se6)) (.map se1))
    (.not (.equal (.cardinality (.setOp .difference (.map se1) (.map se6)))
       (.integer (.nonnegative 1))))

noncomputable def samplePath : Path support sv1 sv3 :=
  .cons se4 rfl (.cons se0 rfl (.cons se1 rfl (.nil sv3)))

noncomputable def pathNavigation : Expr support [] (.collection (.objects sv3)) :=
  samplePath.navigate .this

def twoBinderBoundary : BendResolvedSyntax.Constraint where
  id := 22
  context := ⟨7⟩
  scope := [⟨2⟩, ⟨2⟩, ⟨6⟩, ⟨7⟩, ⟨0⟩]
  binders := [binderX, ⟨⟨11⟩, BendName.encode "x", [⟨2⟩]⟩]

-- [impl->req~clafer-core-typing~1]
noncomputable def constraint : Constraint := ⟨support, [], quantified⟩

noncomputable def nestedConstraint : Constraint := ⟨support, [], nested⟩

noncomputable def externalConstraint : Constraint :=
  ⟨support, [binderB], Expr.some (.var .here)⟩

noncomputable def externalDomains : Domains support nestedCtx :=
  .cons binderInner (.cons binderB .nil rfl navigation) rfl (.var .here)

-- [proof->req~clafer-core-typing~1]
theorem shadowed_name_keeps_ids :
    FormalCD.BendName.decode binderB.name = FormalCD.BendName.decode binderInner.name ∧
    binderB.id ≠ binderInner.id := by
  refine ⟨rfl, ?_⟩
  decide

-- [proof->req~clafer-core-typing~1]
theorem outer_variable_position : outerVar.index = 1 := rfl

-- [proof->req~clafer-core-typing~1]
theorem outer_lookup_recovers_b :
    nestedCtx[outerVar.index]? = Option.some binderB := rfl

-- [proof->req~clafer-core-typing~1]
theorem path_len_exact : samplePath.length = 3 := rfl

-- [proof->req~clafer-core-support~1]
theorem constraint_input_valid : Nonempty (constraint.Input ast boundary) := by
  rw [Constraint.input_exact, ast, BendResolvedSyntax.AST.decode_encode]
  refine ⟨sample_wellFormed, ?_, ?_, ?_, ?_, ?_⟩
  · change support.decode.Resolved sample
    rw [support_decode_eq]
    exact Clafer.Constraints.Examples.support_resolved
  · simp [BendResolvedSyntax.Constraint.decode, boundary, Clafer.ConstraintBoundary.Resolved,
      AST.Known, sample_entries, rootDecl, basicDecl, derivedDecl, abstractRefDecl]
  · exact ⟨boundaryValid.decode⟩
  · rfl
  · exact ⟨.nil⟩

-- [proof->req~clafer-core-support~1]
theorem resolved_constraint_nonempty : Nonempty (ResolvedConstraint ast) := by
  obtain ⟨inp⟩ := constraint_input_valid
  exact ⟨⟨boundary, constraint, inp⟩⟩

-- [proof->req~clafer-core-support~1]
theorem external_input_valid : Nonempty (externalConstraint.Input ast externalBoundary) := by
  rw [Constraint.input_exact, ast, BendResolvedSyntax.AST.decode_encode]
  refine ⟨sample_wellFormed, ?_, ?_, ?_, ?_, ?_⟩
  · change support.decode.Resolved sample
    rw [support_decode_eq]
    exact Clafer.Constraints.Examples.support_resolved
  · simp [BendResolvedSyntax.Constraint.decode, BendResolvedSyntax.Binder.decode,
      externalBoundary, binderX, Clafer.ConstraintBoundary.Resolved,
      AST.Known, sample_entries, rootDecl, basicDecl, derivedDecl, abstractRefDecl]
  · exact ⟨externalBoundaryValid.decode⟩
  · simp [Constraint.decode, externalConstraint, Local.decode, binderB,
      BendResolvedSyntax.Constraint.decode, externalBoundary, BendResolvedSyntax.Binder.decode, binderX]
  · exact ⟨(Domains.cons binderB .nil rfl navigation).decode⟩

-- [proof->req~clafer-core-typing~1]
theorem external_domains_nonempty : Nonempty (Domains support nestedCtx) :=
  ⟨externalDomains⟩

noncomputable def oneConstraint (_ : Unit) : Constraint := constraint

noncomputable def idBinding : Code support.graph support.graph := Code.id support.graph

noncomputable def sampleFormula :
    FormulaCode Unit (sigArity oneConstraint) support.graph :=
  formula oneConstraint () idBinding

-- [proof->req~clafer-core-binding~1]
theorem full_graph_binding : sampleFormula.binding = idBinding := rfl

-- [proof->req~clafer-core-binding~1]
theorem sample_formula_valid : sampleFormula.Valid :=
  formula_valid oneConstraint () idBinding ⟨fun _ => rfl, fun _ => rfl⟩

-- [proof->req~clafer-core-typing~1]
theorem closed_var_rejected : ¬ Nonempty (@Var support [] sv3) := by
  rintro ⟨v⟩
  exact Var.closed.false v

-- [proof->req~clafer-core-typing~1]
theorem duplicate_binder_id_rejected : ¬ (freshIn ⟨10⟩ [binderB] = true) := by
  decide

-- [proof->req~clafer-integer-extraction~1]
theorem non_primitive_integer_of_rejected : ¬ (support.isInteger sv1 = true) := by
  intro h
  cases h

-- [proof->req~clafer-core-typing~1]
theorem mismatched_path_step_rejected : ¬ (support.mapSource se0 = sv1) := by
  intro h
  cases h

-- [proof->req~clafer-core-typing~1]
theorem wrong_locals_order_rejected :
    ¬ (([binderB, binderInner].reverse.map (fun b => (b.id, FormalCD.BendName.decode b.name))) =
        (twoBinderBoundary.binders.map (fun b => (b.id, FormalCD.BendName.decode b.name)))) := by
  simp [binderB, binderInner, twoBinderBoundary, binderX]

namespace Candidate

def rhsVarAt (keep : Bool) : Var nestedCtx sv3 :=
  if keep then outerVar else innerVar

noncomputable def constraintAt (keep : Bool) : Constraint :=
  ⟨support, [], nestedWithRhs (rhsVarAt keep)⟩

-- [proof->req~clafer-core-typing~1]
theorem original_exact : constraintAt true = nestedConstraint := rfl

-- [proof->req~clafer-core-support~1]
theorem candidate_input_valid (keep : Bool) :
    Nonempty ((constraintAt keep).Input ast boundary) := by
  rw [Constraint.input_exact, ast, BendResolvedSyntax.AST.decode_encode]
  refine ⟨sample_wellFormed, ?_, ?_, ?_, ?_, ?_⟩
  · change support.decode.Resolved sample
    rw [support_decode_eq]
    exact Clafer.Constraints.Examples.support_resolved
  · simp [BendResolvedSyntax.Constraint.decode, boundary, Clafer.ConstraintBoundary.Resolved,
      AST.Known, sample_entries, rootDecl, basicDecl, derivedDecl, abstractRefDecl]
  · exact ⟨boundaryValid.decode⟩
  · rfl
  · exact ⟨.nil⟩

-- [proof->req~clafer-core-typing~1]
theorem mutated_capture_rejected :
    ¬ (nestedCtx[(rhsVarAt false).index]? = Option.some binderB) := by
  simp only [rhsVarAt, Bool.false_eq_true, ↓reduceIte, innerVar, Var.index, nestedCtx,
    List.getElem?_cons_zero, Option.some.injEq]
  intro h
  have hid := congrArg Local.id h
  cases hid

end Candidate

def observedOuterIndex : Nat := 1

theorem observedOuterIndex_exact : observedOuterIndex = outerVar.index := rfl

def observedRhsIndex (keep : Bool) : Nat :=
  if keep then 1 else 0

theorem observedRhsIndex_exact (keep : Bool) :
    observedRhsIndex keep = (Candidate.rhsVarAt keep).index := by
  cases keep <;> rfl

def observedSamplePathLen : Nat := 3

theorem observedSamplePathLen_exact : observedSamplePathLen = samplePath.length := rfl

-- [itest->req~clafer-constraint-boundary~1]
-- [itest->req~clafer-integer-extraction~1]
def observations (keep : Bool) : List Nat :=
  [accepted shadowed_name_keeps_ids,
   observedOuterIndex,
   observedSamplePathLen,
   accepted constraint_input_valid,
   accepted external_input_valid,
   accepted external_domains_nonempty,
   accepted sample_formula_valid,
   rejected closed_var_rejected,
   rejected duplicate_binder_id_rejected,
   rejected non_primitive_integer_of_rejected,
   rejected mismatched_path_step_rejected,
   rejected wrong_locals_order_rejected,
   observedRhsIndex keep]

def observationValues (keep : Bool) : List Nat :=
  [1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, if keep then 1 else 0]

-- [proof->req~clafer-core-typing~1]
theorem observations_eq (keep : Bool) : observations keep = observationValues keep := by
  cases keep <;> rfl

-- [proof->req~clafer-core-typing~1]
theorem original_observations :
    observations true = [1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1] := rfl

-- [proof->req~clafer-core-typing~1]
theorem mutated_observations :
    observations false = [1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := rfl

end Clafer.BendConstraintTypingExamples
