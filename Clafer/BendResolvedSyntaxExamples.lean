module

public import Clafer.Syntax

/-! Independent ordinary resolved-syntax oracle, SoSyM sections 5.3–5.5 and
6.2.2, with the separately accepted keyword-sensitive child-default policy.
The complete ordinary recursor equations certify the finite observations;
this module does not import the Bend representation. No full AST validity is
claimed for this boundary dataset. -/

@[expose] public section
namespace Clafer.BendResolvedSyntaxExamples
open DPGraph.Predicates

def binder : Binder := ⟨⟨7⟩,"x",[⟨2⟩,⟨1⟩,⟨2⟩]⟩
def constraint : ConstraintBoundary := ⟨9,⟨1⟩,[⟨1⟩,⟨2⟩,⟨1⟩],[binder]⟩

def root : Declaration :=
  { id := ⟨0⟩,name := "root",origin := .syntheticRoot,group := ⟨some .opt,.opt⟩ }
def first : Declaration :=
  { id := ⟨1⟩,name := "répété",reference := .set ⟨2⟩,super := some ⟨2⟩,
    multiplicity := ⟨none,optional⟩,group := ⟨none,.opt⟩,constraints := [constraint,constraint] }
def second : Declaration :=
  { id := ⟨2⟩,name := "répété",reference := .bag ⟨1⟩,
    multiplicity := ⟨none,optional⟩,group := ⟨some .opt,.opt⟩ }
def leaf : Declaration :=
  { id := ⟨3⟩,name := "葉",multiplicity := ⟨some ⟨2,.finite 3⟩,⟨2,.finite 3⟩⟩ }
def abstractParent : Declaration :=
  { id := ⟨20⟩,name := "abstract",authoredAbstract := true,isAbstract := true }
def abstractChild : Declaration :=
  { id := ⟨21⟩,name := "child",isAbstract := true }

def tree : Tree := Tree.branch root [Tree.branch first [Tree.branch leaf []],Tree.branch second []]
def ast : AST := ⟨root.id,[tree]⟩

/-- A closed reification of the ordinary recursor's list, certified below.
The original mutual recursor is kernel executable, but intentionally has no
Lean native evaluator because its generated recursion helpers are excluded. -/
def entries : List Located :=
  [⟨root,none,0⟩,⟨first,some root.id,1⟩,⟨leaf,some first.id,2⟩,⟨second,some root.id,1⟩]

-- [proof->req~clafer-finite-traversal~1]
theorem entries_exact : ast.entries = entries := rfl

-- [proof->req~clafer-finite-traversal~1]
theorem complete_occurrences (l : Located) (member : l ∈ ast.entries) :
    ∃ i : ast.Occurrence, ast.at i = l := AST.every_entry_indexed ast l member

-- [proof->req~clafer-resolved-syntax~1]
theorem duplicate_names : first.name = second.name ∧ first.id ≠ second.id := ⟨rfl,by decide⟩
-- [proof->req~clafer-finite-traversal~1]
theorem cyclic_references : first.reference.target = some second.id ∧ second.reference.target = some first.id := ⟨rfl,rfl⟩
-- [proof->req~clafer-finite-traversal~1]
theorem parent_depth : entries[2].parent = some first.id ∧ entries[2].depth = 2 := ⟨rfl,rfl⟩
-- [proof->req~clafer-finite-traversal~1]
theorem leaf_smaller : sizeOf (Tree.branch leaf []) < sizeOf (Tree.branch first [Tree.branch leaf []]) :=
  Tree.child_smaller first [Tree.branch leaf []] _ (by simp)

-- [proof->req~clafer-constraint-boundary~1]
theorem repeated_occurrences :
    first.constraints = [constraint,constraint] ∧
    constraint.scopeOccurrences = [⟨1⟩,⟨2⟩,⟨1⟩] ∧
    binder.domainOccurrences = [⟨2⟩,⟨1⟩,⟨2⟩] := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-constraint-boundary~1]
theorem scope_positions : constraint.referenced ⟨0,by decide⟩ = constraint.referenced ⟨2,by decide⟩ ∧
    (⟨0,by decide⟩ : constraint.Occurrence) ≠ ⟨2,by decide⟩ := ⟨rfl,by decide⟩

-- [proof->req~clafer-constraint-boundary~1]
theorem resolved : constraint.Resolved (fun i => i = first.id ∨ i = second.id) := by
  simp [ConstraintBoundary.Resolved,constraint,binder,first,second]

-- [proof->req~clafer-constraint-boundary~1]
theorem resolved_in_ast : constraint.Resolved ast.Known := by
  have oneKnown : ast.Known ⟨1⟩ :=
    ⟨⟨first,some root.id,1⟩,by rw [entries_exact]; simp [entries],rfl⟩
  have twoKnown : ast.Known ⟨2⟩ :=
    ⟨⟨second,some root.id,1⟩,by rw [entries_exact]; simp [entries],rfl⟩
  simp [ConstraintBoundary.Resolved,constraint,binder,oneKnown,twoKnown]

-- [proof->req~clafer-constraint-boundary~1]
theorem dangling_rejected : ¬ constraint.Resolved (fun i => i = first.id) := by
  intro h
  have impossible := h.2.1 second.id (by simp [constraint,second])
  exact (by decide : second.id ≠ first.id) impossible

-- [proof->req~clafer-input-wellformedness~1]
theorem first_defaults : Defaults first (some root) (some second) := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem second_defaults : Defaults second (some root) none := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem authored_override : Defaults leaf (some first) none := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem inherited_abstract : Defaults abstractChild (some abstractParent) none := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem authored_group_override : Defaults second (some root) (some abstractParent) := ⟨rfl,rfl,rfl⟩

def primitive (domain : PrimitiveDomain) (id : DeclId) : Declaration :=
  { id := id,name := domain.name,origin := .primitive domain }
-- [proof->req~clafer-resolved-syntax~1]
theorem primitive_fields (domain : PrimitiveDomain) (id : DeclId) :
    (primitive domain id).id = id ∧ (primitive domain id).name = domain.name ∧
    (primitive domain id).origin = .primitive domain := ⟨rfl,rfl,rfl⟩

-- [proof->req~clafer-resolved-syntax~1]
theorem inherited_keyword : first.group.effective = .opt := rfl
-- [proof->req~clafer-resolved-syntax~1]
theorem same_range_different_default :
    GroupCard.opt.range = (GroupCard.bounds unrestricted).range ∧
    GroupCard.opt.childDefault ≠ (GroupCard.bounds unrestricted).childDefault := ⟨rfl,by decide⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem basic_over_reference_rejected : ¬ Kind.CanExtend .basic .referenceSet := by
  simp [Kind.CanExtend]
-- [proof->req~clafer-input-wellformedness~1]
theorem bag_over_set_rejected : ¬ Kind.CanExtend .referenceBag .referenceSet := by
  simp [Kind.CanExtend]
-- [proof->req~clafer-input-wellformedness~1]
theorem set_over_bag : Kind.CanExtend .referenceSet .referenceBag := by simp [Kind.CanExtend]

def postAlgebra (d : Declaration) (children : List (List Nat)) : List Nat := children.flatten ++ [d.id.value]
def postorder : List Nat := [3,1,2,0]
-- [proof->req~clafer-finite-traversal~1]
theorem child_first_fold : tree.fold postAlgebra = postorder := rfl

def decimal (digits : List Nat) : Nat := digits.foldl (fun n d => 10*n+d) 0

/-- The child-loss mutant keeps the same well-typed declarations, reference
IDs, root and parent data. It omits the original three child occurrences. -/
def candidateEntries (dropChildren : Bool) : List Located :=
  if dropChildren then [⟨root,none,0⟩] else entries
-- [proof->req~clafer-finite-traversal~1]
theorem candidate_entries_original : candidateEntries false = ast.entries := entries_exact.symm
-- [proof->req~clafer-finite-traversal~1]
theorem dropped_children_rejected : candidateEntries true ≠ ast.entries := by
  rw [entries_exact]
  decide
-- [proof->req~clafer-finite-traversal~1]
theorem lost_original_occurrence : (⟨leaf,some first.id,2⟩ : Located) ∉ candidateEntries true := by decide

/-- Independently typed child-default candidate, changing only opt's branch. -/
def candidateDefault (wrongOpt : Bool) (g : GroupCard) : Range :=
  match g with
  | .opt => if wrongOpt then one else optional
  | _ => g.childDefault
-- [proof->req~clafer-resolved-syntax~1]
theorem candidate_default_original (g : GroupCard) : candidateDefault false g = g.childDefault := by
  cases g <;> rfl
-- [proof->req~clafer-resolved-syntax~1]
theorem wrong_opt_rejected : candidateDefault true .opt ≠ GroupCard.opt.childDefault := by decide

-- [itest->req~clafer-resolved-syntax~1]
-- [itest->req~clafer-constraint-boundary~1]
-- [itest->req~clafer-finite-traversal~1]
def observations (dropChildren wrongOpt : Bool) : List Nat :=
  [entries.length,entries[2].declaration.id.value,entries[3].declaration.id.value,
   (entries[2].parent.getD ⟨99⟩).value,entries[2].depth,decimal postorder,
   first.constraints.length,constraint.scopeOccurrences.length,
   constraint.scopeOccurrences[0].value,constraint.scopeOccurrences[2].value,
   binder.domainOccurrences.length,binder.domainOccurrences[0].value,binder.domainOccurrences[2].value,
   GroupCard.opt.childDefault.lower,(GroupCard.bounds unrestricted).childDefault.lower,
   leaf.multiplicity.effective.lower,if first.group.effective = .opt then 1 else 0,
   if abstractChild.isAbstract then 1 else 0,(candidateEntries dropChildren).length,
   (candidateDefault wrongOpt .opt).lower]
-- [proof->req~clafer-finite-traversal~1]
theorem observations_exact : observations false false = [4,3,2,1,2,3120,2,3,1,1,3,2,2,0,1,2,1,1,4,0] := by decide
-- [proof->req~clafer-finite-traversal~1]
theorem child_mutation_observation : observations true false = [4,3,2,1,2,3120,2,3,1,1,3,2,2,0,1,2,1,1,1,0] := by decide
-- [proof->req~clafer-resolved-syntax~1]
theorem default_mutation_observation : observations false true = [4,3,2,1,2,3120,2,3,1,1,3,2,2,0,1,2,1,1,4,1] := by decide
end Clafer.BendResolvedSyntaxExamples
