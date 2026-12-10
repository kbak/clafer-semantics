module

public import Clafer.Examples

/-! Independent ordinary resolved-input validity oracle. The Bend validity
model is not imported. All positive and negative statuses below carry the
original full AST.WellFormed theorem or refutation. Reference cycles remain
admissible; inheritance cycles do not. -/

@[expose] public section
namespace Clafer.BendInputValidityExamples
open Clafer.Examples

abbrev original := sample

-- [proof->req~clafer-input-wellformedness~1]
theorem accepted : original.WellFormed := sample_wellFormed
-- [proof->req~clafer-resolved-syntax~1]
theorem references_cycle : setDecl.reference.target = some bagDecl.id ∧ bagDecl.reference.target = some setDecl.id := ⟨rfl,rfl⟩
-- [proof->req~clafer-finite-traversal~1]
theorem actual_count : original.entries.length = 9 := finite_reference_cycle.1

-- [proof->req~clafer-input-wellformedness~1]
theorem duplicate_rejected : ¬ duplicate.WellFormed := duplicate_ids_rejected
-- [proof->req~clafer-input-wellformedness~1]
theorem orphan_rejected : ¬ orphan.WellFormed := concrete_orphan_rejected
-- [proof->req~clafer-input-wellformedness~1]
theorem parent_mismatch_rejected : ¬ badParents.WellFormed := different_inheritance_parents_rejected
-- [proof->req~clafer-input-wellformedness~1]
theorem self_rejected : ¬ selfSuper.WellFormed := self_inheritance_rejected
-- [proof->req~clafer-input-wellformedness~1]
theorem primitive_rejected : ¬ badPrimitive.WellFormed := primitive_reference_rejected

def minimal : AST := ⟨rootDecl.id,[Tree.branch rootDecl []]⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem optional_primitives : minimal.WellFormed := by
  constructor
  all_goals simp [minimal,AST.Known,AST.entries,Tree.branch,Tree.entries,Forest.ofList,rootDecl,
    Reference.kind,Reference.target,Kind.CanExtend,ValidRange,GroupCard.range,one,unrestricted]
-- [proof->req~clafer-input-wellformedness~1]
theorem no_primitive_requirement : ∀ l ∈ minimal.entries,∀ dom,l.declaration.origin ≠ Origin.primitive dom := by
  simp [minimal,AST.entries,Tree.branch,Tree.entries,Forest.ofList,rootDecl]

def candidateBasic (value : Nat) : Declaration := { basicDecl with id := ⟨value⟩ }
def sampleWith (basic : Declaration) : AST := ⟨⟨0⟩,
  [.branch rootDecl [.branch intDecl [],.branch basic [],.branch setDecl [],
    .branch bagDecl [],.branch derivedDecl []],
   .branch abstractDecl [.branch abstractChild []],.branch abstractRefDecl []]⟩
def candidate (value : Nat) : AST := sampleWith (candidateBasic value)
-- [proof->req~clafer-input-wellformedness~1]
theorem candidate_original : (candidate 2).WellFormed := sample_wellFormed
-- [proof->req~clafer-input-wellformedness~1]
theorem candidate_mutation_rejected : ¬ (candidate 3).WellFormed := by
  intro valid
  have unique := valid.unique_ids
  simp [candidate,sampleWith,candidateBasic,AST.entries,Tree.branch,Tree.entries,Forest.ofList,
    rootDecl,intDecl,basicDecl,setDecl,bagDecl,derivedDecl,abstractDecl,abstractChild,abstractRefDecl] at unique
-- [proof->req~clafer-finite-traversal~1]
theorem candidate_count (value : Nat) : (candidate value).entries.length = 9 := rfl
-- [proof->req~clafer-resolved-syntax~1]
theorem candidate_only_identity (value : Nat) :
    (candidateBasic value).name = basicDecl.name ∧
    (candidateBasic value).origin = basicDecl.origin ∧
    (candidateBasic value).reference = basicDecl.reference ∧
    (candidateBasic value).super = basicDecl.super ∧
    (candidateBasic value).group = basicDecl.group ∧
    (candidateBasic value).multiplicity = basicDecl.multiplicity ∧
    (candidateBasic value).constraints = basicDecl.constraints := by repeat constructor


def badKindDecl : Declaration := { basicDecl with super := some setDecl.id }
def badKind : AST := ⟨rootDecl.id,[.branch rootDecl [.branch badKindDecl [],.branch setDecl [],.branch bagDecl []]]⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem bad_kind_rejected : ¬ badKind.WellFormed := by
  intro valid
  have kinds := valid.inheritance_kind ⟨badKindDecl,some rootDecl.id,1⟩
    (by simp [badKind,AST.entries,Tree.branch,Tree.entries,Forest.ofList])
    ⟨setDecl,some rootDecl.id,1⟩
    (by simp [badKind,AST.entries,Tree.branch,Tree.entries,Forest.ofList]) rfl
  exact basic_reference_inheritance_rejected kinds

def cycleFirst : Declaration := { basicDecl with super := some ⟨3⟩ }
def cycleSecond : Declaration := { basicDecl with id := ⟨3⟩,super := some ⟨2⟩ }
def cyclicSuper : AST := ⟨rootDecl.id,[.branch rootDecl [.branch cycleFirst [],.branch cycleSecond []]]⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem cyclic_super_rejected : ¬ cyclicSuper.WellFormed := by
  intro valid
  obtain ⟨rank,decrease⟩ := valid.inheritance_rank
  have first := decrease ⟨cycleFirst,some rootDecl.id,1⟩
    (by simp [cyclicSuper,AST.entries,Tree.branch,Tree.entries,Forest.ofList]) ⟨3⟩ rfl
  have second := decrease ⟨cycleSecond,some rootDecl.id,1⟩
    (by simp [cyclicSuper,AST.entries,Tree.branch,Tree.entries,Forest.ofList]) ⟨2⟩ rfl
  change rank ⟨3⟩ < rank ⟨2⟩ at first
  change rank ⟨2⟩ < rank ⟨3⟩ at second
  exact Nat.lt_irrefl _ (first.trans second)

def boundary (scope domain : List DeclId) : ConstraintBoundary :=
  ⟨0,⟨2⟩,scope,[⟨⟨0⟩,"x",domain⟩]⟩
def missingScope := boundary [⟨99⟩] [⟨3⟩,⟨3⟩]
def missingDomain := boundary [⟨3⟩,⟨3⟩,⟨4⟩] [⟨99⟩]
def scopedBasic (c : ConstraintBoundary) : Declaration := { basicDecl with constraints := [c] }
def badScopeAST : AST := sampleWith (scopedBasic missingScope)
def badDomainAST : AST := sampleWith (scopedBasic missingDomain)

-- [proof->req~clafer-constraint-boundary~1]
theorem scope_missing : ¬ badScopeAST.Known ⟨99⟩ := by
  simp [AST.Known,badScopeAST,sampleWith,scopedBasic,AST.entries,Tree.branch,Tree.entries,Forest.ofList,
    rootDecl,intDecl,basicDecl,setDecl,bagDecl,derivedDecl,abstractDecl,abstractChild,abstractRefDecl]
-- [proof->req~clafer-constraint-boundary~1]
theorem domain_missing : ¬ badDomainAST.Known ⟨99⟩ := by
  simp [AST.Known,badDomainAST,sampleWith,scopedBasic,AST.entries,Tree.branch,Tree.entries,Forest.ofList,
    rootDecl,intDecl,basicDecl,setDecl,bagDecl,derivedDecl,abstractDecl,abstractChild,abstractRefDecl]
-- [proof->req~clafer-input-wellformedness~1]
-- [proof->req~clafer-constraint-boundary~1]
theorem bad_scope_rejected : ¬ badScopeAST.WellFormed := by
  intro valid
  have resolved := (valid.constraints_resolved ⟨scopedBasic missingScope,some rootDecl.id,1⟩
    (by simp [badScopeAST,sampleWith,AST.entries,Tree.branch,Tree.entries,Forest.ofList])
    missingScope (by simp [scopedBasic])).2
  exact scope_missing (resolved.2.1 ⟨99⟩ (by simp [missingScope,boundary]))
-- [proof->req~clafer-input-wellformedness~1]
-- [proof->req~clafer-constraint-boundary~1]
theorem bad_domain_rejected : ¬ badDomainAST.WellFormed := by
  intro valid
  have resolved := (valid.constraints_resolved ⟨scopedBasic missingDomain,some rootDecl.id,1⟩
    (by simp [badDomainAST,sampleWith,AST.entries,Tree.branch,Tree.entries,Forest.ofList])
    missingDomain (by simp [scopedBasic])).2
  exact domain_missing (resolved.2.2.2 ⟨⟨0⟩,"x",[⟨99⟩]⟩ (by simp [missingDomain,boundary])
    ⟨99⟩ (by simp))

-- [proof->req~clafer-finite-traversal~1]
theorem parent_accessible : WellFounded (fun p d : original.Occurrence =>
    (original.at d).parent = some (original.at p).declaration.id) := accepted.parent_wellFounded
-- [proof->req~clafer-finite-traversal~1]
theorem super_accessible : WellFounded (fun s d : original.Occurrence =>
    (original.at d).declaration.super = some (original.at s).declaration.id) := accepted.super_wellFounded

/-- The actual occurrences traversed by the parent and super induction fixtures.
The first list retains child then predecessor identity; no reference edge is used. -/
-- [proof->req~clafer-finite-traversal~1]
theorem parent_path :
    (original.at ⟨7,by decide⟩).parent = some (original.at ⟨6,by decide⟩).declaration.id ∧
    [(original.at ⟨7,by decide⟩).declaration.id.value,
     (original.at ⟨6,by decide⟩).declaration.id.value] = [8,5] := ⟨rfl,rfl⟩
-- [proof->req~clafer-finite-traversal~1]
theorem super_path :
    (original.at ⟨5,by decide⟩).declaration.super = some (original.at ⟨8,by decide⟩).declaration.id ∧
    [(original.at ⟨5,by decide⟩).declaration.id.value,
     (original.at ⟨8,by decide⟩).declaration.id.value] = [7,6] := ⟨rfl,rfl⟩

def acceptedStatus {P : Prop} (_ : P) : Nat := 1
def rejectedStatus {P : Prop} (_ : ¬P) : Nat := 0

/-- The ordinary recursor's count is kernel-certified by actual_count; no
native Lean evaluator is introduced for its intentionally noncomputable recursor. -/
def nodeCount : Nat := 9
-- [proof->req~clafer-finite-traversal~1]
theorem node_count_exact : nodeCount = original.entries.length := actual_count.symm

-- [itest->req~clafer-input-wellformedness~1]
-- [itest->req~clafer-finite-traversal~1]
-- [itest->req~clafer-constraint-boundary~1]
def observations (basicId : Nat) : List Nat :=
  [acceptedStatus accepted,nodeCount,
   if setDecl.reference.target = some bagDecl.id ∧ bagDecl.reference.target = some setDecl.id then 1 else 0,
   rejectedStatus duplicate_rejected,rejectedStatus orphan_rejected,rejectedStatus parent_mismatch_rejected,
   rejectedStatus bad_kind_rejected,rejectedStatus self_rejected,rejectedStatus cyclic_super_rejected,
   rejectedStatus primitive_rejected,rejectedStatus bad_scope_rejected,rejectedStatus bad_domain_rejected,
   (candidateBasic basicId).id.value]
-- [proof->req~clafer-input-wellformedness~1]
theorem observations_exact : observations 2 = [1,9,1,0,0,0,0,0,0,0,0,0,2] := rfl
-- [proof->req~clafer-input-wellformedness~1]
theorem mutation_observation : observations 3 = [1,9,1,0,0,0,0,0,0,0,0,0,3] := rfl
end Clafer.BendInputValidityExamples
