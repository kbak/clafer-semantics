module

public import Clafer.Syntax
public import FormalCD.BendName
public import DPGraph.BendPredicateSignature

/-! Resolved deep syntax: SoSyM sections 5.3–5.5, 6.2.2/Figure 22 and
Appendix 3/Figure 27. Native names use the existing exact Unicode scalar
presentation. IDs, enum tags, intervals and list positions retain their ordinary
meanings. The alternative child/sibling forest is isomorphic to the original
mutual syntax. No AST well-formedness or target-model condition is imposed. -/

@[expose] public section
universe u
namespace Clafer.BendResolvedSyntax
open DPGraph.Predicates
open FormalCD.BendName

/-- Native IDs/enums/ranges have precisely these existing constructor domains. -/
abbrev Id := Clafer.DeclId
abbrev BoundId := Clafer.BinderId
abbrev Kind := Clafer.Kind
abbrev Reference := Clafer.Reference
abbrev Group := Clafer.GroupCard
abbrev Multiplicity := Clafer.Multiplicity
abbrev GroupMultiplicity := Clafer.GroupMultiplicity
abbrev Primitive := Clafer.PrimitiveDomain
abbrev Origin := Clafer.Origin

-- [impl->req~clafer-constraint-boundary~1]
structure Binder where
  id : BoundId
  name : Name
  domain : List Id

namespace Binder
def decode (b : Binder) : Clafer.Binder := ⟨b.id,FormalCD.BendName.decode b.name,b.domain⟩
def encode (b : Clafer.Binder) : Binder := ⟨b.id,FormalCD.BendName.encode b.name,b.domainOccurrences⟩
@[simp] theorem decode_encode (b : Clafer.Binder) : decode (encode b) = b := by cases b; simp [decode,encode]
@[simp] theorem encode_decode (b : Binder) : encode (decode b) = b := by cases b; simp [decode,encode]
def equivalence : Binder ≃ Clafer.Binder := ⟨decode,encode,encode_decode,decode_encode⟩
end Binder

-- [impl->req~clafer-constraint-boundary~1]
structure Constraint where
  id : Nat
  context : Id
  scope : List Id
  binders : List Binder

namespace Constraint
def decode (c : Constraint) : Clafer.ConstraintBoundary :=
  ⟨c.id,c.context,c.scope,c.binders.map Binder.decode⟩
def encode (c : Clafer.ConstraintBoundary) : Constraint :=
  ⟨c.id,c.context,c.scopeOccurrences,c.binders.map Binder.encode⟩
@[simp] theorem decode_encode (c : Clafer.ConstraintBoundary) : decode (encode c) = c := by
  cases c; simp [decode,encode,List.map_map,Function.comp_def]
@[simp] theorem encode_decode (c : Constraint) : encode (decode c) = c := by
  cases c; simp [decode,encode,List.map_map,Function.comp_def]
def equivalence : Constraint ≃ Clafer.ConstraintBoundary := ⟨decode,encode,encode_decode,decode_encode⟩
abbrev Occurrence (c : Constraint) := Fin c.scope.length
def referenced (c : Constraint) (i : c.Occurrence) : Id := c.scope[i]
-- [proof->req~clafer-constraint-boundary~1]
theorem occurrence_exact (c : Constraint) (i : c.Occurrence) :
    c.referenced i = c.decode.referenced i := rfl

def Resolved (c : Constraint) (known : Id → Prop) : Prop :=
  known c.context ∧ (∀ i ∈ c.scope,known i) ∧
    (c.binders.map Binder.id).Nodup ∧ ∀ b ∈ c.binders,∀ i ∈ b.domain,known i
-- [proof->req~clafer-constraint-boundary~1]
theorem resolved_exact (c : Constraint) (known : Id → Prop) : c.Resolved known ↔ c.decode.Resolved known := by
  simp [Resolved,decode,Clafer.ConstraintBoundary.Resolved,Binder.decode,List.map_map,Function.comp_def]
end Constraint

-- [impl->req~clafer-resolved-syntax~1]
structure Declaration where
  id : Id
  name : Name
  origin : Origin
  reference : Reference
  super : Option Id
  authoredAbstract : Bool
  isAbstract : Bool
  multiplicity : Multiplicity
  group : GroupMultiplicity
  constraints : List Constraint

namespace Declaration
def decode (d : Declaration) : Clafer.Declaration :=
  ⟨d.id,FormalCD.BendName.decode d.name,d.origin,d.reference,d.super,d.authoredAbstract,d.isAbstract,
    d.multiplicity,d.group,d.constraints.map Constraint.decode⟩
def encode (d : Clafer.Declaration) : Declaration :=
  ⟨d.id,FormalCD.BendName.encode d.name,d.origin,d.reference,d.super,d.authoredAbstract,d.isAbstract,
    d.multiplicity,d.group,d.constraints.map Constraint.encode⟩
@[simp] theorem decode_encode (d : Clafer.Declaration) : decode (encode d) = d := by
  cases d; simp [decode,encode,List.map_map,Function.comp_def]
@[simp] theorem encode_decode (d : Declaration) : encode (decode d) = d := by
  cases d; simp [decode,encode,List.map_map,Function.comp_def]
-- [proof->req~clafer-resolved-syntax~1]
def equivalence : Declaration ≃ Clafer.Declaration := ⟨decode,encode,encode_decode,decode_encode⟩
end Declaration

def referenceKind : Reference → Kind
  | .basic => .basic
  | .set _ => .referenceSet
  | .bag _ => .referenceBag

def referenceTarget : Reference → Option Id
  | .basic => none
  | .set i | .bag i => some i
-- [proof->req~clafer-resolved-syntax~1]
theorem reference_kind (r : Reference) : referenceKind r = r.kind := by cases r <;> rfl
-- [proof->req~clafer-resolved-syntax~1]
theorem reference_target (r : Reference) : referenceTarget r = r.target := by cases r <;> rfl

def canExtend (sub sup : Kind) : Bool :=
  match sub,sup with
  | .basic,.basic => true
  | .basic,_ => false
  | .referenceBag,.referenceSet => false
  | _,_ => true
-- [proof->req~clafer-input-wellformedness~1]
theorem canExtend_exact (sub sup : Kind) : canExtend sub sup = true ↔ sub.CanExtend sup := by
  cases sub <;> cases sup <;> simp [canExtend,Clafer.Kind.CanExtend]

/-- Exact keyword-sensitive default algorithm. Invalid numeric bounds remain
representable; their separate validation is not a hidden syntax premise. -/
def childDefault : Group → Range
  | .bounds ⟨0,.unbounded⟩ => Clafer.one
  | _ => Clafer.optional
-- [proof->req~clafer-resolved-syntax~1]
theorem childDefault_exact (g : Group) : childDefault g = g.childDefault := by
  cases g <;> try rfl
  rename_i r
  rcases r with ⟨n,upper⟩
  cases n <;> cases upper <;> rfl

def inheritedGroup (sup : Option Declaration) : Group :=
  (sup.map (·.group.effective)).getD (.bounds Clafer.unrestricted)
def parentBounds (parent : Option Declaration) : Range :=
  (parent.map (fun d => childDefault d.group.effective)).getD Clafer.one
def parentAbstract (parent : Option Declaration) : Bool := (parent.map (·.isAbstract)).getD false

-- [impl->req~clafer-input-wellformedness~1]
def Defaults (d : Declaration) (parent sup : Option Declaration) : Prop :=
  d.group.effective = d.group.authored.getD (inheritedGroup sup) ∧
  d.multiplicity.effective = d.multiplicity.authored.getD (parentBounds parent) ∧
  d.isAbstract = (d.authoredAbstract || parentAbstract parent)

-- [proof->req~clafer-input-wellformedness~1]
theorem defaults_exact (d : Declaration) (parent sup : Option Declaration) :
    Defaults d parent sup ↔ Clafer.Defaults d.decode (parent.map Declaration.decode) (sup.map Declaration.decode) := by
  cases parent <;> cases sup <;> simp [Defaults,Clafer.Defaults,inheritedGroup,parentBounds,parentAbstract,
    Declaration.decode,childDefault_exact]

-- [impl->req~clafer-input-wellformedness~1]
def applyDefaults (d : Declaration) (parent sup : Option Declaration) : Declaration :=
  ⟨d.id,d.name,d.origin,d.reference,d.super,d.authoredAbstract,
    d.authoredAbstract || parentAbstract parent,
    ⟨d.multiplicity.authored,d.multiplicity.authored.getD (parentBounds parent)⟩,
    ⟨d.group.authored,d.group.authored.getD (inheritedGroup sup)⟩,d.constraints⟩
-- [proof->req~clafer-input-wellformedness~1]
theorem apply_correct (d : Declaration) (parent sup : Option Declaration) :
    Defaults (applyDefaults d parent sup) parent sup := ⟨rfl,rfl,rfl⟩
-- [proof->req~clafer-resolved-syntax~1]
theorem apply_fixed_fields (d : Declaration) (parent sup : Option Declaration) :
    (applyDefaults d parent sup).id = d.id ∧ (applyDefaults d parent sup).name = d.name ∧
    (applyDefaults d parent sup).origin = d.origin ∧ (applyDefaults d parent sup).reference = d.reference ∧
    (applyDefaults d parent sup).super = d.super ∧
    (applyDefaults d parent sup).constraints = d.constraints ∧
    (applyDefaults d parent sup).multiplicity.authored = d.multiplicity.authored ∧
    (applyDefaults d parent sup).group.authored = d.group.authored := by repeat constructor

-- [impl->req~clafer-resolved-syntax~1]
inductive Forest where
  | empty
  | branch (declaration : Declaration) (children siblings : Forest)

structure Tree where
  declaration : Declaration
  children : Forest

namespace Forest
-- Kernel-reducible mathematical recursors. As for the original mutual syntax,
-- noncomputable prevents unsupported native recursor compilation from emitting
-- unchecked unsafe helpers. The executable Bend operations are checked against
-- these equations; no choice or termination axiom is introduced.
noncomputable def decode : Forest → Clafer.Forest
  | .empty => .nil
  | .branch d children siblings => .cons (.node d.decode children.decode) siblings.decode
noncomputable def encode (f : Clafer.Forest) : Forest :=
  Clafer.Forest.rec (motive_1 := fun _ => Tree) (motive_2 := fun _ => Forest)
    (fun d _ children => ⟨Declaration.encode d,children⟩) .empty
    (fun _ _ tree siblings => .branch tree.declaration tree.children siblings) f
end Forest
namespace Tree
noncomputable def decode (t : Tree) : Clafer.Tree := .node t.declaration.decode t.children.decode
noncomputable def encode (t : Clafer.Tree) : Tree :=
  Clafer.Tree.rec (motive_1 := fun _ => Tree) (motive_2 := fun _ => Forest)
    (fun d _ children => ⟨Declaration.encode d,children⟩) .empty
    (fun _ _ tree siblings => .branch tree.declaration tree.children siblings) t
end Tree

-- [proof->req~clafer-resolved-syntax~1]
theorem encode_decode_forest (f : Forest) : Forest.encode f.decode = f := by
  induction f with
  | empty => rfl
  | branch d children siblings ihc ihs =>
    change Forest.branch (Declaration.encode d.decode) (Forest.encode children.decode) (Forest.encode siblings.decode) = _
    rw [Declaration.encode_decode,ihc,ihs]
-- [proof->req~clafer-resolved-syntax~1]
theorem encode_decode_tree (t : Tree) : Tree.encode t.decode = t := by
  cases t with
  | mk d children =>
    change Tree.mk (Declaration.encode d.decode) (Forest.encode children.decode) = _
    rw [Declaration.encode_decode,encode_decode_forest]

-- [proof->req~clafer-resolved-syntax~1]
theorem decode_encode_tree (t : Clafer.Tree) : Tree.decode (Tree.encode t) = t := by
  induction t using Clafer.Tree.rec (motive_2 := fun f => (Forest.encode f).decode = f) with
  | node d ch ih =>
    change Clafer.Tree.node (Declaration.encode d).decode (Forest.encode ch).decode = _
    rw [Declaration.decode_encode,ih]
  | nil => rfl
  | cons t f iht ihf =>
    change Clafer.Forest.cons (Tree.encode t).decode (Forest.encode f).decode = _
    rw [iht,ihf]
-- [proof->req~clafer-resolved-syntax~1]
theorem decode_encode_forest (f : Clafer.Forest) : (Forest.encode f).decode = f := by
  induction f using Clafer.Forest.rec (motive_1 := fun t => (Tree.encode t).decode = t) with
  | node d ch ih =>
    change Clafer.Tree.node (Declaration.encode d).decode (Forest.encode ch).decode = _
    rw [Declaration.decode_encode,ih]
  | nil => rfl
  | cons t f iht ihf =>
    change Clafer.Forest.cons (Tree.encode t).decode (Forest.encode f).decode = _
    rw [iht,ihf]

noncomputable def treeEquiv : Tree ≃ Clafer.Tree := ⟨Tree.decode,Tree.encode,encode_decode_tree,decode_encode_tree⟩
noncomputable def forestEquiv : Forest ≃ Clafer.Forest := ⟨Forest.decode,Forest.encode,encode_decode_forest,decode_encode_forest⟩

end Clafer.BendResolvedSyntax

namespace Clafer.BendResolvedSyntax

namespace Forest
def cons (t : Tree) (rest : Forest) : Forest := .branch t.declaration t.children rest

def ofList (trees : List Tree) : Forest := trees.foldr cons .empty

noncomputable def toList : Forest → List Tree
  | .empty => []
  | .branch d children siblings => ⟨d,children⟩ :: siblings.toList

-- [proof->req~clafer-resolved-syntax~1]
@[simp] theorem toList_ofList (trees : List Tree) : (ofList trees).toList = trees := by
  induction trees with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | mk d children =>
      change Tree.mk d children :: (ofList rest).toList = _
      rw [ih]

-- [proof->req~clafer-resolved-syntax~1]
@[simp] theorem ofList_toList (forest : Forest) : ofList forest.toList = forest := by
  induction forest with
  | empty => rfl
  | branch d children siblings _ ihs =>
    change Forest.branch d children (ofList siblings.toList) = _
    rw [ihs]

noncomputable def measure : Forest → Nat
  | .empty => 0
  | .branch _ children siblings => 1 + measure children + measure siblings
end Forest

namespace Tree
def branch (d : Declaration) (children : List Tree) : Tree := ⟨d,Forest.ofList children⟩
noncomputable def measure (t : Tree) : Nat := 1 + t.children.measure
end Tree

def Child (t : Tree) (forest : Forest) : Prop := t ∈ forest.toList
-- [proof->req~clafer-finite-traversal~1]
theorem child_le (forest : Forest) (t : Tree) (child : Child t forest) : t.measure ≤ forest.measure := by
  induction forest with
  | empty => cases child
  | branch d children siblings _ ihs =>
    rcases List.mem_cons.mp child with equal | later
    · cases equal; simp [Tree.measure,Forest.measure]
    · have h := ihs later
      simp only [Forest.measure]
      omega
-- [proof->req~clafer-finite-traversal~1]
theorem child_smaller (d : Declaration) (children : Forest) (t : Tree) (child : Child t children) :
    t.measure < (Tree.mk d children).measure := by
  have h := child_le children t child
  change t.measure < 1 + children.measure
  omega

-- [impl->req~clafer-finite-traversal~1]
noncomputable def Forest.fold {A : Type u} (algebra : Declaration → List A → A) : Forest → List A
  | .empty => []
  | .branch d children siblings => algebra d (children.fold algebra) :: siblings.fold algebra

noncomputable def Tree.fold {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) : A :=
  algebra tree.declaration (tree.children.fold algebra)

-- The original API uses Type 0. The native mathematical operation also admits
-- independent result universes; no extra restriction is used by the bridge.
-- [proof->req~clafer-finite-traversal~1]
theorem fold_exact (algebra : Clafer.Declaration → List A → A) (forest : Forest) :
    forest.fold (fun d => algebra d.decode) = forest.decode.fold algebra := by
  induction forest with
  | empty => rfl
  | branch d children siblings ihc ihs =>
    change algebra d.decode (children.fold _) :: siblings.fold _ = _
    rw [ihc,ihs]
    rfl
-- [proof->req~clafer-finite-traversal~1]
theorem tree_fold_exact (algebra : Clafer.Declaration → List A → A) (tree : Tree) :
    tree.fold (fun d => algebra d.decode) = tree.decode.fold algebra := by
  cases tree
  simp only [Tree.fold,fold_exact]
  rfl

/-- Independent relational meaning, with one original declaration and the
ordered list of computed child values at each node. -/
-- [impl->req~clafer-finite-traversal~1]
inductive Folded {A : Type u} (algebra : Declaration → List A → A) : Forest → List A → Prop
  | empty : Folded algebra .empty []
  | branch {d children siblings childValues siblingValues result}
      (child : Folded algebra children childValues)
      (sibling : Folded algebra siblings siblingValues)
      (computed : result = algebra d childValues) :
      Folded algebra (.branch d children siblings) (result :: siblingValues)

-- [proof->req~clafer-finite-traversal~1]
theorem folded_exact {A : Type u} (algebra : Declaration → List A → A) (forest : Forest) (values : List A) :
    Folded algebra forest values ↔ values = forest.fold algebra := by
  constructor
  · intro proof
    induction proof with
    | empty => rfl
    | branch _ _ computed ihc ihs => simp only [Forest.fold]; rw [computed,ihc,ihs]
  · rintro rfl
    induction forest with
    | empty => exact .empty
    | branch d children siblings ihc ihs => exact .branch ihc ihs rfl

/-- A callback computes the same fixed algebra, on the actual child result.
It is not a precomputed answer or a correctness oracle for a particular tree. -/
structure Input (A : Type u) where
  declaration : Declaration
  children : List A

def Live {A : Type u} (algebra : Declaration → List A → A) :=
  ∀ input : Input A, {value : A // value = algebra input.declaration input.children}

/-- One independent callback per actual containment node, supplied finitely.
The native affine protocol does not copy an opaque callback. -/
inductive Supply {A : Type u} (algebra : Declaration → List A → A) : Forest → Type u
  | empty : Supply algebra .empty
  | branch {d children siblings} (live : Live algebra)
      (child : Supply algebra children) (sibling : Supply algebra siblings) :
      Supply algebra (.branch d children siblings)

-- [proof->req~clafer-finite-traversal~1]
noncomputable def supply {A : Type u} (algebra : Declaration → List A → A) : (forest : Forest) → Supply algebra forest
  | .empty => .empty
  | .branch _ children siblings => .branch (fun input => ⟨algebra input.declaration input.children,rfl⟩)
      (supply algebra children) (supply algebra siblings)

-- [proof->req~clafer-finite-traversal~1]
theorem supply_available {A : Type u} (algebra : Declaration → List A → A) (forest : Forest) :
    Nonempty (Supply algebra forest) := ⟨supply algebra forest⟩

/-- Execution calls each supplied algebra realization on the actual recursively
computed ordered child list. Proofs only certify the result it returns. -/
-- [impl->req~clafer-finite-traversal~1]
noncomputable def run {A : Type u} {algebra : Declaration → List A → A} {forest : Forest}
    (resources : Supply algebra forest) : List A :=
  match resources with
  | .empty => []
  | @Supply.branch _ _ d _ _ live children siblings => (live ⟨d,run children⟩).val :: run siblings

-- [proof->req~clafer-finite-traversal~1]
theorem run_sound {A : Type u} {algebra : Declaration → List A → A} {forest : Forest}
    (resources : Supply algebra forest) : Folded algebra forest (run resources) := by
  induction resources with
  | empty => exact .empty
  | branch live children siblings ihc ihs => exact .branch ihc ihs (live _).property

-- [proof->req~clafer-finite-traversal~1]
theorem run_exact {A : Type u} {algebra : Declaration → List A → A} {forest : Forest}
    (resources : Supply algebra forest) : run resources = forest.fold algebra :=
  (folded_exact algebra forest _).mp (run_sound resources)

structure Located where
  declaration : Declaration
  parent : Option Id
  depth : Nat

def Located.decode (l : Located) : Clafer.Located := ⟨l.declaration.decode,l.parent,l.depth⟩

-- [impl->req~clafer-finite-traversal~1]
noncomputable def Forest.entries : Forest → Option Id → Nat → List Located
  | .empty,_,_ => []
  | .branch d children siblings,parent,depth =>
    ⟨d,parent,depth⟩ :: (children.entries (some d.id) (depth+1) ++ siblings.entries parent depth)

noncomputable def Tree.entries (tree : Tree) (parent : Option Id) (depth : Nat) : List Located :=
  ⟨tree.declaration,parent,depth⟩ :: tree.children.entries (some tree.declaration.id) (depth+1)

-- [proof->req~clafer-finite-traversal~1]
theorem entries_exact (forest : Forest) (parent : Option Id) (depth : Nat) :
    (forest.entries parent depth).map Located.decode = forest.decode.entries parent depth := by
  induction forest generalizing parent depth with
  | empty => rfl
  | branch d children siblings ihc ihs =>
    simp only [Forest.entries,List.map_cons,List.map_append,ihc,ihs]
    rfl

-- [proof->req~clafer-finite-traversal~1]
theorem tree_entries_exact (tree : Tree) (parent : Option Id) (depth : Nat) :
    (tree.entries parent depth).map Located.decode = tree.decode.entries parent depth := by
  cases tree
  simp only [Tree.entries,List.map_cons,entries_exact]
  rfl

-- [proof->req~clafer-finite-traversal~1]
theorem entries_length (forest : Forest) (parent : Option Id) (depth : Nat) :
    (forest.entries parent depth).length = forest.measure := by
  induction forest generalizing parent depth with
  | empty => rfl
  | branch d children siblings ihc ihs => simp [Forest.entries,Forest.measure,ihc,ihs,Nat.add_assoc,Nat.add_comm]

abbrev Occurrence (forest : Forest) (parent : Option Id) (depth : Nat) := Fin (forest.entries parent depth).length

noncomputable def lookup (forest : Forest) (parent : Option Id) (depth : Nat) (i : Occurrence forest parent depth) : Located :=
  (forest.entries parent depth)[i]

-- [proof->req~clafer-finite-traversal~1]
theorem every_entry_indexed (forest : Forest) (parent : Option Id) (depth : Nat)
    (l : Located) (member : l ∈ forest.entries parent depth) :
    ∃ i : Occurrence forest parent depth, lookup forest parent depth i = l := by
  obtain ⟨i,hi,equal⟩ := List.getElem_of_mem member
  exact ⟨⟨i,hi⟩,equal⟩

-- [proof->req~clafer-finite-traversal~1]
noncomputable def indexEquiv (forest : Forest) (parent : Option Id) (depth : Nat) :
    DPGraph.BendPredicateSignature.Index (forest.entries parent depth).length ≃ Occurrence forest parent depth :=
  DPGraph.BendPredicateSignature.indexEquiv _

end Clafer.BendResolvedSyntax

namespace Clafer.BendResolvedSyntax
open DPGraph.Predicates

def primitiveName : Primitive → FormalCD.BendName.Name
  | .int => FormalCD.BendName.encode "int"
  | .string => FormalCD.BendName.encode "string"
  | .bool => FormalCD.BendName.encode "bool"
-- [proof->req~clafer-resolved-syntax~1]
theorem primitive_name (p : Primitive) :
    FormalCD.BendName.decode (primitiveName p) = p.name := by
  cases p <;> simp [primitiveName,Clafer.PrimitiveDomain.name]

/-- Numeric bound validity has no bearing on representing the syntax itself. -/
def ValidRange (r : Range) : Prop := match r.upper with
  | .finite n => r.lower ≤ n
  | .unbounded => True
-- [proof->req~clafer-input-wellformedness~1]
theorem validRange_exact (r : Range) : ValidRange r ↔ Clafer.ValidRange r := Iff.rfl

/-- The semantic model of the finite live evidence in Resolution.Resolved.
Known remains arbitrary evidence, rather than a decidable or copyable predicate. -/
structure ResolvedEvidence (known : Id → Type u) (c : Constraint) where
  context : known c.context
  scope : ∀ i : Fin c.scope.length, known c.scope[i]
  unique : (c.binders.map Binder.id).Nodup
  domains : ∀ b : Fin c.binders.length, ∀ i : Fin c.binders[b].domain.length, known c.binders[b].domain[i]

-- [proof->req~clafer-constraint-boundary~1]
theorem resolution_evidence_exact (known : Id → Type u) (c : Constraint) :
    Nonempty (ResolvedEvidence known c) ↔ c.decode.Resolved (fun i => Nonempty (known i)) := by
  rw [← Constraint.resolved_exact]
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨e.context⟩,?_,e.unique,?_⟩
    · intro id member
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
      exact ⟨e.scope ⟨i,hi⟩⟩
    · intro b member id idmem
      obtain ⟨bi,bhi,rfl⟩ := List.getElem_of_mem member
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem idmem
      exact ⟨e.domains ⟨bi,bhi⟩ ⟨i,hi⟩⟩
  · classical
    rintro ⟨ctx,sc,unique,domains⟩
    exact ⟨⟨Classical.choice ctx,fun i => Classical.choice (sc _ (List.getElem_mem _)),unique,
      fun b i => Classical.choice (domains _ (List.getElem_mem _) _ (List.getElem_mem _))⟩⟩

structure AST where
  root : Id
  trees : List Tree

namespace AST
noncomputable def decode (a : AST) : Clafer.AST := ⟨a.root,a.trees.map Tree.decode⟩
noncomputable def encode (a : Clafer.AST) : AST := ⟨a.root,a.trees.map Tree.encode⟩
-- [proof->req~clafer-resolved-syntax~1]
@[simp] theorem decode_encode (a : Clafer.AST) : decode (encode a) = a := by
  cases a
  simp [decode,encode,List.map_map,Function.comp_def,decode_encode_tree]
-- [proof->req~clafer-resolved-syntax~1]
@[simp] theorem encode_decode (a : AST) : encode (decode a) = a := by
  cases a
  simp [decode,encode,List.map_map,Function.comp_def,encode_decode_tree]
noncomputable def equivalence : AST ≃ Clafer.AST := ⟨decode,encode,encode_decode,decode_encode⟩

noncomputable def entries (a : AST) : List Located := (Forest.ofList a.trees).entries none 0

-- [proof->req~clafer-finite-traversal~1]
theorem entries_ofList (trees : List Tree) (parent : Option Id) (depth : Nat) :
    (Forest.ofList trees).entries parent depth = trees.flatMap (fun t => t.entries parent depth) := by
  induction trees with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | mk d children =>
      change _ :: (_ ++ (Forest.ofList rest).entries parent depth) = _
      rw [ih]
      rfl

-- [proof->req~clafer-finite-traversal~1]
theorem entries_exact (a : AST) : a.entries.map Located.decode = a.decode.entries := by
  simp only [entries,entries_ofList,List.map_flatMap]
  change _ = (a.trees.map Tree.decode).flatMap (fun t => t.entries none 0)
  rw [List.flatMap_map]
  apply congrArg (fun f => a.trees.flatMap f)
  funext t
  exact tree_entries_exact t none 0

abbrev Occurrence (a : AST) := Fin a.entries.length

noncomputable def lookup (a : AST) (i : a.Occurrence) : Located := a.entries[i]
def Known (a : AST) (id : Id) : Prop := ∃ l ∈ a.entries,l.declaration.id = id

-- [proof->req~clafer-finite-traversal~1]
theorem every_entry (a : AST) (l : Located) (member : l ∈ a.entries) :
    ∃ i : a.Occurrence,a.lookup i = l := by
  obtain ⟨i,hi,equal⟩ := List.getElem_of_mem member
  exact ⟨⟨i,hi⟩,equal⟩
-- [proof->req~clafer-finite-traversal~1]
theorem lookup_member (a : AST) (i : a.Occurrence) : a.lookup i ∈ a.entries := List.getElem_mem _
-- [proof->req~clafer-finite-traversal~1]
theorem known_exact (a : AST) (id : Id) : a.Known id ↔ a.decode.Known id := by
  unfold Known Clafer.AST.Known
  rw [← entries_exact]
  simp only [List.mem_map]
  constructor
  · rintro ⟨l,member,same⟩
    exact ⟨l.decode,⟨l,member,rfl⟩,same⟩
  · rintro ⟨_,⟨l,member,rfl⟩,same⟩
    exact ⟨l,member,same⟩

noncomputable def occurrencesEquiv (a : AST) : a.Occurrence ≃ a.decode.Occurrence :=
  finCongr (by simpa only [List.length_map] using congrArg List.length a.entries_exact)
-- [proof->req~clafer-finite-traversal~1]
theorem lookup_exact (a : AST) (i : a.Occurrence) :
    (a.lookup i).decode = a.decode.at (occurrencesEquiv a i) := by
  have mapped := a.entries_exact
  have point := congrArg (fun xs => xs[i.val]?) mapped
  have hi : i.val < a.decode.entries.length := (occurrencesEquiv a i).isLt
  have exactAt := Option.some.inj (show some (a.entries[i.val]).decode = some a.decode.entries[i.val] from by
    simpa only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,
      List.getElem?_eq_getElem hi] using point)
  simpa only [lookup,Clafer.AST.at,Fin.getElem_fin,occurrencesEquiv,finCongr_apply_coe] using exactAt
end AST
end Clafer.BendResolvedSyntax

namespace Clafer.BendResolvedSyntax

/-- Exact existential form of the native relation, including the full output
list equality. Relation witnesses do not assert a call to the evaluator. -/
-- [proof->req~clafer-finite-traversal~1]
theorem folded_branch_iff {A : Type u} (algebra : Declaration → List A → A)
    (d : Declaration) (children siblings : Forest) (values : List A) :
    Folded algebra (.branch d children siblings) values ↔
      ∃ childValues restValues head, Folded algebra children childValues ∧
        Folded algebra siblings restValues ∧ algebra d childValues = head ∧ values = head :: restValues := by
  constructor
  · intro h
    cases h with
    | branch child sibling computed => exact ⟨_,_,_,child,sibling,computed.symm,rfl⟩
  · rintro ⟨_,_,_,child,sibling,computed,rfl⟩
    exact .branch child sibling computed.symm

-- [proof->req~clafer-finite-traversal~1]
theorem folded_empty_iff {A : Type u} (algebra : Declaration → List A → A) (values : List A) :
    Folded algebra .empty values ↔ values = [] := folded_exact algebra .empty values

/-- The child/sibling/live product is exactly the native resource packet. The
index on the inductive representation avoids an unsafe recursive Type-valued
definition in Lean, and adds no witness or result field. -/
-- [proof->req~clafer-finite-traversal~1]
def supply_branch_equiv {A : Type u} (algebra : Declaration → List A → A)
    (d : Declaration) (children siblings : Forest) :
    Supply algebra (.branch d children siblings) ≃
      Supply algebra children × (Supply algebra siblings × Live algebra) where
  toFun s := match s with | .branch live child sibling => ⟨child,sibling,live⟩
  invFun s := .branch s.2.2 s.1 s.2.1
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

-- [proof->req~clafer-finite-traversal~1]
def supply_empty_equiv {A : Type u} (algebra : Declaration → List A → A) :
    Supply algebra .empty ≃ PUnit.{u+1} where
  toFun _ := ⟨⟩
  invFun _ := .empty
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

-- [proof->req~clafer-finite-traversal~1]
theorem independent_resources {A : Type u} {algebra : Declaration → List A → A} {forest : Forest}
    (first second : Supply algebra forest) : run first = run second :=
  (run_exact first).trans (run_exact second).symm

def TreeSupplies {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) :=
  Supply algebra tree.children × Live algebra

def TreeFolded {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) (value : A) : Prop :=
  ∃ childValues, Folded algebra tree.children childValues ∧ algebra tree.declaration childValues = value

-- [proof->req~clafer-finite-traversal~1]
noncomputable def treeSupply {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) : TreeSupplies algebra tree :=
  ⟨supply algebra tree.children,fun input => ⟨algebra input.declaration input.children,rfl⟩⟩

-- [proof->req~clafer-finite-traversal~1]
theorem tree_supply_available {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) :
    Nonempty (TreeSupplies algebra tree) := ⟨treeSupply algebra tree⟩

-- [impl->req~clafer-finite-traversal~1]
noncomputable def treeRun {A : Type u} {algebra : Declaration → List A → A} {tree : Tree}
    (resources : TreeSupplies algebra tree) : A :=
  (resources.2 ⟨tree.declaration,run resources.1⟩).val

-- [proof->req~clafer-finite-traversal~1]
theorem tree_run_sound {A : Type u} {algebra : Declaration → List A → A} {tree : Tree}
    (resources : TreeSupplies algebra tree) : TreeFolded algebra tree (treeRun resources) :=
  ⟨run resources.1,run_sound resources.1,(resources.2 ⟨tree.declaration,run resources.1⟩).property.symm⟩

-- [proof->req~clafer-finite-traversal~1]
theorem tree_folded_exact {A : Type u} (algebra : Declaration → List A → A) (tree : Tree) (value : A) :
    TreeFolded algebra tree value ↔ value = tree.fold algebra := by
  constructor
  · rintro ⟨cs,proof,equal⟩
    rw [(folded_exact _ _ _).mp proof] at equal
    exact equal.symm
  · rintro rfl
    exact ⟨tree.children.fold algebra,(folded_exact _ _ _).mpr rfl,rfl⟩

-- [proof->req~clafer-finite-traversal~1]
theorem tree_run_exact {A : Type u} {algebra : Declaration → List A → A} {tree : Tree}
    (resources : TreeSupplies algebra tree) : treeRun resources = tree.fold algebra :=
  (tree_folded_exact _ _ _).mp (tree_run_sound resources)

-- [proof->req~clafer-finite-traversal~1]
noncomputable def AST.nativeIndexEquiv (ast : AST) :
    DPGraph.BendPredicateSignature.Index ast.entries.length ≃ ast.decode.Occurrence :=
  (DPGraph.BendPredicateSignature.indexEquiv _).trans ast.occurrencesEquiv
end Clafer.BendResolvedSyntax
