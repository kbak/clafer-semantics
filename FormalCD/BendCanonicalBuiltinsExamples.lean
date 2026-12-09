module

public import FormalCD.Metamodel.Realization.Correctness
public import FormalCD.BendCanonicalNamesExamples

/-! Independent ordinary realization oracle for the unconditional built-ins.
The actual class-inclusion target action, original link identities, duplicated
registry names, both predefined kinds and unrealized reserved identifiers are
observed. No Bend correspondence theorem supplies expected outcomes. -/

@[expose] public section
namespace FormalCD.BendCanonicalBuiltinsExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

abbrev source := BendCanonicalNamesExamples.diagram
abbrev users := BendTaggedExtentsExamples.diagram
abbrev registry := BendCanonicalNamesExamples.registry

def classObject (v : Bool) : extent source .class := ⟨vertex source v,v,rfl⟩
def classifierObject (v : Bool) : extent source .classifier := ⟨vertex source v,Or.inl ⟨v,rfl⟩⟩

def candidateValue (move : Bool) (v : Bool) : Bool := if move then !v else v

/-- A typed function span with the same source and link identities in both
versions. The mutation changes only the actual ambient target object. -/
def candidate (move : Bool) : Span (extent source .class) (extent source .classifier) where
  Link := Bool
  source := classObject
  target v := classifierObject (candidateValue move v)

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_source (move : Bool) (v : Bool) :
    (candidate move).source v = ((encode source).map Edge.classIn).source (classObject v) := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_target (v : Bool) :
    (candidate false).target v = ((encode source).map Edge.classIn).target (classObject v) := rfl

-- [proof->req~predicate-unary-maps~1]
theorem source_bijective : Function.Bijective classObject := by
  constructor
  · intro a b same
    exact Ambient.vertex.inj (congrArg Subtype.val same)
  · rintro ⟨x,⟨v,rfl⟩⟩
    exact ⟨v,rfl⟩

-- A changed target cannot invalidate source functionality, or erase a link.
-- [proof->req~span-representation~1]
noncomputable def original_iso : Span.Iso (candidate false) ((encode source).map Edge.classIn) where
  equiv := Equiv.ofBijective classObject source_bijective
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~predicate-unary-maps~1]
theorem candidate_function (move : Bool) :
    Total (candidate move) ∧ SingleValued (candidate move) ∧ SetValued (candidate move) :=
  ⟨source_bijective.2,source_bijective.1,singleValued_setValued source_bijective.1⟩

-- [proof->req~predicate-unary-maps~1]
theorem inclusion_exact (move : Bool) : Inclusion (candidate move) ↔ move = false := by
  cases move
  · exact ⟨fun _ => rfl,fun _ => ⟨source_bijective,fun _ => rfl⟩⟩
  · constructor
    · intro inclusion
      have contradiction := inclusion.2 false
      cases contradiction
    · intro contradiction; cases contradiction

-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_rejected :
    Total (candidate true) ∧ SingleValued (candidate true) ∧ SetValued (candidate true) ∧
      ¬ Inclusion (candidate true) := by
  exact ⟨(candidate_function true).1,(candidate_function true).2.1,
    (candidate_function true).2.2,fun h => Bool.noConfusion ((inclusion_exact true).mp h)⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_inclusion : (interpretation (context source)).Satisfies (encode source) (declaration .classIn) :=
  other_declarations source .classIn (by decide) (by decide)

-- [proof->req~formalcd-metamodel-realization~1]
theorem partitions :
    (interpretation (context source)).Satisfies (encode source) (declaration .classifiersCover) ∧
    (interpretation (context source)).Satisfies (encode source) (declaration .classifiersDisjoint) ∧
    (interpretation (context source)).Satisfies (encode source) (declaration .predefinedCover) ∧
    (interpretation (context source)).Satisfies (encode source) (declaration .predefinedDisjoint) :=
  ⟨classifiers_cover source,classifiers_disjoint source,predefined_cover source,predefined_disjoint source⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_bank : IsEmpty (Declared source) := ⟨fun x => x.property⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_pred_total :
    (interpretation (context source)).Satisfies (encode source) (declaration .predTotal) :=
  other_declarations source .predTotal (by decide) (by decide)

-- [proof->req~formalcd-realization-boundaries~1]
theorem duplicate_names : registry.name false = registry.name true ∧ (false : Bool) ≠ true :=
  ⟨rfl,by decide⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem unrealized_reserved :
    (∀ v, users.predefined v = none) ∧ text users (registry.name true) ∈ extent users .predefStr :=
  ⟨fun _ => rfl,BendTaggedExtentsExamples.unrealized_reserved⟩

-- Explicit witnesses retain the actual original inclusion links.
def singletonTarget : extent source .predef :=
  ⟨vertex source false,⟨false,rfl⟩,false,rfl⟩

def primitiveTarget : extent source .predef :=
  ⟨vertex source true,⟨true,rfl⟩,true,rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem singleton_target_exact : singletonTarget =
    ((encode source).map Edge.singIn).target BendCanonicalNamesExamples.singletonObject := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem primitive_target_exact : primitiveTarget =
    ((encode source).map Edge.domIn).target BendCanonicalNamesExamples.domainObject := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem partition_witnesses : singletonTarget.val = vertex source false ∧
    primitiveTarget.val = vertex source true := ⟨rfl,rfl⟩

inductive Status (P : Prop) where
  | accepted : P → Status P
  | rejected : (¬ P) → Status P

def report {P : Prop} : Status P → Bool
  | .accepted _ => true
  | .rejected _ => false

def bit (b : Bool) : Nat := if b then 1 else 0

def readClass : Ambient source → Nat
  | .vertex v => bit v
  | _ => 2

def partitionStatus : Bool := report (.accepted partitions)
def emptyPredStatus : Bool := report (.accepted empty_pred_total)
def unrealizedStatus : Bool := report (.accepted unrealized_reserved)

def observed (move : Bool) : List Nat :=
  [readClass ((candidate move).source false).val,readClass ((candidate move).source true).val,
   readClass ((candidate move).target false).val,readClass ((candidate move).target true).val,
   bit (registry.name false == registry.name true),readClass singletonTarget.val,readClass primitiveTarget.val,
   bit partitionStatus,bit emptyPredStatus,bit unrealizedStatus]

def observations : List Nat := observed false

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations = [0,1,0,1,1,0,1,1,1,1] := rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_observed : observed true = [0,1,1,0,1,0,1,1,1,1] := rfl

end FormalCD.BendCanonicalBuiltinsExamples
