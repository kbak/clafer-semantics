module

public import FormalCD.Metamodel.Realization.Context
public import FormalCD.BendTaggedExtentsExamples

/-! Independent ordinary-CD witnesses for canonical name contexts.
Observations use the existing Lean context and encoding, without importing the
Bend correspondence or deriving expected values from native output. -/

@[expose] public section
namespace FormalCD.BendCanonicalNamesExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

abbrev registry := BendTaggedExtentsExamples.registry
abbrev graph : Quiv := ⟨Bool,⟨fun _ _ => Empty⟩⟩

def diagram : CDOver Vocabulary.builtins registry where
  carrier := graph
  declarations := ∅
  className _ := "Reserved"
  mapName e := nomatch e
  predefined v := some v
  mode e := nomatch e
  wellFormed :=
    { predefined_name := by intros; rfl
      user_name := by intro _ h; cases h
      unique_predefined := by intro _ _ _ h k; exact Option.some.inj (h.trans k.symm)
      inclusion_name := by intro _ _ e; exact e.elim
      inclusion_decl := by intro _ _ e; exact e.elim
      ordinary_decl := by intro _ _ e; exact e.elim }

-- Full declarations supply the defaults for the actual inclusion maps.
def inclusionDiagram : CDOver Vocabulary.builtins registry where
  carrier := BendTaggedExtentsExamples.graph
  declarations := Set.univ
  className _ := "Reserved"
  mapName _ := "isA"
  predefined v := some v
  mode _ := .inclusion
  wellFormed :=
    { predefined_name := by intros; rfl
      user_name := by intro _ h; cases h
      unique_predefined := by intro _ _ _ h k; exact Option.some.inj (h.trans k.symm)
      inclusion_name := by intros; rfl
      inclusion_decl := by intros; trivial
      ordinary_decl := by intro _ _ _ h; cases h }

def singletonObject : extent diagram .sing := ⟨vertex diagram false,⟨false,rfl⟩,false,rfl,rfl⟩
def domainObject : extent diagram .dom := ⟨vertex diagram true,⟨true,rfl⟩,true,rfl,rfl⟩
def reservedObject : extent BendTaggedExtentsExamples.diagram .predefStr :=
  ⟨text BendTaggedExtentsExamples.diagram "Reserved",true,rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem names_valid : NameDiscipline (names diagram) (nameBinding.comp (encode diagram)) :=
  name_discipline diagram

-- [proof->req~formalcd-realization-boundaries~1]
theorem distinct_identifiers_same_name : (names diagram).name (vertex diagram false) =
    (names diagram).name (vertex diagram true) ∧
    (names diagram).identifier (vertex diagram false) ≠ (names diagram).identifier (vertex diagram true) :=
  ⟨rfl,by change (some false : Option Bool) ≠ some true; decide⟩

def number (b : Bool) : Nat := if b then 1 else 0

def identifierNumber : Option Bool → Nat
  | none => 2
  | some b => number b

def readClass : Ambient diagram → Nat
  | .vertex v => number v
  | _ => 2

def readText : Ambient BendTaggedExtentsExamples.diagram → String
  | .text s => s
  | _ => ""

def observations : List Nat :=
  [number ((names diagram).name (vertex diagram false) == "Reserved"),
   number ((names diagram).name (vertex diagram true) == "Reserved"),
   number ((names diagram).name (symbol diagram (.cover 42)) == ""),
   identifierNumber ((names diagram).identifier (vertex diagram false)),
   identifierNumber ((names diagram).identifier (vertex diagram true)),
   readClass singletonObject.val,readClass domainObject.val,
   number (readText reservedObject.val == "Reserved"),
   number ((names BendTaggedExtentsExamples.diagram).name (vertex BendTaggedExtentsExamples.diagram false) == "User"),
   number ((names BendTaggedExtentsExamples.diagram).name (vertex BendTaggedExtentsExamples.diagram true) == "User"),
   number ((names inclusionDiagram).name (arrow inclusionDiagram ⟨false,true,BendTaggedExtentsExamples.Edge.first⟩) == "isA")]

-- [itest->req~formalcd-metamodel-realization~1]
theorem observations_expected : observations = [1,1,1,0,1,0,1,1,1,1,1] := rfl

end FormalCD.BendCanonicalNamesExamples
