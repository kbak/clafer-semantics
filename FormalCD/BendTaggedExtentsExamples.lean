module

public import FormalCD.Metamodel.Realization.Encoding

/-! Independent ordinary-CD witnesses for the tagged-extent comparison.
Uses the established canonical encoding directly; no Bend carrier definition
or new correspondence theorem supplies the expected observations. -/

@[expose] public section
namespace FormalCD.BendTaggedExtentsExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

inductive Edge : Bool → Bool → Type
  | first : Edge false true
  | second : Edge false true
instance : Quiver Bool := ⟨Edge⟩
abbrev graph : Quiv := Quiv.of Bool

def registry : Registry where
  Id := Bool
  name _ := "Reserved"
  kind | false => .singleton | true => .primitive

-- [impl->req~formalcd-realization-boundaries~1]
def diagram : CDOver Vocabulary.builtins registry where
  carrier := graph
  declarations := ∅
  className _ := "User"
  mapName _ := "edge"
  predefined _ := none
  mode _ := .bag
  wellFormed :=
    { predefined_name := by intro _ _ h; cases h
      user_name := by
        rintro _ _ ⟨_,h⟩
        exact (by decide : "Reserved" ≠ "User") h
      unique_predefined := by intro _ _ _ h; cases h
      inclusion_name := by intro _ _ _ h; cases h
      inclusion_decl := by intro _ _ _ h; cases h
      ordinary_decl := by intro _ _ _ h; cases h }

-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_names : diagram.className false = diagram.className true ∧
    registry.name false = registry.name true := ⟨rfl,rfl⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem parallel_identity : (⟨false,true,Edge.first⟩ : ArrowData graph) ≠ ⟨false,true,Edge.second⟩ := by
  intro same
  cases same

-- [proof->req~formalcd-realization-boundaries~1]
theorem no_predefined : extent diagram .predef = ∅ := by
  ext x
  constructor
  · rintro ⟨⟨v,rfl⟩,i,hi⟩
    cases hi
  · simp

-- [proof->req~formalcd-realization-boundaries~1]
theorem unrealized_reserved : text diagram (registry.name true) ∈ extent diagram .predefStr := ⟨true,rfl⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem exactly_reserved : extent diagram .predefStr = {text diagram "Reserved"} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; rfl
  · rintro rfl; exact ⟨true,rfl⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_formulas : IsEmpty (Declared diagram) := ⟨fun x => x.property⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem unused_symbols (s : Symbol) : symbol diagram s ∈ extent diagram .signature := ⟨s,rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem all_strings (s : String) : text diagram s ∈ extent diagram .string := ⟨s,rfl⟩

def readName : Ambient diagram → String
  | .text s => s
  | _ => ""
def readClass : Ambient diagram → Bool
  | .vertex v => v
  | _ => false
def edgeFlag {a b : Bool} : Edge a b → Nat
  | .first => 0
  | .second => 1
def readArrow : Ambient diagram → Nat
  | .arrow e => edgeFlag e.2.2
  | _ => 0
def readArity : Ambient diagram → Nat
  | .symbol (.cover n) => n
  | _ => 0

def reservedObject : extent diagram .predefStr :=
  ⟨text diagram (registry.name true),unrealized_reserved⟩
def classObject : extent diagram .class := ⟨vertex diagram true, true,rfl⟩
def arrowObject : extent diagram .map := ⟨arrow diagram ⟨false,true,Edge.second⟩,⟨false,true,Edge.second⟩,rfl⟩
def symbolObject : extent diagram .signature := ⟨symbol diagram (.cover 42),unused_symbols _⟩
def stringObject : extent diagram .string := ⟨text diagram "π🚀",all_strings _⟩

def observations : List Nat :=
  [if readName reservedObject.val == "Reserved" then 1 else 0,
   if readClass classObject.val then 1 else 0,
   readArrow arrowObject.val,
   if (diagram.predefined true).isSome then 1 else 0,
   readArity symbolObject.val,
   if readName stringObject.val == "π🚀" then 1 else 0]

-- [itest->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations = [1,1,1,0,42,1] := rfl

end FormalCD.BendTaggedExtentsExamples
