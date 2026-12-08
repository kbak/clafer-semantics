module

public import DPGraph.Semantics

/-!
# Graph binding observations

SoSyM Appendix 2 Definitions 6–8 and 10, and satisfaction preceding Theorem 3.
Concrete correspondence witnesses for Bend's generic graph foundation. The arity
has an isolated vertex and two parallel arrows. Target graph maps may identify
vertices while preserving distinct arrow observations. No cross-language
encoding equivalence is asserted by this finite comparison.
-/

@[expose] public section
namespace DPGraph.BendFoundation
open CategoryTheory

inductive Vertex where
  | source | target | isolated

inductive Arrow : Vertex → Vertex → Type where
  | first : Arrow .source .target
  | second : Arrow .source .target

instance : Quiver Vertex := ⟨Arrow⟩
instance : Quiver Nat := ⟨fun _ _ => Nat⟩

abbrev signature : Signature where
  Symbol := Unit
  arity _ := Quiv.of Vertex

abbrev carrier : Quiv := Quiv.of Nat

-- [impl->req~dpgraph-core~1]
def binding : Quiv.of Vertex ⥤q carrier where
  obj
    | .source => (0 : Nat)
    | .target => (1 : Nat)
    | .isolated => (2 : Nat)
  map
    | .first => (0 : Nat)
    | .second => (1 : Nat)

def formula : Formula signature carrier := ⟨(), binding⟩

def mapping (collapse : Bool) (vshift eshift : Nat) : carrier ⥤q carrier where
  obj n := if collapse then (0 : Nat) else Nat.add n vshift
  map label := Nat.add label eshift

def model : carrier ⥤q carrier where
  obj n := Nat.mul n 2
  map label := Nat.add label 5

def interpretation : Interpretation signature carrier where
  meaning _ := {b | @Eq Nat (b.obj .isolated) 4 ∧ @Eq Nat (b.map Arrow.second) 6}

def verdict (collapse : Bool) (vshift eshift : Nat) : Bool :=
  let b := ((formula.translate (mapping collapse vshift eshift)).binding).comp model
  (Nat.beq (b.obj .isolated) 4) && (Nat.beq (b.map Arrow.second) 6)

-- [proof->req~dpgraph-interpretation~1]
theorem verdict_correct (collapse : Bool) (vshift eshift : Nat) :
    verdict collapse vshift eshift = true ↔
      interpretation.Satisfies model (formula.translate (mapping collapse vshift eshift)) := by
  have reflected (a b : Nat) :
      (Nat.beq a 4 && Nat.beq b 6) = true ↔ a = 4 ∧ b = 6 := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
  exact reflected _ _

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction_translation (collapse : Bool) (vshift eshift : Nat) :
    interpretation.Satisfies model (formula.translate (mapping collapse vshift eshift)) ↔
      interpretation.Satisfies ((mapping collapse vshift eshift).comp model) formula :=
  interpretation.satisfies_translate formula (mapping collapse vshift eshift) model

/-- Observe all arity vertices and both arrow occurrences, then the decision. -/
def observations (collapse : Bool) (vshift eshift : Nat) : List Nat :=
  let b := ((formula.translate (mapping collapse vshift eshift)).binding).comp model
  [b.obj .source, b.obj .target, b.obj .isolated,
   b.map Arrow.first, b.map Arrow.second, if verdict collapse vshift eshift then 1 else 0]

-- [utest->req~dpgraph-core~1]
-- [utest->req~dpgraph-interpretation~1]
theorem witnesses :
    observations false 0 0 = [0,2,4,5,6,1] ∧
    observations true 0 0 = [0,0,0,5,6,0] ∧
    observations false 1 2 = [2,4,6,7,8,0] := by
  constructor
  · rfl
  constructor <;> rfl

end DPGraph.BendFoundation
