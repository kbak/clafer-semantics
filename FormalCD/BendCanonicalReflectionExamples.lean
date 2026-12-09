module

public import FormalCD.BendCanonicalRestrictionsExamples

/-! Independent ordinary satisfaction oracles for the canonical restrictions.
The candidate mutation changes the actual source action of a typed unary span,
keeping both original link identities, its target action and its Total symbol.
-/

@[expose] public section
namespace FormalCD.BendCanonicalReflectionExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization
namespace Boundary
open BendCanonicalRestrictionsExamples

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_total_satisfied :
    (interpretation (context emptySource)).Satisfies (encode emptySource) (declaration .argsTotal) :=
  empty_total
-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_key_satisfied :
    (interpretation (context emptySource)).Satisfies (encode emptySource) literalKey := empty_key
-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_total_satisfied :
    (interpretation (context positive)).Satisfies (encode positive) (declaration .argsTotal) := positive_total
-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_key_satisfied :
    (interpretation (context positive)).Satisfies (encode positive) literalKey := positive_key
-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_total_rejected :
    ¬ (interpretation (context zero)).Satisfies (encode zero) (declaration .argsTotal) := declared_zero_not_total
-- [proof->req~formalcd-formula-identity~1]
theorem collision_key_rejected :
    ¬ (interpretation (context collision)).Satisfies (encode collision) literalKey :=
  BendCanonicalRestrictionsExamples.collision_key_rejected
-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_set_rejected :
    ¬ (Predicates.interpretation _).Satisfies (encode positive)
      ⟨.setValued,FormalCD.arrowBinding Edge.args⟩ := repeated_not_setValued

/-- Complete occurrence identities remain distinct although target values repeat. -/
-- [proof->req~span-representation~1]
theorem original_occurrences : occurrences.Nodup ∧
    (∀ a : ArrowData Metamodel.Realization.Examples.positionGraph, a ∈ occurrences) ∧
    occurrences.length = 2 := ⟨occurrences_nodup,occurrences_complete,rfl⟩

end Boundary

namespace Mutation

def sourceValue (collapse b : Bool) : Bool := if collapse then false else b

def sourceExtent : Set Bool := Set.univ
def targetExtent : Set Bool := {false}

-- [impl->req~predicate-unary-maps~1]
def candidate (collapse : Bool) : Span sourceExtent targetExtent where
  Link := Bool
  source b := ⟨sourceValue collapse b,Set.mem_univ _⟩
  target _ := ⟨false,rfl⟩

/-- Both branches are actual typed full diagrams with the same Total symbol. -/
def diagram (collapse : Bool) : Arity.unary ⥤q semanticGraph Bool where
  obj | .source => sourceExtent | .target => targetExtent
  map | .arrow => candidate collapse

def Holds (collapse : Bool) : Prop := diagram collapse ∈ (Predicates.interpretation Bool).meaning .total

-- [proof->req~predicate-unary-maps~1]
theorem total_exact (collapse : Bool) : Holds collapse ↔ collapse = false := by
  cases collapse
  · constructor
    · intro _; rfl
    · intro _ x; exact ⟨x.val,Subtype.ext rfl⟩
  · constructor
    · intro total
      obtain ⟨b,same⟩ := total ⟨true,Set.mem_univ _⟩
      cases congrArg Subtype.val same
    · intro same; cases same

-- [proof->req~formalcd-realization-boundaries~1]
theorem original_total : Holds false := (total_exact false).mpr rfl
-- [proof->req~formalcd-realization-boundaries~1]
theorem collapsed_rejected : ¬ Holds true := fun h => Bool.noConfusion ((total_exact true).mp h)

-- The source support is fixed, as are the original link identities and targets.
-- [proof->req~span-representation~1]
theorem identities_retained : (candidate false).Link = (candidate true).Link := rfl
-- [proof->req~formalcd-formula-identity~1]
theorem target_retained (b : Bool) : (candidate false).target b = (candidate true).target b := rfl

def fiber (collapse source : Bool) : List Bool :=
  [false,true].filter (fun b => ((candidate collapse).source b).val == source)

-- [proof->req~span-family-correspondence~1]
theorem fiber_exact (collapse source b : Bool) : b ∈ fiber collapse source ↔
    ((candidate collapse).source b).val = source := by
  cases collapse <;> cases source <;> cases b <;> decide

-- [proof->req~span-representation~1]
theorem fiber_nodup (collapse source : Bool) : (fiber collapse source).Nodup :=
  (by decide : ([false,true] : List Bool).Nodup).filter _

-- [proof->req~predicate-unary-maps~1]
theorem fiber_counts : [(fiber false false).length,(fiber false true).length] = [1,1] ∧
    [(fiber true false).length,(fiber true true).length] = [2,0] := ⟨rfl,rfl⟩

end Mutation

inductive Status (P : Prop) where
  | accepted : P → Status P
  | rejected : (¬P) → Status P

def report {P : Prop} : Status P → Nat
  | .accepted _ => 1
  | .rejected _ => 0

def observations (collapse : Bool := false) : List Nat :=
  [report (.accepted Boundary.empty_total_satisfied),
   report (.accepted Boundary.empty_key_satisfied),
   report (.accepted Boundary.repeated_total_satisfied),
   report (.accepted Boundary.repeated_key_satisfied),
   report (.rejected Boundary.zero_total_rejected),
   report (.rejected Boundary.collision_key_rejected),
   report (.rejected Boundary.repeated_set_rejected),
   BendCanonicalRestrictionsExamples.occurrences.length,
   (Mutation.fiber collapse false).length,(Mutation.fiber collapse true).length]

-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations false = [1,1,1,1,0,0,0,2,1,1] := rfl
-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_expected : observations true = [1,1,1,1,0,0,0,2,2,0] := rfl

end FormalCD.BendCanonicalReflectionExamples
