module

public import DPGraph.BendSupport
public import DPGraph.Predicates.Examples

/-!
# Literal inclusion boundaries

SoSyM A.1/Table 2 and §6.1.1. These ordinary subtype spans independently
distinguish ambient identity from an injective permutation. Duplicate supports
are allowed only when they represent one link. Infinite and empty sources use
the same inclusion contract as the finite comparison witnesses.
-/

@[expose] public section

namespace DPGraph.BendInclusionExamples

open BendSupport

def select (move x : Bool) : Bool := if move then !x else x

def selected (move : Bool) : Span (Set.univ : Set Bool) (Set.univ : Set Bool) where
  Link := Bool
  source x := ⟨x,trivial⟩
  target x := ⟨select move x,trivial⟩

-- [proof->req~predicate-examples~1]
theorem literal_inclusion : Predicates.Inclusion (selected false) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y h
    exact congrArg Subtype.val h
  · intro a
    exact ⟨a.val,Subtype.ext rfl⟩
  · intro x
    rfl

-- [proof->req~predicate-examples~1]
theorem moving_not_inclusion : ¬ Predicates.Inclusion (selected true) :=
  fun h => Bool.false_ne_true (h.2 false).symm

theorem moving_target_injective : Function.Injective (selected true).target := by
  intro x y h
  have hv := congrArg Subtype.val h
  cases x <;> cases y <;> simp_all [selected,select]

def candidate (move : Bool) : Bool := !move

-- [proof->req~predicate-unary-maps~1]
theorem candidate_spec (move : Bool) :
    candidate move = true ↔ Predicates.Inclusion (selected move) := by
  cases move
  · exact ⟨fun _ => literal_inclusion,fun _ => rfl⟩
  · exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (moving_not_inclusion h).elim⟩

def duplicateSpan : Span (Set.univ : Set Unit) (Set.univ : Set Unit) where
  Link := Bool
  source _ := ⟨(),trivial⟩
  target _ := ⟨(),trivial⟩

def duplicate : Presentation duplicateSpan Unit where
  key _ := ()
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [proof->req~predicate-examples~1]
theorem duplicate_inclusion : Predicates.Inclusion duplicate.toSpan := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y _
    exact Subtype.ext (Subsingleton.elim _ _)
  · intro a
    exact ⟨duplicate.present false,Subtype.ext (Subsingleton.elim _ _)⟩
  · intro x
    exact Subsingleton.elim _ _

-- [proof->req~predicate-examples~1]
theorem distinct_not_inclusion : ¬ Predicates.Inclusion duplicateSpan :=
  fun h => Bool.false_ne_true (h.1.1 (show duplicateSpan.source false = duplicateSpan.source true from rfl))

abbrev empty := Predicates.Examples.literal (Set.empty_subset (Set.univ : Set Bool))

-- [proof->req~predicate-examples~1]
theorem empty_inclusion : Predicates.Inclusion empty := Predicates.Examples.literal_inclusion _

def infinite := Predicates.Examples.literal (Set.Subset.refl (Set.univ : Set Nat))

-- [proof->req~predicate-examples~1]
theorem infinite_inclusion : Predicates.Inclusion infinite := Predicates.Examples.literal_inclusion _

def infiniteTarget (n : Nat) : Nat := (infinite.target ⟨n,trivial⟩).val

-- [proof->req~predicate-examples~1]
theorem infinite_target (n : Nat) : infiniteTarget n = n := rfl

def duplicateTarget (_ : Unit) : Unit := ()

-- [proof->req~predicate-examples~1]
theorem duplicate_target_exact (u : Unit) :
    (duplicate.toSpan.target (duplicate.present false)).val = duplicateTarget u := rfl

def properTarget : Bool :=
  (Predicates.Examples.properInclusion.target ⟨false,by simp⟩).val

def observations : List Nat :=
  [BendSpan.Fixture.tag (candidate false),
   BendSpan.Fixture.tag (candidate true),
   BendSpan.Fixture.tag ((selected false).target false).val,
   BendSpan.Fixture.tag ((selected false).target true).val,
   infiniteTarget 5,
   BendSpan.Fixture.tag (duplicateTarget () == ()),
   BendSpan.Fixture.tag properTarget]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [1,0,0,1,5,1,0] := rfl

end DPGraph.BendInclusionExamples
