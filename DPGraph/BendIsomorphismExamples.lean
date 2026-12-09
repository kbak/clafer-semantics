module

public import DPGraph.BendUnaryExamples

/-!
# Semantic isomorphism boundaries

SoSyM B.1 Definition 2 and A.1/Table 2. Isomorphisms preserve link identities,
not the number of supporting witnesses or the unused part of a key carrier.
These ordinary span examples independently describe the native observations.
-/

@[expose] public section

namespace DPGraph.BendIsomorphismExamples

open BendSupport

abbrev parallel (H : Type) : Span Unit Unit where
  Link := H
  source _ := ()
  target _ := ()

def duplicate : Presentation (parallel Bool) Unit where
  key _ := ()
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

def unused : Presentation (parallel Bool) Nat where
  key _ := 0
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [proof->req~span-examples~1]
def duplicateIso : Span.Iso duplicate.toSpan (parallel Unit) where
  equiv :=
    { toFun := fun _ => ()
      invFun := fun _ => duplicate.present false
      left_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ => Subsingleton.elim _ _ }
  source_eq _ := Subsingleton.elim _ _
  target_eq _ := Subsingleton.elim _ _

-- [proof->req~span-examples~1]
def unusedIso : Span.Iso unused.toSpan (parallel Unit) where
  equiv :=
    { toFun := fun _ => ()
      invFun := fun _ => unused.present false
      left_inv := by
        intro x
        apply Subtype.ext
        obtain ⟨h, hh⟩ := x.property
        exact hh
      right_inv := fun _ => Subsingleton.elim _ _ }
  source_eq _ := Subsingleton.elim _ _
  target_eq _ := Subsingleton.elim _ _

-- [proof->req~span-examples~1]
def swap : Span.Iso (parallel Bool) (parallel Bool) where
  equiv :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  source_eq _ := rfl
  target_eq _ := rfl

def twice : Span.Iso (parallel Bool) (parallel Bool) := swap.trans swap

-- [proof->req~span-examples~1]
theorem no_parallel_singleton (e : Span.Iso (parallel Bool) (parallel Unit)) : False :=
  Bool.false_ne_true (e.equiv.injective (Subsingleton.elim _ _))

-- [proof->req~span-examples~1]
theorem no_duplicate_parallel (e : Span.Iso duplicate.toSpan (parallel Bool)) : False := by
  apply Bool.false_ne_true
  apply e.equiv.symm.injective
  exact Subtype.ext (Subsingleton.elim _ _)

def emptyIso : Span.Iso (parallel Empty) (parallel Empty) := Span.Iso.refl _

-- [proof->req~span-examples~1]
theorem empty_has_no_link (x : (parallel Empty).Link) : False := Empty.elim x

def infiniteIso : Span.Iso (parallel Nat) (parallel Nat) := Span.Iso.refl _

-- [proof->req~span-examples~1]
theorem infinite_action (n : Nat) : infiniteIso.equiv n = n := rfl

-- [proof->req~span-examples~1]
theorem swap_roundtrip (b : Bool) : swap.equiv.symm (swap.equiv b) = b :=
  swap.equiv.symm_apply_apply b

def candidate (b : Bool) : Bool := !b

-- [proof->req~span-examples~1]
theorem candidate_reflects (x y : Bool) (h : candidate x = candidate y) : x = y :=
  by cases x <;> cases y <;> simp_all [candidate]

def duplicateBackward (_ : Unit) : Bool := false

def duplicateForward (_ : Bool) : Unit := ()

-- [proof->req~span-examples~1]
theorem duplicate_forward_exact (x : Bool) :
    duplicateIso.equiv (duplicate.present x) = duplicateForward x := rfl

-- [proof->req~span-examples~1]
theorem duplicate_backward_exact (u : Unit) :
    duplicateIso.symm.equiv u = duplicate.present (duplicateBackward u) := rfl

-- [proof->req~span-examples~1]
theorem unused_backward_exact (u : Unit) :
    unusedIso.symm.equiv u = unused.present (duplicateBackward u) := rfl

def observations : List Nat :=
  [BendSpan.Fixture.tag (candidate false),
   BendSpan.Fixture.tag (candidate true),
   BendSpan.Fixture.tag (swap.equiv false),
   BendSpan.Fixture.tag (twice.equiv true),
   infiniteIso.equiv 5,
   BendSpan.Fixture.tag (duplicateForward true == ()),
   unused.key (duplicateBackward ())]

-- [proof->req~span-examples~1]
theorem observations_eq : observations = [1,0,1,1,5,1,0] := rfl

end DPGraph.BendIsomorphismExamples
