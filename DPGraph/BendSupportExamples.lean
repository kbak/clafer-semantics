module

public import DPGraph.BendSupport

/-! Boundary witnesses for support identities and the adopted Q1 criteria. -/

@[expose] public section
namespace DPGraph.BendSupportExamples
open BendSupport

abbrev parallel := BendComposition.Fixture.parallel

def duplicate : Presentation parallel Unit where
  key _ := ()
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [proof->req~span-examples~1]
theorem same_link : duplicate.present false = duplicate.present true :=
  (duplicate.present_eq_iff false true).mpr rfl

/-- Supports are witnesses, not a multiplicity count. -/
theorem one_identity (x y : duplicate.toSpan.Link) : x = y :=
  Subtype.ext (Subsingleton.elim x.val y.val)

def parallelKeys : Presentation parallel Bool where
  key := id
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [proof->req~span-examples~1]
theorem parallel_not_injective : ¬ parallelKeys.Injective := by
  intro h
  exact Bool.false_ne_true (h false true rfl rfl)

abbrev incoming := BendComposition.Fixture.incoming
abbrev outgoing := BendComposition.Fixture.outgoing

-- [proof->req~span-examples~1]
theorem inconsistent_key_rejected (p : Presentation incoming Unit) : False :=
  Bool.false_ne_true (p.target_respects false true (Subsingleton.elim _ _))

-- [proof->req~span-examples~1]
theorem two_paths_not_unique : ¬ UniqueIntermediate incoming.red outgoing.red := by
  intro h
  exact Bool.false_ne_true (h ⟨false,rfl,rfl⟩ ⟨false,rfl,rfl⟩ ⟨true,rfl,rfl⟩ ⟨true,rfl,rfl⟩)

theorem second_single : SingleValued outgoing.red := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

-- [proof->req~span-examples~1]
theorem single_second_insufficient : SingleValued outgoing.red ∧ ¬ UniqueIntermediate incoming.red outgoing.red :=
  ⟨second_single,two_paths_not_unique⟩

theorem one_intermediate : UniqueIntermediate parallel.red (Span.identity Unit).red := by
  intro _ _ _ _ _ _ _ _
  exact Subsingleton.elim _ _

-- [proof->req~span-examples~1]
theorem parallel_comp_not_injective : ¬ (parallel.comp (Span.identity Unit)).JointlyInjective := by
  intro h
  have he := h (show ((parallel.comp (Span.identity Unit)).source ⟨(false,()),rfl⟩,
    (parallel.comp (Span.identity Unit)).target ⟨(false,()),rfl⟩) =
    ((parallel.comp (Span.identity Unit)).source ⟨(true,()),rfl⟩,
    (parallel.comp (Span.identity Unit)).target ⟨(true,()),rfl⟩) from rfl)
  exact Bool.false_ne_true (congrArg (fun p => p.val.1) he)

abbrev partialFirst : Span Bool Bool where
  Link := Unit
  source _ := false
  target _ := true

abbrev infiniteSecond : Span Bool Nat where
  Link := Nat
  source _ := true
  target := id

theorem partial_single : SingleValued partialFirst.red := by
  rintro a b b' ⟨_,_,h⟩ ⟨_,_,h'⟩
  exact h.symm.trans h'

-- [proof->req~span-examples~1]
theorem no_true_source (b : Bool) : ¬ partialFirst.red true b := by
  rintro ⟨_,h,_⟩
  exact Bool.false_ne_true h

def infinitePath (n : Nat) : (partialFirst.comp infiniteSecond).Link := ⟨((),n),rfl⟩

-- [proof->req~span-examples~1]
theorem infinite_index (n : Nat) : (infinitePath n).val.2 = n := rfl

theorem partial_unique : UniqueIntermediate partialFirst.red infiniteSecond.red :=
  uniqueIntermediate_of_singleValued partial_single

-- [proof->req~span-examples~1]
theorem empty_composite (p : (BendComposition.Fixture.emptyFirst.comp BendComposition.Fixture.emptySecond).Link) : False :=
  Bool.false_ne_true p.property

def observations : List Nat := [BendSpan.Fixture.tag false,BendSpan.Fixture.tag true,(infinitePath 5).val.2]

end DPGraph.BendSupportExamples
