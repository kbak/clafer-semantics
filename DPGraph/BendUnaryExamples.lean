module

public import DPGraph.BendUnary
public import DPGraph.BendSupportExamples

/-!
# Unary map boundaries

SoSyM A.1/Table 2, §6.1.1 and B.1 Theorem 2. These witnesses distinguish
semantic links from supports and reachable values. The finite executable
comparison checks source/key functions independently of the target function;
the mathematical predicates also cover empty and infinite carriers.
-/

@[expose] public section

namespace DPGraph.BendUnaryExamples

open BendSupport

abbrev duplicate := BendSupportExamples.duplicate
abbrev parallel := BendSupportExamples.parallelKeys
abbrev incoming := raw BendSupportExamples.incoming
abbrev outgoing := raw BendSupportExamples.outgoing

-- [proof->req~predicate-examples~1]
theorem duplicate_total : BendUnary.Total duplicate := by
  intro a
  cases a
  exact ⟨false,rfl⟩

theorem duplicate_single : BendUnary.SingleValued duplicate := fun _ _ _ => rfl

theorem duplicate_set : BendUnary.SetValued duplicate :=
  BendUnary.singleValued_setValued duplicate duplicate_single

-- [proof->req~predicate-examples~1]
theorem parallel_total : BendUnary.Total parallel := by
  intro a
  cases a
  exact ⟨false,rfl⟩

theorem parallel_not_single : ¬ BendUnary.SingleValued parallel :=
  fun h => Bool.false_ne_true (h false true rfl)

theorem parallel_not_set : ¬ BendUnary.SetValued parallel :=
  BendSupportExamples.parallel_not_injective

/-- One reachable target value does not imply one link. -/
-- [proof->req~predicate-examples~1]
theorem parallel_target_unique : DPGraph.SingleValued parallel.toSpan.red := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

theorem relation_single_insufficient :
    DPGraph.SingleValued parallel.toSpan.red ∧ ¬ BendUnary.SingleValued parallel :=
  ⟨parallel_target_unique,parallel_not_single⟩

-- [proof->req~predicate-examples~1]
theorem incoming_total : BendUnary.Total incoming := by
  intro a
  cases a
  exact ⟨false,rfl⟩

theorem incoming_set : BendUnary.SetValued incoming := fun _ _ _ ht => ht

theorem incoming_not_single : ¬ BendUnary.SingleValued incoming :=
  fun h => Bool.false_ne_true (h false true rfl)

-- [proof->req~predicate-examples~1]
theorem outgoing_total : BendUnary.Total outgoing := fun a => ⟨a,rfl⟩

theorem outgoing_single : BendUnary.SingleValued outgoing := fun _ _ hs => hs

theorem outgoing_set : BendUnary.SetValued outgoing :=
  BendUnary.singleValued_setValued outgoing outgoing_single

/-- Equal targets at different sources are permitted by single-valuedness. -/
theorem outgoing_repeated_target :
    outgoing.key false ≠ outgoing.key true ∧
      BendSupportExamples.outgoing.target false = BendSupportExamples.outgoing.target true :=
  ⟨Bool.false_ne_true,rfl⟩

def emptySpan : Span Unit Unit where
  Link := Empty
  source := Empty.elim
  target := Empty.elim

abbrev emptyHead := raw emptySpan
abbrev emptySource := raw (Span.identity Empty)

-- [proof->req~predicate-examples~1]
theorem empty_single : BendUnary.SingleValued emptyHead := fun x => Empty.elim x

theorem empty_set : BendUnary.SetValued emptyHead :=
  BendUnary.singleValued_setValued emptyHead empty_single

theorem empty_not_total : ¬ BendUnary.Total emptyHead := by
  intro h
  obtain ⟨x,_⟩ := h ()
  exact Empty.elim x

-- [proof->req~predicate-examples~1]
theorem empty_source_total : BendUnary.Total emptySource := fun a => Empty.elim a

theorem empty_source_single : BendUnary.SingleValued emptySource := fun x => Empty.elim x

theorem empty_source_set : BendUnary.SetValued emptySource :=
  BendUnary.singleValued_setValued emptySource empty_source_single

abbrev infinite := raw (Span.identity Nat)

-- [proof->req~predicate-examples~1]
theorem infinite_total : BendUnary.Total infinite := fun n => ⟨n,rfl⟩

theorem infinite_single : BendUnary.SingleValued infinite := fun _ _ hs => hs

theorem infinite_set : BendUnary.SetValued infinite :=
  BendUnary.singleValued_setValued infinite infinite_single

def infiniteIndex (n : Nat) : Nat := infinite.key n

-- [proof->req~predicate-examples~1]
theorem infinite_index (n : Nat) : infiniteIndex n = n := rfl

/-- Decide the link-sensitive specification directly on two supports. -/
-- [impl->req~predicate-examples~1]
def singleCheck (source key : Bool → Bool) : Bool :=
  decide (∀ x y : Bool, source x = source y → key x = key y)

-- [proof->req~predicate-unary-maps~1]
theorem singleCheck_spec (source key : Bool → Bool) :
    singleCheck source key = true ↔ ∀ x y : Bool, source x = source y → key x = key y := by
  simp only [singleCheck,decide_eq_true_eq]

def finiteSpan (source target : Bool → Bool) : Span Bool Bool where
  Link := Bool
  source := source
  target := target

def checkPresentation {source target : Bool → Bool}
    (p : Presentation (finiteSpan source target) Bool) : Bool := singleCheck source p.key

-- [proof->req~predicate-unary-maps~1]
theorem checkPresentation_exact {source target : Bool → Bool}
    (p : Presentation (finiteSpan source target) Bool) :
    checkPresentation p = true ↔ BendUnary.SingleValued p := singleCheck_spec source p.key

-- [proof->req~predicate-unary-maps~1]
theorem checkPresentation_semantics {source target : Bool → Bool}
    (p : Presentation (finiteSpan source target) Bool) :
    checkPresentation p = true ↔ Predicates.SingleValued p.toSpan :=
  (checkPresentation_exact p).trans (BendUnary.singleValued_exact p)

abbrev parallelBool := raw (finiteSpan (fun _ => false) (fun _ => false))

def duplicateBool : Presentation (finiteSpan (fun _ => false) (fun _ => false)) Bool where
  key _ := false
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

abbrev splitBool := raw (finiteSpan (fun _ => false) id)
abbrev repeatedBool := raw (finiteSpan id (fun _ => false))

def observations : List Nat :=
  [BendSpan.Fixture.tag (checkPresentation parallelBool),
   BendSpan.Fixture.tag (checkPresentation duplicateBool),
   BendSpan.Fixture.tag (checkPresentation splitBool),
   BendSpan.Fixture.tag (checkPresentation repeatedBool),
   infiniteIndex 5]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [0,1,0,1,5] := rfl

end DPGraph.BendUnaryExamples
