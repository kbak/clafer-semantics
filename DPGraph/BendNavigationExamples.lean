module

public import DPGraph.Predicates.Navigation
public import DPGraph.Predicates.Finite

/-! Independent ordinary-span witnesses for Appendix 4 navigation and Q1. -/
@[expose] public section
namespace DPGraph.BendNavigationExamples

abbrev Sources := ({false} : Set Bool)
abbrev Objects := (Set.univ : Set Bool)
def parallel : Span Sources Objects where
  Link := Bool
  source _ := ⟨false,rfl⟩
  target _ := ⟨true,Set.mem_univ _⟩

def check (y : Bool) : Bool := [false,true].any (fun _ => y)

-- [proof->req~reusable-span-laws~1]
theorem image_exact (y : Bool) : y ∈ Predicates.navigationImage parallel {false} ↔ y = true := by
  constructor
  · rintro ⟨l,_,hy⟩
    exact hy.symm
  · rintro rfl
    exact ⟨false,rfl,rfl⟩

-- [proof->req~reusable-span-laws~1]
theorem checker_exact (y : Bool) : check y = true ↔ y ∈ Predicates.navigationImage parallel {false} := by
  rw [image_exact]
  cases y <;> decide

-- [proof->req~reusable-span-laws~1]
theorem parallel_not_single : ¬ Predicates.SingleValued parallel := by
  intro h
  have bad : (false : Bool) = true := h (a₁ := false) (a₂ := true) rfl
  cases bad

-- [proof->req~reusable-span-laws~1]
theorem parallel_not_one : ¬ Predicates.TargetMultiplicity ⟨1,.finite 1⟩ parallel := by
  intro h
  exact parallel_not_single ((Predicates.one_iff_total_single parallel).mp h).2

-- [proof->req~reusable-span-laws~1]
theorem unique_values (a : Sources) : ∃! b, parallel.red a b := by
  refine ⟨⟨true,Set.mem_univ _⟩,⟨false,?_,rfl⟩,?_⟩
  · exact Subtype.ext a.property.symm
  · rintro b ⟨l,hs,ht⟩
    exact ht.symm

def branching : Span Sources Objects where
  Link := Bool
  source _ := ⟨false,rfl⟩
  target b := ⟨b,Set.mem_univ _⟩

-- [proof->req~reusable-span-laws~1]
theorem branching_not_singleton : Predicates.navigationImage branching {false} ≠ {false} := by
  intro eq
  have mem : true ∈ Predicates.navigationImage branching {false} := ⟨true,rfl,rfl⟩
  rw [eq] at mem
  cases mem

def emptySpan : Span Sources Objects where
  Link := Empty
  source := Empty.elim
  target := Empty.elim

-- [proof->req~reusable-span-laws~1]
theorem empty_image : Predicates.navigationImage emptySpan {false} = ∅ := by
  ext y
  constructor
  · rintro ⟨l,_,_⟩
    exact l.elim
  · simp

abbrev Nats := (Set.univ : Set Nat)
def plusFive (n : Nats) : Nats := ⟨5+n.val,Set.mem_univ _⟩

-- [proof->req~reusable-span-laws~1]
theorem nat_function_image : Predicates.navigationImage (Span.ofFunction plusFive) {7} = {12} :=
  Predicates.navigationImage_function plusFive ⟨7,Set.mem_univ _⟩

def q : Span Unit Unit where
  Link := Fin 2
  source _ := ()
  target _ := ()

def r : Span Unit Unit := Span.ofFunction id

def sample : (q.comp r).Link := ⟨((1 : Fin 2),()),rfl⟩

-- [proof->req~reusable-span-laws~1]
theorem composite_first :
    ((Predicates.compositeFiber q r (fun a => ⟨a,rfl⟩) Function.injective_id () ⟨sample,rfl⟩).val : Fin 2) = (1 : Fin 2) := rfl

-- [proof->req~reusable-span-laws~1]
theorem composite_multiplicity (range : Predicates.Range) :
    Predicates.TargetMultiplicity range (q.comp r) ↔ Predicates.TargetMultiplicity range q :=
  Predicates.composite_multiplicity q r (fun a => ⟨a,rfl⟩) Function.injective_id range

def twoRight : Span Unit Bool where
  Link := Bool
  source _ := ()
  target _ := true

def joined (h : Fin 2) (k : Bool) : (q.comp twoRight).Link := ⟨(h,k),rfl⟩

-- [proof->req~reusable-span-laws~1]
theorem joined_identity (h h' : Fin 2) (k k' : Bool) : joined h k = joined h' k' ↔ h = h' ∧ k = k' := by
  constructor
  · intro eq
    have e := congrArg Subtype.val eq
    exact Prod.mk.inj e
  · rintro ⟨rfl,rfl⟩
    rfl

-- [proof->req~reusable-span-laws~1]
theorem finite_range : Predicates.InRange ⟨2,.finite 9⟩ (Fin 4) := by
  apply (Predicates.inRange_card _ _).mpr
  decide

-- [proof->req~reusable-span-laws~1]
theorem empty_range : Predicates.InRange ⟨0,.finite 0⟩ Empty := by
  apply (Predicates.inRange_card _ _).mpr
  decide

-- [proof->req~reusable-span-laws~1]
theorem finite_unbounded : Predicates.InRange ⟨3,.unbounded⟩ (Fin 4) := by
  apply (Predicates.inRange_card _ _).mpr
  decide

-- [proof->req~reusable-span-laws~1]
theorem invalid_lower : ¬ Predicates.InRange ⟨5,.unbounded⟩ (Fin 4) := by
  rw [Predicates.inRange_card]
  decide

def finiteUpper : Fin 4 ↪ Fin 9 where
  toFun x := ⟨x.val,Nat.lt_of_lt_of_le x.isLt (by decide)⟩
  inj' := by
    intro x y eq
    exact Fin.ext (congrArg (fun z : Fin 9 => z.val) eq)

/-- The semantic link carrier of the constant-key Nat presentation is Unit. -/
def unitUpper : Unit ↪ Fin 1 where
  toFun _ := 0
  inj' := by intro x y _; cases x; cases y; rfl

-- [proof->req~reusable-span-laws~1]
theorem singleton_bounds : Predicates.InRange ⟨1,.finite 1⟩ Unit := by
  refine ⟨⟨⟨fun _ => (),fun _ _ _ => Subsingleton.elim _ _⟩⟩,⟨unitUpper⟩⟩

def identityNat : Span Nats Nats := Span.ofFunction id

-- [proof->req~reusable-span-laws~1]
theorem literal_identity : Predicates.Inclusion identityNat :=
  ⟨⟨Function.injective_id,Function.surjective_id⟩,fun _ => rfl⟩

-- [proof->req~reusable-span-laws~1]
theorem normalized_source (n : Nats) :
    (Span.ofRelation (fun (a b : Nats) => a.val = b.val)).source
      ((Predicates.inclusionIso identityNat literal_identity).equiv n) = n :=
  (Predicates.inclusionIso identityNat literal_identity).source_eq n

def natIdentity : Span Nat Nat := Span.ofFunction id
def natConstant : Span Nat Unit := Span.ofFunction (fun _ => ())

private theorem identity_red {a b : Nat} (h : natIdentity.red a b) : a = b := by
  obtain ⟨l,hs,ht⟩ := h
  exact hs.symm.trans ht

-- [proof->req~reusable-span-laws~1]
theorem pair_key : Predicates.Key (Predicates.pairSpans natIdentity natConstant) := by
  apply (Predicates.pair_key_iff natIdentity natConstant Function.surjective_id Function.injective_id
    Function.surjective_id Function.injective_id).mpr
  intro a a' b c hq _ hq' _
  exact (identity_red hq).trans (identity_red hq').symm

-- [proof->req~reusable-span-laws~1]
theorem constants_not_key : ¬ Predicates.Key (Predicates.pairSpans natConstant natConstant) := by
  intro key
  have h := (Predicates.pair_key_iff natConstant natConstant Function.surjective_id Function.injective_id
    Function.surjective_id Function.injective_id).mp key
  have bad : (0 : Nat) = 1 := h 0 1 () () ⟨(0 : Nat),rfl,rfl⟩ ⟨(0 : Nat),rfl,rfl⟩ ⟨(1 : Nat),rfl,rfl⟩ ⟨(1 : Nat),rfl,rfl⟩
  cases bad

def boolValue (b : Bool) : Nat := if b then 1 else 0

def observations : List Nat :=
  [boolValue (check true),boolValue (check false),(plusFive ⟨7,Set.mem_univ _⟩).val,
   sample.val.1.val,2*(joined 1 true).val.1.val+boolValue (joined 1 true).val.2,
   (finiteUpper 3).val,(unitUpper ()).val]

end DPGraph.BendNavigationExamples
