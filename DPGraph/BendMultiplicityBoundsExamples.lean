module

public import DPGraph.BendSupport
public import DPGraph.Predicates.Examples

/-!
# Link-cardinality boundaries

SoSyM Table 3 and the accepted cardinal-bound contract. The executable check
independently tests the semantic identity image of two actual parallel supports.
The proofs use ordinary span fibers, including empty and infinite link types.
-/

@[expose] public section

namespace DPGraph.BendMultiplicityBoundsExamples

open BendSupport Predicates

def keyValue (two x : Bool) : Bool := if two then x else false

def parallel : Span Unit Unit := Predicates.Examples.copies Bool

def presentation (two : Bool) : Presentation parallel Bool where
  key := keyValue two
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

def upperOne : Range := ⟨0,.finite 1⟩

theorem one_value (x : (presentation false).toSpan.Link) : x.val = false := by
  obtain ⟨h,hh⟩ := x.property
  exact hh.symm.trans (by rfl)

def zeroLower (F : Type) : Fin 0 ↪ F :=
  ⟨Fin.elim0,fun i => Fin.elim0 i⟩

def oneUpper (a : Unit) : (presentation false).toSpan.toFamily.Index a ↪ Fin 1 where
  toFun _ := 0
  inj' x y _ := Subtype.ext (Subtype.ext ((one_value x.val).trans (one_value y.val).symm))

-- [proof->req~predicate-examples~1]
theorem one_multiplicity : TargetMultiplicity upperOne (presentation false).toSpan :=
  fun a => ⟨⟨zeroLower _⟩,⟨oneUpper a⟩⟩

-- [proof->req~predicate-examples~1]
theorem two_no_multiplicity : ¬ TargetMultiplicity upperOne (presentation true).toSpan := by
  intro h
  obtain ⟨_,⟨upper⟩⟩ := h ()
  let x : (presentation true).toSpan.toFamily.Index () := ⟨(presentation true).present false,rfl⟩
  let y : (presentation true).toSpan.toFamily.Index () := ⟨(presentation true).present true,rfl⟩
  have same := upper.injective (Subsingleton.elim (upper x) (upper y))
  exact Bool.false_ne_true (congrArg (fun z => z.val.val) same)

-- [proof->req~predicate-examples~1]
theorem equal_reductions : (presentation false).toSpan.red = (presentation true).toSpan.red :=
  (presentation false).red_eq.trans (presentation true).red_eq.symm

-- [proof->req~predicate-examples~1]
theorem link_count_not_reduction :
    (presentation false).toSpan.red = (presentation true).toSpan.red ∧
      TargetMultiplicity upperOne (presentation false).toSpan ∧
      ¬ TargetMultiplicity upperOne (presentation true).toSpan :=
  ⟨equal_reductions,one_multiplicity,two_no_multiplicity⟩

/-- Independently decide whether the actual two-support identity image has at most one element. -/
-- [impl->req~predicate-examples~1]
def check (two : Bool) : Bool := decide (∀ x y : Bool, keyValue two x = keyValue two y)

-- [proof->req~predicate-multiplicity~1]
theorem check_exact (two : Bool) : check two = true ↔ TargetMultiplicity upperOne (presentation two).toSpan := by
  cases two
  · exact ⟨fun _ => one_multiplicity,fun _ => rfl⟩
  · exact ⟨fun h => False.elim ((by decide : check true ≠ true) h),fun h => False.elim (two_no_multiplicity h)⟩

-- [proof->req~predicate-examples~1]
theorem exact_finite (n : Nat) : TargetMultiplicity ⟨n,.finite n⟩ (Predicates.Examples.copies (Fin n)) :=
  (Predicates.Examples.copies_finite_range n n n).mpr ⟨le_rfl,le_rfl⟩

-- [proof->req~predicate-examples~1]
theorem empty_fiber : TargetMultiplicity ⟨0,.finite 0⟩ (Predicates.Examples.copies (Fin 0)) := exact_finite 0

-- [proof->req~predicate-examples~1]
theorem reversal_outgoing : TargetMultiplicity upperOne Predicates.Examples.split.inverse := by
  intro a
  obtain ⟨_,hi⟩ := Predicates.Examples.split_source_one a
  exact ⟨⟨zeroLower _⟩,hi⟩

-- [proof->req~predicate-examples~1]
theorem reversal_incoming_fails : ¬ SourceMultiplicity upperOne Predicates.Examples.split.inverse := by
  intro h
  obtain ⟨_,⟨hi⟩⟩ := h ()
  have he := hi.injective (Subsingleton.elim (hi ⟨false,rfl⟩) (hi ⟨true,rfl⟩))
  exact Bool.false_ne_true (congrArg Subtype.val he)

-- [proof->req~predicate-examples~1]
theorem infinite_unbounded (n : Nat) : TargetMultiplicity ⟨n,.unbounded⟩ (Predicates.Examples.copies Nat) :=
  Predicates.Examples.infinite_unbounded n

-- [proof->req~predicate-examples~1]
theorem infinite_no_finite (lower upper : Nat) : ¬ TargetMultiplicity ⟨lower,.finite upper⟩ (Predicates.Examples.copies Nat) :=
  Predicates.Examples.infinite_not_finite lower upper

def finiteIdentity (n : Nat) : Fin n ↪ Fin n := Function.Embedding.refl _
def naturalLower (n : Nat) : Fin n ↪ Nat := ⟨Fin.val,Fin.val_injective⟩

def observations : List Nat :=
  [(check false).toNat,(check true).toNat,(keyValue false true).toNat,(keyValue true true).toNat,
   (oneUpper () ⟨(presentation false).present true,rfl⟩).val,
   (finiteIdentity 2 ⟨1,by decide⟩).val,naturalLower 6 ⟨5,by decide⟩]

-- [proof->req~predicate-examples~1]
theorem observations_expected : observations = [1,0,0,1,0,1,5] := rfl

end DPGraph.BendMultiplicityBoundsExamples
