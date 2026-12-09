module

public import DPGraph.Predicates.Examples

/-!
Bag-key witnesses use ordinary spans and the original predicate meanings.
SoSyM Table 3 and Figure 21c distinguish link multiplicity from reduced support.
-/

@[expose] public section

namespace DPGraph.BendBagKeyExamples

open Predicates
namespace Original
abbrev bag := Predicates.Examples.bagKey
abbrev constant := Predicates.Examples.constantBag
end Original

-- [proof->req~predicate-key~1]
theorem bag_key : Key (fun _ : Fin 1 => Original.bag) :=
  Examples.bagKey_key

-- [proof->req~predicate-key~1]
theorem bags_differ : ¬ Nonempty (BagEquiv Original.bag false true) :=
  Examples.bags_differ

-- [proof->req~predicate-examples~1]
theorem bag_not_set : ¬ SetValued Original.bag := Examples.bagKey_not_setValued

theorem same_support : Original.bag.red false = Original.bag.red true :=
  Examples.bagKey_same_support

def equalBags : BagEquiv Original.constant false true := Examples.equalBags

-- [proof->req~predicate-key~1]
theorem equal_tuple_rejected : ¬ Key (fun _ : Fin 2 => Original.constant) :=
  Examples.equal_tuple_not_key

/-- The represented links after collapsing both true-source copies are Bool. -/
def collapse (h : Original.bag.Link) : Original.constant.Link :=
  match h with
  | none => false
  | some _ => true

theorem collapse_source (h : Original.bag.Link) :
    Original.constant.source (collapse h) = Original.bag.source h := by
  cases h <;> rfl

theorem collapse_target (h : Original.bag.Link) :
    Original.constant.target (collapse h) = Original.bag.target h := rfl

theorem collapse_loses_distinct :
    (some false : Original.bag.Link) ≠ some true ∧
      collapse (some false) = collapse (some true) := by
  constructor
  · intro h
    cases h
  · rfl

-- [proof->req~predicate-key~1]
theorem collapsed_not_key : ¬ Key (fun _ : Fin 1 => Original.constant) :=
  fun h => Bool.false_ne_true (h false true (fun _ => ⟨equalBags⟩))

def emptyBag : Span Unit Unit where
  Link := Empty
  source _ := ()
  target _ := ()

def emptyBags : BagEquiv emptyBag () () where
  equiv := Equiv.refl _
  target_eq _ := rfl

-- [proof->req~predicate-key~1]
theorem empty_key : Key (fun _ : Fin 1 => emptyBag) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem empty_not_total : ¬ Total emptyBag := by
  intro h
  obtain ⟨l, _⟩ := h ()
  exact l.elim

def zeroUnit : Fin 0 → Span Unit Unit := Fin.elim0

def zeroBool : Fin 0 → Span Bool Unit := Fin.elim0

def zeroEmpty : Fin 0 → Span Empty Unit := Fin.elim0

-- [proof->req~predicate-key~1]
theorem zero_unit : Key zeroUnit := (key_zero _).mpr inferInstance

theorem zero_empty : Key zeroEmpty := (key_zero _).mpr inferInstance

theorem zero_bool_rejected : ¬ Key zeroBool := by
  intro h
  exact Bool.false_ne_true (@Subsingleton.elim _ ((key_zero _).mp h) false true)

def natural : Span Nat Nat := Span.identity Nat

-- [proof->req~predicate-key~1]
theorem natural_key : Key (fun _ : Fin 1 => natural) := by
  intro a b bags
  obtain ⟨e⟩ := bags 0
  let x : natural.toFamily.Index a := ⟨a, rfl⟩
  exact (e.target_eq x).symm.trans (e.equiv x).property

theorem transported_natural_key : Key (fun _ : Fin 1 => natural) :=
  (key_iff (fun _ => Span.Iso.refl natural)).mp natural_key

/-- Observe actual ordinary fiber actions, retaining original link identities. -/
def copyImage (copy : Bool) : Original.bag.Link :=
  ((Span.Iso.refl Original.bag).fiberEquiv true ⟨some copy, rfl⟩).val

def firstImage : Original.bag.Link :=
  ((Span.Iso.refl Original.bag).fiberEquiv false ⟨none, rfl⟩).val

def constantImage : Bool := (equalBags.equiv ⟨false, rfl⟩).val

def naturalImage (n : Nat) : Nat :=
  ((Span.Iso.refl natural).fiberEquiv n ⟨n, rfl⟩).val

theorem natural_image (n : Nat) : naturalImage n = n := rfl

def linkTag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

-- [impl->req~predicate-examples~1]
def observations : List Nat :=
  [linkTag (copyImage false), linkTag (copyImage true), linkTag firstImage,
   if constantImage then 1 else 0, naturalImage 5]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [1,2,0,1,5] := rfl

end DPGraph.BendBagKeyExamples
