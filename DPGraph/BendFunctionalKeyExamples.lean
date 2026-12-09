module

public import DPGraph.Predicates.Examples.FunctionalKey
public import DPGraph.Predicates.Examples

/-!
Independent ordinary-span witnesses for the functional-key correspondence.
The two-marriage witness has equal spouses and different dates. It is not an
unrestricted real-world identity rule (Diskin et al. §3.3/Figure 1 and §3.5).
-/

@[expose] public section

namespace DPGraph.BendFunctionalKeyExamples

open Predicates
namespace Original
abbrev Marriage := Examples.Remarriage.Marriage
abbrev Person := Examples.Remarriage.Person
abbrev Date := Examples.Remarriage.Date
abbrev date := Examples.Remarriage.date
end Original

-- [proof->req~predicate-key-functional~1]
theorem same_spouses_different_dates :
    Examples.Remarriage.wife .first = Examples.Remarriage.wife .second ∧
    Examples.Remarriage.husband .first = Examples.Remarriage.husband .second ∧
    Original.date .first ≠ Original.date .second := Examples.Remarriage.same_spouses_different_dates

-- [proof->req~predicate-key-functional~1]
theorem spouses_not_key : ¬ Key Examples.Remarriage.spouses := Examples.Remarriage.spouses_not_key

-- [proof->req~predicate-key-functional~1]
theorem spouseDate_key : Key Examples.Remarriage.spouseDate := Examples.Remarriage.spouseDate_key

/-- The changed date remains a total function but loses the distinguishing value. -/
def droppedValue : (i : Fin 3) → Original.Marriage → Examples.Remarriage.TripleTarget i :=
  Fin.cases Examples.Remarriage.wife (Fin.cases Examples.Remarriage.husband (fun _ _ => .earlier))

def dropped (i : Fin 3) : Span Original.Marriage (Examples.Remarriage.TripleTarget i) :=
  Span.ofFunction (droppedValue i)

-- [proof->req~predicate-key-functional~1]
theorem dropped_not_key : ¬ Key dropped := by
  intro h
  have e : (Examples.Remarriage.Marriage.first : Original.Marriage) = Examples.Remarriage.Marriage.second :=
    (key_ofFunction_iff droppedValue).mp h (funext (fun i =>
      Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i))
  cases e

/-- An ordinary head distinct from the source exercises the normalization action. -/
def liftedDate : Span.{0,0,0} Original.Marriage Original.Date := Examples.liftedFunction.{0,0,0} Original.date

def normalization : Span.Iso liftedDate (Span.ofFunction Original.date) where
  equiv := Equiv.ulift
  source_eq _ := rfl
  target_eq _ := rfl

def selected (m : Original.Marriage) : liftedDate.Link := ULift.up m

def selectedValue (m : Original.Marriage) : Original.Date := liftedDate.target (selected m)

theorem selected_unique (m : Original.Marriage) : selectedValue m =
    targetValue liftedDate (Examples.liftedFunction_total Original.date)
      (Examples.liftedFunction_singleValued Original.date) m :=
  (targetValue_eq_of_source liftedDate _ _ (selected m) rfl).symm

-- [proof->req~predicate-key-functional~1]
theorem normalization_link (m : Original.Marriage) : normalization.equiv (selected m) = m := rfl

-- [proof->req~predicate-key-functional~1]
theorem empty_source {n : Nat} {B : Fin n → Type} (f : ∀ i, Empty → B i) :
    Key (fun i => Span.ofFunction (f i)) := Examples.function_empty_source f

theorem singleton_source {n : Nat} {B : Fin n → Type} (f : ∀ i, Unit → B i) :
    Key (fun i => Span.ofFunction (f i)) := Examples.function_subsingleton_source f

theorem zero_unit : Function.Injective (fun (_ : Unit) (i : Fin 0) => (Fin.elim0 i : Empty)) :=
  Examples.empty_tuple_unit
theorem zero_bool_rejected : ¬ Function.Injective (fun (_ : Bool) (i : Fin 0) => (Fin.elim0 i : Empty)) :=
  Examples.empty_tuple_bool_fails

def natural (_i : Fin 1) : Nat → Nat := id

-- [proof->req~predicate-key-functional~1]
theorem natural_key : Key (fun i => Span.ofFunction (natural i)) :=
  (key_ofFunction_iff natural).mpr (fun _ _ he => congrFun he 0)

-- [proof->req~predicate-examples~1]
theorem unrestricted_bag_boundary : Key (fun _ : Fin 1 => Examples.bagKey) ∧
    ¬ SetValued Examples.bagKey ∧ Examples.bagKey.red false = Examples.bagKey.red true :=
  ⟨Examples.bagKey_key,Examples.bagKey_not_setValued,Examples.bagKey_same_support⟩

def personTag : Original.Person → Nat
  | .wife => 0
  | .husband => 1

def dateTag : Original.Date → Nat
  | .earlier => 0
  | .later => 1

def marriageTag : Original.Marriage → Nat
  | .first => 0
  | .second => 1

-- [impl->req~predicate-examples~1]
def observations : List Nat :=
  [personTag (Examples.Remarriage.wife .first),personTag (Examples.Remarriage.wife .second),
   personTag (Examples.Remarriage.husband .first),personTag (Examples.Remarriage.husband .second),
   dateTag (selectedValue .first),dateTag (selectedValue .second),
   marriageTag (normalization.equiv (selected .second)),natural 0 5]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [0,0,1,1,0,1,1,5] := rfl

end DPGraph.BendFunctionalKeyExamples
