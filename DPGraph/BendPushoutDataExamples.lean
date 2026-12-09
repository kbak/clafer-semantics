module

public import DPGraph.BendMorphism
public import DPGraph.Pushout.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Independent observations of declaration unions

These examples use the ordinary DP-graph carrier-cocone construction from
SoSyM B.4 Definitions 9–10 and the abstract B.5 reduct. They do not import the
Bend pushout correspondence model. The Boolean graph has one loop at `false`
and an isolated vertex `true`, so full bindings can differ with equal arrows.
-/

@[expose] public section

namespace DPGraph.BendPushoutDataExamples
open CategoryTheory CategoryTheory.Limits BendMorphism

def graph : Graph where
  Vertex := Bool
  Edge := Unit
  source _ := false
  target _ := false

def signature : Signature := signatureOf (fun (_ : Unit) => graph)

def binding (isolated : Bool) : Map graph graph where
  code := ⟨fun (x : Bool) => if x = true then isolated else false, id⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def formula (isolated : Bool) : Formula signature graph.carrier :=
  ⟨(), (binding isolated).toPrefunctor⟩

def left : DPGraph signature := ⟨graph.carrier, {formula false}⟩
def right : DPGraph signature := ⟨graph.carrier, {formula true}⟩
def source : DPGraph signature := ⟨graph.carrier, ∅⟩

def f : Hom source left where
  toPrefunctor := (binding false).toPrefunctor
  preserves h := False.elim h

def j : Hom source right where
  toPrefunctor := (binding false).toPrefunctor
  preserves h := False.elim h

def carrier : Pushout.CarrierCocone f j :=
  PushoutCocone.mk (𝟙 graph.carrier) (𝟙 graph.carrier) rfl

def point : DPGraph signature := Pushout.obj f j carrier

-- [proof->req~dpgraph-pushout-data~1]
theorem formula_injective : Function.Injective formula := by
  intro a b h
  have hv := congrArg (fun z : Formula signature graph.carrier => z.binding.obj true) h
  exact hv

-- [proof->req~dpgraph-pushout-data~1]
theorem isolated_distinct : formula false ≠ formula true := by
  intro h
  exact Bool.false_ne_true (formula_injective h)

-- [proof->req~dpgraph-pushout-data~1]
theorem membership_exact (isolated : Bool) :
    formula isolated ∈ point.declarations ↔ isolated = false ∨ isolated = true := by
  change formula isolated ∈
    (fun φ : Formula signature graph.carrier => φ.translate (𝟙 graph.carrier)) '' {formula false} ∪
    (fun φ : Formula signature graph.carrier => φ.translate (𝟙 graph.carrier)) '' {formula true} ↔ _
  constructor
  · rintro (⟨φ, hφ, he⟩ | ⟨φ, hφ, he⟩)
    · have hφ' : φ = formula false := hφ
      subst φ
      exact Or.inl (formula_injective (he.symm.trans (Formula.translate_id _)))
    · have hφ' : φ = formula true := hφ
      subst φ
      exact Or.inr (formula_injective (he.symm.trans (Formula.translate_id _)))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨formula false, rfl, Formula.translate_id _⟩
    · exact Or.inr ⟨formula true, rfl, Formula.translate_id _⟩

-- [impl->req~dpgraph-pushout-data~1]
def check (isolated : Bool) : Bool := decide (isolated = false ∨ isolated = true)

-- [proof->req~dpgraph-pushout-data~1]
theorem checker_exact (isolated : Bool) :
    check isolated = true ↔ formula isolated ∈ point.declarations := by
  simpa only [check, decide_eq_true_eq] using (membership_exact isolated).symm

-- [proof->req~dpgraph-pushout-data~1]
theorem both_declarations : formula false ∈ point.declarations ∧ formula true ∈ point.declarations :=
  ⟨(membership_exact false).mpr (Or.inl rfl), (membership_exact true).mpr (Or.inr rfl)⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem noninjective_input : ¬ Function.Injective f.toPrefunctor.obj := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

def unitGraph : Graph where
  Vertex := Unit
  Edge := Unit
  source _ := ()
  target _ := ()

def collapse : Map graph unitGraph where
  code := ⟨fun _ => (), id⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def sharedCarrier : Pushout.CarrierCocone f j :=
  PushoutCocone.mk collapse.toPrefunctor collapse.toPrefunctor rfl

-- [proof->req~dpgraph-pushout-data~1]
theorem noninjective_legs : ¬ Function.Injective sharedCarrier.inl.obj := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

-- [proof->req~dpgraph-pushout-data~1]
theorem shared_declaration :
    (formula false).translate sharedCarrier.inl = (formula true).translate sharedCarrier.inr := by
  change (⟨(), (binding false).toPrefunctor.comp collapse.toPrefunctor⟩ : Formula signature unitGraph.carrier) =
    ⟨(), (binding true).toPrefunctor.comp collapse.toPrefunctor⟩
  apply congrArg (Formula.mk (σ := signature) (G := unitGraph.carrier) ())
  refine Prefunctor.ext (fun _ => rfl) ?_
  intro x y e
  apply Subtype.ext
  rfl

-- [proof->req~dpgraph-pushout-data~1]
theorem shared_in_union : (formula false).translate sharedCarrier.inl ∈
    (Pushout.obj f j sharedCarrier).declarations :=
  Or.inl ⟨formula false, rfl, rfl⟩

def naturals : Graph where
  Vertex := Nat
  Edge := Unit
  source _ := 0
  target _ := 0

def naturalBinding (n : Nat) : Map graph naturals where
  code := ⟨fun (x : Bool) => if x = true then n else (0 : Nat), id⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def naturalFormula (n : Nat) : Formula signature naturals.carrier :=
  ⟨(), (naturalBinding n).toPrefunctor⟩

def infiniteGraph : DPGraph signature := ⟨naturals.carrier, Set.range naturalFormula⟩
def emptyNaturals : DPGraph signature := ⟨naturals.carrier, ∅⟩
def infiniteInput : Hom emptyNaturals infiniteGraph where
  toPrefunctor := 𝟙 naturals.carrier
  preserves h := False.elim h

def infiniteCarrier : Pushout.CarrierCocone infiniteInput infiniteInput :=
  PushoutCocone.mk (𝟙 naturals.carrier) (𝟙 naturals.carrier) rfl

-- [proof->req~dpgraph-pushout-data~1]
theorem natural_in_union (n : Nat) : naturalFormula n ∈
    (Pushout.obj infiniteInput infiniteInput infiniteCarrier).declarations := by
  exact Or.inl ⟨naturalFormula n, ⟨n, rfl⟩, Formula.translate_id _⟩

-- [proof->req~dpgraph-pushout-data~1]
theorem infinite_declarations : Set.Infinite infiniteGraph.declarations := by
  apply Set.infinite_range_of_injective
  intro n m h
  exact congrArg (fun φ : Formula signature naturals.carrier => φ.binding.obj true) h

def interpretation : Interpretation signature naturals.carrier where
  meaning _ := Set.univ

def leftModel : interpretation.Model left := ⟨(naturalBinding 0).toPrefunctor, fun _ _ => trivial⟩
def rightModel : interpretation.Model right := ⟨(naturalBinding 5).toPrefunctor, fun _ _ => trivial⟩

-- [proof->req~dpgraph-model-reduct~1]
theorem compatible_reducts : interpretation.reduct f leftModel = interpretation.reduct j rightModel := by
  apply Subtype.ext
  refine Prefunctor.ext (fun x => ?_) ?_
  · cases x <;> rfl
  · intro x y e
    apply Subtype.ext
    rfl

-- [proof->req~dpgraph-pushout-data~1]
def compatible : Pushout.CompatibleModels interpretation f j :=
  ⟨(leftModel, rightModel), compatible_reducts⟩

-- [impl->req~dpgraph-pushout-data~1]
def observations : List Nat :=
  [if check false then 1 else 0, if check true then 1 else 0,
   Bool.toNat ((formula false).binding.obj true),
   Bool.toNat ((formula true).binding.obj true),
   (naturalFormula 5).binding.obj true]

-- [proof->req~dpgraph-pushout-data~1]
theorem observations_expected : observations = [1, 1, 0, 1, 5] := rfl

end DPGraph.BendPushoutDataExamples
