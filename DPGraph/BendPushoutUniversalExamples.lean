module

public import DPGraph.BendMorphism
public import DPGraph.Pushout.Universal
public import Mathlib.Data.Set.Finite.Basic

/-!
# Independent examples of the DP-graph pushout universal property

Derived from SoSyM B.4 Definitions 9–10 and the abstract B.5 representation.
The supplied carrier pushout is constructed explicitly for a map and an
identity. The map merges two loop identities; the carriers have infinitely
many isolated vertices. These examples use the ordinary DPGraph construction
without importing the Bend universal-property correspondence model.
-/

@[expose] public section

namespace DPGraph.BendPushoutUniversalExamples
open CategoryTheory CategoryTheory.Limits BendMorphism

def arityGraph : Graph where
  Vertex := Bool
  Edge := Unit
  source _ := false
  target _ := false

def leftCarrier : Graph where
  Vertex := Nat
  Edge := Unit
  source _ := 0
  target _ := 0

def rightCarrier : Graph where
  Vertex := Nat
  Edge := Bool
  source _ := 0
  target _ := 0

def signature : Signature := signatureOf (fun (_ : Unit) => arityGraph)

def original : Map rightCarrier leftCarrier where
  code := ⟨id, fun _ => ()⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def leftBinding (n : Nat) : Map arityGraph leftCarrier where
  code := ⟨fun (x : Bool) => if x = true then n else (0 : Nat), fun _ => ()⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def rightBinding (n : Nat) : Map arityGraph rightCarrier where
  code := ⟨fun (x : Bool) => if x = true then n else (0 : Nat), fun _ => false⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def leftFormula (n : Nat) : Formula signature leftCarrier.carrier :=
  ⟨(), (leftBinding n).toPrefunctor⟩
def rightFormula (n : Nat) : Formula signature rightCarrier.carrier :=
  ⟨(), (rightBinding n).toPrefunctor⟩

def left : DPGraph signature := ⟨leftCarrier.carrier, Set.range leftFormula⟩
def right : DPGraph signature := ⟨rightCarrier.carrier, Set.range rightFormula⟩

def originalHom : Hom right left where
  toPrefunctor := original.toPrefunctor
  preserves := by
    rintro φ ⟨n, rfl⟩
    exact ⟨n, rfl⟩

def carrier : Pushout.CarrierCocone originalHom (Hom.id right) :=
  PushoutCocone.mk (𝟙 leftCarrier.carrier) original.toPrefunctor rfl

-- [proof->req~dpgraph-pushout-universal~1]
def carrierIsColimit : IsColimit carrier := by
  apply PushoutCocone.isColimitAux'
  intro d
  refine ⟨d.inl, ?_, ?_, ?_⟩
  · exact Category.id_comp d.inl
  · exact d.condition.trans (Prefunctor.id_comp d.inr)
  · intro m hl hr
    exact (Category.id_comp m).symm.trans hl

def union : DPGraph signature := Pushout.obj originalHom (Hom.id right) carrier

-- [proof->req~dpgraph-pushout-universal~1]
noncomputable def dpIsColimit : IsColimit (Pushout.cocone originalHom (Hom.id right) carrier) :=
  Pushout.isColimit originalHom (Hom.id right) carrier carrierIsColimit

def desired : Nat → Nat
  | 0 => 0
  | n + 1 => n + 3

def desiredMap : Map leftCarrier leftCarrier where
  code := ⟨desired, id⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def target : DPGraph signature := ⟨leftCarrier.carrier, Set.univ⟩

def first : Hom left target where
  toPrefunctor := desiredMap.toPrefunctor
  preserves _ := trivial

def second : Hom right target := originalHom.comp first

def targetCocone : PushoutCocone (C := DPGraph signature) originalHom (Hom.id right) :=
  PushoutCocone.mk first second (Hom.id_comp second).symm

def targetCarrier : Pushout.CarrierCocone originalHom (Hom.id right) :=
  PushoutCocone.mk first.toPrefunctor second.toPrefunctor rfl

def candidate : Hom union target where
  toPrefunctor := desiredMap.toPrefunctor
  preserves _ := trivial

noncomputable def actual : Hom union target := dpIsColimit.desc targetCocone

def carrierMediator := carrierIsColimit.desc targetCarrier

-- [proof->req~dpgraph-pushout-universal~1]
theorem candidate_left : (Pushout.inl originalHom (Hom.id right) carrier).comp candidate = first := by
  apply Hom.ext
  exact Prefunctor.id_comp _

-- [proof->req~dpgraph-pushout-universal~1]
theorem candidate_right : (Pushout.inr originalHom (Hom.id right) carrier).comp candidate = second := rfl

-- [proof->req~dpgraph-pushout-universal~1]
theorem actual_eq_candidate : actual = candidate := by
  apply PushoutCocone.IsColimit.hom_ext dpIsColimit
  · exact (dpIsColimit.fac targetCocone WalkingSpan.left).trans candidate_left.symm
  · exact (dpIsColimit.fac targetCocone WalkingSpan.right).trans candidate_right.symm

-- [proof->req~dpgraph-pushout-universal~1]
theorem every_mediator_unique (m : Hom union target)
    (hl : (Pushout.inl originalHom (Hom.id right) carrier).comp m = first)
    (hr : (Pushout.inr originalHom (Hom.id right) carrier).comp m = second) : m = candidate := by
  apply PushoutCocone.IsColimit.hom_ext dpIsColimit
  · exact hl.trans candidate_left.symm
  · exact hr.trans candidate_right.symm

-- [proof->req~dpgraph-pushout-universal~1]
theorem preserves_left (n : Nat) :
    (leftFormula n).translate candidate.toPrefunctor ∈ target.declarations := trivial

-- [proof->req~dpgraph-pushout-universal~1]
theorem preserves_right (n : Nat) :
    ((rightFormula n).translate carrier.inr).translate candidate.toPrefunctor ∈ target.declarations := trivial

-- [proof->req~dpgraph-pushout-universal~1]
theorem infinite_vertices : Infinite leftCarrier.Vertex := inferInstanceAs (Infinite Nat)

-- [proof->req~dpgraph-pushout-universal~1]
theorem noninjective_edges : ¬ Function.Injective original.code.edge := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

def badMap : Map leftCarrier leftCarrier where
  code := ⟨fun _ => (0 : Nat), id⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

def bad : Hom union target where
  toPrefunctor := badMap.toPrefunctor
  preserves _ := trivial

-- [proof->req~dpgraph-pushout-universal~1]
theorem bad_rejected : (Pushout.inl originalHom (Hom.id right) carrier).comp bad ≠ first := by
  intro h
  have hv := congrArg (fun m : Hom left target => m.toPrefunctor.obj (1 : Nat)) h
  exact Nat.zero_ne_add_one 2 hv

-- [proof->req~dpgraph-pushout-universal~1]
theorem missing_right_rejected : original.toPrefunctor.comp desiredMap.toPrefunctor ≠
    original.toPrefunctor.comp badMap.toPrefunctor := by
  intro h
  have hv := congrArg (fun m : rightCarrier.carrier ⥤q leftCarrier.carrier => m.obj (1 : Nat)) h
  exact Nat.zero_ne_add_one 2 hv.symm

-- [impl->req~dpgraph-pushout-universal~1]
def observations : List Nat :=
  [candidate.toPrefunctor.obj (1 : Nat), carrierMediator.obj (1 : Nat), carrierMediator.obj (0 : Nat), carrierMediator.obj (3 : Nat)]

-- [proof->req~dpgraph-pushout-universal~1]
theorem observations_expected : observations = [3, 3, 0, 5] := rfl

end DPGraph.BendPushoutUniversalExamples
