module

public import FormalCD.Basic
public import DPGraph.Semantics

/-! Independent ordinary class diagrams for the native metadata/default fixtures. -/

@[expose] public section
namespace FormalCD.BendStructureExamples
open CategoryTheory DPGraph.Predicates

structure Vertex where
  index : Nat
  deriving DecidableEq

inductive Arrow : Vertex → Vertex → Type where
  | first : Arrow ⟨1⟩ ⟨3⟩
  | second : Arrow ⟨2⟩ ⟨3⟩
  | ordinary : Arrow ⟨3⟩ ⟨0⟩
  | bag : Arrow ⟨3⟩ ⟨0⟩
  | authored : Arrow ⟨3⟩ ⟨0⟩

instance : Quiver Vertex := ⟨Arrow⟩
def graph : Quiv := Quiv.of Vertex

def registry : Registry where
  Id := Unit
  name _ := "Unit"
  kind _ := .singleton

def total : DPGraph.Formula signature graph := ⟨.total,arrowBinding Arrow.ordinary⟩

def declarations : Set (DPGraph.Formula signature graph) :=
  {φ | φ = inclusionFormula Arrow.first ∨ φ = inclusionFormula Arrow.second ∨
    φ = setValuedFormula Arrow.ordinary ∨ φ = setValuedFormula Arrow.authored ∨ φ = total}

-- [impl->req~formalcd-examples~1]
def raw : Raw registry where
  carrier := graph
  declarations := declarations
  className v := if v.index = 0 then "Unit" else "Node"
  mapName | .first | .second => "isA" | .ordinary => "values" | .bag | .authored => "bag"
  predefined v := if v.index = 0 then some () else none
  mode | .first | .second => .inclusion | .ordinary => .ordinary | .bag | .authored => .bag

-- [proof->req~formalcd-examples~1]
theorem wellFormed : raw.WellFormed where
  predefined_name := by
    intro c i h
    rcases c with ⟨n⟩
    cases n <;> simp_all [raw,registry]
  user_name := by
    intro c h ⟨i,hi⟩
    rcases c with ⟨n⟩
    cases n <;> simp_all [raw,registry]
  unique_predefined := by
    rintro ⟨c⟩ ⟨d⟩ i hc hd
    cases c <;> cases d <;> simp_all [raw]
    rfl
  inclusion_name := by intro a b e h; cases e <;> simp_all [raw]
  inclusion_decl := by
    intro a b e h
    cases e with
    | first => exact Or.inl rfl
    | second => exact Or.inr (Or.inl rfl)
    | ordinary => cases h
    | bag => cases h
    | authored => cases h
  ordinary_decl := by
    intro a b e h
    cases e with
    | ordinary => exact Or.inr (Or.inr (Or.inl rfl))
    | first => cases h
    | second => cases h
    | bag => cases h
    | authored => cases h

def diagram : CD registry := ⟨raw,wellFormed⟩

-- [proof->req~formalcd-declarations~1]
theorem bag_no_default : setValuedFormula Arrow.bag ∉ raw.declarations := by
  rintro (h | h | h | h | h)
  · have he := congrArg DPGraph.Formula.symbol h; cases he
  · have he := congrArg DPGraph.Formula.symbol h; cases he
  · have hb : arrowBinding (G := graph) Arrow.bag = arrowBinding (G := graph) Arrow.ordinary := by injection h
    have he : Arrow.bag = Arrow.ordinary := Prefunctor.congr_hom hb Arity.UnaryEdge.arrow
    cases he
  · have hb : arrowBinding (G := graph) Arrow.bag = arrowBinding (G := graph) Arrow.authored := by injection h
    have he : Arrow.bag = Arrow.authored := Prefunctor.congr_hom hb Arity.UnaryEdge.arrow
    cases he
  · have he := congrArg DPGraph.Formula.symbol h; cases he

-- [proof->req~formalcd-declarations~1]
theorem authored_bag : setValuedFormula Arrow.authored ∈ raw.declarations :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem authored_total : total ∈ raw.declarations := Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem repeated_names : raw.className ⟨1⟩ = raw.className ⟨2⟩ ∧ (⟨1⟩ : Vertex) ≠ ⟨2⟩ := ⟨rfl,by decide⟩

theorem inclusion_names : raw.mapName Arrow.first = "isA" ∧ raw.mapName Arrow.second = "isA" := ⟨rfl,rfl⟩

theorem infinite_names (n : Nat) : raw.className ⟨n+1⟩ = "Node" := rfl

theorem infinitely_many_vertices : Infinite graph :=
  Infinite.of_injective (fun n : Nat => (⟨n⟩ : Vertex)) (by intro x y h; cases h; rfl)

def wrongPredefined : Raw registry := {raw with className := fun _ => "Node"}
def reservedUser : Raw registry := {raw with predefined := fun _ => none}
def duplicatePredefined : Raw registry := {raw with className := fun _ => "Unit", predefined := fun _ => some ()}
def wrongInclusion : Raw registry := {raw with mapName := fun _ => "Node"}
def missing : Raw registry := {raw with declarations := ∅}

-- [proof->req~formalcd-naming~1]
theorem wrong_predefined_rejected : ¬ wrongPredefined.WellFormed :=
  fun h => (by decide : "Node" ≠ "Unit") (h.predefined_name ⟨0⟩ () rfl)

theorem reserved_user_rejected : ¬ reservedUser.WellFormed :=
  fun h => h.user_name ⟨0⟩ rfl ⟨(),rfl⟩

theorem duplicate_rejected : ¬ duplicatePredefined.WellFormed := by
  intro h
  have eq := h.unique_predefined ⟨0⟩ ⟨1⟩ () rfl rfl
  cases eq

theorem wrong_inclusion_rejected : ¬ wrongInclusion.WellFormed :=
  fun h => (by decide : "Node" ≠ "isA") (h.inclusion_name Arrow.first rfl)

-- [proof->req~formalcd-declarations~1]
theorem missing_inclusion_rejected : ¬ missing.WellFormed := fun h => h.inclusion_decl Arrow.first rfl
theorem missing_ordinary_rejected : ¬ missing.WellFormed := fun h => h.ordinary_decl Arrow.ordinary rfl

def emptyMeaning (Ω : Quiv) : DPGraph.Interpretation signature Ω where
  meaning _ := ∅

-- [proof->req~formalcd-structure~1]
theorem no_model (Ω : Quiv) (m : (emptyMeaning Ω).Model raw.toDPGraph) : False :=
  m.property total authored_total

-- [proof->req~formalcd-declarations~1]
theorem parallel_defaults_distinct : setValuedFormula (G := graph) Arrow.ordinary ≠ setValuedFormula (G := graph) Arrow.authored := by
  intro h
  have hb : arrowBinding (G := graph) Arrow.ordinary = arrowBinding (G := graph) Arrow.authored := by injection h
  have he : Arrow.ordinary = Arrow.authored := Prefunctor.congr_hom hb Arity.UnaryEdge.arrow
  cases he

def edgeIndex {a b : Vertex} : Arrow a b → Nat
  | .first => 0 | .second => 1 | .ordinary => 2 | .bag => 3 | .authored => 4

-- Observe the ordinary implementation's actual complete formula bindings.
def observations : List Nat :=
  [edgeIndex ((setValuedFormula (G := graph) Arrow.ordinary).binding.map Arity.UnaryEdge.arrow),
   edgeIndex ((setValuedFormula (G := graph) Arrow.authored).binding.map Arity.UnaryEdge.arrow),
   ((setValuedFormula (G := graph) Arrow.ordinary).binding.obj .source).index,
   ((setValuedFormula (G := graph) Arrow.ordinary).binding.obj .target).index,
   (raw.mapName Arrow.first).length,(raw.className ⟨5⟩).length]

-- [itest->req~formalcd-examples~1]
theorem observations_exact : observations = [2,4,3,0,3,4] := rfl

end FormalCD.BendStructureExamples
