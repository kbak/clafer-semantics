module

public import FormalCD.BendCanonicalModelExamples
public import DPGraph.BendSemanticViews
public import FormalCD.BendMetamodelShape

/-! Independent ordinary Figure 21c checks. The new closed correspondence is
not imported. Full ordinary meanings, original occurrence identities and literal
span identity supply the comparison oracle. -/

@[expose] public section
namespace FormalCD.BendClosedArityExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization
open BendCanonicalModelExamples

namespace Minimal
inductive Object
  | classifier
  | mapping
  | symbol
  | text : String → Object
  deriving DecidableEq

def graph : Quiv := ⟨Unit,⟨fun _ _ => Unit⟩⟩
def signature : Signature := ⟨Unit,fun _ => graph⟩

def context : ArityContext signature graph Object where
  symbol := ⟨fun _ => .symbol,by intro a b _; cases a; cases b; rfl⟩
  vertex := ⟨fun _ => .classifier,by intro a b _; cases a; cases b; rfl⟩
  arrow := ⟨fun _ => .mapping,by rintro ⟨⟨⟩,⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩,⟨⟩⟩ _; rfl⟩

def objects : ArityNode → Set Object
  | .formula => ∅
  | .signature => {.symbol}
  | .map => {.mapping}
  | .class => {.classifier}

def mapObject : objects .map := ⟨.mapping,rfl⟩
def classObject : objects .class := ⟨.classifier,rfl⟩

def so (duplicate : Bool) : Span (objects .map) (objects .class) :=
  match duplicate with
  | false => ⟨BendAmbientGraph.Box Unit,fun _ => mapObject,fun _ => classObject⟩
  | true => ⟨Bool,fun _ => mapObject,fun _ => classObject⟩

def binding (duplicate : Bool) : arityShape ⥤q semanticGraph Object where
  obj := objects
  map
    | .so => so duplicate
    | .ta => ⟨BendAmbientGraph.Box Unit,fun _ => mapObject,fun _ => classObject⟩
    | .args => ⟨Empty,Empty.elim,Empty.elim⟩
    | .pred => ⟨Empty,Empty.elim,Empty.elim⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing (duplicate : Bool) :
    ArityDiscipline context (binding duplicate) (ArityDescriptor.missing (binding duplicate)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext x; exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  · ext x; exact ⟨fun h => ⟨⟨(),(),()⟩,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  · ext x; exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
  · intro e l _; cases duplicate <;> rfl
  · intro e l _; rfl
  · rintro ⟨_,h⟩; cases h

-- [proof->req~formalcd-formula-identity~1]
theorem off_canonical : binding true ≠ binding false := by
  intro same
  have heads : Bool = BendAmbientGraph.Box Unit := congrArg (fun d => (d.map ArityEdge.so).Link) same
  have unit : Subsingleton (BendAmbientGraph.Box Unit) := ⟨by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩; rfl⟩
  have sub : Subsingleton Bool := heads.symm ▸ unit
  exact Bool.false_ne_true (sub.elim false true)

noncomputable def describe (d : arityShape ⥤q semanticGraph Object) :
    ArityDescriptor (σ := signature) (G := graph) d := by
  classical
  exact if h : d = binding false then h.symm ▸ ArityDescriptor.missing (binding false) else ArityDescriptor.missing d

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem noncanonical_meaning : ArityDiscipline context (binding true) (describe (binding true)) := by
  have chosen : describe (binding true) = ArityDescriptor.missing (binding true) := by simp [describe,off_canonical]
  rw [chosen]
  exact missing true
end Minimal

/-- The actual fixed descriptor is changed, leaving the admitted binding intact. -/
noncomputable def selected (present : Bool) :
    ArityDescriptor (σ := Metamodel.Realization.Examples.vocab.signature)
      (G := Metamodel.Realization.Examples.sourceGraph) (arityBinding.comp (encode positive)) :=
  if present then descriptor positive else ArityDescriptor.missing _

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem selected_valid : ArityDiscipline (arities positive) (arityBinding.comp (encode positive)) (selected true) :=
  arity_discipline positive

-- [proof->req~formalcd-realization-boundaries~1]
theorem missing_rejected : ¬ ArityDiscipline (arities positive) (arityBinding.comp (encode positive)) (selected false) := by
  intro h
  let f : extent positive .formula := formulas positive ⟨Metamodel.Realization.Examples.repeated .right,rfl⟩
  obtain ⟨candidate,selected,_⟩ := h.formulas f
  cases selected


noncomputable def candidateContext (present : Bool) :
    Metamodel.Context BendCanonicalModelExamples.registry Metamodel.Realization.Examples.vocab.signature
      Metamodel.Realization.Examples.sourceGraph (Ambient positive) where
  names := names positive
  arities := arities positive
  describe d := by
    classical
    exact if h : d = arityBinding.comp (encode positive) then h.symm ▸ selected present else ArityDescriptor.missing d

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_whole_model :
    (interpretation (candidateContext true)).IsModel diagram.toDPGraph (encode positive) := by
  have same : candidateContext true = context positive := by rfl
  exact same.symm ▸ repeated_model

-- [proof->req~formalcd-realization-boundaries~1]
theorem candidate_mutation_rejected :
    ¬ (interpretation (candidateContext false)).IsModel diagram.toDPGraph (encode positive) := by
  intro h
  have ad := h _ (declared .ad)
  change ArityDiscipline (candidateContext false).arities (arityBinding.comp (encode positive))
    ((candidateContext false).describe (arityBinding.comp (encode positive))) at ad
  have selected : (candidateContext false).describe (arityBinding.comp (encode positive)) =
      BendClosedArityExamples.selected false := by simp [candidateContext]
  rw [selected] at ad
  exact missing_rejected ad

def presence (present : Bool) : Nat := if present then 1 else 0

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_presence (present : Bool) (f : extent positive .formula) :
    ((selected present).candidate f).isSome = present := by
  cases present <;> rfl

namespace Duplicate
variable {U : Type} {A B : Set U} (q : Span A B)

def raw : BendAmbientGraph.Arrow U where
  source := BendAmbientGraph.Vertex.ofSubset A
  target := BendAmbientGraph.Vertex.ofSubset B
  Support := q.Link × Bool
  Identity := q.Link
  sourceMap x := ⟨q.source x.1⟩
  targetMap x := ⟨q.target x.1⟩
  keyMap := Prod.fst

def view : BendSemanticViews.Arrow U where
  raw := raw q
  span := BendSemanticViews.ofTyped q
  realize x := ⟨x.value.1⟩

-- [proof->req~span-representation~1]
theorem valid : (view q).Valid := by
  refine ⟨{source_valid := BendAmbientGraph.Vertex.ofSubset_valid A
           target_valid := BendAmbientGraph.Vertex.ofSubset_valid B
           source_respects := ?_
           target_respects := ?_},?_⟩
  · rintro ⟨x⟩ ⟨y⟩ same
    exact congrArg (fun l : BendAmbientGraph.Box q.Link => BendAmbientGraph.Box.mk (q.source l.value)) same
  · rintro ⟨x⟩ ⟨y⟩ same
    exact congrArg (fun l : BendAmbientGraph.Box q.Link => BendAmbientGraph.Box.mk (q.target l.value)) same
  · constructor
    · intro l; exact ⟨⟨l,false⟩,rfl⟩
    · intro x y; exact ⟨congrArg BendAmbientGraph.Box.mk,congrArg BendAmbientGraph.Box.value⟩
    · intro x; rfl
    · intro x; rfl

-- [proof->req~span-representation~1]
theorem same : (view q).Same (BendSemanticViews.Arrow.ofSpan q) :=
  ⟨rfl,rfl,(BendSemanticViews.View.same_eq _ _).mpr rfl⟩
end Duplicate

noncomputable def repeatedDiagram := arityBinding.comp (encode positive)
noncomputable def repeatedView : BendSemanticViews.Binding BendMetamodelShape.arityShape (Ambient positive) :=
  BendSemanticViews.Binding.ofDiagram (BendMetamodelShape.arityTo.comp repeatedDiagram)

noncomputable def duplicateView : BendSemanticViews.Binding BendMetamodelShape.arityShape (Ambient positive) where
  map :=
    { code.vertex := repeatedView.map.code.vertex
      code.edge e := match e with
        | .so => Duplicate.view (repeatedDiagram.map ArityEdge.so)
        | .ta | .args | .pred => repeatedView.map.code.edge e
      valid := by constructor <;> intro e <;> cases e <;> rfl }
  admitted :=
    { vertices := repeatedView.admitted.vertices
      arrows e := by cases e
                     · exact Duplicate.valid _
                     all_goals exact repeatedView.admitted.arrows _ }

-- [proof->req~formalcd-formula-identity~1]
theorem duplicate_same : duplicateView.Same repeatedView := by
  constructor
  · intro n; rfl
  · intro e; cases e
    · exact (Duplicate.same _).2.2
    all_goals exact (BendSemanticViews.View.same_eq _ _).mpr rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem duplicate_supports_accepted :
    ArityDiscipline (arities positive) repeatedDiagram (descriptor positive) ∧
    duplicateView.decode = repeatedView.decode ∧ Nonempty (extent positive .formula) :=
  ⟨arity_discipline positive,(BendSemanticViews.Binding.same_exact _ _).mp duplicate_same,
    ⟨formulas positive ⟨Metamodel.Realization.Examples.repeated .right,rfl⟩⟩⟩


-- [proof->req~formalcd-formula-identity~1]
theorem duplicate_diagram_exact : BendMetamodelShape.arityFrom.comp duplicateView.decode = repeatedDiagram := by
  rw [(BendSemanticViews.Binding.same_exact _ _).mp duplicate_same]
  unfold repeatedView
  rw [BendSemanticViews.Binding.decode_ofDiagram,← Prefunctor.comp_assoc,
    BendMetamodelShape.Bridge.original_roundtrip,Prefunctor.id_comp]

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem duplicate_meaning :
    ArityDiscipline (arities positive) (BendMetamodelShape.arityFrom.comp duplicateView.decode)
      ((context positive).describe (BendMetamodelShape.arityFrom.comp duplicateView.decode)) := by
  rw [duplicate_diagram_exact]
  exact satisfies_arities positive

-- [itest->req~formalcd-metamodel-realization~1]
def observations (present : Bool) : List Nat :=
  [accepted empty_model,accepted repeated_model,rejected zero_rejected,rejected collision_rejected,
   BendCanonicalRestrictionsExamples.occurrences.length,accepted BendCanonicalAritiesExamples.repeated_targets,
   accepted Minimal.noncanonical_meaning,accepted Minimal.off_canonical,presence present,accepted duplicate_meaning]

-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations true = [1,1,0,0,2,1,1,1,1,1] := rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_observed : observations false = [1,1,0,0,2,1,1,1,0,1] := rfl
end FormalCD.BendClosedArityExamples
