module

public import DPGraph.Predicates.Examples

/-!
Ordinary predicate-interpretation and full-model witnesses independent of the
native packet representation. SoSyM Table 3, §6.1.1–2 and B.4/B.5, Theorem 3.
The repeated arguments share the same underlying literal identity arrow.
-/

@[expose] public section

universe u w

namespace DPGraph.BendPredicateInterpretationExamples

open CategoryTheory Predicates Arity

def identitySpan (U : Type u) : Span.{u,u,u} (Set.univ : Set U) (Set.univ : Set U) :=
  Examples.literal (fun _ h => h)

def repeated (U : Type u) := inDiagram (fun _ : Fin 2 => identitySpan U)

-- [proof->req~predicate-interpretation~1]
theorem repeated_cover (U : Type u) : repeated U ∈ (interpretation U).meaning (.cover 2) := by
  intro b
  exact ⟨0,b,rfl⟩

-- [proof->req~predicate-interpretation~1]
theorem repeated_rejected (U : Type u) (u : U) :
    repeated U ∉ (interpretation U).meaning (.disjoint 2) := by
  intro h
  exact h 0 1 (by decide) ⟨u,trivial⟩ ⟨u,trivial⟩ rfl

-- [proof->req~predicate-interpretation~1]
theorem rejected_formula : ¬ (interpretation Unit).Satisfies Examples.repeatedDiagram Examples.disjointFormula :=
  Examples.rejected_formula

-- [proof->req~dpgraph-model-reduct~1]
def targetModel (U : Type u) : (interpretation U).Model Examples.targetGraph :=
  ⟨repeated U,by
    intro φ h
    change φ = Examples.coverFormula.translate Examples.collapse at h
    subst φ
    change Cover (fun _ : Fin 2 => identitySpan U)
    intro b
    exact ⟨0,b,rfl⟩⟩

-- [proof->req~dpgraph-model-reduct~1]
def restrictedModel (U : Type u) : (interpretation U).Model Examples.sourceGraph :=
  (interpretation U).reduct Examples.collapseHom (targetModel U)

-- [proof->req~dpgraph-model-reduct~1]
theorem restricted_satisfies (U : Type u) :
    (interpretation U).IsModel Examples.sourceGraph (restrictedModel U).val :=
  (restrictedModel U).property

theorem collapse_nonidentity : Examples.collapse ≠ Prefunctor.id (fanIn 2) := Examples.collapse_not_identity

-- [proof->req~dpgraph-interpretation~1]
theorem translation (U : Type u) :
    (interpretation U).Satisfies (repeated U) (Examples.coverFormula.translate Examples.collapse) ↔
    (interpretation U).Satisfies (Examples.collapse.comp (repeated U)) Examples.coverFormula :=
  (interpretation U).satisfies_translate _ _ _

-- [proof->req~dpgraph-model-reduct~1]
theorem reduct_identity (U : Type u) :
    (interpretation U).reduct (Hom.id Examples.targetGraph) (targetModel U) = targetModel U :=
  (interpretation U).reduct_id _

theorem reduct_composition (U : Type u) :
    (interpretation U).reduct (Examples.collapseHom.comp (Hom.id Examples.targetGraph)) (targetModel U) =
    (interpretation U).reduct Examples.collapseHom
      ((interpretation U).reduct (Hom.id Examples.targetGraph) (targetModel U)) :=
  (interpretation U).reduct_comp _ _ _

-- [proof->req~predicate-interpretation~1]
theorem parallel_not_set : unaryDiagram Examples.duplicatedIdentity ∉
    (interpretation Unit).meaning .setValued := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

-- [proof->req~predicate-interpretation~1]
theorem moving_rejected : unaryDiagram Examples.permutation ∉
    (interpretation Bool).meaning .inclusion := Examples.permutation_not_inclusion

-- [proof->req~predicate-arities~1]
theorem zero_center_bound : (Examples.zeroInDiagram.obj .center : Set Unit).Nonempty :=
  ⟨(),trivial⟩

theorem zero_disjoint : Examples.zeroInDiagram ∈ (interpretation Unit).meaning (.disjoint 0) :=
  Examples.zero_diagram_disjoint

theorem zero_cover_rejected : Examples.zeroInDiagram ∉ (interpretation Unit).meaning (.cover 0) :=
  Examples.zero_diagram_not_cover

def emptyDiagram : fanIn 0 ⥤q semanticGraph.{0,0} Empty :=
  inDiagram (A := fun _ => Set.univ) (B := Set.univ) (fun i => Fin.elim0 i)

-- [proof->req~predicate-interpretation~1]
theorem empty_cover : emptyDiagram ∈ (interpretation Empty).meaning (.cover 0) := by
  intro b
  exact b.val.elim

-- [proof->req~setmap-semantic-graph~1]
theorem larger_universe : unaryDiagram.{1,3} Examples.largeIdentity ∈
    (interpretation.{1,3} (ULift.{1} Unit)).meaning .inclusion := Examples.larger_universe_interpretation

def chosen (U : Type u) (u : U) : Fin 2 × (identitySpan U).Link := (0,⟨u,trivial⟩)

theorem chosen_target (U : Type u) (u : U) : ((identitySpan U).target (chosen U u).2).val = u := rfl

def collapsedIndex : Nat := match Examples.collapse.obj (.member 1) with
  | .center => 2
  | .member i => i.val

def isolatedDiagram : fanIn 0 ⥤q semanticGraph.{0,0} Bool :=
  inDiagram (A := fun _ => Set.univ) (B := Set.univ) (fun i => Fin.elim0 i)

def isolatedSubset : Set Bool := isolatedDiagram.obj .center

def isolatedValue (b : Bool) : Bool := (⟨b,trivial⟩ : isolatedSubset).val

def restrictedSubset (U : Type u) : Set U := (restrictedModel U).val.obj .center

def restrictedValue (n : Nat) : Nat := (⟨n,trivial⟩ : restrictedSubset Nat).val

def boolTag (b : Bool) : Nat := if b then 1 else 0

-- [impl->req~predicate-examples~1]
def observations : List Nat :=
  [(chosen Unit ()).1.val,((identitySpan Nat).target (chosen Nat 5).2).val,collapsedIndex,
   boolTag (isolatedValue false),boolTag (isolatedValue true),restrictedValue 5]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [0,5,0,0,1,5] := rfl

end DPGraph.BendPredicateInterpretationExamples
