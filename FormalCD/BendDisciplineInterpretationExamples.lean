module
public import FormalCD.BendArityDisciplineExamples
/-! Independent extended-interpretation model: exactly ad, the literal
key(args,pred), and total args on the full inhabited arity shape. This is not a
model of all Figure 21c and makes no self-instantiation claim. -/
@[expose] public section
namespace FormalCD.BendDisciplineInterpretationExamples
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Metamodel
open FormalCD.Metamodel.Examples (singleGraph one point)
open FormalCD.BendArityDisciplineExamples (signature diagram context descriptor formula discipline)

def registry : FormalCD.Registry where
  Id := Empty
  name := Empty.elim
  kind := Empty.elim

def selected (d : arityShape ⥤q semanticGraph String) :
    ArityDescriptor (σ := signature Unit) (G := singleGraph) d where
  candidate _ := some (Candidate.ofFormula (formula Unit))
  index _ _ _ := some ⟨.point,.point,()⟩

def fullContext : Context registry (signature Unit) singleGraph String where
  names := ⟨Function.Embedding.refl _,fun _ => "User",fun _ => none⟩
  arities := context Unit
  describe := selected

-- [proof->req~formalcd-metamodel-examples~1]
theorem selected_at_diagram : selected (diagram Unit) = descriptor Unit := by
  congr 1

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ad_satisfied : (interpretation fullContext).Satisfies (diagram Unit) Examples.fragmentAd := by
  change ArityDiscipline (context Unit) (diagram Unit) (selected (diagram Unit))
  rw [selected_at_diagram]
  exact discipline Unit

-- [proof->req~formalcd-formula-identity~1]
theorem key_satisfied : (interpretation fullContext).Satisfies (diagram Unit) Examples.fragmentKey := by
  change Key _
  intro a b _
  exact Subsingleton.elim (α := one "Formula") a b

-- [proof->req~formalcd-metamodel-examples~1]
theorem total_satisfied : (interpretation fullContext).Satisfies (diagram Unit) Examples.fragmentTotal := by
  change Total _
  intro a
  exact ⟨(),Subsingleton.elim (α := one "Formula") _ a⟩

-- [proof->req~formalcd-metamodel-examples~1]
def model : (interpretation fullContext).Model Examples.fragment :=
  ⟨diagram Unit,by
    intro f member
    rcases member with rfl | rfl | rfl
    · exact ad_satisfied
    · exact key_satisfied
    · exact total_satisfied⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem declaration_scope (f : Formula vocabulary.signature arityShape) :
    f ∈ Examples.fragment.declarations ↔
      f = Examples.fragmentAd ∨ f = Examples.fragmentKey ∨ f = Examples.fragmentTotal := Iff.rfl

-- [proof->req~formalcd-metamodel-examples~1]
theorem inhabited_extents (v : ArityNode) : Nonempty (objects (diagram Unit) v) := by
  cases v <;> exact ⟨point _⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem inhabited_links {a b} (e : ArityEdge a b) : Nonempty ((diagram Unit).map e).Link := by
  cases e <;> exact ⟨()⟩
end FormalCD.BendDisciplineInterpretationExamples
