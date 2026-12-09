module

public import FormalCD.BendFormulaIdentityExamples

/-! Independent ordinary full-formula and indexed-family observations.
SoSyM §6.1.3 / Appendix 2 Definition 8. No Bend bank implementation is imported. -/

@[expose] public section
namespace FormalCD.BendEffectiveSyntaxExamples
open CategoryTheory DPGraph FormalCD.Metamodel

abbrev isolated := BendFormulaIdentityExamples.isolated
abbrev isolatedSignature := BendFormulaIdentityExamples.centerSignature
abbrev isolatedCarrier := BendFormulaIdentityExamples.discreteNat

def isolatedBank : Set (Formula isolatedSignature isolatedCarrier) := Set.range isolated

-- [proof->req~formalcd-formula-identity~1]
theorem isolated_injective : Function.Injective isolated := by
  intro a b h
  exact congrArg (fun f : Formula isolatedSignature isolatedCarrier => f.binding.obj ()) h

-- [proof->req~formalcd-metamodel-realization~1]
theorem all_isolated_declared (n : Nat) : isolated n ∈ isolatedBank := ⟨n,rfl⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_arrow_valid (n : Nat) : (Candidate.ofFormula (isolated n)).Valid :=
  Candidate.ofFormula_valid _

-- [proof->req~formalcd-realization-boundaries~1]
theorem no_isolated_argument (n : Nat) : ¬ Nonempty (ArrowData (isolatedSignature.arity (isolated n).symbol)) := by
  rintro ⟨⟨_,_,e⟩⟩
  exact e.elim

-- Authored multiplicity does not change the effective declaration set.
-- [proof->req~formalcd-metamodel-realization~1]
theorem duplicate_occurrences :
    ({isolated 0} ∪ {isolated 0,isolated 1} : Set (Formula isolatedSignature isolatedCarrier)) =
      {isolated 0,isolated 1} := by simp

-- An ordinary signature with two distinct arrows and a one-arrow target.
def arity : Quiv := ⟨Unit,⟨fun _ _ => Bool⟩⟩
def target : Quiv := ⟨Unit,⟨fun _ _ => Unit⟩⟩
def signature : Signature := ⟨Unit,fun _ => arity⟩
def repeated : Formula signature target := ⟨(),{obj := fun _ => (),map := fun _ => ()}⟩

def position (b : Bool) : ArrowData arity := ⟨(),(),b⟩

def repeatArguments : IndexedFamily Unit (ArrowData target) where
  Index _ := ArrowData arity
  eval _ := (Candidate.ofFormula repeated).argument

def link (b : Bool) : repeatArguments.toSpan.Link := ⟨(),position b⟩
def links : List repeatArguments.toSpan.Link := [link false,link true]

-- [proof->req~formalcd-metamodel-realization~1]
theorem links_complete (l : repeatArguments.toSpan.Link) : l ∈ links := by
  rcases l with ⟨⟨⟩,⟨⟨⟩,⟨⟩,b⟩⟩
  cases b with
  | false => exact List.mem_cons_self
  | true => exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

-- [proof->req~formalcd-metamodel-realization~1]
theorem distinct_occurrences : link false ≠ link true := by
  intro h
  cases h

-- [proof->req~formalcd-metamodel-realization~1]
theorem repeated_targets : repeatArguments.toSpan.target (link false) =
    repeatArguments.toSpan.target (link true) := rfl

-- [proof->req~span-family-correspondence~1]
theorem source_fiber_roundtrip (b : Bool) :
    repeatArguments.spanFamilyEquivalence.equiv () ⟨link b,rfl⟩ = position b := rfl

def recovered (b : Bool) : Bool :=
  (repeatArguments.spanFamilyEquivalence.equiv () ⟨link b,rfl⟩).2.2

def observations : List Nat :=
  [(isolated 0).binding.obj (),(isolated 1).binding.obj (),(isolated 7).binding.obj (),
   links.length,if recovered false then 1 else 0,if recovered true then 1 else 0]

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_expected : observations = [0,1,7,2,0,1] := rfl

end FormalCD.BendEffectiveSyntaxExamples
