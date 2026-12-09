module

public import FormalCD.Metamodel.Examples

/-!
# Independent formula admission and projection witnesses

These use ordinary Candidate, Formula and BagEquiv directly, without importing
the Bend correspondence. Literal key and total-argument meanings are unchanged.
-/

@[expose] public section
namespace FormalCD.BendFormulaIdentityExamples
open CategoryTheory DPGraph FormalCD.Metamodel

abbrev loopSignature := Metamodel.Examples.loopSignature
abbrev loops := Metamodel.Examples.loops
abbrev ordered := Metamodel.Examples.ordered
abbrev repeated := Metamodel.Examples.repeated

def reconstructed (move : Bool) : Formula loopSignature loops :=
  (Candidate.ofFormula (ordered move)).toFormula (Candidate.ofFormula_valid _)

-- [proof->req~formalcd-formula-identity~1]
theorem reconstructed_identity (move : Bool) : reconstructed move = ordered move :=
  Candidate.to_ofFormula _

-- [proof->req~formalcd-formula-identity~1]
theorem changed_position : ordered false ≠ ordered true := Metamodel.Examples.changed_position

-- [proof->req~formalcd-formula-identity~1]
theorem changed_symbol : repeated ≠ (⟨true,repeated.binding⟩ : Formula loopSignature loops) :=
  Metamodel.Examples.changed_symbol

-- [proof->req~formalcd-formula-identity~1]
theorem repeated_occurrences :
    repeated.binding.map (X := Metamodel.Examples.Point.point) (Y := Metamodel.Examples.Point.point) false =
    repeated.binding.map (X := Metamodel.Examples.Point.point) (Y := Metamodel.Examples.Point.point) true := rfl

-- [proof->req~formalcd-formula-identity~1]
def argument_bags : Predicates.BagEquiv Metamodel.Examples.orderedArgs false true :=
  Metamodel.Examples.orderedArgsBag

-- [proof->req~formalcd-formula-identity~1]
theorem bag_projection_does_not_identify : ordered false ≠ ordered true ∧
    Nonempty (Predicates.BagEquiv Metamodel.Examples.orderedArgs false true) := ⟨changed_position,⟨argument_bags⟩⟩

-- [proof->req~formalcd-formula-identity~1]
theorem literal_key_unchanged : ¬ Predicates.Key Metamodel.Examples.orderedKeyFamily :=
  Metamodel.Examples.ordered_literal_key_fails

-- [proof->req~formalcd-formula-identity~1]
theorem repeated_key_and_total : Predicates.Key Metamodel.Examples.repeatedKeyFamily ∧
    Predicates.Total Metamodel.Examples.repeatedArgs :=
  ⟨Metamodel.Examples.repeated_literal_key,Metamodel.Examples.repeated_total⟩

-- [proof->req~formalcd-formula-identity~1]
theorem repeated_keeps_occurrence_keys : ¬ Predicates.SetValued Metamodel.Examples.repeatedArgs :=
  Metamodel.Examples.repeated_not_setValued

def doubleCandidate : Candidate loopSignature loops where
  symbol := false
  vertex _ := .point
  argument e := ⟨.point,.point,!(!e.2.2)⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem double_represents : Candidate.ofFormula (ordered false) = doubleCandidate := by
  change (⟨false,fun _ => Metamodel.Examples.Point.point,fun e =>
    ⟨Metamodel.Examples.Point.point,Metamodel.Examples.Point.point,e.2.2⟩⟩ : Candidate loopSignature loops) =
    ⟨false,fun _ => Metamodel.Examples.Point.point,fun e => ⟨Metamodel.Examples.Point.point,Metamodel.Examples.Point.point,!(!e.2.2)⟩⟩
  apply congrArg (fun arguments : ArrowData loops → ArrowData loops =>
    (⟨false,fun _ => Metamodel.Examples.Point.point,arguments⟩ : Candidate loopSignature loops))
  funext e
  rcases e with ⟨x,y,b⟩
  cases x; cases y; cases b <;> rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem double_admitted : doubleCandidate.Valid :=
  (Candidate.valid_iff_represents _).mpr ⟨ordered false,double_represents⟩

def unary := Predicates.Arity.unary

def badSource : Candidate Predicates.signature unary := Metamodel.Examples.badIncidence

def badTarget : Candidate Predicates.signature unary where
  symbol := .total
  vertex _ := .source
  argument _ := ⟨.source,.target,Predicates.Arity.UnaryEdge.arrow⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem source_rejected : ¬ badSource.Valid := Metamodel.Examples.bad_incidence_rejected

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem target_rejected : ¬ badTarget.Valid := by
  intro h
  have ht := h.target ⟨.source,.target,Predicates.Arity.UnaryEdge.arrow⟩
  cases ht

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem malformed_have_no_formulas :
    (¬ ∃ f, Candidate.ofFormula f = badSource) ∧ (¬ ∃ f, Candidate.ofFormula f = badTarget) :=
  ⟨fun h => source_rejected ((Candidate.valid_iff_represents _).mpr h),
   fun h => target_rejected ((Candidate.valid_iff_represents _).mpr h)⟩

-- One isolated center, no arrows, and an unbounded target vertex carrier.
def center : Quiv := ⟨Unit,⟨fun _ _ => Empty⟩⟩
def discreteNat : Quiv := ⟨Nat,⟨fun _ _ => Empty⟩⟩
def centerSignature : Signature := ⟨Unit,fun _ => center⟩

def isolated (n : Nat) : Formula centerSignature discreteNat :=
  ⟨(),{obj := fun _ => n,map := fun e => nomatch e}⟩

def reconstructCenter (n : Nat) : Formula centerSignature discreteNat :=
  (Candidate.ofFormula (isolated n)).toFormula (Candidate.ofFormula_valid _)

-- [proof->req~formalcd-formula-identity~1]
theorem center_preserved (n : Nat) : (reconstructCenter n).binding.obj () = n := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem isolated_different : isolated 0 ≠ isolated 1 := by
  intro h
  have hv := congrArg (fun f : Formula centerSignature discreteNat => f.binding.obj ()) h
  cases hv

-- [proof->req~formalcd-formula-identity~1]
theorem arrow_projection_equal (a b : Nat) :
    (Candidate.ofFormula (isolated a)).argument = (Candidate.ofFormula (isolated b)).argument := by
  funext e
  exact e.2.2.elim

-- [proof->req~formalcd-formula-identity~1]
theorem zero_arrow_admitted (n : Nat) : (Candidate.ofFormula (isolated n)).Valid := Candidate.ofFormula_valid _

-- Unbounded arity vertices and unbounded arrow identities, without enumeration.
structure Natural where
  value : Nat
instance : Quiver Natural := ⟨fun x y => {e : Nat // e = x.value ∧ e = y.value}⟩
def naturalLoops : Quiv := Quiv.of Natural
def infiniteSignature : Signature := ⟨Unit,fun _ => naturalLoops⟩

def infinite (offset : Nat) : Formula infiniteSignature naturalLoops where
  symbol := ()
  binding.obj n := ⟨n.value + offset⟩
  binding.map e := ⟨e.val + offset,congrArg (· + offset) e.property.1,congrArg (· + offset) e.property.2⟩

-- [proof->req~formalcd-formula-identity~1]
theorem infinite_admitted (offset : Nat) : (Candidate.ofFormula (infinite offset)).Valid := Candidate.ofFormula_valid _

-- [proof->req~formalcd-formula-identity~1]
theorem infinite_vertex (offset n : Nat) : ((infinite offset).binding.obj ⟨n⟩).value = n + offset := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem infinite_arrow (offset n : Nat) :
    ((infinite offset).binding.map (⟨n,rfl,rfl⟩ : (⟨n⟩ : naturalLoops) ⟶ ⟨n⟩)).val = n + offset := rfl

def observations : List Nat :=
  [if Metamodel.Examples.firstArg (reconstructed false) then 1 else 0,
   if Metamodel.Examples.firstArg (reconstructed true) then 1 else 0,
   if Metamodel.Examples.firstArg repeated then 1 else 0,
   (reconstructCenter 7).binding.obj (), ((infinite 25).binding.obj ⟨12⟩).value]

-- [proof->req~formalcd-formula-identity~1]
theorem observations_expected : observations = [0,1,1,7,37] := rfl

end FormalCD.BendFormulaIdentityExamples
