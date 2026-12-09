module

public import FormalCD.BendCanonicalRestrictionsExamples

/-! Independent ordinary whole-model witnesses. SoSyM §6.1.3/Figure 21c.
These examples import the original realization, not the new correspondence.
The typed candidate selects a complete repeated-argument formula or a complete
zero-arrow formula. The model law observes that choice; it does not weaken the
literal key, argument totality, declarations, or interpretation. -/

@[expose] public section
namespace FormalCD.BendCanonicalModelExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

abbrev Holds {R : Registry} (D : CDOver Metamodel.Realization.Examples.vocab R) :=
  (interpretation (context D)).IsModel diagram.toDPGraph (encode D)

def registry : Registry where
  Id := Empty
  name := Empty.elim
  kind := Empty.elim

/-- Matching comparison metadata: Bag mode, no predefined objects or identifiers,
and constant class/map names. Source defaults are therefore vacuous. -/
def fixture (S : Set (Formula Metamodel.Realization.Examples.vocab.signature Metamodel.Realization.Examples.sourceGraph)) :
    CDOver Metamodel.Realization.Examples.vocab registry where
  carrier := Metamodel.Realization.Examples.sourceGraph
  declarations := S
  className _ := "class"
  mapName _ := "map"
  predefined _ := none
  mode _ := .bag
  wellFormed :=
    { predefined_name := by intro _ _ h; cases h
      user_name := by rintro _ _ ⟨i,_⟩; cases i
      unique_predefined := by intro _ _ _ h; cases h
      inclusion_name := by intro _ _ _ h; cases h
      inclusion_decl := by intro _ _ _ h; cases h
      ordinary_decl := by intro _ _ _ h; cases h }

abbrev emptySource := fixture ∅
abbrev positive := fixture {Metamodel.Realization.Examples.repeated .right}
abbrev zero := fixture {Metamodel.Realization.Examples.zeroFormula}
abbrev collision := fixture {f | f = Metamodel.Realization.Examples.repeated .left ∨ f = Metamodel.Realization.Examples.repeated .right}

-- [proof->req~formalcd-metamodel-realization~1]
theorem empty_model : Holds emptySource := by
  apply (model_iff _).mpr
  constructor
  · rintro ⟨_,h⟩; cases h
  · rintro ⟨_,h⟩; cases h

-- [proof->req~formalcd-metamodel-realization~1]
theorem repeated_model : Holds positive :=
  (model_iff _).mpr ⟨Metamodel.Realization.Examples.positive_supported,Metamodel.Realization.Examples.positive_separated⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_rejected : ¬ Holds zero :=
  fun h => Metamodel.Realization.Examples.zero_not_model ((model_iff Metamodel.Realization.Examples.zero).mpr ((model_iff zero).mp h))

-- [proof->req~formalcd-realization-boundaries~1]
theorem collision_rejected : ¬ Holds collision :=
  fun h => Metamodel.Realization.Examples.collision_not_separated ((model_iff _).mp h).2

-- [proof->req~formalcd-realization-boundaries~1]
theorem source_boundaries :
    Holds Metamodel.Realization.Examples.positive ∧
    (names Metamodel.Realization.Examples.positive).name (vertex Metamodel.Realization.Examples.positive .left) =
      (names Metamodel.Realization.Examples.positive).name (vertex Metamodel.Realization.Examples.positive .right) ∧
    vertex Metamodel.Realization.Examples.positive .left ≠ vertex Metamodel.Realization.Examples.positive .right ∧
    extent Metamodel.Realization.Examples.positive .predef = ∅ :=
  ⟨Metamodel.Realization.Examples.positive_model,Metamodel.Realization.Examples.repeated_names_distinct_objects.1,
    Metamodel.Realization.Examples.repeated_names_distinct_objects.2,Metamodel.Realization.Examples.reserved_unrealized.2⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem unused_zero_accepted : Holds Metamodel.Realization.Examples.positive ∧
    IsEmpty (ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (Sum.inl (.cover 0)))) :=
  ⟨Metamodel.Realization.Examples.positive_model,BendCanonicalRestrictionsExamples.unused_zero_empty⟩

-- [proof->req~formalcd-formula-identity~1]
theorem collision_retains_full_bindings :
    Metamodel.Realization.Examples.repeated .left ≠ Metamodel.Realization.Examples.repeated .right ∧
    Nonempty (BagEquiv ((encode Metamodel.Realization.Examples.collision).map Edge.args)
      (BendCanonicalRestrictionsExamples.formulaObject false) (BendCanonicalRestrictionsExamples.formulaObject true)) ∧
    ¬ Holds Metamodel.Realization.Examples.collision :=
  ⟨BendCanonicalRestrictionsExamples.collision_formulas_distinct,BendCanonicalRestrictionsExamples.collision_args_bags false true,Metamodel.Realization.Examples.collision_not_model⟩

/-- Both branches are full well-typed source formulas. Only their selected
arity/occurrences change. The surrounding CD retains its complete defaults. -/
def candidateFormula : Bool → Formula Metamodel.Realization.Examples.vocab.signature Metamodel.Realization.Examples.sourceGraph
  | true => Metamodel.Realization.Examples.repeated .right
  | false => Metamodel.Realization.Examples.zeroFormula

def candidateSource (repeated : Bool) : CDOver Metamodel.Realization.Examples.vocab registry :=
  fixture {candidateFormula repeated}

def candidateOccurrences : (repeated : Bool) →
    List (ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (candidateFormula repeated).symbol))
  | true => BendCanonicalRestrictionsExamples.occurrences
  | false => []

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_occurrences_complete (repeated : Bool)
    (i : ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (candidateFormula repeated).symbol)) :
    i ∈ candidateOccurrences repeated := by
  cases repeated with
  | true => exact BendCanonicalRestrictionsExamples.occurrences_complete i
  | false =>
    rcases i with ⟨_,_,edge⟩
    cases edge with | edge i => exact Fin.elim0 i

-- [proof->req~span-representation~1]
theorem candidate_occurrences_distinct (repeated : Bool) : (candidateOccurrences repeated).Nodup := by
  cases repeated with
  | true => exact BendCanonicalRestrictionsExamples.occurrences_nodup
  | false => exact List.nodup_nil

/-- The original occurrence list indexes the actual encoded args fiber. -/
noncomputable def candidateFiberEquiv (repeated : Bool) :
    ((encode (candidateSource repeated)).map Edge.args).toFamily.Index
      (formulas (candidateSource repeated) ⟨candidateFormula repeated,rfl⟩) ≃
    ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (candidateFormula repeated).symbol) :=
  (argumentIndex (candidateSource repeated) _).trans
    (Equiv.cast (congrArg
      (fun f : Declared (candidateSource repeated) => ArrowData (Metamodel.Realization.Examples.vocab.signature.arity f.val.symbol))
      ((formulas (candidateSource repeated)).symm_apply_apply ⟨candidateFormula repeated,rfl⟩)))

noncomputable def encodedOccurrences (repeated : Bool) :=
  (candidateOccurrences repeated).map (candidateFiberEquiv repeated).symm

-- [proof->req~formalcd-metamodel-realization~1]
theorem encoded_occurrences_complete (repeated : Bool)
    (x : ((encode (candidateSource repeated)).map Edge.args).toFamily.Index
      (formulas (candidateSource repeated) ⟨candidateFormula repeated,rfl⟩)) :
    x ∈ encodedOccurrences repeated := by
  apply List.mem_map.mpr
  exact ⟨candidateFiberEquiv repeated x,candidate_occurrences_complete _ _,
    (candidateFiberEquiv repeated).symm_apply_apply x⟩

-- [proof->req~span-representation~1]
theorem encoded_occurrences_distinct (repeated : Bool) : (encodedOccurrences repeated).Nodup :=
  (candidate_occurrences_distinct repeated).map (candidateFiberEquiv repeated).symm.injective

-- [proof->req~formalcd-realization-boundaries~1]
theorem candidate_model_exact (repeated : Bool) : Holds (candidateSource repeated) ↔ repeated = true := by
  cases repeated with
  | false => exact ⟨fun h => False.elim (zero_rejected h),fun h => Bool.noConfusion h⟩
  | true => exact ⟨fun _ => rfl,fun _ => repeated_model⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_whole_model : Holds (candidateSource true) := repeated_model

-- [proof->req~formalcd-realization-boundaries~1]
theorem candidate_mutation_rejected : ¬ Holds (candidateSource false) := zero_rejected

def count (repeated : Bool) : Nat := (candidateOccurrences repeated).length

-- [proof->req~span-representation~1]
theorem count_actual (repeated : Bool) : count repeated = (encodedOccurrences repeated).length := by
  simp only [count,encodedOccurrences,List.length_map]

def accepted {P : Prop} (_proof : P) : Nat := 1
def rejected {P : Prop} (_proof : ¬ P) : Nat := 0

-- Status outputs retain actual whole-model proofs/refutations. Counts enumerate
-- original link identities; the repeated target equality is separately proved.
-- [itest->req~formalcd-realization-boundaries~1]
def observations (repeated : Bool) : List Nat :=
  [accepted empty_model,accepted repeated_model,rejected zero_rejected,rejected collision_rejected,
   BendCanonicalRestrictionsExamples.occurrences.length,accepted BendCanonicalAritiesExamples.repeated_targets,count repeated]

-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations true = [1,1,0,0,2,1,2] := rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_observed : observations false = [1,1,0,0,2,1,0] := rfl

end FormalCD.BendCanonicalModelExamples
