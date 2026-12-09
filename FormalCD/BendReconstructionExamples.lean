module

public import FormalCD.BendCanonicalModelExamples

/-! Independent original realization examples, SoSyM B.4 Definition 8.
Reconstruction is tested on raw syntax even when its encoding is not a model.
The comparison reads complete retained formulas and explicit mode data; the
mode mutation changes neither the full candidates nor the encoded graph. -/

@[expose] public section
namespace FormalCD.BendReconstructionExamples
open CategoryTheory DPGraph Metamodel Metamodel.Realization

abbrev emptySource := BendCanonicalModelExamples.emptySource
abbrev positive := BendCanonicalModelExamples.positive
abbrev zero := BendCanonicalModelExamples.zero
abbrev collision := BendCanonicalModelExamples.collision

-- [proof->req~formalcd-metamodel-realization~1]
theorem empty_roundtrip : decodeRaw (encode emptySource) (context emptySource) (modes emptySource) = emptySource.toRawOver := decode_encode _
-- [proof->req~formalcd-metamodel-realization~1]
theorem repeated_roundtrip : decodeRaw (encode positive) (context positive) (modes positive) = positive.toRawOver := decode_encode _
-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_roundtrip : decodeRaw (encode zero) (context zero) (modes zero) = zero.toRawOver := decode_encode _
-- [proof->req~formalcd-realization-boundaries~1]
theorem collision_roundtrip : decodeRaw (encode collision) (context collision) (modes collision) = collision.toRawOver := decode_encode _

-- [proof->req~formalcd-realization-boundaries~1]
theorem rejected_models_reconstruct :
    ¬ BendCanonicalModelExamples.Holds zero ∧
    ¬ BendCanonicalModelExamples.Holds collision ∧
    decodeRaw (encode zero) (context zero) (modes zero) = zero.toRawOver ∧
    decodeRaw (encode collision) (context collision) (modes collision) = collision.toRawOver :=
  ⟨BendCanonicalModelExamples.zero_rejected,BendCanonicalModelExamples.collision_rejected,zero_roundtrip,collision_roundtrip⟩

def retainedMode (mutated : Bool) : MapMode := if mutated then .ordinary else .bag

def modeData (mutated : Bool) : ModeData positive.carrier := ⟨fun _ => retainedMode mutated⟩

noncomputable def reconstructed (mutated : Bool) :=
  decodeRaw (encode positive) (context positive) (modeData mutated)

-- [proof->req~formalcd-metamodel-realization~1]
theorem actual_mode (mutated : Bool) {a b : positive.carrier} (edge : a ⟶ b) :
    (reconstructed mutated).mode edge = retainedMode mutated := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_roundtrip : reconstructed false = positive.toRawOver := repeated_roundtrip

-- The graph, candidates and all other metadata stay fixed. The explicit mode
-- field is the only input changed; no model or key hypothesis enters the test.
-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_declarations (mutated : Bool) :
    (reconstructed mutated).declarations = positive.declarations := decoded_declarations positive

-- [proof->req~formalcd-metamodel-realization~1]
theorem candidate_metadata (mutated : Bool) :
    (∀ v, (reconstructed mutated).className v = positive.className v) ∧
    (∀ {a b} (e : a ⟶ b), (reconstructed mutated).mapName e = positive.mapName e) ∧
    (∀ v, (reconstructed mutated).predefined v = positive.predefined v) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem mutation_rejected : reconstructed true ≠ positive.toRawOver := by
  intro same
  have hasOrdinary : ∃ (a b : (reconstructed true).carrier) (edge : a ⟶ b),
      (reconstructed true).mode edge = .ordinary :=
    ⟨Metamodel.Realization.Examples.SourceNode.left,Metamodel.Realization.Examples.SourceNode.right,false,rfl⟩
  rw [same] at hasOrdinary
  rcases hasOrdinary with ⟨a,b,edge,eq⟩
  cases eq

-- [proof->req~formalcd-metamodel-realization~1]
theorem duplicate_class_names :
    (reconstructed false).className Metamodel.Realization.Examples.SourceNode.left =
    (reconstructed false).className Metamodel.Realization.Examples.SourceNode.right := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem duplicate_map_names :
    (reconstructed false).mapName (a := Metamodel.Realization.Examples.SourceNode.left)
      (b := Metamodel.Realization.Examples.SourceNode.right) false =
    (reconstructed false).mapName (a := Metamodel.Realization.Examples.SourceNode.left)
      (b := Metamodel.Realization.Examples.SourceNode.right) true := rfl

/-- Full candidates with equal argument bags retain their distinct isolated
vertex assignments. The decoder recovers both as distinct typed declarations. -/
def collisionFormula (b : Bool) := BendCanonicalRestrictionsExamples.formula b

def collisionDeclared (b : Bool) : Declared collision :=
  ⟨collisionFormula b,by cases b with | false => exact Or.inl rfl | true => exact Or.inr rfl⟩

-- [proof->req~formalcd-formula-identity~1]
theorem retained_candidate (b : Bool) :
    ((context collision).describe (arityBinding.comp (encode collision))).candidate
      (formulas collision (collisionDeclared b)) = some (Candidate.ofFormula (collisionFormula b)) := by
  rw [context_describe]
  exact Metamodel.Realization.candidate_roundtrip collision (collisionDeclared b)

-- [proof->req~formalcd-formula-identity~1]
theorem reconstructed_collision (b : Bool) :
    collisionFormula b ∈ (decodeRaw (encode collision) (context collision) (modes collision)).declarations := by
  rw [decoded_declarations]
  exact (collisionDeclared b).property

-- [proof->req~formalcd-formula-identity~1]
theorem full_candidates_distinct : collisionFormula false ≠ collisionFormula true :=
  BendCanonicalRestrictionsExamples.collision_formulas_distinct

def isolatedValue (b : Bool) : Nat :=
  match Metamodel.Realization.Examples.isolatedValue (collisionFormula b) with
  | .left => 0
  | .right => 1

-- [proof->req~span-representation~1]
theorem actual_occurrence_count :
    BendCanonicalModelExamples.count true = (BendCanonicalModelExamples.encodedOccurrences true).length :=
  BendCanonicalModelExamples.count_actual true

def modeValue : MapMode → Nat | .ordinary => 0 | .inclusion => 1 | .bag => 2

def accepted {P : Prop} (_proof : P) : Nat := 1

-- [itest->req~formalcd-metamodel-realization~1]
-- [itest->req~formalcd-realization-boundaries~1]
def observations (mutated : Bool) : List Nat :=
  [accepted empty_roundtrip,accepted repeated_roundtrip,accepted zero_roundtrip,accepted collision_roundtrip,
   accepted duplicate_class_names,accepted duplicate_map_names,BendCanonicalModelExamples.count true,
   isolatedValue false,isolatedValue true,modeValue (retainedMode mutated)]

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_expected : observations false = [1,1,1,1,1,1,2,0,1,2] := rfl
-- [proof->req~formalcd-metamodel-realization~1]
theorem mutation_observed : observations true = [1,1,1,1,1,1,2,0,1,0] := rfl

end FormalCD.BendReconstructionExamples
