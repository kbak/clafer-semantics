module

public import FormalCD.Metamodel.Realization.Self
public import FormalCD.BendLocalReconstructionExamples

/-! Independent ordinary Figure 21c oracle. The Bend self-instance model is not
imported. Counts range over the original effective formulas and original arity
occurrences. Changing only the retained descriptor preserves the complete
encoding and both carriers, but violates the actual ad declaration. -/

@[expose] public section
namespace FormalCD.BendSelfInstanceExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

/-- A complete enumeration of original effective declaration identities. -/
def declarations : List Declaration :=
  [.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,
   .nameSet,.predefNameSet,.soSet,.taSet,.predSet,.nameTotal,.nameSingle,
   .predefNameTotal,.predefNameSingle,.soTotal,.soSingle,.taTotal,.taSingle,
   .argsTotal,.predTotal,.predSingle,.classifiersCover,.classifiersDisjoint,
   .predefinedCover,.predefinedDisjoint,.key,.nd,.ad]

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem declarations_complete (d : Declaration) : d ∈ declarations := by cases d <;> decide

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem declarations_nodup : declarations.Nodup := by decide

abbrev Occurrence := Σ d : Declaration, ArrowData (vocabulary.signature.arity (declaration d).symbol)

def occurrences : List Occurrence := declarations.flatMap fun d => (Self.arityEdges d).map (Sigma.mk d)

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem occurrences_complete (l : Occurrence) : l ∈ occurrences := by
  rcases l with ⟨d,a⟩
  exact List.mem_flatMap.mpr ⟨d,declarations_complete d,
    List.mem_map.mpr ⟨a,Self.arityEdges_complete d a,rfl⟩⟩

/-- Each observed occurrence is the actual link identity in the ordinary model.
The codomain is the encoded Args link carrier, not its set of target values. -/
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem actual_argument_covered (l : ((encode diagram).map Edge.args).Link) :
    ∃ a ∈ occurrences, Self.argumentLinksEquiv a = l :=
  ⟨Self.argumentLinksEquiv.symm l,occurrences_complete _,Self.argumentLinksEquiv.apply_symm_apply l⟩

-- [proof->req~formalcd-formula-identity~1]
theorem original_occurrence_identity (a b : Occurrence) :
    Self.argumentLinksEquiv a = Self.argumentLinksEquiv b ↔ a = b :=
  Self.argumentLinksEquiv.injective.eq_iff

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem formula_count : declarations.length = Fintype.card (extent diagram .formula) := by
  rw [Self.thirty_formula_objects]; rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem argument_count : occurrences.length = Fintype.card (((encode diagram).map Edge.args).Link) := by
  rw [Self.forty_six_argument_links]; rfl

noncomputable def selected (present : Bool) :
    ArityDescriptor (σ := vocabulary.signature) (G := diagram.carrier) (arityBinding.comp (encode diagram)) :=
  if present then descriptor diagram else ArityDescriptor.missing _

noncomputable def candidateContext (present : Bool) :
    Metamodel.Context registry vocabulary.signature diagram.carrier (Ambient diagram) where
  names := names diagram
  arities := arities diagram
  describe d := by
    classical
    exact if h : d = arityBinding.comp (encode diagram) then h.symm ▸ selected present else ArityDescriptor.missing d

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem selected_valid : ArityDiscipline (arities diagram) (arityBinding.comp (encode diagram)) (selected true) :=
  arity_discipline diagram

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem actual_model :
    (interpretation (candidateContext true)).IsModel diagram.toDPGraph (encode diagram) := by
  have same : candidateContext true = context diagram := rfl
  exact same.symm ▸ Self.self_instantiation

/-- The complete admitted binding is identical under both context choices. -/
-- [proof->req~formalcd-formula-identity~1]
theorem unchanged_graph (_present : Bool) :
    (show diagram.carrier ⥤q semanticGraph (Ambient diagram) from encode diagram) = Self.selfModel.val := rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem missing_rejected :
    ¬ ArityDiscipline (arities diagram) (arityBinding.comp (encode diagram)) (selected false) := by
  intro valid
  let f : extent diagram .formula := formulas diagram ⟨declaration .ad,declared .ad⟩
  obtain ⟨candidate,chosen,_⟩ := valid.formulas f
  cases chosen

-- [proof->req~formalcd-realization-boundaries~1]
theorem candidate_mutation_rejected :
    ¬ (interpretation (candidateContext false)).IsModel diagram.toDPGraph (encode diagram) := by
  intro model
  have ad := model _ (declared .ad)
  change ArityDiscipline (candidateContext false).arities (arityBinding.comp (encode diagram))
    ((candidateContext false).describe (arityBinding.comp (encode diagram))) at ad
  have chosen : (candidateContext false).describe (arityBinding.comp (encode diagram)) = selected false := by
    simp [candidateContext]
  rw [chosen] at ad
  exact missing_rejected ad

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem reconstruction :
    decodeRaw Self.selfModel.val (context diagram) (modes diagram) = diagram.toRawOver := Self.self_reconstruction

/-- Ordinary local reconstruction reads the fixed descriptor directly. It takes
no source object as a decoder parameter and uses no global selector. -/
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem local_reconstruction :
    BendLocalReconstructionExamples.reconstructed diagram false = diagram.toRawOver :=
  BendLocalReconstructionExamples.roundtrip diagram

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_presence (present : Bool) (f : extent diagram .formula) :
    ((selected present).candidate f).isSome = present := by cases present <;> rfl

def checked {P : Prop} (_ : P) : Nat := 1

def presence (present : Bool) : Nat := if present then 1 else 0

-- [itest->req~formalcd-metamodel-self-instance~1]
def observations (present : Bool) : List Nat :=
  [checked actual_model,declarations.length,occurrences.length,checked local_reconstruction,presence present]

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem observations_exact : observations true = [1,30,46,1,1] := by decide

-- [proof->req~formalcd-realization-boundaries~1]
theorem mutation_observations : observations false = [1,30,46,1,0] := by decide
end FormalCD.BendSelfInstanceExamples
