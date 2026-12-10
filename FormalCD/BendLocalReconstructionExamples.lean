module

public import FormalCD.BendReconstructionExamples

/-! Independent ordinary local reconstruction examples, SoSyM Appendix 2
Definition 8. The oracle uses the original subset/span encoding and full
ordinary candidates. Both invalid-as-model sources reconstruct, and changing
only the retained candidate to missing loses a complete declaration. -/

@[expose] public section
universe s av ae p v e u w
namespace FormalCD.BendLocalReconstructionExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

/-- Ordinary decoder with its selected descriptor supplied directly. This is
exactly the original raw decoder's local observation, not a new semantics. -/
def decodeLocal {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}} {G : Quiv.{v,e}} {U : Type u}
    (m : graph ⥤q semanticGraph.{u,w} U) (names : NameContext R U)
    (arities : ArityContext Voc.signature G U)
    (descriptor : ArityDescriptor (σ := Voc.signature) (G := G) (arityBinding.comp m))
    (modes : ModeData G) : RawOver Voc R where
  carrier := G
  declarations := {formula | ∃ f, descriptor.candidate f = some (Candidate.ofFormula formula)}
  className v := names.name (arities.vertex v)
  mapName edge := names.name (arities.arrow ⟨_,_,edge⟩)
  predefined v := names.identifier (arities.vertex v)
  mode edge := modes.mode ⟨_,_,edge⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_selected {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}} {G : Quiv.{v,e}} {U : Type u}
    (m : graph ⥤q semanticGraph.{u,w} U)
    (context : Metamodel.Context.{p,s,av,ae,v,e,u,w} R Voc.signature G U) (modes : ModeData G) :
    decodeLocal m context.names context.arities (context.describe (arityBinding.comp m)) modes =
      decodeRaw m context modes := rfl

noncomputable def reconstructed {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (D : CDOver.{s,av,ae,p,v,e} Voc R) (missing : Bool) : RawOver Voc R :=
  decodeLocal (encode D) (names D) (arities D)
    (if missing then ArityDescriptor.missing _ else descriptor D) (modes D)

-- [proof->req~formalcd-metamodel-realization~1]
theorem roundtrip {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (D : CDOver.{s,av,ae,p,v,e} Voc R) : reconstructed D false = D.toRawOver := by
  have same := original_selected (encode D) (context D) (modes D)
  rw [context_describe] at same
  exact same.trans (decode_encode D)

abbrev emptySource := BendReconstructionExamples.emptySource
abbrev positive := BendReconstructionExamples.positive
abbrev zero := BendReconstructionExamples.zero
abbrev collision := BendReconstructionExamples.collision

-- [proof->req~formalcd-metamodel-realization~1]
theorem empty_roundtrip : reconstructed emptySource false = emptySource.toRawOver := roundtrip _
-- [proof->req~formalcd-metamodel-realization~1]
theorem repeated_roundtrip : reconstructed positive false = positive.toRawOver := roundtrip _
-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_roundtrip : reconstructed zero false = zero.toRawOver := roundtrip _
-- [proof->req~formalcd-realization-boundaries~1]
theorem collision_roundtrip : reconstructed collision false = collision.toRawOver := roundtrip _

-- [proof->req~formalcd-realization-boundaries~1]
theorem invalid_models_reconstruct :
    ¬ BendCanonicalModelExamples.Holds zero ∧ ¬ BendCanonicalModelExamples.Holds collision ∧
    reconstructed zero false = zero.toRawOver ∧ reconstructed collision false = collision.toRawOver :=
  ⟨BendCanonicalModelExamples.zero_rejected,BendCanonicalModelExamples.collision_rejected,zero_roundtrip,collision_roundtrip⟩

/-- The mutation alters no represented graph, metadata, modes, or incidence.
Its missing candidate is still a well-typed descriptor on the same packet. -/
-- [proof->req~formalcd-declarations~1]
theorem missing_declarations {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (D : CDOver.{s,av,ae,p,v,e} Voc R) : (reconstructed D true).declarations = ∅ := by
  ext formula
  change (∃ f, (ArityDescriptor.missing (arityBinding.comp (encode D))).candidate f = some _) ↔ False
  constructor
  · rintro ⟨_,eq⟩; cases eq
  · exact False.elim

-- [proof->req~formalcd-metamodel-realization~1]
theorem metadata_unchanged {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
    (D : CDOver.{s,av,ae,p,v,e} Voc R) (missing : Bool) :
    (∀ v, (reconstructed D missing).className v = D.className v) ∧
    (∀ {a b} (edge : a ⟶ b), (reconstructed D missing).mapName edge = D.mapName edge) ∧
    (∀ v, (reconstructed D missing).predefined v = D.predefined v) ∧
    (∀ {a b} (edge : a ⟶ b), (reconstructed D missing).mode edge = D.mode edge) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem mutation_rejected : reconstructed positive true ≠ positive.toRawOver := by
  intro same
  have empty := missing_declarations positive
  rw [same] at empty
  have member : positive.declarations.Nonempty := ⟨Metamodel.Realization.Examples.repeated .right,rfl⟩
  rw [empty] at member
  exact Set.not_nonempty_empty member

-- [proof->req~formalcd-metamodel-realization~1]
theorem duplicate_class_names :
    (reconstructed positive false).className Metamodel.Realization.Examples.SourceNode.left =
    (reconstructed positive false).className Metamodel.Realization.Examples.SourceNode.right := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem duplicate_map_names :
    (reconstructed positive false).mapName (a := Metamodel.Realization.Examples.SourceNode.left)
      (b := Metamodel.Realization.Examples.SourceNode.right) false =
    (reconstructed positive false).mapName (a := Metamodel.Realization.Examples.SourceNode.left)
      (b := Metamodel.Realization.Examples.SourceNode.right) true := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem isolated_retained (b : Bool) :
    BendReconstructionExamples.collisionFormula b ∈ (reconstructed collision false).declarations := by
  exact ⟨formulas collision (BendReconstructionExamples.collisionDeclared b),
    candidate_roundtrip collision (BendReconstructionExamples.collisionDeclared b)⟩

-- [proof->req~formalcd-formula-identity~1]
theorem isolated_distinct :
    BendReconstructionExamples.collisionFormula false ≠ BendReconstructionExamples.collisionFormula true :=
  BendReconstructionExamples.full_candidates_distinct

/-- Executable presence reflects the actual optional candidate, not an
unrelated checker status. -/
def presence (missing : Bool) : Nat := if missing then 0 else 1

-- [proof->req~formalcd-formula-identity~1]
theorem presence_exact (missing : Bool) (f : Declared positive) :
    (if ((if missing then ArityDescriptor.missing _ else descriptor positive).candidate
      (formulas positive f)).isSome then 1 else 0) = presence missing := by
  cases missing with
  | false => rw [show (if false then ArityDescriptor.missing _ else descriptor positive) = descriptor positive from rfl,
      candidate_roundtrip]; rfl
  | true => rfl

def retainedMode : MapMode := .bag

-- [proof->req~formalcd-metamodel-realization~1]
theorem actual_mode (missing : Bool) :
    (reconstructed positive missing).mode (a := Metamodel.Realization.Examples.SourceNode.left)
      (b := Metamodel.Realization.Examples.SourceNode.right) false = retainedMode := rfl

def accepted {P : Prop} (_proof : P) : Nat := 1

-- [itest->req~formalcd-metamodel-realization~1]
-- [itest->req~formalcd-realization-boundaries~1]
def observations (missing : Bool) : List Nat :=
  [accepted empty_roundtrip,accepted repeated_roundtrip,accepted zero_roundtrip,accepted collision_roundtrip,
   accepted duplicate_class_names,accepted duplicate_map_names,BendCanonicalModelExamples.count true,
   BendReconstructionExamples.isolatedValue false,BendReconstructionExamples.isolatedValue true,
   BendReconstructionExamples.modeValue retainedMode,
   presence missing]

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_expected : observations false = [1,1,1,1,1,1,2,0,1,2,1] := rfl
-- [proof->req~formalcd-metamodel-realization~1]
theorem mutation_observed : observations true = [1,1,1,1,1,1,2,0,1,2,0] := rfl

end FormalCD.BendLocalReconstructionExamples
