module

public import FormalCD.Metamodel.Realization.Examples

/-! SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
Independent ordinary canonical arity witnesses. Executable observations use
source formulas; the equations below identify them with the selected descriptor
and actual encoded argument fibers. No Bend correspondence is imported. -/

@[expose] public section
namespace FormalCD.BendCanonicalAritiesExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

abbrev source := Metamodel.Realization.Examples.positive
abbrev original := Metamodel.Realization.Examples.repeated .right

def declared : Declared source := ⟨original,rfl⟩
noncomputable def formulaObject : extent source .formula := formulas source declared

def occurrence : Bool → ArrowData Metamodel.Realization.Examples.positionGraph
  | false => ⟨_,_,Metamodel.Realization.Examples.PositionEdge.first⟩
  | true => ⟨_,_,Metamodel.Realization.Examples.PositionEdge.second⟩

theorem original_recovered : (formulas source).symm formulaObject = declared :=
  (formulas source).symm_apply_apply declared

noncomputable def occurrenceEquiv : ArrowData Metamodel.Realization.Examples.positionGraph ≃
    ArrowData (Metamodel.Realization.Examples.vocab.signature.arity ((formulas source).symm formulaObject).val.symbol) :=
  Equiv.cast (congrArg (fun d : Declared source => ArrowData (Metamodel.Realization.Examples.vocab.signature.arity d.val.symbol)) original_recovered).symm

noncomputable def encodedOccurrence (b : Bool) :
    ArrowData (Metamodel.Realization.Examples.vocab.signature.arity ((formulas source).symm formulaObject).val.symbol) :=
  occurrenceEquiv (occurrence b)

-- Construct the original sigma link directly, before applying argumentIndex.
noncomputable def argument (b : Bool) : ((encode source).map Edge.args).toFamily.Index formulaObject :=
  ⟨⟨formulaObject,encodedOccurrence b⟩,rfl⟩

noncomputable def selected : Candidate Metamodel.Realization.Examples.vocab.signature source.carrier :=
  Candidate.ofFormula ((formulas source).symm formulaObject).val

-- [proof->req~formalcd-metamodel-realization~1]
theorem selected_original : selected = Candidate.ofFormula original := by
  unfold selected
  rw [original_recovered]
  rfl

-- [proof->req~span-family-correspondence~1]
theorem argument_index (b : Bool) : argumentIndex source formulaObject (argument b) = encodedOccurrence b := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem descriptor_index (b : Bool) :
    (descriptor source).index formulaObject selected (argument b) = some (encodedOccurrence b) := by
  simp [descriptor,selected,Candidate.ofFormula,argument_index]

noncomputable def originalIndex (b : Bool) : Option (ArrowData Metamodel.Realization.Examples.positionGraph) :=
  Option.map occurrenceEquiv.symm ((descriptor source).index formulaObject selected (argument b))

-- [proof->req~formalcd-metamodel-realization~1]
theorem original_index (b : Bool) : originalIndex b = some (occurrence b) := by
  unfold originalIndex
  rw [descriptor_index]
  simp [encodedOccurrence]

-- [proof->req~span-representation~1]
theorem arguments_distinct : argument false ≠ argument true := by
  intro h
  have h' := congrArg (argumentIndex source formulaObject) h
  rw [argument_index,argument_index] at h'
  have he := occurrenceEquiv.injective h'
  cases he

-- [proof->req~formalcd-metamodel-realization~1]
theorem argument_target (b : Bool) :
    (((encode source).map Edge.args).target (argument b).val).val =
      arrow source ((Candidate.ofFormula original).argument (occurrence b)) := by
  rw [argumentIndex_target,argument_index]
  have transport (d z : Declared source) (same : d = z)
      (i : ArrowData (Metamodel.Realization.Examples.vocab.signature.arity z.val.symbol)) :
      (Candidate.ofFormula d.val).argument (Equiv.cast (congrArg (fun d : Declared source => ArrowData (Metamodel.Realization.Examples.vocab.signature.arity d.val.symbol)) same).symm i) =
      (Candidate.ofFormula z.val).argument i := by cases same; rfl
  exact congrArg (arrow source) (transport _ _ original_recovered (occurrence b))

-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_targets : ((encode source).map Edge.args).target (argument false).val =
    ((encode source).map Edge.args).target (argument true).val := by
  apply Subtype.ext
  rw [argument_target,argument_target]
  rfl

-- Canonical discipline is unconditional: no literal-key or total-args premise.
-- [proof->req~formalcd-metamodel-realization~1]
theorem canonical_valid : ArityDiscipline (arities source) (arityBinding.comp (encode source)) (descriptor source) :=
  arity_discipline source

-- [proof->req~formalcd-metamodel-realization~1]
theorem canonical_satisfies : (interpretation (context source)).Satisfies (encode source) ad :=
  satisfies_arities source

-- These malformed descriptors leave the actual encoded graph unchanged.
noncomputable def collapsed : ArityDescriptor (σ := Metamodel.Realization.Examples.vocab.signature)
    (G := source.carrier) (arityBinding.comp (encode source)) where
  candidate := (descriptor source).candidate
  index _ c _ := by
    classical
    exact if h : c.symbol = Sum.inr () then
      some (h.symm ▸ occurrence false) else none

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem collapsed_rejected : ¬ collapsed.ValidAt (arities source) formulaObject := by
  rintro ⟨c,hc,hvalid,⟨e,indices,targets⟩,pred,predicate⟩
  have hc' : selected = c := Option.some.inj hc
  subst c
  have equal : e (argument false) = e (argument true) :=
    Option.some.inj ((indices (argument false)).symm.trans (indices (argument true)))
  exact arguments_distinct (e.injective equal)

noncomputable def missingIndex : ArityDescriptor (σ := Metamodel.Realization.Examples.vocab.signature)
    (G := source.carrier) (arityBinding.comp (encode source)) where
  candidate := (descriptor source).candidate
  index _ _ _ := none

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing_index_rejected : ¬ missingIndex.ValidAt (arities source) formulaObject := by
  rintro ⟨c,hc,hvalid,⟨e,indices,targets⟩,pred,predicate⟩
  have h := indices (argument false)
  cases h

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem missing_candidate_rejected :
    ¬ (ArityDescriptor.missing (arityBinding.comp (encode source))).ValidAt (arities source) formulaObject := by
  rintro ⟨c,hc,rest⟩
  cases hc

def wrongCandidate : Candidate Metamodel.Realization.Examples.vocab.signature source.carrier where
  symbol := .inr ()
  vertex := original.binding.obj
  argument _ := ⟨Metamodel.Realization.Examples.SourceNode.left,Metamodel.Realization.Examples.SourceNode.left,true⟩

-- Endpoint validity alone cannot excuse the wrong actual argument image.
-- [proof->req~formalcd-formula-identity~1]
theorem wrong_candidate_valid : wrongCandidate.Valid := by
  constructor <;> rintro ⟨a,b,e⟩ <;> cases e <;> rfl

noncomputable def wrongTarget : ArityDescriptor (σ := Metamodel.Realization.Examples.vocab.signature)
    (G := source.carrier) (arityBinding.comp (encode source)) where
  candidate _ := some wrongCandidate
  index := (descriptor source).index

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem wrong_target_rejected : ¬ wrongTarget.ValidAt (arities source) formulaObject := by
  rintro ⟨c,hc,hvalid,⟨e,indices,targets⟩,pred,predicate⟩
  have hc' : wrongCandidate = c := Option.some.inj hc
  subst c
  have target := targets (argument false)
  change (((encode source).map Edge.args).target (argument false).val).val =
    arrow source (wrongCandidate.argument (e (argument false))) at target
  rw [argument_target] at target
  have arrowsEqual := (arrow source).injective target
  cases arrowsEqual

-- Empty arities satisfy ad; the printed total-args declaration is separate.
-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_valid : ArityDiscipline (arities Metamodel.Realization.Examples.zero)
    (arityBinding.comp (encode Metamodel.Realization.Examples.zero))
    (descriptor Metamodel.Realization.Examples.zero) := arity_discipline _

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_satisfies :
    (interpretation (context Metamodel.Realization.Examples.zero)).Satisfies
      (encode Metamodel.Realization.Examples.zero) ad := satisfies_arities _

noncomputable def zeroObject : extent Metamodel.Realization.Examples.zero .formula :=
  formulas _ ⟨Metamodel.Realization.Examples.zeroFormula,rfl⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_arguments_empty : IsEmpty (((encode Metamodel.Realization.Examples.zero).map Edge.args).toFamily.Index zeroObject) := by
  refine ⟨fun l => ?_⟩
  have recovered := argumentIndex Metamodel.Realization.Examples.zero zeroObject l
  have hf := (formulas Metamodel.Realization.Examples.zero).symm_apply_apply
    (⟨Metamodel.Realization.Examples.zeroFormula,rfl⟩ : Declared Metamodel.Realization.Examples.zero)
  change ArrowData (Metamodel.Realization.Examples.vocab.signature.arity
    ((formulas Metamodel.Realization.Examples.zero).symm zeroObject).val.symbol) at recovered
  unfold zeroObject at recovered
  rw [hf] at recovered
  rcases recovered with ⟨a,b,e⟩
  cases e with | edge i => exact Fin.elim0 i

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_not_total : ¬ Total ((encode Metamodel.Realization.Examples.zero).map Edge.args) := by
  intro total
  obtain ⟨l,hl⟩ := total zeroObject
  exact zero_arguments_empty.false ⟨l,hl⟩

-- Distinct complete candidates retain the isolated vertex despite equal arguments.
-- [proof->req~formalcd-formula-identity~1]
theorem isolated_candidates_distinct :
    Candidate.ofFormula (Metamodel.Realization.Examples.repeated .left) ≠
      Candidate.ofFormula (Metamodel.Realization.Examples.repeated .right) := by
  intro h
  have hf := (full_binding_identity _ _).mp h
  have hi := congrArg Metamodel.Realization.Examples.isolatedValue hf
  cases hi

-- Both full bindings are individually admitted by canonical arity discipline.
-- [proof->req~formalcd-metamodel-realization~1]
theorem isolated_candidates_valid : ArityDiscipline (arities Metamodel.Realization.Examples.collision)
    (arityBinding.comp (encode Metamodel.Realization.Examples.collision))
    (descriptor Metamodel.Realization.Examples.collision) := arity_discipline _

def edgePosition {a b : Metamodel.Realization.Examples.Position} :
    Metamodel.Realization.Examples.PositionEdge a b → Nat
  | .first => 0
  | .second => 1

def position (a : ArrowData Metamodel.Realization.Examples.positionGraph) : Nat :=
  edgePosition a.2.2

def readIndex : Option (ArrowData Metamodel.Realization.Examples.positionGraph) → Nat
  | none => 2
  | some a => position a

def sourceNumber : Metamodel.Realization.Examples.SourceNode → Nat
  | .left => 0
  | .right => 1

def readIsolated : Option (Candidate Metamodel.Realization.Examples.vocab.signature source.carrier) → Nat
  | some ⟨.inr (),v,_⟩ => sourceNumber (v .isolated)
  | _ => 2

def readTarget : Ambient source → Nat
  | .arrow e => if (show Bool from e.2.2) then 1 else 0
  | _ => 2

def collisionDeclared (x : Metamodel.Realization.Examples.SourceNode) :
    Declared Metamodel.Realization.Examples.collision :=
  ⟨Metamodel.Realization.Examples.repeated x,by cases x with
    | left => exact Or.inl rfl
    | right => exact Or.inr rfl⟩

-- [proof->req~formalcd-formula-identity~1]
theorem collision_selected (x : Metamodel.Realization.Examples.SourceNode) :
    (descriptor Metamodel.Realization.Examples.collision).candidate
      (formulas Metamodel.Realization.Examples.collision (collisionDeclared x)) =
    some (Candidate.ofFormula (Metamodel.Realization.Examples.repeated x)) := by
  change some (Candidate.ofFormula ((formulas Metamodel.Realization.Examples.collision).symm
    (formulas Metamodel.Realization.Examples.collision (collisionDeclared x))).val) = _
  rw [Equiv.symm_apply_apply]
  rfl

def zeroArrows : List (ArrowData (Metamodel.Realization.Examples.vocab.signature.arity
    Metamodel.Realization.Examples.zeroFormula.symbol)) := []

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_arrows_complete (a : ArrowData (Metamodel.Realization.Examples.vocab.signature.arity
    Metamodel.Realization.Examples.zeroFormula.symbol)) : a ∈ zeroArrows := by
  rcases a with ⟨s,t,e⟩
  cases e with | edge i => exact Fin.elim0 i

noncomputable def encodedZeroArrows : List (((encode Metamodel.Realization.Examples.zero).map Edge.args).toFamily.Index zeroObject) := []

-- [proof->req~formalcd-realization-boundaries~1]
theorem zero_encoded_complete (a : ((encode Metamodel.Realization.Examples.zero).map Edge.args).toFamily.Index zeroObject) :
    a ∈ encodedZeroArrows := zero_arguments_empty.false a |>.elim

def collapsedSource (_ : Bool) : ArrowData Metamodel.Realization.Examples.positionGraph := occurrence false

noncomputable def collapsedIndex (b : Bool) : Option (ArrowData Metamodel.Realization.Examples.positionGraph) :=
  collapsed.index formulaObject (Candidate.ofFormula original) (argument b)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem collapsed_index (b : Bool) : collapsedIndex b = some (collapsedSource b) := by
  unfold collapsedIndex collapsed
  dsimp only
  split
  · rfl
  · rename_i h
    exact False.elim (h rfl)

def readCandidateTarget : Option (Candidate Metamodel.Realization.Examples.vocab.signature source.carrier) → Nat
  | some ⟨.inr (),_,a⟩ => if (show Bool from (a (occurrence false)).2.2) then 1 else 0
  | _ => 2

def observations : List Nat :=
  [position (occurrence false),position (occurrence true),
   if (show Bool from ((Candidate.ofFormula original).argument (occurrence false)).2.2) then 1 else 0,
   if (show Bool from ((Candidate.ofFormula original).argument (occurrence true)).2.2) then 1 else 0,
   readIsolated (some (Candidate.ofFormula (Metamodel.Realization.Examples.repeated .left))),
   readIsolated (some (Candidate.ofFormula (Metamodel.Realization.Examples.repeated .right))),
   zeroArrows.length,position (collapsedSource false),position (collapsedSource true),
   if (show Bool from (wrongCandidate.argument (occurrence false)).2.2) then 1 else 0]

noncomputable def encodedObservations : List Nat :=
  [readIndex (originalIndex false),readIndex (originalIndex true),
   readTarget (((encode source).map Edge.args).target (argument false).val).val,
   readTarget (((encode source).map Edge.args).target (argument true).val).val,
   readIsolated ((descriptor Metamodel.Realization.Examples.collision).candidate
     (formulas Metamodel.Realization.Examples.collision (collisionDeclared .left))),
   readIsolated ((descriptor Metamodel.Realization.Examples.collision).candidate
     (formulas Metamodel.Realization.Examples.collision (collisionDeclared .right))),
   encodedZeroArrows.length,readIndex (collapsedIndex false),readIndex (collapsedIndex true),
   readCandidateTarget (wrongTarget.candidate formulaObject)]

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_are_encoded : encodedObservations = observations := by
  unfold encodedObservations
  rw [original_index,original_index,argument_target,argument_target,collision_selected,collision_selected,collapsed_index,collapsed_index]
  rfl

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations = [0,1,0,0,0,1,0,0,0,1] := rfl

end FormalCD.BendCanonicalAritiesExamples
