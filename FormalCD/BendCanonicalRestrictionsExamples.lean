module

public import FormalCD.Metamodel.Realization.Examples
public import FormalCD.BendCanonicalAritiesExamples

/-! Independent ordinary realization witnesses for Figure 21c support and key.
All semantic assertions use the existing subset/span realization. The finite
observer is confined to its explicitly listed fixture formulas and arguments;
no Bend correspondence, global enumeration or ordered-key assumption is used.
-/

@[expose] public section
namespace FormalCD.BendCanonicalRestrictionsExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

abbrev emptySource := Metamodel.Realization.Examples.fixture ∅
abbrev positive := Metamodel.Realization.Examples.positive
abbrev zero := Metamodel.Realization.Examples.zero
abbrev collision := Metamodel.Realization.Examples.collision

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_total : Total ((encode emptySource).map Edge.args) :=
  (total_args_iff _).mpr (by rintro ⟨_,h⟩; cases h)

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_key : (interpretation (context emptySource)).Satisfies (encode emptySource) literalKey :=
  (literal_key_iff _).mpr (by rintro ⟨_,h⟩; cases h)

-- [proof->req~formalcd-realization-boundaries~1]
theorem declared_zero_not_total : ¬ Total ((encode zero).map Edge.args) := BendCanonicalAritiesExamples.zero_not_total

-- [proof->req~formalcd-realization-boundaries~1]
theorem declared_zero_key : (interpretation (context zero)).Satisfies (encode zero) literalKey :=
  (literal_key_iff _).mpr (by intro f g _ _; exact Subtype.ext (f.property.trans g.property.symm))

-- [proof->req~formalcd-realization-boundaries~1]
theorem positive_total : Total ((encode positive).map Edge.args) :=
  (total_args_iff _).mpr Metamodel.Realization.Examples.positive_supported

-- [proof->req~formalcd-realization-boundaries~1]
theorem positive_key : (interpretation (context positive)).Satisfies (encode positive) literalKey :=
  (literal_key_iff _).mpr Metamodel.Realization.Examples.positive_separated

-- An unused zero-arrow vocabulary symbol does not impose a source condition.
-- [proof->req~formalcd-realization-boundaries~1]
theorem unused_zero_empty : IsEmpty (ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (Sum.inl (.cover 0)))) := by
  refine ⟨?_⟩
  rintro ⟨a,b,e⟩
  cases e with | edge i => exact Fin.elim0 i

-- [proof->req~formalcd-realization-boundaries~1]
theorem unused_zero_not_declared (f : Declared positive) : f.val.symbol ≠ Sum.inl (.cover 0) := by
  have eq : f.val = Metamodel.Realization.Examples.repeated .right := f.property
  rw [eq]
  intro h
  cases h

-- [proof->req~formalcd-realization-boundaries~1]
theorem unused_zero_irrelevant : Total ((encode positive).map Edge.args) ∧
    IsEmpty (ArrowData (Metamodel.Realization.Examples.vocab.signature.arity (Sum.inl (.cover 0)))) :=
  ⟨positive_total,unused_zero_empty⟩

-- Both collision formulas are individually valid and supported.
-- [proof->req~formalcd-realization-boundaries~1]
theorem collision_total : Total ((encode collision).map Edge.args) :=
  (total_args_iff _).mpr Metamodel.Realization.Examples.collision_supported

-- [proof->req~formalcd-formula-identity~1]
theorem collision_key_rejected : ¬ (interpretation (context collision)).Satisfies (encode collision) literalKey :=
  fun h => Metamodel.Realization.Examples.collision_not_separated ((literal_key_iff _).mp h)

def formula (b : Bool) : Formula Metamodel.Realization.Examples.vocab.signature Metamodel.Realization.Examples.sourceGraph :=
  Metamodel.Realization.Examples.repeated (if b then .right else .left)

def declared (b : Bool) : Declared collision :=
  ⟨formula b,by cases b with | false => exact Or.inl rfl | true => exact Or.inr rfl⟩

noncomputable def formulaObject (b : Bool) : extent collision .formula := formulas collision (declared b)

-- [proof->req~formalcd-formula-identity~1]
theorem collision_formulas_distinct : formula false ≠ formula true := by
  intro same
  cases congrArg Metamodel.Realization.Examples.isolatedValue same

-- [proof->req~formalcd-formula-identity~1]
theorem collision_objects_distinct : formulaObject false ≠ formulaObject true := by
  intro same
  exact collision_formulas_distinct (congrArg Subtype.val ((formulas collision).injective same))

-- [proof->req~predicate-key~1]
theorem collision_args_bags (a b : Bool) :
    Nonempty (BagEquiv ((encode collision).map Edge.args) (formulaObject a) (formulaObject b)) := by
  apply (args_bags collision _ _).mpr
  change SameArguments collision ((formulas collision).symm (formulas collision (declared a)))
    ((formulas collision).symm (formulas collision (declared b)))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine ⟨Equiv.refl _,?_⟩
  rintro ⟨s,t,e⟩
  cases e <;> rfl

-- [proof->req~predicate-key~1]
theorem collision_pred_bags (a b : Bool) :
    Nonempty (BagEquiv ((encode collision).map Edge.pred) (formulaObject a) (formulaObject b)) := by
  apply (pred_bags collision _ _).mpr
  change ((formulas collision).symm (formulas collision (declared a))).val.symbol =
    ((formulas collision).symm (formulas collision (declared b))).val.symbol
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

def mixed := Metamodel.Realization.Examples.fixture {f | f = formula true ∨ f = Metamodel.Realization.Examples.zeroFormula}
def mixedDeclared (which : Bool) : Declared mixed :=
  if which then ⟨formula true,Or.inl rfl⟩ else ⟨Metamodel.Realization.Examples.zeroFormula,Or.inr rfl⟩

-- [proof->req~predicate-key~1]
theorem different_pred_bags_rejected : ¬ Nonempty (BagEquiv ((encode mixed).map Edge.pred)
    (formulas mixed (mixedDeclared false)) (formulas mixed (mixedDeclared true))) := by
  intro same
  have symbols := (pred_bags mixed _ _).mp same
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at symbols
  cases symbols

-- The complete occurrence list has two identities even though its values repeat.
def occurrences : List (ArrowData Metamodel.Realization.Examples.positionGraph) := [BendCanonicalAritiesExamples.occurrence false,BendCanonicalAritiesExamples.occurrence true]

-- [proof->req~span-family-correspondence~1]
theorem occurrences_complete (a : ArrowData Metamodel.Realization.Examples.positionGraph) : a ∈ occurrences := by
  rcases a with ⟨s,t,e⟩
  cases e <;> simp [occurrences,BendCanonicalAritiesExamples.occurrence]

-- [proof->req~span-representation~1]
theorem occurrences_nodup : occurrences.Nodup := by
  simp only [occurrences,List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self,and_true]
  exact Metamodel.Realization.Examples.positions_distinct

noncomputable def encodedOccurrences : List (((encode positive).map Edge.args).toFamily.Index BendCanonicalAritiesExamples.formulaObject) :=
  [BendCanonicalAritiesExamples.argument false,BendCanonicalAritiesExamples.argument true]

-- [proof->req~span-family-correspondence~1]
theorem encoded_occurrences_complete (l : ((encode positive).map Edge.args).toFamily.Index BendCanonicalAritiesExamples.formulaObject) :
    l ∈ encodedOccurrences := by
  have member := occurrences_complete (BendCanonicalAritiesExamples.occurrenceEquiv.symm (argumentIndex positive BendCanonicalAritiesExamples.formulaObject l))
  simp only [occurrences,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first | second
  · apply List.mem_cons.mpr
    left
    apply (argumentIndex positive BendCanonicalAritiesExamples.formulaObject).injective
    rw [BendCanonicalAritiesExamples.argument_index]
    exact BendCanonicalAritiesExamples.occurrenceEquiv.symm.injective (first.trans (BendCanonicalAritiesExamples.occurrenceEquiv.symm_apply_apply _).symm)
  · apply List.mem_cons.mpr
    right
    apply List.mem_singleton.mpr
    apply (argumentIndex positive BendCanonicalAritiesExamples.formulaObject).injective
    rw [BendCanonicalAritiesExamples.argument_index]
    exact BendCanonicalAritiesExamples.occurrenceEquiv.symm.injective (second.trans (BendCanonicalAritiesExamples.occurrenceEquiv.symm_apply_apply _).symm)

-- [proof->req~span-representation~1]
theorem encoded_occurrences_nodup : encodedOccurrences.Nodup := by
  simp only [encodedOccurrences,List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self,and_true]
  exact BendCanonicalAritiesExamples.arguments_distinct

-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_actual_targets :
    ((encode positive).map Edge.args).target (BendCanonicalAritiesExamples.argument false).val =
      ((encode positive).map Edge.args).target (BendCanonicalAritiesExamples.argument true).val := BendCanonicalAritiesExamples.repeated_targets

-- [proof->req~formalcd-realization-boundaries~1]
theorem repeated_not_setValued : ¬ SetValued ((encode positive).map Edge.args) := Metamodel.Realization.Examples.repeated_args_not_setValued

-- The fixture decision compares actual finite argument multisets and complete
-- formula identities. Its semantic oracle remains the ordinary realization.
def argumentValues (b : Bool) : List (ArrowData Metamodel.Realization.Examples.sourceGraph) :=
  occurrences.map (Candidate.ofFormula (formula b)).argument

local instance : DecidableEq (ArrowData Metamodel.Realization.Examples.sourceGraph) := by
  change DecidableEq (Σ _ : Metamodel.Realization.Examples.SourceNode, Σ _ : Metamodel.Realization.Examples.SourceNode, Bool)
  infer_instance

def sameBags (a b : Bool) : Bool := decide ((argumentValues a).Perm (argumentValues b))

def fullIdentity (a b : Bool) : Bool :=
  decide ((show Metamodel.Realization.Examples.SourceNode from (formula a).binding.obj Metamodel.Realization.Examples.Position.isolated) =
    (formula b).binding.obj Metamodel.Realization.Examples.Position.isolated)

-- [proof->req~predicate-key~1]
theorem sameBags_true (a b : Bool) : sameBags a b = true := by cases a <;> cases b <;> decide

-- [proof->req~formalcd-formula-identity~1]
theorem fullIdentity_sound (a b : Bool) (h : fullIdentity a b = true) : formula a = formula b := by
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · rfl

-- [proof->req~formalcd-formula-identity~1]
theorem fullIdentity_complete (a b : Bool) (h : formula a = formula b) : fullIdentity a b = true := by
  cases a <;> cases b
  · rfl
  · exact (collision_formulas_distinct h).elim
  · exact (collision_formulas_distinct h.symm).elim
  · rfl

def sourceFor (choices : List Bool) :=
  Metamodel.Realization.Examples.fixture {φ | ∃ b, b ∈ choices ∧ φ = formula b}

def keyCheck (choices : List Bool) : Bool :=
  choices.all (fun a => choices.all (fun b => !sameBags a b || fullIdentity a b))

def supportCheck (choices : List Bool) : Bool := choices.all (fun _ => !occurrences.isEmpty)
def accept (choices : List Bool) : Bool := supportCheck choices && keyCheck choices

-- [proof->req~formalcd-metamodel-realization~1]
theorem supportCheck_true (choices : List Bool) : supportCheck choices = true := by
  apply List.all_eq_true.mpr
  intro _ _
  rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem sourceFor_supported (choices : List Bool) : Supported (sourceFor choices) := by
  rintro ⟨φ,⟨b,member,same⟩⟩
  subst φ
  exact ⟨BendCanonicalAritiesExamples.occurrence false⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem supportCheck_exact (choices : List Bool) : supportCheck choices = true ↔
    Total ((encode (sourceFor choices)).map Edge.args) :=
  ⟨fun _ => (total_args_iff _).mpr (sourceFor_supported choices),fun _ => supportCheck_true choices⟩

-- [proof->req~predicate-key~1]
theorem checker_sound (choices : List Bool) (checked : keyCheck choices = true) :
    (interpretation (context (sourceFor choices))).Satisfies (encode (sourceFor choices)) literalKey := by
  apply (literal_key_iff _).mpr
  intro f g _ _
  rcases f.property with ⟨a,memberA,formulaA⟩
  rcases g.property with ⟨b,memberB,formulaB⟩
  have checkedPair := List.all_eq_true.mp (List.all_eq_true.mp checked a memberA) b memberB
  rw [sameBags_true] at checkedPair
  have same := fullIdentity_sound a b checkedPair
  exact Subtype.ext (formulaA.trans (same.trans formulaB.symm))

-- [proof->req~predicate-key~1]
theorem checker_complete (choices : List Bool)
    (key : (interpretation (context (sourceFor choices))).Satisfies (encode (sourceFor choices)) literalKey) :
    keyCheck choices = true := by
  apply List.all_eq_true.mpr
  intro a memberA
  apply List.all_eq_true.mpr
  intro b memberB
  have separated := (literal_key_iff _).mp key
  have same := separated (⟨formula a,⟨a,memberA,rfl⟩⟩ : Declared (sourceFor choices))
    ⟨formula b,⟨b,memberB,rfl⟩⟩ rfl
    ⟨Equiv.refl _,by rintro ⟨s,t,e⟩; cases e <;> rfl⟩
  rw [sameBags_true,fullIdentity_complete a b (congrArg Subtype.val same)]
  rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem accept_exact (choices : List Bool) : accept choices = true ↔
    Total ((encode (sourceFor choices)).map Edge.args) ∧
      (interpretation (context (sourceFor choices))).Satisfies (encode (sourceFor choices)) literalKey := by
  change supportCheck choices && keyCheck choices = true ↔ _
  rw [Bool.and_eq_true]
  exact and_congr (supportCheck_exact choices) ⟨checker_sound choices,checker_complete choices⟩

-- [proof->req~predicate-key~1]
theorem sameBags_exact (a b : Bool) : sameBags a b = true ↔
    Nonempty (BagEquiv ((encode collision).map Edge.args) (formulaObject a) (formulaObject b)) :=
  ⟨fun _ => collision_args_bags a b,fun _ => sameBags_true a b⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem sourceFor_empty : sourceFor [] = emptySource := by
  unfold sourceFor emptySource
  congr 1
  ext φ
  simp

-- [proof->req~formalcd-realization-boundaries~1]
theorem sourceFor_positive : sourceFor [true] = positive := by
  unfold sourceFor positive Metamodel.Realization.Examples.positive
  congr 1
  ext φ
  simp [formula]

-- [proof->req~formalcd-formula-identity~1]
theorem sourceFor_collision : sourceFor [false,true] = collision := by
  unfold sourceFor collision Metamodel.Realization.Examples.collision
  congr 1
  ext φ
  simp [formula]

-- The executable symbol observation is complete for the displayed finite pair.
def symbolNumber (c : Formula Metamodel.Realization.Examples.vocab.signature Metamodel.Realization.Examples.sourceGraph) : Nat :=
  match c.symbol with
  | .inr _ => 1
  | .inl _ => 0

def bit (b : Bool) : Nat := if b then 1 else 0

def zeroTotal : Bool := !BendCanonicalAritiesExamples.zeroArrows.isEmpty

def samePredicate (a b : Formula Metamodel.Realization.Examples.vocab.signature Metamodel.Realization.Examples.sourceGraph) : Bool :=
  decide (symbolNumber a = symbolNumber b)

-- [proof->req~predicate-key~1]
theorem samePredicate_collision : samePredicate (formula false) (formula true) = true ↔
    Nonempty (BagEquiv ((encode collision).map Edge.pred) (formulaObject false) (formulaObject true)) :=
  ⟨fun _ => collision_pred_bags _ _,fun _ => rfl⟩

-- [proof->req~predicate-key~1]
theorem samePredicate_mixed : samePredicate Metamodel.Realization.Examples.zeroFormula (formula true) = true ↔
    Nonempty (BagEquiv ((encode mixed).map Edge.pred)
      (formulas mixed (mixedDeclared false)) (formulas mixed (mixedDeclared true))) :=
  ⟨(fun h => by cases h),fun h => (different_pred_bags_rejected h).elim⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem zeroTotal_exact : zeroTotal = true ↔ Total ((encode zero).map Edge.args) :=
  ⟨(fun h => by cases h),fun h => (declared_zero_not_total h).elim⟩

-- [proof->req~span-representation~1]
theorem occurrence_count_exact : encodedOccurrences.length = (argumentValues true).length := rfl

-- A bag-equality-as-identity mutation makes the real collision pass.
def bagIdentityMutation (choices : List Bool) : Bool :=
  choices.all (fun a => choices.all (fun b => !sameBags a b || sameBags a b))

-- [proof->req~formalcd-formula-identity~1]
theorem mutation_rejected : bagIdentityMutation [false,true] = true ∧
    ¬ (interpretation (context (sourceFor [false,true]))).Satisfies (encode (sourceFor [false,true])) literalKey := by
  refine ⟨rfl,?_⟩
  rw [sourceFor_collision]
  exact collision_key_rejected

def observations : List Nat :=
  [bit (accept []),bit zeroTotal,bit (supportCheck [true]),bit (keyCheck [true]),
   bit (keyCheck [false,true]),(argumentValues true).length,
   bit (samePredicate (formula false) (formula true)),
   bit (samePredicate Metamodel.Realization.Examples.zeroFormula (formula true)),
   BendCanonicalAritiesExamples.sourceNumber ((formula false).binding.obj .isolated),
   BendCanonicalAritiesExamples.sourceNumber ((formula true).binding.obj .isolated)]

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~formalcd-realization-boundaries~1]
theorem observations_expected : observations = [1,0,1,1,0,2,1,0,0,1] := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem selected_original (b : Bool) :
    (descriptor collision).candidate (formulaObject b) = some (Candidate.ofFormula (formula b)) := by
  change some (Candidate.ofFormula ((formulas collision).symm (formulas collision (declared b))).val) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def truth (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

theorem truth_of_true {P : Prop} (h : P) : truth P = 1 := by simp [truth,h]
theorem truth_of_false {P : Prop} (h : ¬ P) : truth P = 0 := by simp [truth,h]

/-- The comparison vector observes the ordinary encoded spans and selected full
formulas. Executability is provided only by the certified finite fixture check. -/
noncomputable def encodedObservations : List Nat :=
  [truth (Total ((encode emptySource).map Edge.args) ∧
      (interpretation (context emptySource)).Satisfies (encode emptySource) literalKey),
   truth (Total ((encode zero).map Edge.args)),
   truth (Total ((encode positive).map Edge.args)),
   truth ((interpretation (context positive)).Satisfies (encode positive) literalKey),
   truth ((interpretation (context collision)).Satisfies (encode collision) literalKey),
   encodedOccurrences.length,
   truth (Nonempty (BagEquiv ((encode collision).map Edge.pred) (formulaObject false) (formulaObject true))),
   truth (Nonempty (BagEquiv ((encode mixed).map Edge.pred)
     (formulas mixed (mixedDeclared false)) (formulas mixed (mixedDeclared true)))),
   BendCanonicalAritiesExamples.readIsolated ((descriptor collision).candidate (formulaObject false)),
   BendCanonicalAritiesExamples.readIsolated ((descriptor collision).candidate (formulaObject true))]

-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~formalcd-formula-identity~1]
theorem observations_are_encoded : encodedObservations = observations := by
  rw [observations_expected]
  unfold encodedObservations
  rw [truth_of_true (show Total ((encode emptySource).map Edge.args) ∧
      (interpretation (context emptySource)).Satisfies (encode emptySource) literalKey from ⟨empty_total,empty_key⟩),
    truth_of_false declared_zero_not_total,truth_of_true positive_total,truth_of_true positive_key,
    truth_of_false collision_key_rejected,truth_of_true (collision_pred_bags false true),
    truth_of_false different_pred_bags_rejected,selected_original,selected_original]
  rfl

end FormalCD.BendCanonicalRestrictionsExamples
