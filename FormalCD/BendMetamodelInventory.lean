module

public import Mathlib.Data.Fin.VecNotation
public import FormalCD.BendMetamodelShape
public import FormalCD.BendCanonicalRestrictions
public import FormalCD.Metamodel.Realization.Self

/-! SoSyM §6.1.3 Figure 21c. Source-side inventory and realization hypotheses
for the particular metamodel. The finite enumerations describe this diagram;
they restrict neither arbitrary source diagrams nor interpretations. Full formula
identity and literal argument bags retain their existing meanings. The ordinary
metamodel is related by the already proved complete formula/graph correspondence;
this is not a verified translation of Bend source. -/

@[expose] public section
namespace FormalCD.BendMetamodelInventory
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD.BendVocabulary FormalCD.BendMetamodelShape

-- [impl->req~formalcd-metamodel-self-instance~1]
def declarationAt : Fin 30 → Declaration :=
  ![.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,.nameSet,.predefNameSet,.soSet,.taSet,.predSet,.nameTotal,.nameSingle,.predefNameTotal,.predefNameSingle,.soTotal,.soSingle,.taTotal,.taSingle,.argsTotal,.predTotal,.predSingle,.classifiersCover,.classifiersDisjoint,.predefinedCover,.predefinedDisjoint,.key,.nd,.ad]

def declarationIndex : Declaration → Fin 30
  | .predefStrIn => 0
  | .classIn => 1
  | .mapIn => 2
  | .predefIn => 3
  | .singIn => 4
  | .domIn => 5
  | .inclIn => 6
  | .nameSet => 7
  | .predefNameSet => 8
  | .soSet => 9
  | .taSet => 10
  | .predSet => 11
  | .nameTotal => 12
  | .nameSingle => 13
  | .predefNameTotal => 14
  | .predefNameSingle => 15
  | .soTotal => 16
  | .soSingle => 17
  | .taTotal => 18
  | .taSingle => 19
  | .argsTotal => 20
  | .predTotal => 21
  | .predSingle => 22
  | .classifiersCover => 23
  | .classifiersDisjoint => 24
  | .predefinedCover => 25
  | .predefinedDisjoint => 26
  | .key => 27
  | .nd => 28
  | .ad => 29

-- [proof->req~formalcd-metamodel-self-instance~1]
def declarationsEquiv : Fin 30 ≃ Declaration where
  toFun := declarationAt
  invFun := declarationIndex
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by cases d <;> rfl

def arityCount : Declaration → Nat
  | .predefStrIn => 1
  | .classIn => 1
  | .mapIn => 1
  | .predefIn => 1
  | .singIn => 1
  | .domIn => 1
  | .inclIn => 1
  | .nameSet => 1
  | .predefNameSet => 1
  | .soSet => 1
  | .taSet => 1
  | .predSet => 1
  | .nameTotal => 1
  | .nameSingle => 1
  | .predefNameTotal => 1
  | .predefNameSingle => 1
  | .soTotal => 1
  | .soSingle => 1
  | .taTotal => 1
  | .taSingle => 1
  | .argsTotal => 1
  | .predTotal => 1
  | .predSingle => 1
  | .classifiersCover => 2
  | .classifiersDisjoint => 2
  | .predefinedCover => 2
  | .predefinedDisjoint => 2
  | .key => 2
  | .nd => 9
  | .ad => 4

abbrev Arrows (d : Declaration) := (arities (declaration d).val.symbol).Edge

def unaryIndex : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv i := by fin_cases i; rfl

def nameIndex : NameEdge ≃ Fin 9 where
  toFun
    | .predefStrIn => 0
    | .classIn => 1
    | .mapIn => 2
    | .predefIn => 3
    | .singIn => 4
    | .domIn => 5
    | .inclIn => 6
    | .name => 7
    | .predefName => 8
  invFun := ![.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,.name,.predefName]
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

def disciplineIndex : ArityEdge ≃ Fin 4 where
  toFun
    | .so => 0
    | .ta => 1
    | .args => 2
    | .pred => 3
  invFun := ![.so,.ta,.args,.pred]
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
noncomputable def arrowsEquiv (d : Declaration) : Arrows d ≃ Fin (arityCount d) := by
  cases d
  all_goals first
    | exact unaryIndex
    | exact indexEquiv 2
    | exact nameIndex
    | exact disciplineIndex

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem supported (d : Declaration) : Nonempty (Arrows d) := by
  have positive : 0 < arityCount d := by cases d <;> decide
  exact ⟨(arrowsEquiv d).symm ⟨0,positive⟩⟩

/-- The bank's identity uses the complete existing formula relation. -/
-- [proof->req~formalcd-formula-identity~1]
noncomputable def effectiveBankEquiv : Declaration ≃ {c : Certified // Nonempty (Entry c.val)} where
  toFun d := ⟨declaration d,declared d⟩
  invFun c := (Classical.choice c.property).item
  left_inv d := by
    apply declaration_injective
    apply Subtype.ext
    exact (FormulaCode.same_exact _ _).mp ((Classical.choice (declared d)).same)
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact (FormulaCode.same_exact _ _).mp ((Classical.choice c.property).same)

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem formula_correspondence (d : Declaration) :
    decode (declaration d) = Metamodel.declaration d := declaration_exact d

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem thirty_formula_objects : Fintype.card (Metamodel.Realization.extent Metamodel.diagram .formula) = 30 :=
  Metamodel.Realization.Self.thirty_formula_objects

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem forty_six_argument_links :
    Fintype.card (((Metamodel.Realization.encode Metamodel.diagram).map Metamodel.Edge.args).Link) = 46 :=
  Metamodel.Realization.Self.forty_six_argument_links

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem ordinary_supported : Metamodel.Realization.Supported Metamodel.diagram :=
  Metamodel.Realization.Self.metamodel_supported

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem ordinary_separated : Metamodel.Realization.Separated Metamodel.diagram :=
  Metamodel.Realization.Self.metamodel_separated

/-- This concrete discriminator witnesses separation; it does not alter bags. -/
def symbolGroup : Symbol → Nat
  | .inl .inclusion => 0
  | .inl .setValued => 1
  | .inl .total => 2
  | .inl .singleValued => 3
  | .inl (.cover _) => 4
  | .inl (.disjoint _) => 5
  | .inl (.key _) => 6
  | .inr .nd => 7
  | .inr .ad => 8
  | _ => 9

def classify : Nat → Edge → Declaration
  | 0, .predefStrIn => .predefStrIn
  | 0, .classIn => .classIn
  | 0, .mapIn => .mapIn
  | 0, .predefIn => .predefIn
  | 0, .singIn => .singIn
  | 0, .domIn => .domIn
  | 0, .inclIn => .inclIn
  | 0, .name => .predefStrIn
  | 0, .predefName => .predefStrIn
  | 0, .so => .predefStrIn
  | 0, .ta => .predefStrIn
  | 0, .args => .predefStrIn
  | 0, .pred => .predefStrIn
  | 1, .predefStrIn => .nameSet
  | 1, .classIn => .nameSet
  | 1, .mapIn => .nameSet
  | 1, .predefIn => .nameSet
  | 1, .singIn => .nameSet
  | 1, .domIn => .nameSet
  | 1, .inclIn => .nameSet
  | 1, .name => .nameSet
  | 1, .predefName => .predefNameSet
  | 1, .so => .soSet
  | 1, .ta => .taSet
  | 1, .args => .nameSet
  | 1, .pred => .predSet
  | 2, .predefStrIn => .nameTotal
  | 2, .classIn => .nameTotal
  | 2, .mapIn => .nameTotal
  | 2, .predefIn => .nameTotal
  | 2, .singIn => .nameTotal
  | 2, .domIn => .nameTotal
  | 2, .inclIn => .nameTotal
  | 2, .name => .nameTotal
  | 2, .predefName => .predefNameTotal
  | 2, .so => .soTotal
  | 2, .ta => .taTotal
  | 2, .args => .argsTotal
  | 2, .pred => .predTotal
  | 3, .predefStrIn => .nameSingle
  | 3, .classIn => .nameSingle
  | 3, .mapIn => .nameSingle
  | 3, .predefIn => .nameSingle
  | 3, .singIn => .nameSingle
  | 3, .domIn => .nameSingle
  | 3, .inclIn => .nameSingle
  | 3, .name => .nameSingle
  | 3, .predefName => .predefNameSingle
  | 3, .so => .soSingle
  | 3, .ta => .taSingle
  | 3, .args => .nameSingle
  | 3, .pred => .predSingle
  | 4, .predefStrIn => .classifiersCover
  | 4, .classIn => .classifiersCover
  | 4, .mapIn => .classifiersCover
  | 4, .predefIn => .classifiersCover
  | 4, .singIn => .predefinedCover
  | 4, .domIn => .predefinedCover
  | 4, .inclIn => .classifiersCover
  | 4, .name => .classifiersCover
  | 4, .predefName => .classifiersCover
  | 4, .so => .classifiersCover
  | 4, .ta => .classifiersCover
  | 4, .args => .classifiersCover
  | 4, .pred => .classifiersCover
  | 5, .predefStrIn => .classifiersDisjoint
  | 5, .classIn => .classifiersDisjoint
  | 5, .mapIn => .classifiersDisjoint
  | 5, .predefIn => .classifiersDisjoint
  | 5, .singIn => .predefinedDisjoint
  | 5, .domIn => .predefinedDisjoint
  | 5, .inclIn => .classifiersDisjoint
  | 5, .name => .classifiersDisjoint
  | 5, .predefName => .classifiersDisjoint
  | 5, .so => .classifiersDisjoint
  | 5, .ta => .classifiersDisjoint
  | 5, .args => .classifiersDisjoint
  | 5, .pred => .classifiersDisjoint
  | 6, _ => .key
  | 7, _ => .nd
  | 8, _ => .ad
  | _, _ => .predefStrIn

def evaluate (d : Declaration) : Arrows d → Edge := (declaration d).val.binding.edge

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem classifies (d : Declaration) (i : Arrows d) :
    classify (symbolGroup (declaration d).val.symbol) (evaluate d i) = d := by
  cases d
  all_goals first
    | rfl
    | (cases i with
      | zero => rfl
      | next i => cases i with
        | zero => rfl
        | next i => exact nomatch i)

-- [proof->req~predicate-key~1]
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem separated (a b : Declaration)
    (symbol : (declaration a).val.symbol = (declaration b).val.symbol)
    (bags : ∃ e : Arrows a ≃ Arrows b, ∀ i, evaluate a i = evaluate b (e i)) : a = b := by
  obtain ⟨i⟩ := supported a
  obtain ⟨e,targets⟩ := bags
  calc
    a = classify (symbolGroup (declaration a).val.symbol) (evaluate a i) := (classifies a i).symm
    _ = classify (symbolGroup (declaration b).val.symbol) (evaluate b (e i)) := by rw [symbol,targets i]
    _ = b := classifies b (e i)

-- The exact indexed source interface consumed by the native whole-model law.
-- [proof->req~formalcd-metamodel-realization~1]
theorem indexed_separation : Nonempty (BendCanonicalRestrictions.Source.Separated
    Arrows evaluate (fun d => (declaration d).val.symbol)) :=
  (BendCanonicalRestrictions.Source.separated_exact _ _ _).mpr separated

noncomputable instance (d : Declaration) : Fintype (Arrows d) :=
  Fintype.ofEquiv (Fin (arityCount d)) (arrowsEquiv d).symm

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_occurrence_count : Fintype.card (Sigma Arrows) = 46 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_congr (arrowsEquiv _), Fintype.card_fin]
  decide

end FormalCD.BendMetamodelInventory
