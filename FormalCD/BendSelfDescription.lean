module

public import FormalCD.BendMetamodelShape
public import FormalCD.BendFormulaIdentity
public import FormalCD.SelfDescription

/-! SoSyM §6.1.3/Figure 21c: bounded syntactic self-description using the
actual supported construction and complete formula representation. The syntax
and registry here are small; no semantic self-instance is an input or conclusion.
-/
@[expose] public section
namespace FormalCD.BendSelfDescription
open DPGraph FormalCD.BendVocabulary

-- [impl->req~formalcd-bounded-self-description~1]
noncomputable def representation : BendStructure.Supported.CD BendMetamodelShape.description BendMetamodelShape.registry := BendMetamodelShape.diagram

-- [proof->req~formalcd-bounded-self-description~1]
theorem representation_exact : representation = BendMetamodelShape.diagram := rfl

-- [proof->req~formalcd-bounded-self-description~1]
theorem raw_exact : representation.diagram.raw = BendMetamodelShape.raw := rfl

-- [proof->req~formalcd-bounded-self-description~1]
theorem well_formed : representation.diagram.raw.WellFormed BendMetamodelShape.registry := BendMetamodelShape.wellFormed

/-- The decoded actual construction witnesses the original bounded statement. -/
-- [proof->req~formalcd-bounded-self-description~1]
theorem bounded_self_description :
    ∃ D : CDOver.{0,0,0,0,0,0} Metamodel.vocabulary Metamodel.registry,
      D = BendMetamodelShape.decodedDiagram ∧ D = Metamodel.diagram ∧ D.toRawOver = Metamodel.raw ∧
      D.toRawOver.WellFormed ∧ Fintype.card Metamodel.Node = 11 ∧ Metamodel.edges.length = 13 :=
  ⟨BendMetamodelShape.decodedDiagram,rfl,BendMetamodelShape.decodedDiagram_exact,BendMetamodelShape.decodedRaw_exact,
    BendMetamodelShape.decoded_wellFormed,Metamodel.eleven_nodes,Metamodel.thirteen_arrows⟩

-- [impl->req~formalcd-bounded-self-description~1]
noncomputable def metamodelFormulaRepresentation : BendMetamodelShape.Certified ≃ BendMetamodelShape.Ordinary := BendMetamodelShape.formulaEquivalence

/-- Factor through the existing admitted raw candidates without quotienting
argument bags, arrow positions or isolated vertex assignments. -/
noncomputable def candidateRepresentation : BendMetamodelShape.Certified ≃
    {c : Metamodel.Candidate Metamodel.vocabulary.signature Metamodel.graph // c.Valid} :=
  metamodelFormulaRepresentation.trans Metamodel.Candidate.formulaEquiv.symm

-- [proof->req~formalcd-bounded-self-description~1]
theorem existing_representation (f : BendMetamodelShape.Certified) :
    FormalCD.metamodelFormulaRepresentation (candidateRepresentation f) = metamodelFormulaRepresentation f :=
  Metamodel.Candidate.formulaEquiv.apply_symm_apply _

-- [proof->req~formalcd-bounded-self-description~1]
theorem formula_roundtrip (f : BendMetamodelShape.Ordinary) :
    metamodelFormulaRepresentation (metamodelFormulaRepresentation.symm f) = f :=
  metamodelFormulaRepresentation.apply_symm_apply f

-- [proof->req~formalcd-bounded-self-description~1]
theorem candidate_roundtrip (f : BendMetamodelShape.Certified) :
    metamodelFormulaRepresentation.symm (metamodelFormulaRepresentation f) = f :=
  metamodelFormulaRepresentation.symm_apply_apply f

-- [proof->req~formalcd-bounded-self-description~1]
theorem semantic_identity (f g : BendMetamodelShape.Certified) :
    FormulaCode.Same f.val g.val ↔ metamodelFormulaRepresentation f = metamodelFormulaRepresentation g :=
  BendMetamodelShape.formula_exact f g

-- [proof->req~formalcd-bounded-self-description~1]
theorem admission (c : FormulaCode BendMetamodelShape.Symbol BendMetamodelShape.arities BendMetamodelShape.shape) :
    Nonempty (BendFormulaIdentity.Represents c) ↔ c.Valid := BendFormulaIdentity.represents_exact c

end FormalCD.BendSelfDescription
