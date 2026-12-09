module

public import FormalCD.Telematics.Basic

/-! Independent observations of the actual ordinary Figure 21b construction.
SoSyM §6.1.1–3, Figure 21b and the PDF p.21 declaration inventory. -/
@[expose] public section
namespace FormalCD.BendTelematicsShapeExamples
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Telematics

def boundLower : vocabulary.signature.Symbol → Nat
  | .inl (.targetMultiplicity bounds) => bounds.lower
  | _ => 0

def serverLower : Nat := boundLower (declaration .serverMult).symbol

def vcVertex (v : Node) : Node := vc.binding.obj v

def vcVersion : Nat := edgeCode ⟨_,_,vc.binding.map VCEdge.version⟩

-- [impl->req~formalcd-figure21-example~1]
def observations : List Nat :=
  [Fintype.card Node,edges.length,Fintype.card Declaration,serverLower,vcVersion,
    match vcVertex .int with | .comp => 0 | .ecu => 1 | .display => 2 | .int => 3,
    edgeCode ⟨_,_,Edge.i1⟩,edgeCode ⟨_,_,Edge.i2⟩]

-- [proof->req~formalcd-figure21-example~1]
theorem exact_observations : observations = [4,5,12,0,4,3,0,1] := by decide

-- [proof->req~formalcd-figure21-example~1]
theorem optional_server : (declaration .serverMult).symbol = .inl (.targetMultiplicity ⟨0,.finite 1⟩) := rfl

end FormalCD.BendTelematicsShapeExamples
