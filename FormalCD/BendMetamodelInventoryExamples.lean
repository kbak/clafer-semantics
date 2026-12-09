module

public import FormalCD.BendMetamodelInventory

/-! The ordinary Figure 21c inventory is the independent observation source.
Duplicating one name-discipline occurrence preserves the total size but omits
a distinct original arrow. This tests completeness, not a cardinality shortcut. -/

@[expose] public section
namespace FormalCD.BendMetamodelInventoryExamples
open CategoryTheory DPGraph FormalCD.Metamodel

abbrev source := Realization.Self.arityEdges

def nameInventory (mutated : Bool) :=
  if mutated then (source .nd).take 1 ++ (source .nd).take 1 ++ (source .nd).drop 2
  else source .nd

def secondCode (mutated : Bool) : Nat :=
  match nameInventory mutated with
  | _ :: a :: _ => edgeCode ((Candidate.ofFormula (declaration .nd)).argument a)
  | _ => 0

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem unchanged_size (mutated : Bool) : (nameInventory mutated).length = 9 := by
  cases mutated <;> rfl

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem original_distinct : (nameInventory false).Nodup := Realization.Self.arityEdges_nodup .nd

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem duplicate_rejected : ¬ (nameInventory true).Nodup := by
  simp [nameInventory,Realization.Self.arityEdges]

-- The omitted item is an actual original arity arrow, independently of names.
-- [proof->req~formalcd-metamodel-self-instance~1]
theorem omitted_arrow : (⟨.class,.classifier,NameEdge.classIn⟩ : ArrowData nameShape) ∉ nameInventory true := by
  intro member
  have observed : NameNode.class ∈ (nameInventory true).map (fun a : ArrowData nameShape => a.1) :=
    List.mem_map.mpr ⟨_,member,rfl⟩
  have missing : NameNode.class ∉ (nameInventory true).map (fun a : ArrowData nameShape => a.1) := by decide
  exact missing observed


-- [itest->req~formalcd-metamodel-self-instance~1]
def observations : List Nat :=
  [Fintype.card Declaration,
   (List.ofFn BendMetamodelInventory.declarationAt).foldl (fun n d => n + (source d).length) 0,
   (source .nd).length,(source .ad).length,secondCode false]

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem observations_exact : observations = [30,46,9,4,1] := by decide

-- [proof->req~formalcd-metamodel-self-instance~1]
theorem changed_observation : secondCode true = 0 := rfl
end FormalCD.BendMetamodelInventoryExamples
