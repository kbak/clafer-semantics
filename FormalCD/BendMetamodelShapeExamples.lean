module

public import FormalCD.Metamodel.Basic

/-! Independent observations of the ordinary typed Figure 21c diagram.
The finite lists describe this one source figure; no semantic carrier bound follows.
-/
@[expose] public section
namespace FormalCD.BendMetamodelShapeExamples
open CategoryTheory DPGraph.Predicates
open FormalCD.Metamodel

-- [impl->req~formalcd-metamodel-shape~1]
def inventory : List Declaration := [
  .predefStrIn, .classIn, .mapIn, .predefIn, .singIn, .domIn, .inclIn,
  .nameSet, .predefNameSet, .soSet, .taSet, .predSet,
  .nameTotal, .nameSingle, .predefNameTotal, .predefNameSingle,
  .soTotal, .soSingle, .taTotal, .taSingle, .argsTotal, .predTotal, .predSingle,
  .classifiersCover, .classifiersDisjoint, .predefinedCover, .predefinedDisjoint,
  .key, .nd, .ad]

-- [proof->req~formalcd-metamodel-shape~1]
theorem inventory_complete (d : Declaration) : d ∈ inventory := by cases d <;> simp [inventory]
theorem inventory_nodup : inventory.Nodup := by decide
theorem thirty_declarations : inventory.length = 30 := rfl
theorem exact_declarations : diagram.toRawOver.declarations = Set.range declaration := rfl

theorem actual_membership (d : Declaration) : declaration d ∈ diagram.toRawOver.declarations := declared d

theorem absent_args_set : vocabulary.embed (setValuedFormula Edge.args) ∉ diagram.toRawOver.declarations := args_no_setValued
theorem total_bag_args : diagram.toRawOver.mode Edge.args = .bag ∧
    vocabulary.embed ⟨.total, arrowBinding Edge.args⟩ ∈ diagram.toRawOver.declarations := args_bag_total

-- Full inferred bindings, not just names or numbers of arguments.
-- [proof->req~formalcd-metamodel-shape~1]
theorem nd_full : nd.binding = nameBinding := rfl
theorem ad_full : ad.binding = arityBinding := rfl
theorem key_full : literalKey.binding = keyBinding := rfl

theorem actual_same_name : diagram.toRawOver.mapName Edge.name = diagram.toRawOver.mapName Edge.predefName := same_name
theorem names_still_distinct :
    (⟨.classifier, .string, Edge.name⟩ : Σ a b : graph, a ⟶ b) ≠
    ⟨.predef, .predefStr, Edge.predefName⟩ := name_identities_distinct

-- The counterexample changes an effective declaration while retaining the full
-- unary binding and every naming/default obligation.
-- [impl->req~formalcd-metamodel-shape~1]
def mutatedDeclaration (d : Declaration) : DPGraph.Formula vocabulary.signature graph :=
  match d with
  | .argsTotal => vocabulary.embed (setValuedFormula Edge.args)
  | d => declaration d

def mutatedRaw : RawOver vocabulary registry :=
  { raw with declarations := Set.range mutatedDeclaration }

-- [proof->req~formalcd-metamodel-shape~1]
theorem mutated_wellFormed : mutatedRaw.WellFormed where
  predefined_name := wellFormed.predefined_name
  user_name := wellFormed.user_name
  unique_predefined := wellFormed.unique_predefined
  inclusion_name := wellFormed.inclusion_name
  inclusion_decl := by
    intro a b e h
    cases e <;> simp only [mutatedRaw, raw, edgeMode] at h <;> cases h
    · exact ⟨.predefStrIn, rfl⟩
    · exact ⟨.classIn, rfl⟩
    · exact ⟨.mapIn, rfl⟩
    · exact ⟨.predefIn, rfl⟩
    · exact ⟨.singIn, rfl⟩
    · exact ⟨.domIn, rfl⟩
    · exact ⟨.inclIn, rfl⟩
  ordinary_decl := by
    intro a b e h
    cases e <;> simp only [mutatedRaw, raw, edgeMode] at h <;> cases h
    · exact ⟨.nameSet, rfl⟩
    · exact ⟨.predefNameSet, rfl⟩
    · exact ⟨.soSet, rfl⟩
    · exact ⟨.taSet, rfl⟩
    · exact ⟨.predSet, rfl⟩

theorem mutated_args_set : vocabulary.embed (setValuedFormula Edge.args) ∈ mutatedRaw.declarations :=
  ⟨.argsTotal, rfl⟩

theorem mutated_binding_retained : (mutatedDeclaration .argsTotal).binding =
    (declaration .argsTotal).binding := rfl

def nodeIndex : Node → Nat
  | .classifier => 1 | .class => 2 | .map => 3 | .incl => 4 | .predef => 5
  | .sing => 6 | .dom => 7 | .string => 8 | .predefStr => 9
  | .formula => 10 | .signature => 11

def totalFlag (f : DPGraph.Formula vocabulary.signature graph) : Nat :=
  match f.symbol with
  | .inl .total => 1
  | _ => 0

def observations : List Nat := [
  Fintype.card Node, edges.length, inventory.length,
  totalFlag (declaration .argsTotal),
  1 + edgeCode ⟨_, _, ad.binding.map ArityEdge.args⟩,
  nodeIndex (nd.binding.obj NameNode.classifier),
  1 + edgeCode ⟨_, _, nd.binding.map NameEdge.predefName⟩,
  nodeIndex (ad.binding.obj ArityNode.formula),
  nodeIndex (ad.binding.obj ArityNode.signature),
  1 + edgeCode ⟨_, _, Edge.name⟩, 1 + edgeCode ⟨_, _, Edge.predefName⟩]

-- [proof->req~formalcd-metamodel-shape~1]
theorem observations_exact : observations = [11,13,30,1,12,1,9,10,11,8,9] := by decide

end FormalCD.BendMetamodelShapeExamples
