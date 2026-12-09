module
public import Clafer.Shape.Diagram

/-! Independent ordinary Figure 16/Table 4 fixtures. These do not import the
native correspondence or its declaration-index enumerator. -/
@[expose] public section
namespace Clafer.BendShapeDiagramsExamples
open CategoryTheory DPGraph DPGraph.Predicates

def shape (kind : Kind) (parent : Bool) : Shape :=
  ⟨kind,parent,"相机📷",⟨2,.finite 5⟩⟩
def setShape := shape .referenceSet true
def bagShape := shape .referenceBag true
def rootSet := shape .referenceSet false

-- [proof->req~clafer-individual-shapes~1]
theorem all_local_valid (kind : Kind) (parent : Bool) : (Shape.raw (shape kind parent)).WellFormed :=
  Shape.raw_wellFormed _
-- [proof->req~clafer-individual-shapes~1]
theorem invalid_range_still_valid :
    (Shape.raw {setShape with multiplicity := ⟨3,.finite 1⟩}).WellFormed := Shape.raw_wellFormed _
-- [proof->req~clafer-individual-shapes~1]
theorem identity_realization (kind : Kind) (parent : Bool) :
    (Shape.realization (shape kind parent)).binding = Prefunctor.id _ := rfl

-- [proof->req~clafer-individual-shapes~1]
theorem bag_no_key (f : DPGraph.Formula signature bagShape.carrier)
    (symbol : f.symbol = .key 2) : f ∉ bagShape.declarations := by
  intro h
  have bad := (Shape.key_conditions _ _ h symbol).1
  contradiction
-- [proof->req~clafer-individual-shapes~1]
theorem root_no_key (f : DPGraph.Formula signature rootSet.carrier)
    (symbol : f.symbol = .key 2) : f ∉ rootSet.declarations := by
  intro h
  have bad := (Shape.key_conditions _ _ h symbol).2
  contradiction

/-- Full same-symbol formula equality retains the typed binding. -/
theorem same_binding {G : Quiv} {p : Symbol} {a b : signature.arity p ⥤q G}
    (h : DPGraph.Formula.mk (σ := signature) p a = DPGraph.Formula.mk p b) : a = b := by
  cases h
  rfl

-- [proof->req~clafer-individual-shapes~1]
theorem bag_target_no_default :
    FormalCD.setValuedFormula (Shape.targetArrow bagShape rfl (by decide)) ∉ bagShape.declarations := by
  intro h
  rcases h with ordinary | effective | one | inv | triangle | key
  · rcases ordinary with ⟨a,b,e,mode,equal⟩
    have binding := same_binding equal
    have role := congrArg (fun b => (b.map Arity.UnaryEdge.arrow).val) binding
    change Roles.MapRole.target = e.val at role
    rw [← role] at mode
    contradiction
  all_goals first
    | (rcases effective with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal)
    | (rcases one with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal)
    | (rcases inv with ⟨_,equal⟩; cases congrArg DPGraph.Formula.symbol equal)
    | (rcases triangle with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal)
    | (rcases key with ⟨_,_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal)

def effective (s : Shape) (m : Roles.Map s.kind s.hasParent) : DPGraph.Formula signature s.carrier :=
  ⟨.targetMultiplicity s.multiplicity,FormalCD.arrowBinding (Roles.arrow m)⟩
def exactlyOne (s : Shape) (m : Roles.Map s.kind s.hasParent) : DPGraph.Formula signature s.carrier :=
  ⟨.targetMultiplicity one,FormalCD.arrowBinding (Roles.arrow m)⟩
def headFormula := effective setShape ⟨.head,rfl⟩
def targetFormula := effective setShape ⟨.target,rfl⟩
def parentFormula := exactlyOne setShape ⟨.parent,rfl⟩
def derefFormula := exactlyOne setShape ⟨.dereference,rfl⟩
-- [proof->req~clafer-individual-shapes~1]
theorem multiplicity_members : headFormula ∈ setShape.declarations ∧ targetFormula ∈ setShape.declarations ∧
    parentFormula ∈ setShape.declarations ∧ derefFormula ∈ setShape.declarations := by
  refine ⟨Or.inr (Or.inl ⟨_,Or.inl rfl,rfl⟩),Or.inr (Or.inl ⟨_,Or.inr rfl,rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨_,Or.inl rfl,rfl⟩)),Or.inr (Or.inr (Or.inl ⟨_,Or.inr rfl,rfl⟩))⟩

/-- A real valid binding with the two outer vertices and projections swapped. -/
def swapped : Arity.fanOut 2 ⥤q setShape.carrier where
  obj
    | .center => Roles.head _ _
    | .member i => if i = 0 then Shape.targetClass setShape (by decide) else Shape.sourceClass setShape rfl
  map := by
    intro a b e
    cases e with
    | edge i =>
      change Roles.head _ _ ⟶ (if i = 0 then Shape.targetClass setShape (by decide) else Shape.sourceClass setShape rfl)
      by_cases hi : i = 0
      · simpa [hi] using Shape.derefArrow setShape (by decide)
      · simpa [hi] using Shape.parentArrow setShape rfl

def candidate (original : Bool) : DPGraph.Formula signature setShape.carrier :=
  ⟨.key 2,if original then Shape.keyBinding setShape rfl (by decide) else swapped⟩
-- [proof->req~clafer-individual-shapes~1]
theorem candidate_declared : candidate true ∈ setShape.declarations := Shape.key_declared _ rfl rfl
-- [proof->req~clafer-individual-shapes~1]
theorem swapped_not_declared : candidate false ∉ setShape.declarations := by
  intro h
  rcases h with ordinary | effective | one | inv | triangle | key
  · rcases ordinary with ⟨_,_,_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal
  · rcases effective with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal
  · rcases one with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal
  · rcases inv with ⟨_,equal⟩; cases congrArg DPGraph.Formula.symbol equal
  · rcases triangle with ⟨_,_,equal⟩; cases congrArg DPGraph.Formula.symbol equal
  · rcases key with ⟨_,hp,hr,equal⟩
    have binding := same_binding equal
    have role := congrArg (fun b => (b.map (Arity.OutEdge.edge (0 : Fin 2))).val) binding
    change Roles.MapRole.dereference = .parent at role
    contradiction

-- [proof->req~clafer-individual-shapes~1]
theorem candidate_exact (flag : Bool) : candidate flag ∈ setShape.declarations ↔ flag = true := by
  cases flag
  · exact ⟨fun h => False.elim (swapped_not_declared h),fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl,fun _ => candidate_declared⟩

-- [proof->req~clafer-individual-shapes~1]
theorem target_name_unicode : (Shape.raw setShape).mapName (Shape.targetArrow setShape rfl (by decide)) = "相机📷*" := rfl
-- [proof->req~clafer-individual-shapes~1]
theorem target_name_empty :
    (Shape.raw {setShape with name := ""}).mapName (Shape.targetArrow {setShape with name := ""} rfl (by decide)) = "*" := rfl

def cdStatus (_ : FormalCD.CD Shape.roleRegistry) : Nat := 1
def rejected {P : Prop} (_ : ¬ P) : Nat := 0
def lower : Symbol → Nat
  | .targetMultiplicity r => r.lower
  | _ => 0
def roleCode : Roles.MapRole → Nat
  | .head => 0 | .parent => 1 | .dereference => 2 | .target => 3

def rootBinding : Arity.fanOut 2 ⥤q rootSet.carrier where
  obj | .center => Roles.head _ _ | .member _ => Shape.targetClass rootSet (by decide)
  map | .edge _ => Shape.derefArrow rootSet (by decide)

def observationsFor (flag : Bool) : List Nat :=
  [cdStatus (Shape.diagram (shape .basic true)),cdStatus (Shape.diagram setShape),cdStatus (Shape.diagram bagShape),
   cdStatus (Shape.diagram (shape .basic false)),cdStatus (Shape.diagram rootSet),cdStatus (Shape.diagram (shape .referenceBag false)),
   rejected (bag_no_key ⟨.key 2,Shape.keyBinding bagShape rfl (by decide)⟩ rfl),
   rejected (root_no_key ⟨.key 2,rootBinding⟩ rfl),
   rejected bag_target_no_default,
   lower headFormula.symbol,lower targetFormula.symbol,lower parentFormula.symbol,lower derefFormula.symbol,
   if (Shape.raw setShape).mapName (Shape.targetArrow setShape rfl (by decide)) == "相机📷*" then 1 else 0,
   if (Shape.raw {setShape with name := ""}).mapName (Shape.targetArrow {setShape with name := ""} rfl (by decide)) == "*" then 1 else 0,
   roleCode ((Shape.inverseBinding setShape rfl).map Arity.OppositeEdge.forward).val,
   roleCode ((Shape.triangleBinding setShape rfl (by decide)).map Arity.TriangleEdge.direct).val,
   roleCode (((candidate flag).binding).map (Arity.OutEdge.edge (0 : Fin 2))).val]
def observations := observationsFor true
end Clafer.BendShapeDiagramsExamples
