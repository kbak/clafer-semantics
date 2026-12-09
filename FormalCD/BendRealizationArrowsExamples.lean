module

public import FormalCD.Metamodel.Realization.Encoding

/-! Independent ordinary-CD witnesses for the canonical span comparison.
The endpoint observations are proved against the existing encoding. Executable
projections use the same ordinary source objects; no Bend implementation or
correspondence theorem supplies their values. -/

@[expose] public section
namespace FormalCD.BendRealizationArrowsExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel Metamodel.Realization

inductive Point where | point
instance : Quiver Point := ⟨fun _ _ => Bool⟩
abbrev graph : Quiv := Quiv.of Point
def registry : Registry where
  Id := Bool
  name _ := "Reserved"
  kind | false => .singleton | true => .primitive

def repeated : Formula Predicates.signature graph :=
  ⟨.inverse,{obj := fun _ => Point.point,map := fun _ => false}⟩

-- [impl->req~formalcd-realization-boundaries~1]
def diagram : CDOver Vocabulary.builtins registry where
  carrier := graph
  declarations := {repeated}
  className _ := "User"
  mapName _ := "edge"
  predefined _ := none
  mode _ := .bag
  wellFormed :=
    { predefined_name := by intro _ _ h; cases h
      user_name := by rintro _ _ ⟨_,h⟩; exact (by decide : "Reserved" ≠ "User") h
      unique_predefined := by intro _ _ _ h; cases h
      inclusion_name := by intro _ _ _ h; cases h
      inclusion_decl := by intro _ _ _ h; cases h
      ordinary_decl := by intro _ _ _ h; cases h }

def declared : Declared diagram := ⟨repeated,Set.mem_singleton _⟩

def occurrence : Bool → ArrowData (Predicates.signature.arity repeated.symbol)
  | false => ⟨Arity.Opposite.left,Arity.Opposite.right,Arity.OppositeEdge.forward⟩
  | true => ⟨Arity.Opposite.right,Arity.Opposite.left,Arity.OppositeEdge.backward⟩

noncomputable def linkEquiv : (Σ d : Declared diagram, ArrowData (Predicates.signature.arity d.val.symbol)) ≃ (arguments diagram).toSpan.Link :=
  (Equiv.sigmaCongrLeft (β := fun d : Declared diagram => ArrowData (Predicates.signature.arity d.val.symbol)) (formulas diagram).symm).symm

noncomputable def link (b : Bool) : (arguments diagram).toSpan.Link := linkEquiv ⟨declared,occurrence b⟩

-- [proof->req~span-representation~1]
theorem occurrences_distinct : link false ≠ link true := by
  intro h
  have h' := linkEquiv.injective h
  have h'' : occurrence false = occurrence true := eq_of_heq (Sigma.mk.inj_iff.mp h').2
  cases h''

-- [proof->req~formalcd-metamodel-realization~1]
theorem argument_target (b : Bool) :
    ((encode diagram).map Edge.args).target (link b) = arrows diagram ((Candidate.ofFormula repeated).argument (occurrence b)) := by
  have transported (d z : Declared diagram) (same : d = z)
      (i : ArrowData (Predicates.signature.arity d.val.symbol)) :
      (Candidate.ofFormula z.val).argument (same ▸ i) = (Candidate.ofFormula d.val).argument i := by
    cases same
    rfl
  change arrows diagram ((Candidate.ofFormula ((formulas diagram).symm (formulas diagram declared)).val).argument
    ((Equiv.symm_apply_apply (formulas diagram) declared).symm ▸ occurrence b)) = _
  exact congrArg (arrows diagram) (transported _ _ _ _)

-- [proof->req~span-representation~1]
theorem repeated_targets : ((encode diagram).map Edge.args).target (link false) =
    ((encode diagram).map Edge.args).target (link true) := by rw [argument_target,argument_target]; rfl

abbrev isolatedGraph : Quiv := ⟨Unit,⟨fun _ _ => Empty⟩⟩

-- An isolated predefined class, with one unused alias and no declarations.
def isolated : CDOver Vocabulary.builtins registry where
  carrier := isolatedGraph
  declarations := ∅
  className _ := "Reserved"
  mapName e := nomatch e
  predefined _ := some false
  mode e := nomatch e
  wellFormed :=
    { predefined_name := by intro _ _ _; rfl
      user_name := by intro _ h; cases h
      unique_predefined := by intros; exact Subsingleton.elim _ _
      inclusion_name := by intro _ _ e; exact e.elim
      inclusion_decl := by intro _ _ e; exact e.elim
      ordinary_decl := by intro _ _ e; exact e.elim }

def predefObject : extent isolated .predef := ⟨vertex isolated (),⟨(),rfl⟩,false,rfl⟩
def singletonObject : extent isolated .sing := ⟨vertex isolated (),⟨(),rfl⟩,false,rfl,rfl⟩
def mapObject : extent diagram .map := ⟨arrow diagram ⟨Point.point,Point.point,true⟩,⟨Point.point,Point.point,true⟩,rfl⟩
def classifierObject : extent diagram .classifier := ⟨arrow diagram ⟨Point.point,Point.point,false⟩,Or.inr ⟨⟨Point.point,Point.point,false⟩,rfl⟩⟩
def reservedObject : extent diagram .predefStr := ⟨text diagram "Reserved",true,rfl⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem map_target : (((encode diagram).map Edge.mapIn).target mapObject).val = arrow diagram ⟨Point.point,Point.point,true⟩ := rfl
-- [proof->req~formalcd-naming~1]
theorem name_target : (((encode diagram).map Edge.name).target classifierObject).val = text diagram "edge" := rfl
-- [proof->req~formalcd-naming~1]
theorem reserved_target : (((encode diagram).map Edge.predefStrIn).target reservedObject).val = text diagram "Reserved" := rfl
-- [proof->req~formalcd-metamodel-realization~1]
theorem predicate_target : (((encode diagram).map Edge.pred).target (formulas diagram declared)).val = symbol diagram .inverse := by
  change ((symbols diagram) ((formulas diagram).symm (formulas diagram declared)).val.symbol).val = _
  rw [Equiv.symm_apply_apply]
  rfl
-- [proof->req~formalcd-naming~1]
theorem predefined_target : (((encode isolated).map Edge.predefName).target predefObject).val = text isolated "Reserved" := rfl
-- [proof->req~formalcd-metamodel-realization~1]
theorem singleton_target : (((encode isolated).map Edge.singIn).target singletonObject).val = vertex isolated () := rfl
-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_arguments : IsEmpty ((arguments isolated).toSpan.Link) :=
  ⟨fun x => ((formulas isolated).symm x.1).property⟩

def edgePosition {a b : Arity.Opposite} : Arity.OppositeEdge a b → Nat
  | .forward => 0
  | .backward => 1

def position (a : ArrowData (Predicates.signature.arity repeated.symbol)) : Nat :=
  edgePosition a.2.2

def readMap : Ambient diagram → Nat
  | .arrow e => if (show Bool from e.2.2) then 1 else 0
  | _ => 0

def readText {D : CDOver Vocabulary.builtins registry} : Ambient D → String
  | .text s => s
  | _ => ""

def inverse : Symbol → Bool
  | .inverse => true
  | _ => false

def readPredicate : Ambient diagram → Nat
  | .symbol s => if inverse s then 1 else 0
  | _ => 0

def readVertex : Ambient isolated → Nat
  | .vertex _ => 1
  | _ => 0

def observations : List Nat :=
  [position (occurrence false),position (occurrence true),
   if (show Bool from ((Candidate.ofFormula repeated).argument (occurrence false)).2.2) then 1 else 0,
   if (show Bool from ((Candidate.ofFormula repeated).argument (occurrence true)).2.2) then 1 else 0,
   readMap mapObject.val,
   if diagram.mapName (a := Point.point) (b := Point.point) false == "edge" then 1 else 0,
   if registry.name true == "Reserved" then 1 else 0,
   if inverse repeated.symbol then 1 else 0,
   if isolated.className () == "Reserved" then 1 else 0,readVertex singletonObject.val]

noncomputable def encodedObservations : List Nat :=
  [position (occurrence false),position (occurrence true),
   readMap (((encode diagram).map Edge.args).target (link false)).val,
   readMap (((encode diagram).map Edge.args).target (link true)).val,
   readMap (((encode diagram).map Edge.mapIn).target mapObject).val,
   if readText (((encode diagram).map Edge.name).target classifierObject).val == "edge" then 1 else 0,
   if readText (((encode diagram).map Edge.predefStrIn).target reservedObject).val == "Reserved" then 1 else 0,
   readPredicate (((encode diagram).map Edge.pred).target (formulas diagram declared)).val,
   if readText (((encode isolated).map Edge.predefName).target predefObject).val == "Reserved" then 1 else 0,
   readVertex (((encode isolated).map Edge.singIn).target singletonObject).val]

-- [proof->req~formalcd-metamodel-realization~1]
theorem observations_are_encoded : encodedObservations = observations := by
  unfold encodedObservations
  rw [argument_target,argument_target,map_target,name_target,reserved_target,predicate_target,predefined_target,singleton_target]
  rfl

-- [itest->req~formalcd-metamodel-realization~1]
theorem observations_expected : observations = [0,1,0,0,1,1,1,1,1,1] := rfl

end FormalCD.BendRealizationArrowsExamples
