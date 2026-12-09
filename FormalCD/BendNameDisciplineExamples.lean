module

public import FormalCD.Metamodel.NameExamples
public import FormalCD.BendNameDiscipline

/-! # Independent name-discipline boundaries
SoSyM §6.1.3/Figure 21c. The oracle uses ordinary subset/span semantics.
Names may repeat on an unbounded object carrier. The naming square preserves
link multiplicity even when its reduced endpoint relation is unchanged. -/

@[expose] public section
namespace FormalCD.BendNameDisciplineExamples
open CategoryTheory DPGraph DPGraph.Predicates Metamodel

abbrev Value := Nat ⊕ String

def objectSet : Set Value := Set.range Sum.inl
def textSet : Set Value := Set.range Sum.inr

def emptySpan (A B : Type) : Span A B := ⟨Empty,Empty.elim,Empty.elim⟩
def classSpan : Span objectSet objectSet := ⟨Nat,fun n => ⟨.inl n,⟨n,rfl⟩⟩,fun n => ⟨.inl n,⟨n,rfl⟩⟩⟩
def nameSpan (s : String) : Span objectSet textSet :=
  ⟨Nat,fun n => ⟨.inl n,⟨n,rfl⟩⟩,fun _ => ⟨.inr s,⟨s,rfl⟩⟩⟩

-- [impl->req~formalcd-metamodel-examples~1]
def userDiagram (s : String) : nameShape ⥤q semanticGraph Value where
  obj | .class | .classifier => objectSet
      | .string => textSet
      | _ => (∅ : Set Value)
  map | .classIn => classSpan
      | .name => nameSpan s
      | .mapIn => emptySpan _ _
      | .inclIn => emptySpan _ _
      | .predefIn => emptySpan _ _
      | .singIn => emptySpan _ _
      | .domIn => emptySpan _ _
      | .predefStrIn => emptySpan _ _
      | .predefName => emptySpan _ _

def emptyRegistry : Registry := ⟨Empty,Empty.elim,Empty.elim⟩
def userContext : NameContext emptyRegistry Value where
  text := ⟨Sum.inr,Sum.inr_injective⟩
  name _ := "User"
  identifier _ := none

def userSquare : Span.Iso
    ((((userDiagram "User").map NameEdge.predefIn).comp ((userDiagram "User").map NameEdge.classIn)).comp ((userDiagram "User").map NameEdge.name))
    (((userDiagram "User").map NameEdge.predefName).comp ((userDiagram "User").map NameEdge.predefStrIn)) where
  equiv := { toFun := fun l => l.val.1.val.1.elim
             invFun := fun l => l.val.1.elim
             left_inv := fun l => l.val.1.val.1.elim
             right_inv := fun l => l.val.1.elim }
  source_eq l := l.val.1.val.1.elim
  target_eq l := l.val.1.val.1.elim

-- [proof->req~formalcd-metamodel-examples~1]
theorem user_valid : NameDiscipline userContext (userDiagram "User") where
  names _ := rfl
  predefined_names _ _ i := i.elim
  user_names _ _ _ h := h.choose.elim
  unique_identifier _ _ _ _ i := i.elim
  realized u := by simp [objects,userDiagram,userContext]
  reserved u := by simp [objects,userDiagram,emptyRegistry]
  singleton_kind u := by simp [objects,userDiagram,userContext]
  primitive_kind u := by simp [objects,userDiagram,userContext]
  inclusion_names _ h := h.elim
  restriction := ⟨userSquare⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem repeated_names (n m : Nat) :
    userContext.name (.inl n) = userContext.name (.inl m) ∧
    ((userDiagram "User").map NameEdge.name).source n = ⟨.inl n,⟨n,rfl⟩⟩ := ⟨rfl,rfl⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem arbitrary_object (n : Nat) : (.inl n : Value) ∈ objects (userDiagram "User") .class := ⟨n,rfl⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem wrong_name_rejected : ¬ NameDiscipline userContext (userDiagram "Wrong") := by
  intro h
  have eq := h.names (0 : Nat)
  exact (by decide : (Sum.inr "Wrong" : Value) ≠ Sum.inr "User") eq

-- Existing ordinary witnesses retain both realized predefined and user cases.
-- [proof->req~formalcd-metamodel-examples~1]
theorem predefined_valid : NameDiscipline (Examples.nameContext true) (Examples.nameDiagram true) := Examples.names_valid true

-- [proof->req~formalcd-metamodel-examples~1]
theorem reserved_user_rejected : ¬ NameDiscipline Examples.reservedUser (Examples.nameDiagram false) := Examples.reserved_user_rejected

-- [proof->req~formalcd-metamodel-examples~1]
theorem wrong_predefined_rejected : ¬ NameDiscipline Examples.wrongPredefined (Examples.nameDiagram true) := Examples.wrong_predefined_rejected

def parallelName : Span (Examples.predefSet true) (Examples.one "SING") :=
  ⟨Bool,fun _ => ⟨"#C",rfl,rfl⟩,fun _ => Examples.point "SING"⟩

def mismatchedDiagram : nameShape ⥤q semanticGraph String where
  obj := (Examples.nameDiagram true).obj
  map | .predefName => parallelName
      | .predefStrIn => (Examples.nameDiagram true).map NameEdge.predefStrIn
      | .classIn => (Examples.nameDiagram true).map NameEdge.classIn
      | .mapIn => (Examples.nameDiagram true).map NameEdge.mapIn
      | .predefIn => (Examples.nameDiagram true).map NameEdge.predefIn
      | .singIn => (Examples.nameDiagram true).map NameEdge.singIn
      | .domIn => (Examples.nameDiagram true).map NameEdge.domIn
      | .inclIn => (Examples.nameDiagram true).map NameEdge.inclIn
      | .name => (Examples.nameDiagram true).map NameEdge.name

abbrev leftPath := (((mismatchedDiagram.map NameEdge.predefIn).comp (mismatchedDiagram.map NameEdge.classIn)).comp (mismatchedDiagram.map NameEdge.name))
abbrev rightPath := ((mismatchedDiagram.map NameEdge.predefName).comp (mismatchedDiagram.map NameEdge.predefStrIn))

def leftLink : leftPath.Link := ⟨(⟨(⟨"#C",rfl,rfl⟩,Examples.point "#C"),rfl⟩,Examples.point "#C"),rfl⟩
def rightLink (b : Bool) : rightPath.Link := ⟨(b,Examples.point "SING"),rfl⟩

theorem left_unique (x y : leftPath.Link) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact x.val.1.val.1.property.1.trans y.val.1.val.1.property.1.symm
    · apply Subtype.ext
      exact x.val.1.val.2.property.trans y.val.1.val.2.property.symm
  · apply Subtype.ext
    exact x.val.2.property.trans y.val.2.property.symm

-- [proof->req~formalcd-metamodel-examples~1]
theorem square_multiplicity_rejected : ¬ Nonempty (Span.Iso leftPath rightPath) := by
  rintro ⟨e⟩
  have same := e.equiv.symm.injective (left_unique (e.equiv.symm (rightLink false)) (e.equiv.symm (rightLink true)))
  have impossible : false = true := congrArg (fun l : rightPath.Link => l.val.1) same
  exact Bool.false_ne_true impossible

-- [proof->req~formalcd-metamodel-examples~1]
theorem mismatched_names_rejected : ¬ NameDiscipline (Examples.nameContext true) mismatchedDiagram :=
  fun h => square_multiplicity_rejected h.restriction

-- [proof->req~formalcd-metamodel-examples~1]
theorem same_reduced_square (a : Examples.predefSet true) (b : (Set.univ : Set String)) :
    leftPath.red a b ↔ rightPath.red a b := by
  constructor
  · rintro ⟨l,hs,ht⟩
    refine ⟨rightLink false,?_,?_⟩
    · apply Subtype.ext
      exact a.property.1.symm
    · exact (show leftPath.target l = rightPath.target (rightLink false) by rfl).symm.trans ht
  · rintro ⟨l,hs,ht⟩
    refine ⟨leftLink,?_,?_⟩
    · apply Subtype.ext
      exact a.property.1.symm
    · apply Subtype.ext
      change "SING" = b.val
      exact l.val.2.property.symm.trans (congrArg Subtype.val ht)

-- [impl->req~formalcd-metamodel-examples~1]
def observations : List Nat :=
  [((nameSpan "User").target (5 : Nat)).val.getRight?.getD "" |>.length,
   ((nameSpan "User").source (5 : Nat)).val.getLeft?.getD 0,
   "Single".length, if (show Bool from (rightLink false).val.1) then 1 else 0,
   if (show Bool from (rightLink true).val.1) then 1 else 0]

-- [proof->req~formalcd-metamodel-examples~1]
theorem observations_exact : observations = [4,5,6,0,1] := rfl

end FormalCD.BendNameDisciplineExamples
