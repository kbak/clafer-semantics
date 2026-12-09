module

public import FormalCD.Semantics
public import DPGraph.Examples

/-!
# Metadata morphism and model restriction witnesses

Independent ordinary FormalCD constructions: a compatible extension, a permitted
noninjective edge map, composable morphisms, and an actual model reduct. Valid
underlying maps between valid diagrams fail to lift when metadata differs.
-/

@[expose] public section

namespace FormalCD.BendMorphismExamples
open CategoryTheory

def vocabulary : Vocabulary := Vocabulary.extend DPGraph.Examples.signature

def registry : Registry where
  Id := Empty
  name := Empty.elim
  kind := Empty.elim

def declaration (binding : DPGraph.Examples.arity ⥤q DPGraph.Examples.arity) : DPGraph.Formula vocabulary.signature DPGraph.Examples.arity :=
  ⟨.inr .mark,binding⟩

def diagram (binding : DPGraph.Examples.arity ⥤q DPGraph.Examples.arity) : CDOver vocabulary registry where
  carrier := DPGraph.Examples.arity
  declarations := {declaration binding}
  className _ := "Class"
  mapName _ := "map"
  predefined _ := none
  mode _ := .bag
  wellFormed :=
    { predefined_name := fun _ i _ => Empty.elim i
      user_name := by rintro _ _ ⟨i,_⟩; exact Empty.elim i
      unique_predefined := fun _ _ i _ _ => Empty.elim i
      inclusion_name := by intro _ _ _ h; cases h
      inclusion_decl := by intro _ _ _ h; cases h
      ordinary_decl := by intro _ _ _ h; cases h }

def source := diagram (Prefunctor.id DPGraph.Examples.arity)
def target := diagram DPGraph.Examples.collapse
def final := diagram (DPGraph.Examples.collapse.comp DPGraph.Examples.swap)

def collapse : HomOver source target where
  toDPHom :=
    { toPrefunctor := DPGraph.Examples.collapse
      preserves := by
        intro φ h
        change φ = declaration (Prefunctor.id DPGraph.Examples.arity) at h
        subst φ
        rfl }
  className_eq _ := rfl
  mapName_eq _ := rfl
  predefined_eq _ := rfl
  mode_eq _ := rfl

def swap : HomOver target final where
  toDPHom :=
    { toPrefunctor := DPGraph.Examples.swap
      preserves := by
        intro φ h
        change φ = declaration DPGraph.Examples.collapse at h
        subst φ
        rfl }
  className_eq _ := rfl
  mapName_eq _ := rfl
  predefined_eq _ := rfl
  mode_eq _ := rfl

-- [proof->req~formalcd-examples~1]
theorem noninjective : collapse.toDPHom.toPrefunctor.map DPGraph.Examples.firstArrow =
    collapse.toDPHom.toPrefunctor.map DPGraph.Examples.secondArrow := rfl

-- [proof->req~formalcd-examples~1]
theorem composable : (collapse.comp swap).toDPHom = collapse.toDPHom.comp swap.toDPHom := rfl

-- [proof->req~formalcd-examples~1]
theorem units : (HomOver.id source).comp collapse = collapse ∧ collapse.comp (HomOver.id target) = collapse :=
  ⟨HomOver.id_comp collapse,HomOver.comp_id collapse⟩

def edgeValue {x y : DPGraph.Examples.Vertex} (e : x ⟶ y) : Bool :=
  match x,y with
  | .source,.target => e
  | .source,.source | .source,.isolated | .target,.source | .target,.target |
    .target,.isolated | .isolated,.source | .isolated,.target | .isolated,.isolated => PEmpty.elim e

def meaning : DPGraph.Interpretation vocabulary.signature DPGraph.Examples.arity where
  meaning
    | .inl _ => ∅
    | .inr .mark => {b | ∀ e : Bool, edgeValue (b.map (show DPGraph.Examples.Vertex.source ⟶ DPGraph.Examples.Vertex.target from e)) = true}

def targetModel : meaning.Model target.toDPGraph :=
  ⟨DPGraph.Examples.swap,by
    intro φ h
    change φ = declaration DPGraph.Examples.collapse at h
    subst φ
    intro e
    rfl⟩

def finalModel : meaning.Model final.toDPGraph :=
  ⟨Prefunctor.id _,by
    intro φ h
    change φ = declaration (DPGraph.Examples.collapse.comp DPGraph.Examples.swap) at h
    subst φ
    intro e
    rfl⟩

def restricted : meaning.Model source.toDPGraph := collapse.reduct meaning targetModel

-- [proof->req~formalcd-examples~1]
theorem actual_reduct : restricted.val = DPGraph.Examples.collapse.comp DPGraph.Examples.swap := rfl

-- [proof->req~formalcd-examples~1]
theorem contravariant : (collapse.comp swap).reduct meaning finalModel =
    collapse.reduct meaning (swap.reduct meaning finalModel) := HomOver.reduct_comp meaning collapse swap finalModel

-- [proof->req~formalcd-examples~1]
theorem identity_fails : ¬ meaning.IsModel source.toDPGraph (Prefunctor.id _) := by
  intro h
  have false_true : (false : Bool) = true := h (declaration (Prefunctor.id _)) rfl false
  cases false_true

def moveIsolated : DPGraph.Examples.Vertex → DPGraph.Examples.Vertex
  | .source => .source
  | .target => .target
  | .isolated => .source

def alternativeMap : DPGraph.Examples.arity ⥤q DPGraph.Examples.arity where
  obj := moveIsolated
  map {x y} e := by
    cases x <;> cases y
    all_goals first | exact true | exact PEmpty.elim e

def alternative : meaning.Model source.toDPGraph :=
  ⟨alternativeMap,by
    intro φ h
    change φ = declaration (Prefunctor.id _) at h
    subst φ
    intro e
    rfl⟩

-- [proof->req~formalcd-examples~1]
theorem alternative_is_different : alternative.val ≠ restricted.val := by
  intro h
  have vertices := Prefunctor.congr_obj h DPGraph.Examples.Vertex.isolated
  cases vertices

inductive Point where | point
instance : Quiver Point := ⟨fun _ _ => Unit⟩
def pointGraph : Quiv := Quiv.of Point

def pointDiagram (cn mn : String) (mode : MapMode) (inclusionName : mode = .inclusion → mn = "isA") :
    CDOver Vocabulary.builtins registry where
  carrier := pointGraph
  declarations := Set.univ
  className _ := cn
  mapName _ := mn
  predefined _ := none
  mode _ := mode
  wellFormed :=
    { predefined_name := fun _ i _ => Empty.elim i
      user_name := by rintro _ _ ⟨i,_⟩; exact Empty.elim i
      unique_predefined := fun _ _ i _ _ => Empty.elim i
      inclusion_name := fun _ h => inclusionName h
      inclusion_decl := by intros; trivial
      ordinary_decl := by intros; trivial }

def bagDiagram (cn mn : String) := pointDiagram cn mn .bag (by intro h; cases h)
def modeDiagram (mode : MapMode) := pointDiagram "A" "isA" mode (fun _ => rfl)

-- [proof->req~formalcd-examples~1]
def underlyingValid (cn mn cn' mn' : String) :
    DPGraph.Hom (bagDiagram cn mn).toDPGraph (bagDiagram cn' mn').toDPGraph where
  toPrefunctor := Prefunctor.id _
  preserves := by intros; trivial

-- [proof->req~formalcd-examples~1]
theorem changed_class : ¬ Nonempty (HomOver (bagDiagram "A" "A") (bagDiagram "B" "A")) := by
  rintro ⟨f⟩
  have h : ("B" : String) = "A" := f.className_eq Point.point
  exact (by decide : ("B" : String) ≠ "A") h

-- [proof->req~formalcd-examples~1]
theorem changed_map : ¬ Nonempty (HomOver (bagDiagram "A" "A") (bagDiagram "A" "B")) := by
  rintro ⟨f⟩
  have h : ("B" : String) = "A" := f.mapName_eq (show Point.point ⟶ Point.point from ())
  exact (by decide : ("B" : String) ≠ "A") h

-- [proof->req~formalcd-examples~1]
theorem mode_preserved {a b : MapMode} (f : HomOver (modeDiagram a) (modeDiagram b)) : b = a :=
  f.mode_eq (show Point.point ⟶ Point.point from ())

-- [proof->req~formalcd-examples~1]
theorem bag_to_ordinary : ¬ Nonempty (HomOver (modeDiagram .bag) (modeDiagram .ordinary)) := by
  rintro ⟨f⟩
  have h := mode_preserved f
  cases h

-- [proof->req~formalcd-examples~1]
theorem ordinary_to_inclusion : ¬ Nonempty (HomOver (modeDiagram .ordinary) (modeDiagram .inclusion)) := by
  rintro ⟨f⟩
  have h := mode_preserved f
  cases h

inductive EmptyPoint where | point
instance : Quiver EmptyPoint := ⟨fun _ _ => Empty⟩
def emptyGraph : Quiv := Quiv.of EmptyPoint

def boolRegistry : Registry where
  Id := Bool
  name _ := "P"
  kind _ := .singleton

def annotationName : Option Bool → String | none => "A" | some _ => "P"

def annotated (annotation : Option Bool) : CDOver Vocabulary.builtins boolRegistry where
  carrier := emptyGraph
  declarations := Set.univ
  className _ := annotationName annotation
  mapName e := Empty.elim e
  predefined _ := annotation
  mode e := Empty.elim e
  wellFormed :=
    { predefined_name := by intro c i h; cases annotation with | none => cases h | some key => rfl
      user_name := by
        rintro c h ⟨i,eq⟩
        cases annotation with
        | none => exact (by decide : ("P" : String) ≠ "A") eq
        | some key => cases h
      unique_predefined := by intro c d i hc hd; cases c; cases d; rfl
      inclusion_name := by intro a b e; exact Empty.elim e
      inclusion_decl := by intro a b e; exact Empty.elim e
      ordinary_decl := by intro a b e; exact Empty.elim e }

-- [proof->req~formalcd-examples~1]
def annotatedUnderlying (a b : Option Bool) : DPGraph.Hom (annotated a).toDPGraph (annotated b).toDPGraph where
  toPrefunctor := Prefunctor.id _
  preserves := by intros; trivial

-- [proof->req~formalcd-examples~1]
theorem annotations_preserved {a b : Option Bool} (f : HomOver (annotated a) (annotated b)) : b = a :=
  f.predefined_eq EmptyPoint.point

-- [proof->req~formalcd-examples~1]
theorem changed_identifier : ¬ Nonempty (HomOver (annotated (some false)) (annotated (some true))) := by
  rintro ⟨f⟩
  have h := annotations_preserved f
  cases h

-- [proof->req~formalcd-examples~1]
theorem missing_annotation : ¬ Nonempty (HomOver (annotated none) (annotated (some true))) := by
  rintro ⟨f⟩
  have h := annotations_preserved f
  cases h

def boolNumber : Bool → Nat | false => 0 | true => 1
def vertexNumber : DPGraph.Examples.Vertex → Nat | .source => 0 | .target => 1 | .isolated => 2

def observations : List Nat :=
  [boolNumber (collapse.toDPHom.toPrefunctor.map DPGraph.Examples.firstArrow),
   boolNumber (collapse.toDPHom.toPrefunctor.map DPGraph.Examples.secondArrow),
   boolNumber ((collapse.comp swap).toDPHom.toPrefunctor.map DPGraph.Examples.secondArrow),
   vertexNumber (restricted.val.obj .isolated),
   boolNumber (restricted.val.map DPGraph.Examples.secondArrow)]

-- [proof->req~formalcd-examples~1]
theorem observations_expected : observations = [0,0,1,2,1] := rfl

end FormalCD.BendMorphismExamples
