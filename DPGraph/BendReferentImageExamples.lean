module

public import DPGraph.Gluing
public import DPGraph.BendReferentImage

/-!
# Used-referent and exact-image witnesses

Independent ordinary `Gluing`/`Interpretation` fixtures for SoSyM Appendix 2
Definitions 6–10, §6.2.5 and B.5. Equal referents identify occurrences, parallel
referents survive, and the infinite vertex carrier retains isolated vertices.
The bank repeats declarations and merges different original bindings. An extra
obligation demonstrates why whole-model reflection requires exact images.
-/

@[expose] public section
namespace DPGraph.BendReferentImageExamples
open CategoryTheory

abbrev Vertex := Bool × Nat
abbrev Arrow := Bool × Bool

def vertexRef (v : Vertex) : Nat := v.2
def arrowRef (e : Arrow) : Bool := e.2
def ends (e : Arrow) : Vertex × Vertex := ((e.1,0),(e.1,1))

theorem incidence : Gluing.Incidence ends vertexRef arrowRef :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

noncomputable abbrev graph := Gluing.graph ends vertexRef arrowRef
noncomputable abbrev label := Gluing.label ends vertexRef arrowRef incidence

-- [proof->req~dpgraph-referent-image~1]
theorem noninjective_vertices (n : Nat) : label.obj (false,n) = label.obj (true,n) := rfl

-- [proof->req~dpgraph-referent-image~1]
theorem shared_arrow : Gluing.identify arrowRef (false,true) = Gluing.identify arrowRef (true,true) := rfl

-- [proof->req~dpgraph-referent-image~1]
theorem distinct_parallel : Gluing.identify arrowRef (false,false) ≠ Gluing.identify arrowRef (true,true) := by
  intro h
  have : false = true := congrArg Subtype.val h
  cases this

-- [proof->req~dpgraph-referent-image~1]
theorem all_vertices_used (n : Nat) : ∃ v : Vertex, (label.obj v).val = n := ⟨(false,n),rfl⟩

-- [proof->req~dpgraph-referent-image~1]
theorem all_arrows_used (b : Bool) : ∃ e : Arrow, (Gluing.identify arrowRef e).val = b := ⟨(false,b),rfl⟩

-- [proof->req~dpgraph-referent-image~1]
theorem arrow_endpoints (e : Arrow) :
    (Gluing.source ends vertexRef arrowRef (Gluing.identify arrowRef e)).val = 0 ∧
    (Gluing.target ends vertexRef arrowRef (Gluing.identify arrowRef e)).val = 1 := by
  rw [Gluing.source_identify incidence,Gluing.target_identify incidence]
  exact ⟨rfl,rfl⟩

-- [proof->req~dpgraph-referent-image~1]
theorem isolated_five : ∀ e : Gluing.Used arrowRef,
    (Gluing.source ends vertexRef arrowRef e).val ≠ 5 ∧
    (Gluing.target ends vertexRef arrowRef e).val ≠ 5 := by
  intro e
  change 0 ≠ 5 ∧ 1 ≠ 5
  decide

def badEnds (e : Arrow) : Vertex × Vertex := ((e.1,0),(e.1,if e.1 then 1 else 0))

-- [proof->req~dpgraph-referent-image~1]
theorem inconsistent_rejected : ¬ Gluing.Incidence badEnds vertexRef arrowRef := by
  intro h
  have bad := h.target (false,false) (true,false) rfl
  exact Nat.zero_ne_one bad

/-- Full isolated-vertex arity; its single point cannot be discarded. -/
def arity : Quiv := @Quiv.of Unit ⟨fun _ _ => Empty⟩
def signature : Signature := ⟨Unit,fun _ => arity⟩

def binding (copy : Bool) : arity ⥤q Gluing.origin ends where
  obj _ := (copy,0)
  map e := Empty.elim e

def formula (i : Vertex) : Formula signature (Gluing.origin ends) := ⟨(),binding i.1⟩
def source : DPGraph signature := ⟨Gluing.origin ends,Set.range formula⟩
noncomputable def target : DPGraph signature := Gluing.diagram ends vertexRef arrowRef incidence formula

-- [proof->req~dpgraph-declaration-image~1]
theorem repeated (copy : Bool) (m n : Nat) : formula (copy,m) = formula (copy,n) := rfl

-- [proof->req~dpgraph-declaration-image~1]
theorem distinct_original : formula (false,0) ≠ formula (true,0) := by
  intro h
  have : (false,0) = (true,0) := congrArg (fun φ => φ.binding.obj ()) h
  have : false = true := congrArg Prod.fst this
  cases this

-- [proof->req~dpgraph-declaration-image~1]
theorem translated_collision (m n : Nat) :
    (formula (false,m)).translate label = (formula (true,n)).translate label := by
  change (⟨(),(binding false).comp label⟩ : Formula signature graph) = ⟨(),(binding true).comp label⟩
  apply congrArg (fun b : arity ⥤q graph => (⟨(),b⟩ : Formula signature graph))
  apply Prefunctor.ext (F := (binding false).comp label) (G := (binding true).comp label) (fun _ => rfl)
  intro x y e
  exact Empty.elim e

noncomputable def interpretation : Interpretation signature graph where
  meaning _ := {b | (b.obj ()).val = 0}

-- [proof->req~dpgraph-declaration-image~1]
theorem source_model : interpretation.IsModel source (label.comp (Prefunctor.id graph)) := by
  rintro _ ⟨i,rfl⟩
  rfl

-- [proof->req~dpgraph-declaration-image~1]
theorem target_model : interpretation.IsModel target (Prefunctor.id graph) :=
  (interpretation.isModel_range_translate formula label (Prefunctor.id graph)).mpr source_model

-- [proof->req~dpgraph-declaration-image~1]
theorem exact_image_model_iff (m : graph ⥤q graph) :
    interpretation.IsModel target m ↔ interpretation.IsModel source (label.comp m) :=
  interpretation.isModel_range_translate formula label m

noncomputable def labelHom : Hom source target :=
  Gluing.labelHom ends vertexRef arrowRef incidence formula

-- [proof->req~dpgraph-declaration-image~1]
theorem restricted_model : interpretation.IsModel source (labelHom.toPrefunctor.comp (Prefunctor.id graph)) :=
  interpretation.isModel_reduct labelHom _ target_model

noncomputable def extraBinding : arity ⥤q graph where
  obj _ := Gluing.identify vertexRef (false,1)
  map e := Empty.elim e

noncomputable def extraFormula : Formula signature graph := ⟨(),extraBinding⟩
noncomputable def enlarged : DPGraph signature := ⟨graph,target.declarations ∪ {extraFormula}⟩

-- [proof->req~dpgraph-declaration-image~1]
noncomputable def preservingExtra : Hom source enlarged where
  toPrefunctor := label
  preserves h := Or.inl (labelHom.preserves h)

-- [proof->req~dpgraph-declaration-image~1]
theorem extra_rejected : ¬ interpretation.IsModel enlarged (Prefunctor.id graph) := by
  intro h
  have bad := h extraFormula (Or.inr rfl)
  exact Nat.one_ne_zero bad

/-- The fixed image is not merely an arbitrary declaration-preserving target. -/
-- [proof->req~dpgraph-declaration-image~1]
theorem preservation_not_reflection :
    interpretation.IsModel source (preservingExtra.toPrefunctor.comp (Prefunctor.id graph)) ∧
      ¬ interpretation.IsModel enlarged (Prefunctor.id graph) :=
  ⟨source_model,extra_rejected⟩

/-- Executable ordinary referent projection, independent of the native candidate. -/
def observeVertex (v : Vertex) : Nat := (Gluing.identify vertexRef v).val
def observeArrow (e : Arrow) : Nat := if (Gluing.identify arrowRef e).val then 1 else 0
def observeModel (n : Nat) : Nat := n

noncomputable def reflectedModel : interpretation.Model target := ⟨Prefunctor.id graph,target_model⟩

-- [proof->req~dpgraph-declaration-image~1]
theorem observed_model_action (n : Nat) :
    (reflectedModel.val.obj (Gluing.identify vertexRef (false,n))).val = observeModel n := rfl

-- [impl->req~dpgraph-referent-image~1]
-- [impl->req~dpgraph-declaration-image~1]
def observations : List Nat :=
  [observeVertex (true,5),observeArrow (false,false),observeArrow (false,true),observeArrow (true,true),
    vertexRef (ends (false,true)).1,vertexRef (ends (false,true)).2,observeVertex (false,5),observeModel 5]

-- [proof->req~dpgraph-referent-image~1]
-- [proof->req~dpgraph-declaration-image~1]
theorem observations_exact : observations = [5,0,1,1,0,1,5,5] := rfl

end DPGraph.BendReferentImageExamples
