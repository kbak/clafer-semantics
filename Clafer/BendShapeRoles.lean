module

public import Clafer.Shape
public import Clafer.BendResolvedSyntax
public import DPGraph.BendPredicateSignature
public import FormalCD.BendStructure

/-! Individual role graphs, SoSyM §5.2/Figure 16, §5.3/Table 4,
§5.5/Figure 18 and §6.2.3/Figure 23. The slot representation retains
exact role identities and every endpoint. Targets remain arbitrary graphs;
no local declaration bank, MCS or semantic model is asserted. -/

@[expose] public section
universe v e p
namespace Clafer.BendShapeRoles
open CategoryTheory DPGraph.BendMorphism

def Enabled : Bool → Type
  | false => Empty
  | true => Unit

inductive ClassSlots (P R : Type) where
  | head
  | source : P → ClassSlots P R
  | target : R → ClassSlots P R
inductive MapSlots (P R : Type) where
  | head : P → MapSlots P R
  | parent : P → MapSlots P R
  | dereference : R → MapSlots P R
  | target : P → R → MapSlots P R

def reference : Kind → Bool
  | .basic => false
  | .referenceSet | .referenceBag => true

abbrev Class (k : Kind) (parent : Bool) := ClassSlots (Enabled parent) (Enabled (reference k))
abbrev Maps (k : Kind) (parent : Bool) := MapSlots (Enabled parent) (Enabled (reference k))

def classRole {P R : Type} : ClassSlots P R → Roles.ClassRole
  | .head => .head | .source _ => .source | .target _ => .target

def mapRole {P R : Type} : MapSlots P R → Roles.MapRole
  | .head _ => .head | .parent _ => .parent | .dereference _ => .dereference | .target _ _ => .target

def slotSource {P R : Type} : MapSlots P R → ClassSlots P R
  | .head p => .source p | .parent _ => .head | .dereference _ => .head | .target p _ => .source p

def slotTarget {P R : Type} : MapSlots P R → ClassSlots P R
  | .head _ => .head | .parent p => .source p | .dereference r => .target r | .target _ r => .target r

-- [proof->req~clafer-individual-shapes~1]
theorem enabled_true {b : Bool} (x : Enabled b) : b = true := by
  cases b with
  | false => exact x.elim
  | true => rfl

def enable (b : Bool) (h : b = true) : Enabled b := by cases h; exact ()

-- [proof->req~clafer-individual-shapes~1]
theorem enabled_unique (b : Bool) (x y : Enabled b) : x = y := by
  cases b with
  | false => exact x.elim
  | true => cases x; cases y; rfl

-- [proof->req~clafer-individual-shapes~1]
theorem class_present (k : Kind) (p : Bool) (c : Class k p) :
    Roles.classPresent k p (classRole c) = true := by
  cases c with
  | head => rfl
  | source x => exact enabled_true x
  | target x => cases k <;> exact enabled_true x

-- [proof->req~clafer-individual-shapes~1]
theorem map_present (k : Kind) (p : Bool) (m : Maps k p) :
    Roles.mapPresent k p (mapRole m) = true := by
  cases m with
  | head x | parent x => exact enabled_true x
  | dereference x => cases k <;> exact enabled_true x
  | target x y =>
    have hp := enabled_true x
    have hr := enabled_true y
    cases k <;> simp_all [Roles.mapPresent,mapRole,reference]

-- [impl->req~clafer-individual-shapes~1]
def classDecode (k : Kind) (p : Bool) (c : Class k p) : Roles.Class k p :=
  ⟨classRole c,class_present k p c⟩

def classEncode (k : Kind) (p : Bool) (c : Roles.Class k p) : Class k p := by
  rcases c with ⟨r,h⟩
  cases r with
  | head => exact .head
  | source => exact .source (enable p h)
  | target => exact .target (enable (reference k) (by cases k <;> exact h))

-- [proof->req~clafer-individual-shapes~1]
def classEquiv (k : Kind) (p : Bool) : Class k p ≃ Roles.Class k p where
  toFun := classDecode k p
  invFun := classEncode k p
  left_inv c := by
    cases c with
    | head => rfl
    | source x => exact congrArg ClassSlots.source (enabled_unique p _ _)
    | target x => exact congrArg ClassSlots.target (enabled_unique (reference k) _ _)
  right_inv c := by rcases c with ⟨r,h⟩; cases r <;> rfl

def mapDecode (k : Kind) (p : Bool) (m : Maps k p) : Roles.Map k p :=
  ⟨mapRole m,map_present k p m⟩

def mapEncode (k : Kind) (p : Bool) (m : Roles.Map k p) : Maps k p := by
  rcases m with ⟨r,h⟩
  cases r with
  | head => exact .head (enable p h)
  | parent => exact .parent (enable p h)
  | dereference => exact .dereference (enable (reference k) (by cases k <;> exact h))
  | target =>
    have pair : p = true ∧ reference k = true := by
      cases k with
      | basic => simp [Roles.mapPresent] at h
      | referenceSet | referenceBag => exact ⟨by simpa [Roles.mapPresent] using h,rfl⟩
    exact .target (enable p pair.1) (enable (reference k) pair.2)

-- [proof->req~clafer-individual-shapes~1]
def mapEquiv (k : Kind) (p : Bool) : Maps k p ≃ Roles.Map k p where
  toFun := mapDecode k p
  invFun := mapEncode k p
  left_inv m := by
    cases m with
    | head x => exact congrArg MapSlots.head (enabled_unique p _ _)
    | parent x => exact congrArg MapSlots.parent (enabled_unique p _ _)
    | dereference x => exact congrArg MapSlots.dereference (enabled_unique (reference k) _ _)
    | target x y => exact congrArg₂ MapSlots.target (enabled_unique p _ _) (enabled_unique (reference k) _ _)
  right_inv m := by rcases m with ⟨r,h⟩; cases r <;> rfl

-- [proof->req~clafer-individual-shapes~1]
theorem source_role {P R : Type} (m : MapSlots P R) :
    classRole (slotSource m) = Roles.source (mapRole m) := by cases m <;> rfl
-- [proof->req~clafer-individual-shapes~1]
theorem target_role {P R : Type} (m : MapSlots P R) :
    classRole (slotTarget m) = Roles.target (mapRole m) := by cases m <;> rfl
-- [proof->req~clafer-individual-shapes~1]
theorem source_exact (k : Kind) (p : Bool) (m : Maps k p) :
    classEquiv k p (slotSource m) = Roles.mapSource (mapEquiv k p m) := Subtype.ext (source_role m)
-- [proof->req~clafer-individual-shapes~1]
theorem target_exact (k : Kind) (p : Bool) (m : Maps k p) :
    classEquiv k p (slotTarget m) = Roles.mapTarget (mapEquiv k p m) := Subtype.ext (target_role m)

-- [impl->req~clafer-individual-shapes~1]
def graph (k : Kind) (p : Bool) : Graph where
  Vertex := Class k p
  Edge := Maps k p
  source := slotSource
  target := slotTarget

/-- Every endpoint-indexed arrow is exactly one total map role. -/
-- [proof->req~clafer-individual-shapes~1]
def ordinaryEdges (k : Kind) (p : Bool) : Roles.Map k p ≃ (Σ a b : Roles.Class k p,a ⟶ b) where
  toFun m := ⟨Roles.mapSource m,Roles.mapTarget m,Roles.arrow m⟩
  invFun e := ⟨e.2.2.val,e.2.2.property.1⟩
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨a,b,⟨r,hp,hs,ht⟩⟩
    have aeq : Roles.mapSource (⟨r,hp⟩ : Roles.Map k p) = a := Subtype.ext hs
    have beq : Roles.mapTarget (⟨r,hp⟩ : Roles.Map k p) = b := Subtype.ext ht
    cases aeq; cases beq; rfl

-- [proof->req~dpgraph-core~1]
-- [proof->req~clafer-individual-shapes~1]
def graphEquiv (k : Kind) (p : Bool) :
    DPGraph.BendPredicateSignature.GraphEquiv (graph k p) (Graph.ofQuiver (Roles.graph k p)) where
  vertex := classEquiv k p
  edge := (mapEquiv k p).trans (ordinaryEdges k p)
  source_eq m := (source_exact k p m).symm
  target_eq m := (target_exact k p m).symm

-- [proof->req~clafer-individual-shapes~1]
theorem no_basic_target (p : Bool) (c : Class .basic p) : classRole c ≠ .target :=
  Roles.no_basic_target p (classEquiv .basic p c)
-- [proof->req~clafer-individual-shapes~1]
theorem no_parent_source (k : Kind) (c : Class k false) : classRole c ≠ .source :=
  Roles.no_parent_source k (classEquiv k false c)
-- [proof->req~clafer-individual-shapes~1]
theorem root_only_head (c : Class .basic false) : c = .head :=
  (classEquiv .basic false).injective (Roles.root_only_head _)
-- [proof->req~clafer-individual-shapes~1]
theorem root_no_maps : IsEmpty (Maps .basic false) :=
  ⟨fun m => (Roles.root_no_maps.false (mapEquiv .basic false m))⟩

-- [impl->req~clafer-individual-shapes~1]
def mode (k : Kind) (r : Roles.MapRole) : FormalCD.MapMode :=
  match k,r with
  | .referenceBag,.target => .bag
  | _,_ => .ordinary
-- [proof->req~clafer-individual-shapes~1]
theorem mode_exact (k : Kind) (r : Roles.MapRole) : mode k r = Roles.mode k r := by
  cases k <;> cases r <;> rfl



def classCount : Bool → Bool → Nat
  | false,false => 1 | false,true => 2 | true,false => 2 | true,true => 3
def mapCount : Bool → Bool → Nat
  | false,false => 0 | false,true => 1 | true,false => 2 | true,true => 4

def classAt : (p r : Bool) → Fin (classCount p r) → ClassSlots (Enabled p) (Enabled r)
  | false,false => Fin.cases .head Fin.elim0
  | false,true => Fin.cases .head (Fin.cases (.target ()) Fin.elim0)
  | true,false => Fin.cases .head (Fin.cases (.source ()) Fin.elim0)
  | true,true => Fin.cases .head (Fin.cases (.source ()) (Fin.cases (.target ()) Fin.elim0))

def classPosition : (p r : Bool) → ClassSlots (Enabled p) (Enabled r) → Fin (classCount p r)
  | p,r,.head => ⟨0,by cases p <;> cases r <;> decide⟩
  | false,_,.source x => x.elim
  | true,r,.source _ => ⟨1,by cases r <;> decide⟩
  | _,false,.target x => x.elim
  | false,true,.target _ => ⟨1,by decide⟩
  | true,true,.target _ => ⟨2,by decide⟩

-- [proof->req~clafer-finite-traversal~1]
def classIndexEquiv (p r : Bool) : ClassSlots (Enabled p) (Enabled r) ≃ Fin (classCount p r) where
  toFun := classPosition p r
  invFun := classAt p r
  left_inv c := by
    cases p <;> cases r <;> cases c
    all_goals first | rfl | (casesm* Enabled _)
  right_inv i := by cases p <;> cases r <;> fin_cases i <;> rfl

def mapAt : (p r : Bool) → Fin (mapCount p r) → MapSlots (Enabled p) (Enabled r)
  | false,false => Fin.elim0
  | false,true => Fin.cases (.dereference ()) Fin.elim0
  | true,false => Fin.cases (.head ()) (Fin.cases (.parent ()) Fin.elim0)
  | true,true => Fin.cases (.head ()) (Fin.cases (.parent ()) (Fin.cases (.dereference ()) (Fin.cases (.target () ()) Fin.elim0)))

def mapPosition : (p r : Bool) → MapSlots (Enabled p) (Enabled r) → Fin (mapCount p r)
  | false,_,.head x => x.elim
  | false,_,.parent x => x.elim
  | false,_,.target x _ => x.elim
  | true,r,.head _ => ⟨0,by cases r <;> decide⟩
  | true,r,.parent _ => ⟨1,by cases r <;> decide⟩
  | _,false,.dereference x => x.elim
  | true,false,.target _ x => x.elim
  | false,true,.dereference _ => ⟨0,by decide⟩
  | true,true,.dereference _ => ⟨2,by decide⟩
  | true,true,.target _ _ => ⟨3,by decide⟩

-- [proof->req~clafer-finite-traversal~1]
def mapIndexEquiv (p r : Bool) : MapSlots (Enabled p) (Enabled r) ≃ Fin (mapCount p r) where
  toFun := mapPosition p r
  invFun := mapAt p r
  left_inv m := by
    cases p <;> cases r <;> cases m
    all_goals first | rfl | (casesm* Enabled _)
  right_inv i := by cases p <;> cases r <;> fin_cases i <;> rfl

/-- The actual zero/next indices preserve the same constructor ordering. -/
-- [proof->req~clafer-finite-traversal~1]
noncomputable def nativeClassIndex (k : Kind) (p : Bool) :
    Class k p ≃ DPGraph.BendPredicateSignature.Index (classCount p (reference k)) :=
  (classIndexEquiv p (reference k)).trans (DPGraph.BendPredicateSignature.indexEquiv _).symm
-- [proof->req~clafer-finite-traversal~1]
noncomputable def nativeMapIndex (k : Kind) (p : Bool) :
    Maps k p ≃ DPGraph.BendPredicateSignature.Index (mapCount p (reference k)) :=
  (mapIndexEquiv p (reference k)).trans (DPGraph.BendPredicateSignature.indexEquiv _).symm

-- [impl->req~clafer-individual-shapes~1]
structure Recipe where
  kind : Kind
  parent : Bool
  name : FormalCD.BendName.Name
  multiplicity : DPGraph.Predicates.Range

abbrev Recipe.decode (s : Recipe) : Clafer.Shape :=
  ⟨s.kind,s.parent,FormalCD.BendName.decode s.name,s.multiplicity⟩
def Recipe.encode (s : Clafer.Shape) : Recipe :=
  ⟨s.kind,s.hasParent,FormalCD.BendName.encode s.name,s.multiplicity⟩
-- [proof->req~clafer-individual-shapes~1]
def Recipe.equivalence : Recipe ≃ Clafer.Shape where
  toFun := Recipe.decode
  invFun := Recipe.encode
  left_inv s := by cases s; simp [Recipe.encode]
  right_inv s := by cases s; simp [Recipe.encode]

def localRecipe (d : BendResolvedSyntax.Located) : Recipe :=
  ⟨BendResolvedSyntax.referenceKind d.declaration.reference,d.parent.isSome,
    d.declaration.name,d.declaration.multiplicity.effective⟩
-- [proof->req~clafer-individual-shapes~1]
theorem local_exact (d : BendResolvedSyntax.Located) :
    (localRecipe d).decode = d.decode.shape := by
  simp [localRecipe,Recipe.decode,BendResolvedSyntax.Located.decode,
    BendResolvedSyntax.Declaration.decode,Located.shape,BendResolvedSyntax.reference_kind]
-- [proof->req~clafer-individual-shapes~1]
theorem local_name (d : BendResolvedSyntax.Located) :
    (localRecipe d).name = d.declaration.name := rfl
-- [proof->req~clafer-individual-shapes~1]
theorem local_bounds (d : BendResolvedSyntax.Located) :
    (localRecipe d).multiplicity = d.declaration.multiplicity.effective := rfl



def toOriginal (k : Kind) (p : Bool) : (graph k p).carrier ⥤q Roles.graph k p :=
  (graphEquiv k p).toMap.toPrefunctor.comp (Graph.toOriginal _)
def fromOriginal (k : Kind) (p : Bool) : Roles.graph k p ⥤q (graph k p).carrier :=
  (Graph.fromOriginal _).comp (graphEquiv k p).fromMap.toPrefunctor

-- [proof->req~clafer-individual-shapes~1]
theorem native_roundtrip (k : Kind) (p : Bool) :
    (toOriginal k p).comp (fromOriginal k p) = Prefunctor.id (graph k p).carrier := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (Graph.toOriginal _),Graph.flattened_roundtrip]
  rw [Prefunctor.id_comp,← Map.to_comp,(graphEquiv k p).left_inverse,Map.to_id]
-- [proof->req~clafer-individual-shapes~1]
theorem original_roundtrip (k : Kind) (p : Bool) :
    (fromOriginal k p).comp (toOriginal k p) = Prefunctor.id (Roles.graph k p) := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (graphEquiv k p).fromMap.toPrefunctor]
  rw [← Map.to_comp,(graphEquiv k p).right_inverse,Map.to_id,Prefunctor.id_comp,Graph.original_roundtrip]

-- [proof->req~clafer-individual-shapes~1]
-- [proof->req~dpgraph-core~1]
def bindingEquiv (k : Kind) (p : Bool) (G : Graph.{v,e}) :
    Map (graph k p) G ≃ (Roles.graph k p ⥤q G.carrier) where
  toFun b := (fromOriginal k p).comp b.toPrefunctor
  invFun b := Map.fromPrefunctor ((toOriginal k p).comp b)
  left_inv b := by
    apply Map.equivalence.injective
    change (Map.fromPrefunctor ((toOriginal k p).comp ((fromOriginal k p).comp b.toPrefunctor))).toPrefunctor = _
    rw [Map.to_from,← Prefunctor.comp_assoc,native_roundtrip,Prefunctor.id_comp]
    rfl
  right_inv b := by
    change (fromOriginal k p).comp (Map.fromPrefunctor ((toOriginal k p).comp b)).toPrefunctor = _
    rw [Map.to_from,← Prefunctor.comp_assoc,original_roundtrip,Prefunctor.id_comp]

-- [proof->req~clafer-individual-shapes~1]
theorem binding_full (k : Kind) (p : Bool) {G : Graph.{v,e}} (b : Map (graph k p) G) :
    (toOriginal k p).comp (bindingEquiv k p G b) = b.toPrefunctor := by
  change (toOriginal k p).comp ((fromOriginal k p).comp b.toPrefunctor) = _
  rw [← Prefunctor.comp_assoc,native_roundtrip,Prefunctor.id_comp]
-- [proof->req~clafer-individual-shapes~1]
theorem binding_vertex (k : Kind) (p : Bool) {G : Graph.{v,e}} (b : Map (graph k p) G) (x : Class k p) :
    (bindingEquiv k p G b).obj (classEquiv k p x) = b.code.vertex x :=
  congrArg (fun f => f.obj x) (binding_full k p b)
-- [proof->req~clafer-individual-shapes~1]
theorem binding_edge (k : Kind) (p : Bool) {G : Graph.{v,e}} (b : Map (graph k p) G) (x : Maps k p) :
    ((bindingEquiv k p G b).map ((toOriginal k p).map
      (⟨x,rfl,rfl⟩ : ((graph k p).source x : (graph k p).carrier) ⟶ (graph k p).target x))).val = b.code.edge x :=
  congrArg (fun f => (f.map (⟨x,rfl,rfl⟩ : ((graph k p).source x : (graph k p).carrier) ⟶ (graph k p).target x)).val)
    (binding_full k p b)

/-- Exactly the edge-action condition of the native fixed metadata description. -/
def Modes {G : Graph.{v,e}} (s : Recipe) (mode : G.Edge → FormalCD.MapMode)
    (b : Code (graph s.kind s.parent) G) : Prop :=
  ∀ e,mode (b.edge e) = Roles.mode s.kind (mapRole e)

structure Realization (s : Recipe) (G : Graph.{v,e}) (mode : G.Edge → FormalCD.MapMode) where
  binding : Map (graph s.kind s.parent) G
  modes : Modes s mode binding.code

/-- The target mode is evaluated on each actual total edge, at both fixed endpoints. -/
def TypedModes {G : Graph.{v,e}} (s : Recipe) (mode : G.Edge → FormalCD.MapMode)
    (b : s.decode.carrier ⥤q G.carrier) : Prop :=
  ∀ {a z} (edge : a ⟶ z),mode (b.map edge).val = Roles.mode s.kind edge.val

-- [proof->req~clafer-individual-shapes~1]
theorem modes_exact {G : Graph.{v,e}} (s : Recipe) (mode : G.Edge → FormalCD.MapMode)
    (b : Map (graph s.kind s.parent) G) :
    Modes s mode b.code ↔ TypedModes s mode (bindingEquiv s.kind s.parent G b) := by
  constructor
  · intro h a z edge
    change mode (b.code.edge ((mapEquiv s.kind s.parent).symm ⟨edge.val,edge.property.1⟩)) = _
    exact (h ((mapEquiv s.kind s.parent).symm ⟨edge.val,edge.property.1⟩)).trans
      (congrArg (Roles.mode s.kind) (congrArg Subtype.val
        ((mapEquiv s.kind s.parent).apply_symm_apply ⟨edge.val,edge.property.1⟩)))
  · intro h edge
    have result := h (Roles.arrow (mapEquiv s.kind s.parent edge))
    change mode (b.code.edge ((mapEquiv s.kind s.parent).symm (mapEquiv s.kind s.parent edge))) = _ at result
    exact (congrArg (fun m => mode (b.code.edge m))
      ((mapEquiv s.kind s.parent).symm_apply_apply edge)).symm.trans result



/-- Flattening an arbitrary target quiver preserves every original arrow. -/
-- [proof->req~clafer-individual-shapes~1]
def quiverBindingEquiv (k : Kind) (p : Bool) (Q : Quiv.{e,v}) :
    Map (graph k p) (Graph.ofQuiver Q) ≃ (Roles.graph k p ⥤q Q) where
  toFun b := (bindingEquiv k p (Graph.ofQuiver Q) b).comp (Graph.toOriginal Q)
  invFun b := (bindingEquiv k p (Graph.ofQuiver Q)).symm (b.comp (Graph.fromOriginal Q))
  left_inv b := by
    apply (bindingEquiv k p (Graph.ofQuiver Q)).injective
    change bindingEquiv k p (Graph.ofQuiver Q) ((bindingEquiv k p (Graph.ofQuiver Q)).symm _) = _
    rw [Equiv.apply_symm_apply,Prefunctor.comp_assoc,Graph.flattened_roundtrip,Prefunctor.comp_id]
  right_inv b := by
    change (bindingEquiv k p (Graph.ofQuiver Q) ((bindingEquiv k p (Graph.ofQuiver Q)).symm _)).comp _ = _
    rw [Equiv.apply_symm_apply,Prefunctor.comp_assoc,Graph.original_roundtrip,Prefunctor.comp_id]

def targetMode {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) :
    (Graph.ofQuiver D.carrier).Edge → FormalCD.MapMode := fun edge => D.mode edge.2.2

-- [proof->req~clafer-individual-shapes~1]
theorem target_mode_exact {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R)
    {a b : (Graph.ofQuiver D.carrier).carrier} (edge : a ⟶ b) :
    D.mode ((Graph.toOriginal D.carrier).map edge) = targetMode D edge.val := by
  rcases edge with ⟨⟨x,y,edge⟩,hs,ht⟩
  cases hs; cases ht; rfl

-- [proof->req~clafer-individual-shapes~1]
theorem raw_modes_exact {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R)
    (s : Recipe) (b : Map (graph s.kind s.parent) (Graph.ofQuiver D.carrier)) :
    Modes s (targetMode D) b.code ↔
      ∀ {a z} (edge : a ⟶ z),D.mode ((quiverBindingEquiv s.kind s.parent D.carrier b).map edge) = Roles.mode s.kind edge.val := by
  rw [modes_exact]
  constructor
  · intro h a z edge
    exact (target_mode_exact D ((bindingEquiv s.kind s.parent (Graph.ofQuiver D.carrier) b).map edge)).trans (h edge)
  · intro h a z edge
    exact (target_mode_exact D ((bindingEquiv s.kind s.parent (Graph.ofQuiver D.carrier) b).map edge)).symm.trans (h edge)

/-- The certified public interface corresponds to an actual ordinary realization,
not just a map description lacking incidence evidence. -/
-- [proof->req~clafer-individual-shapes~1]
def realizationEquiv {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (s : Recipe) :
    Realization s (Graph.ofQuiver D.carrier) (targetMode D) ≃ s.decode.Realization D where
  toFun a := ⟨quiverBindingEquiv s.kind s.parent D.carrier a.binding,(raw_modes_exact D s a.binding).mp a.modes⟩
  invFun a := ⟨(quiverBindingEquiv s.kind s.parent D.carrier).symm a.binding,
    (raw_modes_exact D s _).mpr (by
      rw [Equiv.apply_symm_apply]
      exact a.modes)⟩
  left_inv a := by
    cases a with
    | mk binding modes =>
      simp only [Equiv.symm_apply_apply]
  right_inv a := by
    cases a with
    | mk binding modes =>
      simp only [Equiv.apply_symm_apply]

-- [proof->req~clafer-individual-shapes~1]
theorem realization_exact {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (s : Recipe) :
    Nonempty (Realization s (Graph.ofQuiver D.carrier) (targetMode D)) ↔ Nonempty (s.decode.Realization D) :=
  (realizationEquiv D s).nonempty_congr

/-- Shared slots are inhabited exactly when both shapes have the role. -/
abbrev Shared (sub sup : Recipe) := ClassSlots (Enabled (sub.parent && sup.parent))
  (Enabled (reference sub.kind && reference sup.kind))

theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

def enabledLeft (a b : Bool) (x : Enabled (a && b)) : Enabled a :=
  enable a ((and_true_iff _ _).mp (enabled_true x)).1
def enabledRight (a b : Bool) (x : Enabled (a && b)) : Enabled b :=
  enable b ((and_true_iff _ _).mp (enabled_true x)).2

def sharedSub (sub sup : Recipe) : Shared sub sup → Class sub.kind sub.parent
  | .head => .head
  | .source x => .source (enabledLeft _ _ x)
  | .target x => .target (enabledLeft _ _ x)
def sharedSuper (sub sup : Recipe) : Shared sub sup → Class sup.kind sup.parent
  | .head => .head
  | .source x => .source (enabledRight _ _ x)
  | .target x => .target (enabledRight _ _ x)

theorem sharedSub_role (sub sup : Recipe) (x : Shared sub sup) : classRole (sharedSub sub sup x) = classRole x := by cases x <;> rfl
theorem sharedSuper_role (sub sup : Recipe) (x : Shared sub sup) : classRole (sharedSuper sub sup x) = classRole x := by cases x <;> rfl

def sharedDecode (sub sup : Recipe) (x : Shared sub sup) : Shape.SharedClass sub.decode sup.decode :=
  ⟨classRole x,by
    constructor
    · exact (congrArg (Roles.classPresent sub.kind sub.parent) (sharedSub_role sub sup x)).symm.trans (class_present _ _ (sharedSub sub sup x))
    · exact (congrArg (Roles.classPresent sup.kind sup.parent) (sharedSuper_role sub sup x)).symm.trans (class_present _ _ (sharedSuper sub sup x))⟩

def sharedEncode (sub sup : Recipe) (x : Shape.SharedClass sub.decode sup.decode) : Shared sub sup := by
  rcases x with ⟨r,hs,ht⟩
  cases r with
  | head => exact .head
  | source => exact .source (enable _ ((and_true_iff _ _).mpr ⟨hs,ht⟩))
  | target =>
    have a : reference sub.kind = true := by cases h : sub.kind <;> simp_all [Roles.classPresent,reference]
    have b : reference sup.kind = true := by cases h : sup.kind <;> simp_all [Roles.classPresent,reference]
    exact .target (enable _ ((and_true_iff _ _).mpr ⟨a,b⟩))

-- [proof->req~clafer-individual-shapes~1]
def sharedEquiv (sub sup : Recipe) : Shared sub sup ≃ Shape.SharedClass sub.decode sup.decode where
  toFun := sharedDecode sub sup
  invFun := sharedEncode sub sup
  left_inv x := by
    cases x with
    | head => rfl
    | source x => exact congrArg ClassSlots.source (enabled_unique _ _ _)
    | target x => exact congrArg ClassSlots.target (enabled_unique _ _ _)
  right_inv x := by rcases x with ⟨r,hs,ht⟩; cases r <;> rfl

-- [proof->req~clafer-individual-shapes~1]
theorem shared_subclass (sub sup : Recipe) (x : Shared sub sup) :
    classEquiv sub.kind sub.parent (sharedSub sub sup x) = (sharedEquiv sub sup x).subClass :=
  Subtype.ext (sharedSub_role sub sup x)
-- [proof->req~clafer-individual-shapes~1]
theorem shared_superclass (sub sup : Recipe) (x : Shared sub sup) :
    classEquiv sup.kind sup.parent (sharedSuper sub sup x) = (sharedEquiv sub sup x).superClass :=
  Subtype.ext (sharedSuper_role sub sup x)
-- [proof->req~clafer-individual-shapes~1]
theorem shared_head (sub sup : Recipe) :
    sharedEquiv sub sup .head = Shape.headInclusion sub.decode sup.decode := rfl
-- [proof->req~clafer-finite-traversal~1]
noncomputable def sharedIndexEquiv (sub sup : Recipe) : Shared sub sup ≃
    DPGraph.BendPredicateSignature.Index (classCount (sub.parent && sup.parent) (reference sub.kind && reference sup.kind)) :=
  (classIndexEquiv _ _).trans (DPGraph.BendPredicateSignature.indexEquiv _).symm



/-- The native live fixed-code observations add precisely endpoint and mode
conditions, with no relation on display names or resolved referents. -/
structure InclusionLive {G : Graph.{v,e}} (sub sup : Recipe) (mode : G.Edge → FormalCD.MapMode)
    (first : Code (graph sub.kind sub.parent) G) (second : Code (graph sup.kind sup.parent) G)
    (maps : Shared sub sup → G.Edge) where
  observe : (r : Shared sub sup) → {edge : G.Edge // edge = maps r ∧
    G.source edge = first.vertex (sharedSub sub sup r) ∧
    G.target edge = second.vertex (sharedSuper sub sup r) ∧ mode edge = .inclusion}

structure Inclusions {G : Graph.{v,e}} {mode : G.Edge → FormalCD.MapMode} {sub sup : Recipe}
    (first : Realization sub G mode) (second : Realization sup G mode) where
  maps : Shared sub sup → G.Edge
  source : ∀ r,G.source (maps r) = first.binding.code.vertex (sharedSub sub sup r)
  target : ∀ r,G.target (maps r) = second.binding.code.vertex (sharedSuper sub sup r)
  inclusion : ∀ r,mode (maps r) = .inclusion

-- [proof->req~clafer-individual-shapes~1]
theorem inclusion_live_exact {G : Graph.{v,e}} (sub sup : Recipe) (mode : G.Edge → FormalCD.MapMode)
    (first : Code (graph sub.kind sub.parent) G) (second : Code (graph sup.kind sup.parent) G)
    (maps : Shared sub sup → G.Edge) : Nonempty (InclusionLive sub sup mode first second maps) ↔
      (∀ r,G.source (maps r) = first.vertex (sharedSub sub sup r)) ∧
      (∀ r,G.target (maps r) = second.vertex (sharedSuper sub sup r)) ∧
      (∀ r,mode (maps r) = .inclusion) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨?_,?_,?_⟩
    · intro r; exact (congrArg G.source (h.observe r).property.1).symm.trans (h.observe r).property.2.1
    · intro r; exact (congrArg G.target (h.observe r).property.1).symm.trans (h.observe r).property.2.2.1
    · intro r; exact (congrArg mode (h.observe r).property.1).symm.trans (h.observe r).property.2.2.2
  · rintro ⟨source,target,mode⟩
    exact ⟨⟨fun r => ⟨maps r,rfl,source r,target r,mode r⟩⟩⟩

-- [proof->req~clafer-individual-shapes~1]
theorem realization_vertex {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (s : Recipe)
    (b : Realization s (Graph.ofQuiver D.carrier) (targetMode D)) (x : Class s.kind s.parent) :
    (realizationEquiv D s b).binding.obj (classEquiv s.kind s.parent x) = b.binding.code.vertex x :=
  binding_vertex s.kind s.parent b.binding x

-- [proof->req~clafer-individual-shapes~1]
theorem realization_sub {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (sub sup : Recipe)
    (a : Realization sub (Graph.ofQuiver D.carrier) (targetMode D)) (r : Shared sub sup) :
    (realizationEquiv D sub a).binding.obj (sharedEquiv sub sup r).subClass =
      a.binding.code.vertex (sharedSub sub sup r) :=
  (congrArg (realizationEquiv D sub a).binding.obj (shared_subclass sub sup r)).symm.trans
    (realization_vertex D sub a (sharedSub sub sup r))
-- [proof->req~clafer-individual-shapes~1]
theorem realization_super {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (sub sup : Recipe)
    (b : Realization sup (Graph.ofQuiver D.carrier) (targetMode D)) (r : Shared sub sup) :
    (realizationEquiv D sup b).binding.obj (sharedEquiv sub sup r).superClass =
      b.binding.code.vertex (sharedSuper sub sup r) :=
  (congrArg (realizationEquiv D sup b).binding.obj (shared_superclass sub sup r)).symm.trans
    (realization_vertex D sup b (sharedSuper sub sup r))

namespace Inclusions
variable {R : FormalCD.Registry.{p}} {D : FormalCD.Raw.{p,v,e} R} {sub sup : Recipe}
  {a : Realization sub (Graph.ofQuiver D.carrier) (targetMode D)}
  {b : Realization sup (Graph.ofQuiver D.carrier) (targetMode D)}

def nativeEdge (i : Inclusions a b) (r : Shape.SharedClass sub.decode sup.decode) :
    {edge : (Graph.ofQuiver D.carrier).Edge //
      (Graph.ofQuiver D.carrier).source edge = (realizationEquiv D sub a).binding.obj r.subClass ∧
      (Graph.ofQuiver D.carrier).target edge = (realizationEquiv D sup b).binding.obj r.superClass} :=
  ⟨i.maps ((sharedEquiv sub sup).symm r),
    (i.source _).trans ((realization_sub D sub sup a _).symm.trans
      (congrArg (fun x => (realizationEquiv D sub a).binding.obj x.subClass)
        ((sharedEquiv sub sup).apply_symm_apply r))),
    (i.target _).trans ((realization_super D sub sup b _).symm.trans
      (congrArg (fun x => (realizationEquiv D sup b).binding.obj x.superClass)
        ((sharedEquiv sub sup).apply_symm_apply r)))⟩

def toOrdinary (i : Inclusions a b) : Shape.Inclusions (realizationEquiv D sub a) (realizationEquiv D sup b) where
  map r := (Graph.toOriginal D.carrier).map (i.nativeEdge r)
  inclusion _r := (target_mode_exact D _).trans (i.inclusion _)

def ofOrdinary (i : Shape.Inclusions (realizationEquiv D sub a) (realizationEquiv D sup b)) : Inclusions a b where
  maps r := ⟨(realizationEquiv D sub a).binding.obj (sharedEquiv sub sup r).subClass,
    (realizationEquiv D sup b).binding.obj (sharedEquiv sub sup r).superClass,i.map (sharedEquiv sub sup r)⟩
  source := realization_sub D sub sup a
  target := realization_super D sub sup b
  inclusion _r := i.inclusion _

-- [proof->req~clafer-individual-shapes~1]
theorem exact : Nonempty (Inclusions a b) ↔
    Nonempty (Shape.Inclusions (realizationEquiv D sub a) (realizationEquiv D sup b)) :=
  ⟨fun ⟨i⟩ => ⟨i.toOrdinary⟩,fun ⟨i⟩ => ⟨ofOrdinary i⟩⟩

/-- The exact chosen inclusion edge supplies the existing full declaration. -/
-- [proof->req~clafer-individual-shapes~1]
theorem declared (i : Inclusions a b) (valid : D.WellFormed) (r : Shared sub sup) :
    FormalCD.inclusionFormula (i.toOrdinary.map (sharedEquiv sub sup r)) ∈ D.declarations :=
  i.toOrdinary.declared valid _

/-- Retain the actual total target edge, including its original endpoints. -/
-- [proof->req~clafer-individual-shapes~1]
theorem action (i : Inclusions a b) (r : Shape.SharedClass sub.decode sup.decode) :
    (⟨(realizationEquiv D sub a).binding.obj r.subClass,
       (realizationEquiv D sup b).binding.obj r.superClass,i.toOrdinary.map r⟩ : (Graph.ofQuiver D.carrier).Edge) =
      i.maps ((sharedEquiv sub sup).symm r) :=
  congrArg (fun f => (f.map (i.nativeEdge r)).val) (Graph.flattened_roundtrip D.carrier)

end Inclusions

/-- The absent-super branch has no family; a present super includes its full
certified realization and every shared-role inclusion. -/
def Optional {G : Graph.{v,e}} {mode : G.Edge → FormalCD.MapMode} {sub : Recipe}
    (a : Realization sub G mode) : Option Recipe → Type (max v e)
  | none => PUnit
  | some sup => Σ b : Realization sup G mode,Inclusions a b

-- [proof->req~clafer-individual-shapes~1]
theorem optional_exact {R : FormalCD.Registry.{p}} (D : FormalCD.Raw.{p,v,e} R) (sub : Recipe)
    (a : Realization sub (Graph.ofQuiver D.carrier) (targetMode D)) (sup : Option Recipe) :
    Nonempty (Optional a sup) ↔ Nonempty (Shape.OptionalInclusions (realizationEquiv D sub a) (sup.map Recipe.decode)) := by
  cases sup with
  | none => exact ⟨fun _ => ⟨⟨⟩⟩,fun _ => ⟨⟨⟩⟩⟩
  | some sup =>
    constructor
    · rintro ⟨b,i⟩
      exact ⟨⟨realizationEquiv D sup b,i.toOrdinary⟩⟩
    · rintro ⟨b,i⟩
      let native := (realizationEquiv D sup).symm b
      have incl : Shape.Inclusions (realizationEquiv D sub a) (realizationEquiv D sup native) := by
        simpa only [native,Equiv.apply_symm_apply] using i
      exact ⟨⟨native,Inclusions.ofOrdinary incl⟩⟩



-- [proof->req~clafer-finite-traversal~1]
theorem class_count (k : Kind) (parent : Bool) :
    Fintype.card (Roles.Class k parent) = classCount parent (reference k) :=
  (Fintype.card_congr ((classEquiv k parent).symm.trans (classIndexEquiv parent (reference k)))).trans (Fintype.card_fin _)
-- [proof->req~clafer-finite-traversal~1]
theorem map_count (k : Kind) (parent : Bool) :
    Fintype.card (Roles.Map k parent) = mapCount parent (reference k) :=
  (Fintype.card_congr ((mapEquiv k parent).symm.trans (mapIndexEquiv parent (reference k)))).trans (Fintype.card_fin _)
-- [proof->req~clafer-individual-shapes~1]
theorem parentless_maps (k : Kind) (m : Maps k false) : mapRole m = .dereference :=
  Roles.no_parent_maps k (mapEquiv k false m)
-- [proof->req~clafer-individual-shapes~1]
theorem impossible_head_source (k : Kind) (parent : Bool) (m : Maps k parent)
    (arrow : mapRole m = .head) (source : slotSource m = .head) : False := by
  have h := (source_role m).symm.trans (congrArg classRole source)
  rw [arrow] at h
  cases h

def needsReferenceKey : Kind → Bool → Bool
  | .basic,_ | .referenceBag,_ => false
  | .referenceSet,parent => parent
-- [proof->req~clafer-individual-shapes~1]
theorem reference_key_exact (k : Kind) (parent : Bool) :
    needsReferenceKey k parent = Roles.needsReferenceKey k parent := by cases k <;> cases parent <;> rfl

/-- This is the same default obligation for a supported extension vocabulary;
its full embedded formula and actual selected arrow are retained. -/
-- [proof->req~clafer-individual-shapes~1]
theorem declared_extended {Vocab : FormalCD.Vocabulary} {R : FormalCD.Registry.{p}}
    (D : FormalCD.RawOver Vocab R) (valid : D.WellFormed)
    {a b : D.carrier} (edge : a ⟶ b) (inclusion : D.mode edge = .inclusion) :
    Vocab.embed (FormalCD.inclusionFormula edge) ∈ D.declarations :=
  valid.inclusion_decl edge inclusion

end Clafer.BendShapeRoles
