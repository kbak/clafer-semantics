module
public import Clafer.MCS.Laws
public import Clafer.BendShapeRoles
public import DPGraph.BendFiniteCount

/-! SoSyM §6.2.3/Figure 23 and Tables 5–7. Arbitrary resolved owner/class
carriers, exact occurrence identities and role-vertex cojoining. The original
MCS interfaces use Type; no finiteness, rank bound or reference acyclicity is
introduced. Labels, formula disciplines, compilation and gluing are separate. -/
@[expose] public section
namespace Clafer.BendMCSFamilies
open CategoryTheory DPGraph DPGraph.BendMorphism BendShapeRoles
open FormalCD DPGraph.BendPredicateSignature

abbrev Reference (C : Type) := MCS.ReferenceTo C
-- [impl->req~clafer-compile-group-data~1]
structure Row (C : Type) where
  parent : Option C
  reference : Reference C
  super : Option C
  origin : Origin
  isAbstract : Bool
  name : BendName.Name
  multiplicity : Predicates.Range
  group : GroupMultiplicity
-- [impl->req~clafer-mcs-disciplines~1]
structure Code (C : Type) where
  root : C
  rows : C → Row C
namespace Code
variable {C : Type}
def decode (f : Code C) : MCS.Family C where
  root := f.root
  parent c := (f.rows c).parent
  reference c := (f.rows c).reference
  super c := (f.rows c).super
  origin c := (f.rows c).origin
  isAbstract c := (f.rows c).isAbstract
  name c := BendName.decode (f.rows c).name
  multiplicity c := (f.rows c).multiplicity
  group c := (f.rows c).group
def encode (f : MCS.Family C) : Code C :=
  ⟨f.root,fun c => ⟨f.parent c,f.reference c,f.super c,f.origin c,f.isAbstract c,
    BendName.encode (f.name c),f.multiplicity c,f.group c⟩⟩
-- [proof->req~clafer-compile-group-data~1]
theorem decode_encode (f : MCS.Family C) : decode (encode f) = f := by
  cases f
  simp [decode,encode,BendName.decode_encode]
-- [proof->req~clafer-compile-group-data~1]
theorem encode_decode (f : Code C) : encode (decode f) = f := by
  cases f with
  | mk root rows =>
    apply congrArg (Code.mk root)
    funext c
    simp [decode,BendName.encode_decode]
-- [proof->req~clafer-mcs-disciplines~1]
def equivalence : Code C ≃ MCS.Family C := ⟨decode,encode,encode_decode,decode_encode⟩

def Live (f : Code C) := ∀ c,{row : Row C // row = f.rows c}
-- [proof->req~clafer-mcs-disciplines~1]
def live (f : Code C) : f.Live := fun c => ⟨f.rows c,rfl⟩
def recipe (f : Code C) (c : C) : Recipe :=
  ⟨(f.rows c).reference.kind,(f.rows c).parent.isSome,(f.rows c).name,(f.rows c).multiplicity⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem recipe_exact (f : Code C) (c : C) : (f.recipe c).decode = f.decode.shape c := rfl
end Code

structure Ranked {C : Type} (next : C → Option C) where
  rank : C → Nat
  live : ∀ c,{n : Nat // n = rank c}
  decreasing : ∀ c p,next c = some p → rank p < rank c
-- [proof->req~clafer-mcs-disciplines~1]
theorem ranked_exact {C : Type} (next : C → Option C) : Nonempty (Ranked next) ↔
    ∃ rank : C → Nat,∀ c p,next c = some p → rank p < rank c := by
  constructor
  · rintro ⟨r⟩;exact ⟨r.rank,r.decreasing⟩
  · rintro ⟨rank,h⟩;exact ⟨⟨rank,fun c => ⟨rank c,rfl⟩,h⟩⟩

structure RootShape {C : Type} (f : Code C) where
  parent : (f.rows f.root).parent = none
  reference : (f.rows f.root).reference = .basic
  super : (f.rows f.root).super = none
  isAbstract : (f.rows f.root).isAbstract = false
structure PrimitiveShape {C : Type} (f : Code C) (c : C) where
  parent : (f.rows c).parent = some f.root
  reference : (f.rows c).reference = .basic
  super : (f.rows c).super = none
-- [impl->req~clafer-mcs-disciplines~1]
structure WellFormed {C : Type} (f : Code C) where
  root_origin : ∀ c,((f.rows c).origin = .syntheticRoot → c = f.root) ∧ (c = f.root → (f.rows c).origin = .syntheticRoot)
  root_shape : RootShape f
  primitive_shape : ∀ c d,(f.rows c).origin = .primitive d → PrimitiveShape f c
  unique_primitive : ∀ c c' d,(f.rows c).origin = .primitive d → (f.rows c').origin = .primitive d → c = c'
  parentless_abstract : ∀ c,(f.rows c).parent = none → c ≠ f.root → (f.rows c).isAbstract = true
  nested_abstract : ∀ c p,(f.rows c).parent = some p → (f.rows c).isAbstract = true → (f.rows p).isAbstract = true
  inheritance_kind : ∀ c s,(f.rows c).super = some s → (f.rows c).reference.kind.CanExtend (f.rows s).reference.kind
  inheritance_parent : ∀ c s,(f.rows c).super = some s → (f.rows s).parent ≠ none → (f.rows c).parent = (f.rows s).parent
  parent_rank : Ranked (fun c => (f.rows c).parent)
  super_rank : Ranked (fun c => (f.rows c).super)
  valid_bounds : ∀ c,ValidRange (f.rows c).multiplicity
-- [proof->req~clafer-mcs-disciplines~1]
theorem wellFormed_exact {C : Type} (f : Code C) : Nonempty (WellFormed f) ↔ f.decode.WellFormed := by
  constructor
  · rintro ⟨h⟩
    exact ⟨fun c => ⟨(h.root_origin c).1,(h.root_origin c).2⟩,
      ⟨h.root_shape.parent,h.root_shape.reference,h.root_shape.super,h.root_shape.isAbstract⟩,
      fun c d hc => ⟨(h.primitive_shape c d hc).parent,(h.primitive_shape c d hc).reference,(h.primitive_shape c d hc).super⟩,
      h.unique_primitive,h.parentless_abstract,h.nested_abstract,h.inheritance_kind,h.inheritance_parent,
      ⟨h.parent_rank.rank,h.parent_rank.decreasing⟩,⟨h.super_rank.rank,h.super_rank.decreasing⟩,h.valid_bounds⟩
  · intro h
    obtain ⟨pr⟩ := (ranked_exact _).mpr h.parent_rank
    obtain ⟨sr⟩ := (ranked_exact _).mpr h.super_rank
    exact ⟨⟨fun c => ⟨(h.root_origin c).mp,(h.root_origin c).mpr⟩,
      ⟨h.root_shape.1,h.root_shape.2.1,h.root_shape.2.2.1,h.root_shape.2.2.2⟩,
      fun c d hc => ⟨(h.primitive_shape c d hc).1,(h.primitive_shape c d hc).2.1,(h.primitive_shape c d hc).2.2⟩,
      h.unique_primitive,h.parentless_abstract,h.nested_abstract,h.inheritance_kind,h.inheritance_parent,pr,sr,h.valid_bounds⟩⟩

structure ClassBox {C : Type} (f : Code C) (c : C) where
  slot : Class (f.recipe c).kind (f.recipe c).parent
structure MapBox {C : Type} (f : Code C) (c : C) where
  slot : Maps (f.recipe c).kind (f.recipe c).parent

def classBoxEquiv {C : Type} (f : Code C) (c : C) : ClassBox f c ≃ (f.decode.shape c).carrier :=
  (Equiv.mk ClassBox.slot ClassBox.mk (by rintro ⟨s⟩;rfl) (by intro s;rfl)).trans (classEquiv _ _)
def mapBoxEquiv {C : Type} (f : Code C) (c : C) : MapBox f c ≃ Clafer.Roles.Map (f.decode.shape c).kind (f.decode.shape c).hasParent :=
  (Equiv.mk MapBox.slot MapBox.mk (by rintro ⟨s⟩;rfl) (by intro s;rfl)).trans (mapEquiv _ _)

inductive SharedSlot (P Q R S : Type) where
  | head
  | source (left : P) (right : Q)
  | target (left : R) (right : S)
abbrev Shared {C : Type} (f : Code C) (c s : C) :=
  SharedSlot (Enabled (f.recipe c).parent) (Enabled (f.recipe s).parent)
    (Enabled (reference (f.recipe c).kind)) (Enabled (reference (f.recipe s).kind))

def sharedRole {P Q R S : Type} : SharedSlot P Q R S → Clafer.Roles.ClassRole
  | .head => .head | .source _ _ => .source | .target _ _ => .target

def sharedSub {C : Type} {f : Code C} {c s : C} : Shared f c s → ClassBox f c
  | .head => ⟨.head⟩ | .source left _ => ⟨.source left⟩ | .target left _ => ⟨.target left⟩
def sharedSuper {C : Type} {f : Code C} {c s : C} : Shared f c s → ClassBox f s
  | .head => ⟨.head⟩ | .source _ right => ⟨.source right⟩ | .target _ right => ⟨.target right⟩

def sharedDecode {C : Type} {f : Code C} {c s : C} (r : Shared f c s) : Shape.SharedClass (f.decode.shape c) (f.decode.shape s) :=
  by
    refine ⟨sharedRole r,?_⟩
    cases r with
    | head => exact ⟨rfl,rfl⟩
    | source l r => exact ⟨enabled_true l,enabled_true r⟩
    | target l r => exact ⟨class_present _ _ (.target l),class_present _ _ (.target r)⟩
def targetEnabled (k : Kind) (p : Bool) (h : Clafer.Roles.classPresent k p .target = true) : Enabled (reference k) :=
  enable _ (by cases k <;> exact h)
def sharedEncode {C : Type} {f : Code C} {c s : C} (r : Shape.SharedClass (f.decode.shape c) (f.decode.shape s)) : Shared f c s := by
  rcases r with ⟨role,hc,hs⟩
  cases role with
  | head => exact .head
  | source => exact .source (enable _ hc) (enable _ hs)
  | target =>
    exact .target (targetEnabled _ _ hc) (targetEnabled _ _ hs)
-- [proof->req~clafer-mcs-disciplines~1]
def sharedEquiv {C : Type} (f : Code C) (c s : C) : Shared f c s ≃ Shape.SharedClass (f.decode.shape c) (f.decode.shape s) where
  toFun := sharedDecode
  invFun := sharedEncode
  left_inv r := by
    cases r with
    | head => rfl
    | source l r => simp only [sharedDecode,sharedEncode,sharedRole];congr <;> exact enabled_unique _ _ _
    | target l r => simp only [sharedDecode,sharedEncode,sharedRole];congr <;> exact enabled_unique _ _ _
  right_inv r := by rcases r with ⟨r,hc,hs⟩;cases r <;> rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem shared_sub_exact {C : Type} (f : Code C) (c s : C) (r : Shared f c s) :
    classBoxEquiv f c (sharedSub r) = (sharedEquiv f c s r).subClass := by cases r <;> rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem shared_super_exact {C : Type} (f : Code C) (c s : C) (r : Shared f c s) :
    classBoxEquiv f s (sharedSuper r) = (sharedEquiv f c s r).superClass := by cases r <;> rfl



def Selected {C : Type} (f : Code C) (c : C) : Option C → Type
  | none => Empty
  | some s => Shared f c s
structure SelectedBox {C : Type} (f : Code C) (c : C) where
  slot : Selected f c (f.rows c).super

/-- The selected target is computed from the fixed row. Ordinary equality
certificates encode no additional occurrence identity. -/
-- [proof->req~clafer-mcs-disciplines~1]
def selectedEquiv {C : Type} (f : Code C) (c : C) (selected : Option C) :
    Selected f c selected ≃ (Σ s,{_r : Shape.SharedClass (f.decode.shape c) (f.decode.shape s) // selected = some s}) := by
  cases selected with
  | none =>
    refine { toFun := fun x => x.elim, invFun := ?_, left_inv := fun x => x.elim, right_inv := ?_ }
    · rintro ⟨s,r,h⟩;cases h
    · rintro ⟨s,r,h⟩;cases h
  | some s =>
    refine ⟨(fun r => ⟨s,sharedEquiv f c s r,rfl⟩),?_,?_,?_⟩
    · rintro ⟨t,r,h⟩
      have eq : s = t := Option.some.inj h
      cases eq
      exact (sharedEquiv f c s).symm r
    · intro r
      exact (sharedEquiv f c s).symm_apply_apply r
    · rintro ⟨t,r,h⟩
      have eq : s = t := Option.some.inj h
      cases eq
      exact congrArg (fun r => (⟨s,r,rfl⟩ : Σ t,{_r : Shape.SharedClass (f.decode.shape c) (f.decode.shape t) // some s = some t}))
        ((sharedEquiv f c s).apply_symm_apply r)

def atEquiv {C : Type} (f : Code C) (c : C) : SelectedBox f c ≃
    (Σ s,{_r : Shape.SharedClass (f.decode.shape c) (f.decode.shape s) // (f.rows c).super = some s}) :=
  (Equiv.mk SelectedBox.slot SelectedBox.mk (by rintro ⟨r⟩;rfl) (by intro r;rfl)).trans (selectedEquiv f c _)
-- [proof->req~clafer-mcs-metamodel~1]
def inclusionEquiv {C : Type} (f : Code C) : (Σ c,SelectedBox f c) ≃ f.decode.InclusionSlot :=
  Equiv.sigmaCongrRight (atEquiv f)
-- [proof->req~clafer-mcs-disciplines~1]
theorem inclusion_owner {C : Type} (f : Code C) (i : Σ c,SelectedBox f c) : (inclusionEquiv f i).1 = i.1 := rfl

-- [impl->req~clafer-mcs-metamodel~1]
inductive MapId {C : Type} (f : Code C) where
  | ordinary (owner : C) (slot : MapBox f owner)
  | inclusion (owner : C) (slot : SelectedBox f owner)

def mapDecode {C : Type} {f : Code C} : MapId f → f.decode.MapId
  | .ordinary c m => .ordinary c (mapBoxEquiv f c m)
  | .inclusion c i => .inclusion (inclusionEquiv f ⟨c,i⟩)
def mapEncode {C : Type} {f : Code C} : f.decode.MapId → MapId f
  | .ordinary c m => .ordinary c ((mapBoxEquiv f c).symm m)
  | .inclusion i => let r := (inclusionEquiv f).symm i; .inclusion r.1 r.2
-- [proof->req~clafer-mcs-metamodel~1]
def mapIdentityEquiv {C : Type} (f : Code C) : MapId f ≃ f.decode.MapId where
  toFun := mapDecode
  invFun := mapEncode
  left_inv m := by
    cases m with
    | ordinary c m => exact congrArg (MapId.ordinary c) ((mapBoxEquiv f c).symm_apply_apply m)
    | inclusion c i => exact congrArg (fun r : Σ c,SelectedBox f c => MapId.inclusion r.1 r.2) ((inclusionEquiv f).symm_apply_apply ⟨c,i⟩)
  right_inv m := by
    cases m with
    | ordinary c m => exact congrArg (MCS.Family.MapId.ordinary c) ((mapBoxEquiv f c).apply_symm_apply m)
    | inclusion i => exact congrArg MCS.Family.MapId.inclusion ((inclusionEquiv f).apply_symm_apply i)

def owner {C : Type} {f : Code C} : MapId f → C
  | .ordinary c _ => c | .inclusion c _ => c
def mode {C : Type} {f : Code C} : MapId f → MapMode
  | .ordinary c m => Clafer.Roles.mode (f.recipe c).kind (mapRole m.slot)
  | .inclusion _ _ => .inclusion
-- [proof->req~clafer-mcs-metamodel~1]
theorem owner_exact {C : Type} (f : Code C) (m : MapId f) : (mapIdentityEquiv f m).owner = owner m := by cases m <;> rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem mode_exact {C : Type} (f : Code C) (m : MapId f) : (mapIdentityEquiv f m).mode = mode m := by cases m <;> rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem owner_unique {C : Type} {f : Code C} {m n : MapId f} (h : m = n) : owner m = owner n := congrArg owner h
-- [proof->req~clafer-mcs-metamodel~1]
theorem ordinary_inclusion_distinct {C : Type} {f : Code C} (c s : C) (m : MapBox f c) (i : SelectedBox f s) :
    MapId.ordinary c m ≠ MapId.inclusion s i := by intro h;cases h
-- [proof->req~clafer-mcs-disciplines~1]
theorem no_super_no_inclusion {C : Type} (f : Code C) (c : C) (h : (f.rows c).super = none) : IsEmpty (SelectedBox f c) := by
  constructor
  rintro ⟨i⟩
  rw [h] at i
  exact i.elim
-- [proof->req~clafer-mcs-disciplines~1]
theorem super_has_head {C : Type} (f : Code C) (c s : C) (h : (f.rows c).super = some s) :
    ∃ i : SelectedBox f c,(atEquiv f c i).1 = s ∧ (atEquiv f c i).2.val.val = .head := by
  let r : Σ t,{_r : Shape.SharedClass (f.decode.shape c) (f.decode.shape t) // (f.rows c).super = some t} :=
    ⟨s,Shape.headInclusion _ _,h⟩
  refine ⟨(atEquiv f c).symm r,?_,?_⟩ <;> rw [Equiv.apply_symm_apply]
  rfl



-- [impl->req~clafer-mcs-disciplines~1]
structure Roles {C : Type} (f : Code C) (V : Type) where
  vertex : (c : C) → ClassBox f c → V
namespace Roles
variable {C V : Type} {f : Code C}
def decode (r : Roles f V) : MCS.Roles C V f.decode :=
  ⟨fun c v => r.vertex c ((classBoxEquiv f c).symm v)⟩
def encode (r : MCS.Roles C V f.decode) : Roles f V :=
  ⟨fun c v => r.vertex c (classBoxEquiv f c v)⟩
-- [proof->req~clafer-mcs-disciplines~1]
def equivalence : Roles f V ≃ MCS.Roles C V f.decode where
  toFun := decode
  invFun := encode
  left_inv r := by cases r with | mk vertex => apply congrArg Roles.mk;funext c v;exact congrArg (vertex c) ((classBoxEquiv f c).symm_apply_apply v)
  right_inv r := by cases r with | mk vertex => apply congrArg MCS.Roles.mk;funext c v;exact congrArg (vertex c) ((classBoxEquiv f c).apply_symm_apply v)

def Live (r : Roles f V) := ∀ c slot,{value : V // value = r.vertex c slot}
-- [proof->req~clafer-mcs-disciplines~1]
def live (r : Roles f V) : r.Live := fun c slot => ⟨r.vertex c slot,rfl⟩

def sourceSelected (r : Roles f V) (c : C) : (selected : Option C) → Selected f c selected → V
  | none,empty => empty.elim
  | some _,slot => r.vertex c (sharedSub slot)
def targetSelected (r : Roles f V) (c : C) : (selected : Option C) → Selected f c selected → V
  | none,empty => empty.elim
  | some s,slot => r.vertex s (sharedSuper slot)

def source (r : Roles f V) : MapId f → V
  | .ordinary c m => r.vertex c ⟨slotSource m.slot⟩
  | .inclusion c i => r.sourceSelected c (f.rows c).super i.slot
def target (r : Roles f V) : MapId f → V
  | .ordinary c m => r.vertex c ⟨slotTarget m.slot⟩
  | .inclusion c i => r.targetSelected c (f.rows c).super i.slot

-- [proof->req~clafer-mcs-disciplines~1]
theorem source_selected_exact (r : Roles f V) (c : C) (o : Option C) (slot : Selected f c o) :
    r.sourceSelected c o slot = r.decode.vertex c (selectedEquiv f c o slot).2.val.subClass := by
  cases o with
  | none => exact slot.elim
  | some s =>
    apply congrArg (r.vertex c)
    apply (classBoxEquiv f c).injective
    rw [Equiv.apply_symm_apply]
    exact shared_sub_exact f c s slot
-- [proof->req~clafer-mcs-disciplines~1]
theorem target_selected_exact (r : Roles f V) (c : C) (o : Option C) (slot : Selected f c o) :
    r.targetSelected c o slot = r.decode.vertex (selectedEquiv f c o slot).1 (selectedEquiv f c o slot).2.val.superClass := by
  cases o with
  | none => exact slot.elim
  | some s =>
    change r.vertex s (sharedSuper slot) = r.vertex s ((classBoxEquiv f s).symm (sharedEquiv f c s slot).superClass)
    apply congrArg (r.vertex s)
    apply (classBoxEquiv f s).injective
    rw [Equiv.apply_symm_apply]
    exact shared_super_exact f c s slot
-- [proof->req~clafer-mcs-disciplines~1]
theorem source_exact (r : Roles f V) (m : MapId f) : r.source m = r.decode.source (mapIdentityEquiv f m) := by
  cases m with
  | ordinary c m =>
    apply congrArg (r.vertex c)
    apply (classBoxEquiv f c).injective
    rw [Equiv.apply_symm_apply]
    exact BendShapeRoles.source_exact _ _ m.slot
  | inclusion c i => exact r.source_selected_exact c _ i.slot
-- [proof->req~clafer-mcs-disciplines~1]
theorem target_exact (r : Roles f V) (m : MapId f) : r.target m = r.decode.target (mapIdentityEquiv f m) := by
  cases m with
  | ordinary c m =>
    apply congrArg (r.vertex c)
    apply (classBoxEquiv f c).injective
    rw [Equiv.apply_symm_apply]
    exact BendShapeRoles.target_exact _ _ m.slot
  | inclusion c i => exact r.target_selected_exact c _ i.slot

def graph (r : Roles f V) : Graph := ⟨V,MapId f,r.source,r.target⟩
def Endpoints (r : Roles f V) :=
  (∀ m,{value : V // value = r.source m}) × (∀ m,{value : V // value = r.target m})
-- [proof->req~clafer-mcs-disciplines~1]
def endpoints (r : Roles f V) : r.Endpoints := ⟨fun m => ⟨r.source m,rfl⟩,fun m => ⟨r.target m,rfl⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem live_resources_available (r : Roles f V) : Nonempty (f.Live × r.Live × f.Live × r.Live) :=
  ⟨f.live,r.live,f.live,r.live⟩

-- [proof->req~clafer-mcs-disciplines~1]
def graphEquiv (r : Roles f V) : GraphEquiv r.graph (Graph.ofQuiver r.decode.graph) where
  vertex := Equiv.refl _
  edge :=
    { toFun m := ⟨r.decode.source (mapIdentityEquiv f m),r.decode.target (mapIdentityEquiv f m),mapIdentityEquiv f m,rfl,rfl⟩
      invFun e := (mapIdentityEquiv f).symm e.2.2.val
      left_inv m := (mapIdentityEquiv f).symm_apply_apply m
      right_inv e := by
        rcases e with ⟨a,b,m,hs,ht⟩
        cases hs;cases ht
        exact congrArg (fun n : f.decode.MapId =>
          (⟨r.decode.source n,r.decode.target n,n,rfl,rfl⟩ : Σ a b : r.decode.graph,a ⟶ b))
          ((mapIdentityEquiv f).apply_symm_apply m) }
  source_eq m := (r.source_exact m).symm
  target_eq m := (r.target_exact m).symm

def toOriginal (r : Roles f V) : r.graph.carrier ⥤q r.decode.graph where
  obj v := v
  map m := ⟨mapIdentityEquiv f m.val,
    (r.source_exact m.val).symm.trans m.property.1,
    (r.target_exact m.val).symm.trans m.property.2⟩

-- [proof->req~clafer-mcs-disciplines~1]
theorem arrow_identity (r : Roles f V) (a b : MapId f) (same : a = b) : r.source a = r.source b ∧ r.target a = r.target b :=
  ⟨congrArg r.source same,congrArg r.target same⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem arrowData_exact (r : Roles f V) (a b : FormalCD.Metamodel.ArrowData r.graph.carrier) :
    a.2.2.val = b.2.2.val ↔ a = b := by
  constructor
  · rcases a with ⟨av,bv,m,hs,ht⟩
    rcases b with ⟨a',b',n,hs',ht'⟩
    intro h
    change m = n at h
    cases h;cases hs;cases ht;cases hs';cases ht';rfl
  · exact congrArg (fun x : FormalCD.Metamodel.ArrowData r.graph.carrier => x.2.2.val)

end Roles

def localGraph {C : Type} (f : Code C) (c : C) : Graph :=
  ⟨ClassBox f c,MapBox f c,fun m => ⟨slotSource m.slot⟩,fun m => ⟨slotTarget m.slot⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
def localEquiv {C : Type} (f : Code C) (c : C) : GraphEquiv (localGraph f c) (BendShapeRoles.graph (f.recipe c).kind (f.recipe c).parent) where
  vertex := ⟨ClassBox.slot,ClassBox.mk,(by rintro ⟨s⟩;rfl),(by intro s;rfl)⟩
  edge := ⟨MapBox.slot,MapBox.mk,(by rintro ⟨s⟩;rfl),(by intro s;rfl)⟩
  source_eq _ := rfl
  target_eq _ := rfl

def localTo {C : Type} (f : Code C) (c : C) : (localGraph f c).carrier ⥤q (f.decode.shape c).carrier where
  obj := classBoxEquiv f c
  map e := ⟨mapRole e.val.slot,map_present _ _ e.val.slot,
    (congrArg Subtype.val (BendShapeRoles.source_exact _ _ e.val.slot)).symm.trans
      (congrArg (fun v : ClassBox f c => classRole v.slot) e.property.1),
    (congrArg Subtype.val (BendShapeRoles.target_exact _ _ e.val.slot)).symm.trans
      (congrArg (fun v : ClassBox f c => classRole v.slot) e.property.2)⟩

def binding {C V : Type} {f : Code C} (r : Roles f V) (c : C) : Map (localGraph f c) r.graph where
  code := ⟨r.vertex c,MapId.ordinary c⟩
  valid := ⟨fun _ => rfl,fun _ => rfl⟩

theorem cast_arrow_val {C V : Type} {f : Code C} (r : Roles f V)
    {a b a2 b2 : r.decode.graph} (m : a ⟶ b) (ha : a = a2) (hb : b = b2) :
    (Quiver.homOfEq m ha hb).val = m.val := by cases ha;cases hb;rfl

-- [proof->req~clafer-mcs-disciplines~1]
theorem binding_exact {C V : Type} {f : Code C} (r : Roles f V) (c : C) :
    (binding r c).toPrefunctor.comp r.toOriginal = (localTo f c).comp (r.decode.binding c) := by
  apply Prefunctor.ext' (by
    intro slot
    exact congrArg (r.vertex c) ((classBoxEquiv f c).symm_apply_apply slot).symm)
  rintro a b ⟨m,hs,ht⟩
  cases hs;cases ht
  apply Subtype.ext
  rw [cast_arrow_val]
  change MCS.Family.MapId.ordinary c (mapBoxEquiv f c m) =
    MCS.Family.MapId.ordinary c _
  rfl

namespace Roles
variable {C V : Type} {f : Code C}
def head (r : Roles f V) (c : C) : V := r.vertex c ⟨.head⟩
-- [impl->req~clafer-mcs-disciplines~1]
structure Cojoining (r : Roles f V) where
  head_injective : Function.Injective r.head
  head_surjective : ∀ v,{c : C // v = r.head c}
  parent : ∀ c p,(f.rows c).parent = some p → ∀ slot : ClassBox f c,
    classRole slot.slot = .source → r.vertex c slot = r.head p
  target : ∀ c t,(f.rows c).reference.target = some t → ∀ slot : ClassBox f c,
    classRole slot.slot = .target → r.vertex c slot = r.head t

-- [proof->req~clafer-mcs-disciplines~1]
theorem head_exact (r : Roles f V) (c : C) : r.head c = r.decode.head c := rfl

theorem vertex_exact (r : Roles f V) (c : C) (v : ClassBox f c) :
    r.vertex c v = r.decode.vertex c (classBoxEquiv f c v) :=
  congrArg (r.vertex c) ((classBoxEquiv f c).symm_apply_apply v).symm

theorem class_inverse_tag (f : Code C) (c : C) (v : (f.decode.shape c).carrier) :
    classRole ((classBoxEquiv f c).symm v).slot = v.val :=
  congrArg Subtype.val ((classBoxEquiv f c).apply_symm_apply v)

-- [proof->req~clafer-mcs-disciplines~1]
theorem cojoining_exact (r : Roles f V) : Nonempty r.Cojoining ↔ r.decode.Cojoining := by
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨h.head_injective,?_⟩,?_,?_⟩
    · intro v;exact ⟨(h.head_surjective v).val,(h.head_surjective v).property.symm⟩
    · intro c p hp
      exact h.parent c p hp ((classBoxEquiv f c).symm _) (class_inverse_tag f c _)
    · intro c t ht hk
      exact h.target c t ht ((classBoxEquiv f c).symm _) (class_inverse_tag f c _)
  · intro h
    classical
    refine ⟨⟨h.head_bijective.1,fun v => ⟨Classical.choose (h.head_bijective.2 v),(Classical.choose_spec (h.head_bijective.2 v)).symm⟩,?_,?_⟩⟩
    · intro c p hp slot hs
      rw [vertex_exact]
      have same : classBoxEquiv f c slot = Shape.sourceClass (f.decode.shape c) (by simp [MCS.Family.shape,Code.decode,hp]) := Subtype.ext hs
      rw [same]
      exact h.parent c p hp
    · intro c t ht slot hs
      have present := (classBoxEquiv f c slot).property
      change Clafer.Roles.classPresent _ _ (classRole slot.slot) at present
      rw [hs] at present
      have hk : (f.decode.shape c).kind ≠ .basic := by
        intro hb
        rw [hb] at present
        cases present
      rw [vertex_exact]
      have same : classBoxEquiv f c slot = Shape.targetClass (f.decode.shape c) hk := Subtype.ext hs
      rw [same]
      exact h.target c t ht hk
end Roles

-- [impl->req~clafer-mcs-disciplines~1]
def canonical {C : Type} (f : Code C) : Roles f C where
  vertex c slot := match slot.slot with
    | .head => c
    | .source _ => (f.rows c).parent.getD c
    | .target _ => (f.rows c).reference.target.getD c

-- [proof->req~clafer-mcs-disciplines~1]
theorem canonical_decode {C : Type} (f : Code C) : (canonical f).decode = f.decode.canonicalRoles := by
  apply congrArg MCS.Roles.mk
  funext c slot
  have tag := Roles.class_inverse_tag f c slot
  generalize he : (classBoxEquiv f c).symm slot = box at *
  rcases box with ⟨box⟩
  cases box <;> change _ = (match slot.val with | .head => c | .source => (f.rows c).parent.getD c | .target => (f.rows c).reference.target.getD c)
  all_goals rw [← tag];rfl

-- [proof->req~clafer-mcs-disciplines~1]
theorem canonical_cojoining {C : Type} (f : Code C) : Nonempty (canonical f).Cojoining := by
  rw [Roles.cojoining_exact,canonical_decode]
  exact f.decode.canonical_cojoining
-- [proof->req~clafer-mcs-disciplines~1]
theorem canonical_resources {C : Type} (f : Code C) : Nonempty (f.Live × f.Live × f.Live × f.Live) :=
  ⟨f.live,f.live,f.live,f.live⟩

-- [proof->req~clafer-mcs-disciplines~1]
theorem root_no_maps {C : Type} (f : Code C) (h : WellFormed f) : IsEmpty (MapBox f f.root) := by
  exact ⟨fun m => (MCS.root_no_maps ((wellFormed_exact f).mp ⟨h⟩)).false (mapBoxEquiv f f.root m)⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem root_has_head {C : Type} (f : Code C) : Nonempty (ClassBox f f.root) := ⟨⟨.head⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem primitive_no_target {C : Type} (f : Code C) (h : WellFormed f) (c : C) (d : PrimitiveDomain)
    (hd : (f.rows c).origin = .primitive d) (slot : ClassBox f c) : classRole slot.slot ≠ .target :=
  MCS.primitive_no_target ((wellFormed_exact f).mp ⟨h⟩) hd (classBoxEquiv f c slot)
-- [proof->req~clafer-mcs-disciplines~1]
theorem primitive_cojoins_root {C V : Type} (f : Code C) (r : Roles f V) (h : WellFormed f)
    (hc : r.Cojoining) (c : C) (d : PrimitiveDomain) (hd : (f.rows c).origin = .primitive d)
    (slot : ClassBox f c) (hs : classRole slot.slot = .source) : r.vertex c slot = r.head f.root :=
  hc.parent c f.root (h.primitive_shape c d hd).parent slot hs
-- [proof->req~clafer-mcs-disciplines~1]
theorem no_self_parent {C : Type} (f : Code C) (h : WellFormed f) (c : C) : (f.rows c).parent ≠ some c :=
  ((wellFormed_exact f).mp ⟨h⟩).no_self_parent c
-- [proof->req~clafer-mcs-disciplines~1]
theorem no_self_super {C : Type} (f : Code C) (h : WellFormed f) (c : C) : (f.rows c).super ≠ some c :=
  ((wellFormed_exact f).mp ⟨h⟩).no_self_super c

-- [proof->req~clafer-mcs-disciplines~1]
theorem missing_super_source {C : Type} (f : Code C) (i : Σ c,SelectedBox f c)
    (h : (f.rows (inclusionEquiv f i).2.1).parent = none) :
    (inclusionEquiv f i).2.2.val.val ≠ .source := MCS.missing_super_source _ h
-- [proof->req~clafer-mcs-disciplines~1]
theorem missing_sub_source {C : Type} (f : Code C) (i : Σ c,SelectedBox f c)
    (h : (f.rows i.1).parent = none) :
    (inclusionEquiv f i).2.2.val.val ≠ .source := MCS.missing_sub_source _ h
-- [proof->req~clafer-mcs-disciplines~1]
theorem missing_super_target {C : Type} (f : Code C) (i : Σ c,SelectedBox f c)
    (h : (f.rows (inclusionEquiv f i).2.1).reference = .basic) :
    (inclusionEquiv f i).2.2.val.val ≠ .target := MCS.missing_super_target _ h
-- [proof->req~clafer-mcs-disciplines~1]
theorem missing_sub_target {C : Type} (f : Code C) (i : Σ c,SelectedBox f c)
    (h : (f.rows i.1).reference = .basic) :
    (inclusionEquiv f i).2.2.val.val ≠ .target := MCS.missing_sub_target _ h

/-- Native Strict carries the already verified structural natural-order witness.
Replacing its proof representation by Nat.lt imposes no rank bound. -/
structure Strict (a b : Nat) where
  proof : DPGraph.BendFiniteCount.LE (a+1) b
-- [proof->req~clafer-mcs-disciplines~1]
theorem strict_exact (a b : Nat) : Nonempty (Strict a b) ↔ a < b := by
  constructor
  · rintro ⟨h⟩;exact (DPGraph.BendFiniteCount.le_exact (a+1) b).mp ⟨h.proof⟩
  · intro h;obtain ⟨p⟩ := (DPGraph.BendFiniteCount.le_exact (a+1) b).mpr h;exact ⟨⟨p⟩⟩
structure RankResources {C : Type} (next : C → Option C) (rank : C → Nat) where
  live : ∀ c,{n : Nat // n = rank c}
  decrease : ∀ c p,next c = some p → Strict (rank p) (rank c)
-- [proof->req~clafer-mcs-disciplines~1]
theorem rank_resources_exact {C : Type} (next : C → Option C) (rank : C → Nat) :
    Nonempty (RankResources next rank) ↔ ∀ c p,next c = some p → rank p < rank c := by
  constructor
  · rintro ⟨r⟩ c p h;exact (strict_exact _ _).mp ⟨r.decrease c p h⟩
  · intro h
    classical
    exact ⟨⟨fun c => ⟨rank c,rfl⟩,fun c p e => Classical.choice ((strict_exact _ _).mpr (h c p e))⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem native_ranked_exact {C : Type} (next : C → Option C) :
    Nonempty (Σ rank : C → Nat,RankResources next rank) ↔ Nonempty (Ranked next) := by
  rw [ranked_exact]
  constructor
  · rintro ⟨rank,h⟩;exact ⟨rank,(rank_resources_exact _ _).mp ⟨h⟩⟩
  · rintro ⟨rank,h⟩;obtain ⟨r⟩ := (rank_resources_exact _ _).mpr h;exact ⟨rank,r⟩

/-- The native primitive consequence returns the actual source slot. -/
-- [proof->req~clafer-mcs-disciplines~1]
theorem primitive_source_witness {C V : Type} (f : Code C) (r : Roles f V) (h : WellFormed f)
    (hc : r.Cojoining) (c : C) (d : PrimitiveDomain) (hd : (f.rows c).origin = .primitive d) :
    ∃ slot : ClassBox f c,classRole slot.slot = .source ∧ r.vertex c slot = r.head f.root := by
  let slot : ClassBox f c := ⟨.source (enable _ (by simp [Code.recipe,(h.primitive_shape c d hd).parent]))⟩
  exact ⟨slot,rfl,primitive_cojoins_root f r h hc c d hd slot rfl⟩

end Clafer.BendMCSFamilies
