module

public import DPGraph.BendAmbientGraph

/-! Fixed original semantic heads, SoSyM B.1 Definitions 1–2 and B.4.
Support realizations may repeat witnesses; the designated head and all endpoint
actions are fixed data. Equality is literal span equality, not an arbitrary
head isomorphism or normalization of a preexisting raw key-image descriptor. -/

@[expose] public section

universe u v w h i e v' e'
namespace DPGraph.BendSemanticViews
open DPGraph

/-- Native Span.Head is a one-field Box interface; the designated carrier
compared by Same and used by decode remains this original Head. -/
-- [impl->req~span-representation~1]
structure View (U : Type u) where
  Head : Type w
  endpoints : Head → U × U

def View.decode {U : Type u} (v : View.{u,w} U) : Span.{u,u,w} U U :=
  ⟨v.Head,fun x => (v.endpoints x).1,fun x => (v.endpoints x).2⟩
def ofSpan {U : Type u} (q : Span.{u,u,w} U U) : View.{u,w} U :=
  ⟨q.Link,fun x => (q.source x,q.target x)⟩

-- [impl->req~span-representation~1]
def View.Same {U : Type u} (v z : View.{u,w} U) : Prop :=
  ∃ eq : v.Head = z.Head, ∀ x, v.endpoints x = z.endpoints (eq ▸ x)

theorem View.same_eq {U : Type u} (v z : View.{u,w} U) : v.Same z ↔ v = z := by
  rcases v with ⟨H,f⟩
  rcases z with ⟨K,g⟩
  constructor
  · rintro ⟨same,points⟩
    dsimp only at same
    subst K
    have : f = g := funext points
    cases this
    rfl
  · intro same
    cases same
    exact ⟨rfl,fun _ => rfl⟩

theorem of_decode {U : Type u} (v : View.{u,w} U) : ofSpan v.decode = v := by
  cases v
  rfl

theorem decode_of {U : Type u} (q : Span.{u,u,w} U U) : (ofSpan q).decode = q := by
  cases q
  rfl

-- [proof->req~span-representation~1]
theorem View.same_exact {U : Type u} (v z : View.{u,w} U) : v.Same z ↔ v.decode = z.decode := by
  rw [v.same_eq z]
  constructor
  · exact congrArg View.decode
  · intro h
    simpa only [of_decode] using congrArg ofSpan h

/-- Exact fixed endpoint subsets; the designated original link carrier remains
unchanged. No quotient, equality decision or link relabeling is introduced. -/
def View.Admitted {U : Type u} (v : View.{u,w} U) (A B : Set U) : Prop :=
  ∀ x, (v.endpoints x).1 ∈ A ∧ (v.endpoints x).2 ∈ B

def View.typed {U : Type u} (v : View.{u,w} U) {A B : Set U} (h : v.Admitted A B) : Span.{u,u,w} A B :=
  ⟨v.Head,fun x => ⟨(v.endpoints x).1,(h x).1⟩,fun x => ⟨(v.endpoints x).2,(h x).2⟩⟩

def ofTyped {U : Type u} {A B : Set U} (q : Span.{u,u,w} A B) : View.{u,w} U :=
  ⟨q.Link,fun x => ((q.source x).val,(q.target x).val)⟩

theorem ofTyped_admitted {U : Type u} {A B : Set U} (q : Span.{u,u,w} A B) : (ofTyped q).Admitted A B :=
  fun x => ⟨(q.source x).property,(q.target x).property⟩

theorem typed_ofTyped {U : Type u} {A B : Set U} (q : Span.{u,u,w} A B) :
    (ofTyped q).typed (ofTyped_admitted q) = q := by cases q; rfl

theorem ofTyped_typed {U : Type u} (v : View.{u,w} U) {A B : Set U} (h : v.Admitted A B) :
    ofTyped (v.typed h) = v := by cases v; rfl

-- [proof->req~setmap-semantic-graph~1]
def equivalence {U : Type u} (A B : Set U) : {v : View.{u,w} U // v.Admitted A B} ≃ Span.{u,u,w} A B where
  toFun v := v.val.typed v.property
  invFun q := ⟨ofTyped q,ofTyped_admitted q⟩
  left_inv v := Subtype.ext (ofTyped_typed v.val v.property)
  right_inv := typed_ofTyped


namespace Realization
open BendSupport
variable {U : Type u} {q : Span.{u,u,h} U U} {I : Type i}

/-- The map to the designated identities is fixed data. These fields certify
coverage, exact identity and actual endpoints without choosing another head. -/
-- [impl->req~span-representation~1]
structure Valid (p : Presentation q I) (view : View.{u,w} U) (assign : q.Link → view.Head) : Prop where
  onto : Function.Surjective assign
  identity : ∀ x y, assign x = assign y ↔ p.key x = p.key y
  source : ∀ x, (view.endpoints (assign x)).1 = q.source x
  target : ∀ x, (view.endpoints (assign x)).2 = q.target x

variable (p : Presentation q I) (view : View.{u,w} U) (assign : q.Link → view.Head)

/-- The induced map sends each original key-image link to its designated
identity. Its actual action is specified below, not just its existence. -/
noncomputable def toIso (valid : Valid p view assign) : Span.Iso p.toSpan view.decode where
  equiv := Equiv.ofBijective (fun x => assign (p.representative x)) (by
    constructor
    · intro x y eq
      apply Subtype.ext
      exact (p.key_representative x).symm.trans
        (((valid.identity _ _).mp eq).trans (p.key_representative y))
    · intro y
      obtain ⟨x,hx⟩ := valid.onto y
      refine ⟨p.present x,?_⟩
      exact ((valid.identity _ _).mpr (p.key_representative (p.present x))).trans hx)
  source_eq x := valid.source (p.representative x)
  target_eq x := valid.target (p.representative x)

-- [proof->req~span-representation~1]
theorem actual_identity (valid : Valid p view assign) (x : q.Link) :
    (toIso p view assign valid).equiv (p.present x) = assign x :=
  (valid.identity _ _).mpr (p.key_representative (p.present x))

noncomputable def assignOfIso (e : Span.Iso p.toSpan view.decode) : q.Link → view.Head :=
  fun x => e.equiv (p.present x)

-- [proof->req~span-representation~1]
theorem ofIso_valid (e : Span.Iso p.toSpan view.decode) : Valid p view (assignOfIso p view e) where
  onto y := by
    obtain ⟨x,hx⟩ := p.present_surjective (e.equiv.symm y)
    exact ⟨x,(congrArg e.equiv hx).trans (e.equiv.apply_symm_apply y)⟩
  identity x y := (e.equiv.injective.eq_iff).trans (p.present_eq_iff x y)
  source x := (e.source_eq (p.present x)).trans (p.source_present x)
  target x := (e.target_eq (p.present x)).trans (p.target_present x)

/-- Existence is precisely a realization of the fixed designated span. This
is not an equality or normalization claim about the old raw key-image span. -/
-- [proof->req~span-representation~1]
theorem exists_exact : (∃ assign, Valid p view assign) ↔ Nonempty (Span.Iso p.toSpan view.decode) :=
  ⟨fun ⟨assign,valid⟩ => ⟨toIso p view assign valid⟩,
   fun ⟨e⟩ => ⟨assignOfIso p view e,ofIso_valid p view e⟩⟩

-- [proof->req~setmap-semantic-graph~1]
theorem admitted (valid : Valid p view assign) {A B : Set U}
    (source : ∀ x, q.source x ∈ A) (target : ∀ x, q.target x ∈ B) : view.Admitted A B := by
  intro l
  obtain ⟨x,rfl⟩ := valid.onto l
  exact ⟨(valid.source x).symm ▸ source x,(valid.target x).symm ▸ target x⟩

/-- Explicit live observations and independently consumed direction laws for the
same fixed assignment. Their existence adds no premise to Valid. -/
structure Live (p : Presentation q I) (view : View.{u,w} U) (assign : q.Link → view.Head) where
  live : ∀ x, {l // l = assign x}
  cover : ∀ l, {x // assign x = l}
  forward : ∀ x y, p.key x = p.key y → assign x = assign y
  backward : ∀ x y, assign x = assign y → p.key x = p.key y
  endpoints : ∀ x, (q.source x,q.target x) = view.endpoints (assign x)

-- [proof->req~span-representation~1]
theorem live_exact : Nonempty (Live p view assign) ↔ Valid p view assign := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun l => ⟨(h.cover l).val,(h.cover l).property⟩,
      fun x y => ⟨h.backward x y,h.forward x y⟩,?_,?_⟩
    · intro x; exact (congrArg Prod.fst (h.endpoints x)).symm
    · intro x; exact (congrArg Prod.snd (h.endpoints x)).symm
  · intro h
    refine ⟨⟨fun x => ⟨assign x,rfl⟩,fun l => ⟨Classical.choose (h.onto l),Classical.choose_spec (h.onto l)⟩,
      fun x y => (h.identity x y).mpr,fun x y => (h.identity x y).mp,?_⟩⟩
    intro x; exact Prod.ext (h.source x).symm (h.target x).symm
end Realization


/-- Forgetting only endpoint-membership certificates is injective once the
endpoint subsets are fixed. The designated head itself is never quotiented. -/
-- [proof->req~span-representation~1]
theorem ambient_injective {U : Type u} {A B : Set U} :
    Function.Injective (@BendAmbientGraph.Arrow.ambient.{u,w} U A B) := by
  intro q r same
  have view_same : ofTyped q = ofTyped r := congrArg ofSpan same
  have records : (⟨ofTyped q,ofTyped_admitted q⟩ : {v : View U // v.Admitted A B}) =
      ⟨ofTyped r,ofTyped_admitted r⟩ := Subtype.ext view_same
  have result := congrArg (fun v : {v : View U // v.Admitted A B} => v.val.typed v.property) records
  simpa only [typed_ofTyped] using result

theorem ambient_cast {U : Type u} {A B C D : Set U} (hs : A = C) (ht : B = D)
    (q : Span.{u,u,max u w} A B) :
    BendAmbientGraph.Arrow.ambient
      (Eq.recOn (motive := fun (B' : Set U) _ => Span C B') ht
        (Eq.recOn (motive := fun (A' : Set U) _ => Span A' B) hs q)) = BendAmbientGraph.Arrow.ambient q := by
  cases hs; cases ht; rfl

abbrev TotalArrow (U : Type u) := Σ A B : Set U, Span.{u,u,max u w} A B

def totalView {U : Type u} (e : TotalArrow.{u,w} U) :
    Set U × Set U × View.{u,max u w} U :=
  (e.1,e.2.1,ofTyped e.2.2)

-- [proof->req~setmap-semantic-graph~1]
theorem totalView_injective {U : Type u} : Function.Injective (@totalView.{u,w} U) := by
  rintro ⟨A,B,q⟩ ⟨C,D,r⟩ same
  have hs : A = C := congrArg Prod.fst same
  have ht : B = D := congrArg (fun e => e.2.1) same
  subst C; subst D
  have hv : ofTyped q = ofTyped r := congrArg (fun e => e.2.2) same
  have records : (⟨ofTyped q,ofTyped_admitted q⟩ : {v : View U // v.Admitted A B}) =
      ⟨ofTyped r,ofTyped_admitted r⟩ := Subtype.ext hv
  have hq := congrArg (fun v : {v : View U // v.Admitted A B} => v.val.typed v.property) records
  have eq : q = r := by simpa only [typed_ofTyped] using hq
  cases eq
  rfl

-- [impl->req~setmap-semantic-graph~1]
structure Arrow (U : Type u) where
  raw : BendAmbientGraph.Arrow.{u,w} U
  span : View.{u,max u w} U
  realize : raw.Head → BendAmbientGraph.Box span.Head

namespace Arrow
open BendAmbientGraph
variable {U : Type u}

def rawSpan (a : Arrow.{u,w} U) : Span.{u,u,max u w} U U :=
  ⟨a.raw.Head,fun x => a.raw.source.embed (a.raw.sourceMap x.value),
    fun x => a.raw.target.embed (a.raw.targetMap x.value)⟩

def presentation (a : Arrow.{u,w} U) (h : a.raw.Valid) :
    BendSupport.Presentation a.rawSpan a.raw.Key :=
  ⟨a.raw.key,fun x y same => congrArg a.raw.source.embed (h.source_respects x y same),
    fun x y same => congrArg a.raw.target.embed (h.target_respects x y same)⟩

-- [impl->req~span-representation~1]
structure Valid (a : Arrow.{u,w} U) : Prop where
  raw : a.raw.Valid
  realization : Realization.Valid (a.presentation raw) a.span (fun x => (a.realize x).value)

-- [proof->req~setmap-semantic-graph~1]
theorem admitted (a : Arrow.{u,w} U) (valid : a.Valid) :
    a.span.Admitted a.raw.source.extent a.raw.target.extent :=
  Realization.admitted _ _ _ valid.realization
    (fun x => ⟨a.raw.sourceMap x.value,rfl⟩) (fun x => ⟨a.raw.targetMap x.value,rfl⟩)

def decode (a : Arrow.{u,w} U) (valid : a.Valid) := a.span.typed (a.admitted valid)

-- [proof->req~span-representation~1]
theorem ambient_decode (a : Arrow.{u,w} U) (valid : a.Valid) :
    BendAmbientGraph.Arrow.ambient (a.decode valid) = a.span.decode := rfl

-- [impl->req~setmap-semantic-graph~1]
def Same (a b : Arrow.{u,w} U) : Prop :=
  a.raw.source.extent = b.raw.source.extent ∧
  a.raw.target.extent = b.raw.target.extent ∧ a.span.Same b.span

-- [proof->req~span-representation~1]
theorem boxed_keys (a : Arrow.{u,w} U) (valid : a.Valid) (x y : a.raw.Head) :
    a.realize x = a.realize y ↔ a.raw.key x = a.raw.key y := by
  constructor
  · intro h; exact (valid.realization.identity x y).mp (congrArg Box.value h)
  · intro h
    have values := (valid.realization.identity x y).mpr h
    cases hx : a.realize x with | mk vx =>
      cases hy : a.realize y with | mk vy =>
        have value_eq : vx = vy := by simpa only [hx,hy] using values
        exact congrArg Box.mk value_eq

-- [proof->req~span-representation~1]
theorem observed_endpoints (a : Arrow.{u,w} U) (valid : a.Valid)
    (l : a.span.Head) (x : a.raw.Head) (observed : a.realize x = Box.mk l) :
    (a.rawSpan.source x,a.rawSpan.target x) = a.span.endpoints l := by
  have h : (a.rawSpan.source x,a.rawSpan.target x) = a.span.endpoints (a.realize x).value :=
    Prod.ext (valid.realization.source x).symm (valid.realization.target x).symm
  have value : (a.realize x).value = l := congrArg Box.value observed
  exact h.trans (congrArg a.span.endpoints value)

/-- Every original bounded span has a fixed view using its very same link
carrier. The support realization has exactly its original identity action. -/
-- [impl->req~span-representation~1]
def ofSpan {A B : Set U} (q : Span.{u,u,max u w} A B) : Arrow.{u,w} U :=
  ⟨BendAmbientGraph.Arrow.ofSpan q,ofTyped q,fun h => ⟨h.value⟩⟩

-- [proof->req~setmap-semantic-graph~1]
theorem ofSpan_valid {A B : Set U} (q : Span.{u,u,max u w} A B) : (ofSpan q).Valid := by
  refine ⟨BendAmbientGraph.Arrow.ofSpan_valid q,?_⟩
  constructor
  · intro h; exact ⟨⟨h⟩,rfl⟩
  · intro x y; exact ⟨fun eq => congrArg Box.mk eq,fun eq => congrArg Box.value eq⟩
  · intro x; rfl
  · intro x; rfl

-- [proof->req~span-representation~1]
theorem ofSpan_identity {A B : Set U} (q : Span.{u,u,max u w} A B) (h : q.Link) :
    ((ofSpan q).realize ⟨h⟩).value = h := rfl

-- [proof->req~span-representation~1]
theorem ofSpan_decode {A B : Set U} (q : Span.{u,u,max u w} A B) :
    (ofSpan q).span.decode = BendAmbientGraph.Arrow.ambient q := rfl

def total (a : Arrow.{u,w} U) (valid : a.Valid) : TotalArrow.{u,w} U :=
  ⟨a.raw.source.extent,a.raw.target.extent,a.decode valid⟩

-- [proof->req~span-representation~1]
theorem same_exact (a b : Arrow.{u,w} U) (ha : a.Valid) (hb : b.Valid) :
    a.Same b ↔ a.total ha = b.total hb := by
  constructor
  · rintro ⟨sources,targets,spans⟩
    apply totalView_injective
    exact Prod.ext sources (Prod.ext targets ((a.span.same_eq b.span).mp spans))
  · intro same
    have parts := congrArg totalView same
    exact ⟨congrArg Prod.fst parts,congrArg (fun e => e.2.1) parts,
      (a.span.same_eq b.span).mpr (congrArg (fun e => e.2.2) parts)⟩

/-- The native Original constructor works over arbitrary admitted endpoint
presentations, with the input span's original link carrier as the fixed head. -/
-- [impl->req~span-representation~1]
def original (source target : Vertex U) (q : Span.{u,u,max u w} source.Carrier target.Carrier) : Arrow.{u,w} U where
  raw := ⟨source,target,q.Link,q.Link,q.source,q.target,id⟩
  span := ⟨q.Link,fun x => (source.embed (q.source x),target.embed (q.target x))⟩
  realize x := ⟨x.value⟩

-- [proof->req~span-representation~1]
theorem original_valid (source target : Vertex U) (q : Span.{u,u,max u w} source.Carrier target.Carrier)
    (hs : source.Valid) (ht : target.Valid) : (original source target q).Valid := by
  refine ⟨⟨hs,ht,?_,?_⟩,?_⟩
  · intro x y eq; exact congrArg (fun x : Box q.Link => q.source x.value) eq
  · intro x y eq; exact congrArg (fun x : Box q.Link => q.target x.value) eq
  · constructor
    · intro x; exact ⟨⟨x⟩,rfl⟩
    · intro x y; exact ⟨fun eq => congrArg Box.mk eq,fun eq => congrArg Box.value eq⟩
    · intro x; rfl
    · intro x; rfl

-- [proof->req~span-representation~1]
theorem original_head (source target : Vertex U) (q : Span.{u,u,max u w} source.Carrier target.Carrier) :
    (original source target q).span.Head = q.Link := rfl

structure OriginalInputs (source target : Vertex U)
    (q : Span.{u,u,max u w} source.Carrier target.Carrier) where
  source_valid : source.Valid
  target_valid : target.Valid
  source_live : ∀ x, {y // y = q.source x}
  target_live : ∀ x, {y // y = q.target x}

-- [proof->req~setmap-semantic-graph~1]
theorem original_inputs_exact (source target : Vertex U)
    (q : Span.{u,u,max u w} source.Carrier target.Carrier) :
    Nonempty (OriginalInputs source target q) ↔ source.Valid ∧ target.Valid :=
  ⟨fun ⟨h⟩ => ⟨h.source_valid,h.target_valid⟩,
   fun ⟨hs,ht⟩ => ⟨⟨hs,ht,fun x => ⟨q.source x,rfl⟩,fun x => ⟨q.target x,rfl⟩⟩⟩⟩

structure LiveSame (a b : Arrow.{u,w} U) where
  sources : Vertex.SameExtent a.raw.source b.raw.source
  targets : Vertex.SameExtent a.raw.target b.raw.target
  span : a.span.Same b.span

-- [proof->req~span-representation~1]
theorem same_live_exact (a b : Arrow.{u,w} U) : Nonempty (LiveSame a b) ↔ a.Same b := by
  constructor
  · rintro ⟨h⟩; exact ⟨h.sources.extent_eq,h.targets.extent_eq,h.span⟩
  · rintro ⟨hs,ht,spans⟩
    exact ⟨⟨Vertex.sameExtentOfEq hs,Vertex.sameExtentOfEq ht,spans⟩⟩
end Arrow

-- [impl->req~setmap-semantic-graph~1]
def graph (U : Type u) : BendMorphism.Graph where
  Vertex := BendAmbientGraph.Vertex U
  Edge := Arrow.{u,w} U
  source a := a.raw.source
  target a := a.raw.target

structure Admission {G : BendMorphism.Graph.{v,e}} {U : Type u}
    (c : BendMorphism.Code G (graph.{u,w} U)) : Prop where
  vertices : ∀ x, (c.vertex x).Valid
  arrows : ∀ e, (c.edge e).Valid

structure Binding (G : BendMorphism.Graph.{v,e}) (U : Type u) where
  map : BendMorphism.Map G (graph.{u,w} U)
  admitted : Admission map.code

namespace Binding
open CategoryTheory BendAmbientGraph
variable {G : BendMorphism.Graph.{v,e}} {U : Type u}

-- [impl->req~setmap-semantic-graph~1]
noncomputable def decode (b : Binding.{u,v,w,e} G U) :
    G.carrier ⥤q Predicates.semanticGraph.{u,w} U where
  obj x := (b.map.code.vertex x).extent
  map {_x _y} edge :=
    BendAmbientGraph.Binding.relocate ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
      (congrArg Vertex.extent ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
      (congrArg Vertex.extent ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))

-- [impl->req~dpgraph-morphisms~1]
def Same (b c : Binding.{u,v,w,e} G U) : Prop :=
  (∀ x, (b.map.code.vertex x).extent = (c.map.code.vertex x).extent) ∧
  (∀ e, (b.map.code.edge e).span.Same (c.map.code.edge e).span)

-- [proof->req~dpgraph-morphisms~1]
theorem same_exact (b c : Binding.{u,v,w,e} G U) : b.Same c ↔ b.decode = c.decode := by
  constructor
  · rintro ⟨vertices,arrows⟩
    apply Prefunctor.ext (F := b.decode) (G := c.decode) vertices
    intro x y edge
    apply ambient_injective
    have endpoints := ambient_cast (vertices x).symm (vertices y).symm (c.decode.map edge)
    exact (((b.map.code.edge edge.val).span.same_exact _).mp (arrows edge.val)).trans endpoints.symm
  · intro same
    constructor
    · intro x; exact congrArg (fun f => f.obj x) same
    · intro e
      apply ((b.map.code.edge e).span.same_exact _).mpr
      exact congrArg (fun f : G.carrier ⥤q Predicates.semanticGraph.{u,w} U =>
        BendAmbientGraph.Arrow.ambient (f.map ⟨e,rfl,rfl⟩)) same

-- [proof->req~dpgraph-morphisms~1]
theorem same_refl (b : Binding.{u,v,w,e} G U) : b.Same b := (b.same_exact b).mpr rfl
-- [proof->req~dpgraph-morphisms~1]
theorem same_symm {b c : Binding.{u,v,w,e} G U} (h : b.Same c) : c.Same b :=
  (c.same_exact b).mpr ((b.same_exact c).mp h).symm
-- [proof->req~dpgraph-morphisms~1]
theorem same_trans {a b c : Binding.{u,v,w,e} G U} (h : a.Same b) (k : b.Same c) : a.Same c :=
  (a.same_exact c).mpr (((a.same_exact b).mp h).trans ((b.same_exact c).mp k))

/-- Every ordinary bounded diagram has this presentation, with its designated
link carriers literally unchanged, not merely a span-isomorphic replacement. -/
-- [impl->req~setmap-semantic-graph~1]
def ofDiagram (d : G.carrier ⥤q Predicates.semanticGraph.{u,w} U) : Binding.{u,v,w,e} G U where
  map :=
    { code :=
        { vertex x := Vertex.ofSubset (d.obj x)
          edge e := Arrow.ofSpan (d.map ⟨e,rfl,rfl⟩) }
      valid := ⟨fun _ => rfl,fun _ => rfl⟩ }
  admitted := ⟨fun x => Vertex.ofSubset_valid (d.obj x),fun e => Arrow.ofSpan_valid (d.map ⟨e,rfl,rfl⟩)⟩

-- [proof->req~setmap-semantic-graph~1]
theorem decode_ofDiagram (d : G.carrier ⥤q Predicates.semanticGraph.{u,w} U) :
    (ofDiagram d).decode = d := by
  apply Prefunctor.ext (F := (ofDiagram d).decode) (G := d) (fun x => Vertex.ofSubset_extent (d.obj x))
  intro x y edge
  rcases edge with ⟨edge,hs,ht⟩
  subst x; subst y
  apply ambient_injective
  exact (ambient_cast (Vertex.ofSubset_extent (d.obj (G.source edge))).symm
    (Vertex.ofSubset_extent (d.obj (G.target edge))).symm (d.map ⟨edge,rfl,rfl⟩)).symm

-- [proof->req~span-representation~1]
theorem represented_head (d : G.carrier ⥤q Predicates.semanticGraph.{u,w} U) (e : G.Edge) :
    ((ofDiagram d).map.code.edge e).span.Head = (d.map ⟨e,rfl,rfl⟩).Link := rfl

-- [proof->req~dpgraph-morphisms~1]
theorem ofDiagram_same (a b : G.carrier ⥤q Predicates.semanticGraph.{u,w} U) :
    (ofDiagram a).Same (ofDiagram b) ↔ a = b := by
  rw [same_exact,decode_ofDiagram,decode_ofDiagram]

/-- Full endpoint extents of each arrow follow from complete incidence and
all vertex observations, rather than a weaker edge-only comparison. -/
-- [proof->req~dpgraph-morphisms~1]
theorem edge_same {b c : Binding.{u,v,w,e} G U} (same : b.Same c) (e : G.Edge) :
    Arrow.Same (b.map.code.edge e) (c.map.code.edge e) := by
  refine ⟨?_,?_,same.2 e⟩
  · change Vertex.extent ((graph U).source (b.map.code.edge e)) =
      Vertex.extent ((graph U).source (c.map.code.edge e))
    rw [b.map.valid.1,c.map.valid.1]
    exact same.1 (G.source e)
  · change Vertex.extent ((graph U).target (b.map.code.edge e)) =
      Vertex.extent ((graph U).target (c.map.code.edge e))
    rw [b.map.valid.2,c.map.valid.2]
    exact same.1 (G.target e)

structure ObservedSame (b c : Binding.{u,v,w,e} G U) where
  vertices : ∀ x, {pair : Vertex U × Vertex U //
    pair.1 = b.map.code.vertex x ∧ pair.2 = c.map.code.vertex x ∧
    Nonempty (Vertex.SameExtent pair.1 pair.2)}
  edges : ∀ e, {pair : Arrow.{u,w} U × Arrow.{u,w} U //
    pair.1 = b.map.code.edge e ∧ pair.2 = c.map.code.edge e ∧ Arrow.Same pair.1 pair.2}

-- [proof->req~dpgraph-morphisms~1]
theorem observations_exact (b c : Binding.{u,v,w,e} G U) : Nonempty (ObservedSame b c) ↔ b.Same c := by
  constructor
  · rintro ⟨h⟩
    constructor
    · intro x
      rcases h.vertices x with ⟨⟨a,z⟩,ha,hz,related⟩
      dsimp only at ha hz related
      subst a; subst z
      exact (Vertex.sameExtent_exact _ _).mp related
    · intro e
      rcases h.edges e with ⟨⟨a,z⟩,ha,hz,related⟩
      dsimp only at ha hz related
      subst a; subst z
      exact related.2.2
  · intro h
    refine ⟨⟨?_,?_⟩⟩
    · intro x
      exact ⟨⟨b.map.code.vertex x,c.map.code.vertex x⟩,rfl,rfl,(Vertex.sameExtent_exact _ _).mpr (h.1 x)⟩
    · intro e
      exact ⟨⟨b.map.code.edge e,c.map.code.edge e⟩,rfl,rfl,edge_same h e⟩

-- [impl->req~dpgraph-morphisms~1]
def restrict {K : BendMorphism.Graph.{v',e'}} (b : Binding.{u,v,w,e} G U)
    (f : BendMorphism.Map K G) : Binding.{u,v',w,e'} K U where
  map := f.comp b.map
  admitted := ⟨fun x => b.admitted.vertices (f.code.vertex x),fun e => b.admitted.arrows (f.code.edge e)⟩

-- [proof->req~dpgraph-morphisms~1]
theorem restrict_decode {K : BendMorphism.Graph.{v',e'}} (b : Binding.{u,v,w,e} G U)
    (f : BendMorphism.Map K G) : (b.restrict f).decode = f.toPrefunctor.comp b.decode := by
  apply Prefunctor.ext (fun _ => rfl)
  intro x y edge
  rfl

-- [proof->req~dpgraph-morphisms~1]
theorem same_restrict {K : BendMorphism.Graph.{v',e'}} {b c : Binding.{u,v,w,e} G U}
    (h : b.Same c) (f : BendMorphism.Map K G) : (b.restrict f).Same (c.restrict f) := by
  rw [same_exact,restrict_decode,restrict_decode,(b.same_exact c).mp h]

-- [proof->req~dpgraph-morphisms~1]
theorem same_of_raw {b c : Binding.{u,v,w,e} G U} (same : b.map.Same c.map) : b.Same c := by
  have hm := (BendMorphism.Map.same_iff_eq b.map c.map).mp same
  cases b; cases c; cases hm
  exact same_refl _
end Binding

/-- Extra live callbacks for a fixed full map, including the independent
restriction input, carry no new mathematical admission premise. -/
structure MapObservations {G : BendMorphism.Graph.{v,e}} {H : BendMorphism.Graph.{v',e'}}
    (code : BendMorphism.Code G H) where
  vertices : ∀ x, {y // y = code.vertex x}
  edges : ∀ x, {y // y = code.edge x}

-- [proof->req~dpgraph-morphisms~1]
theorem map_observations_available {G : BendMorphism.Graph.{v,e}} {H : BendMorphism.Graph.{v',e'}}
    (code : BendMorphism.Code G H) : Nonempty (MapObservations code) :=
  ⟨⟨fun x => ⟨code.vertex x,rfl⟩,fun x => ⟨code.edge x,rfl⟩⟩⟩

open CategoryTheory in
-- [impl->req~setmap-semantic-graph~1]
def represent {Q : Quiv.{e,v}} {U : Type u} (d : Q ⥤q Predicates.semanticGraph.{u,w} U) :
    Binding.{u,v,w,max v e} (BendMorphism.Graph.ofQuiver Q) U :=
  Binding.ofDiagram ((BendMorphism.Graph.toOriginal Q).comp d)

open CategoryTheory in
-- [proof->req~setmap-semantic-graph~1]
theorem represent_exact {Q : Quiv.{e,v}} {U : Type u} (d : Q ⥤q Predicates.semanticGraph.{u,w} U) :
    (BendMorphism.Graph.fromOriginal Q).comp (represent d).decode = d := by
  rw [represent,Binding.decode_ofDiagram]
  rfl


end DPGraph.BendSemanticViews
