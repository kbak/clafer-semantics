module

public import DPGraph.BendInclusion
public import DPGraph.BendMorphism
public import DPGraph.Predicates.SemanticGraph

/-!
# Ambient subset and span presentations

SoSyM §6.1.1, A.1/B.1, and B.4 Definition 6. Vertices present arbitrary
subsets of one ambient type by injective embeddings. Arrows retain support
carriers and semantic link keys; decoding uses the key image, not endpoint
pairs. Full graph admission checks every vertex and arrow, including isolated
vertices. Mathematical object and link universes remain independent; the native
implementation uses the established single-universe interface.

Equal extents preserve literal ambient object identity. Every ordinary bounded
diagram has a presentation with exactly those vertex extents and a bijection of
original links commuting with both endpoints. This is not an isomorphism of the
raw descriptor graph with the subset/span graph: different presentations may
share an extent, and different span records may be isomorphic. No arbitrary
predicate meaning is assumed to ignore such distinctions. Generic satisfaction
and restriction continue to act on full raw presentation maps with admission.
-/

@[expose] public section

universe u w v e v' e'

namespace DPGraph.BendAmbientGraph

open CategoryTheory BendSupport

structure Box (A : Type u) where
  value : A

-- [impl->req~setmap-semantic-graph~1]
structure Vertex (U : Type u) where
  carrier : Type u
  embedding : carrier → U

namespace Vertex

variable {U : Type u}

abbrev Carrier (v : Vertex U) := Box v.carrier

def embed (v : Vertex U) (x : v.Carrier) : U := v.embedding x.value

def Valid (v : Vertex U) : Prop := Function.Injective v.embed

def extent (v : Vertex U) : Set U := Set.range v.embed

def Contains (v : Vertex U) (u : U) := {x : v.Carrier // v.embed x = u}

-- [proof->req~setmap-semantic-graph~1]
theorem contains_exact (v : Vertex U) (u : U) : Nonempty (v.Contains u) ↔ u ∈ v.extent :=
  ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩,fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩⟩

/-- Both directions return actual objects with exactly the same ambient value. -/
-- [impl->req~setmap-semantic-graph~1]
structure SameExtent (v z : Vertex U) where
  forth : ∀ x : v.Carrier, {y : z.Carrier // v.embed x = z.embed y}
  back : ∀ y : z.Carrier, {x : v.Carrier // v.embed x = z.embed y}

namespace SameExtent

variable {v z t : Vertex U}

-- [proof->req~setmap-semantic-graph~1]
theorem extent_eq (h : SameExtent v z) : v.extent = z.extent := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(h.forth x).val,(h.forth x).property.symm⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(h.back y).val,(h.back y).property⟩

def refl (v : Vertex U) : SameExtent v v :=
  ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩⟩

def symm (h : SameExtent v z) : SameExtent z v :=
  ⟨fun y => ⟨(h.back y).val,(h.back y).property.symm⟩,
   fun x => ⟨(h.forth x).val,(h.forth x).property.symm⟩⟩

def trans (h : SameExtent v z) (k : SameExtent z t) : SameExtent v t :=
  ⟨fun x => ⟨(k.forth (h.forth x).val).val,
      (h.forth x).property.trans (k.forth (h.forth x).val).property⟩,
   fun y => ⟨(h.back (k.back y).val).val,
      (h.back (k.back y).val).property.trans (k.back y).property⟩⟩

/-- Valid extent presentations identify their carrier objects without moving U. -/
-- [proof->req~setmap-semantic-graph~1]
def equiv (h : SameExtent v z) (hv : v.Valid) (hz : z.Valid) : v.Carrier ≃ z.Carrier where
  toFun x := (h.forth x).val
  invFun y := (h.back y).val
  left_inv x := hv ((h.back (h.forth x).val).property.trans (h.forth x).property.symm)
  right_inv y := hz ((h.forth (h.back y).val).property.symm.trans (h.back y).property)

-- [proof->req~setmap-semantic-graph~1]
theorem equiv_value (h : SameExtent v z) (hv : v.Valid) (hz : z.Valid) (x : v.Carrier) :
    z.embed (h.equiv hv hz x) = v.embed x := (h.forth x).property.symm

end SameExtent

-- [proof->req~setmap-semantic-graph~1]
noncomputable def sameExtentOfEq {v z : Vertex U} (he : v.extent = z.extent) : SameExtent v z where
  forth x := by
    have hx : v.embed x ∈ z.extent := he ▸ ⟨x,rfl⟩
    exact ⟨Classical.choose hx,(Classical.choose_spec hx).symm⟩
  back y := by
    have hy : z.embed y ∈ v.extent := he.symm ▸ ⟨y,rfl⟩
    exact ⟨Classical.choose hy,Classical.choose_spec hy⟩

-- [proof->req~setmap-semantic-graph~1]
theorem sameExtent_exact (v z : Vertex U) : Nonempty (SameExtent v z) ↔ v.extent = z.extent :=
  ⟨fun ⟨h⟩ => h.extent_eq,fun h => ⟨sameExtentOfEq h⟩⟩

noncomputable def extentEquiv (v : Vertex U) (hv : v.Valid) : v.Carrier ≃ v.extent :=
  Equiv.ofBijective (fun x => ⟨v.embed x,x,rfl⟩)
    ⟨fun _ _ h => hv (congrArg Subtype.val h),fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩

-- [proof->req~setmap-semantic-graph~1]
theorem extentEquiv_value (v : Vertex U) (hv : v.Valid) (x : v.Carrier) :
    (v.extentEquiv hv x).val = v.embed x := rfl

/-- Arbitrary subset membership becomes the carrier; no membership decision is used. -/
-- [impl->req~setmap-semantic-graph~1]
def ofSubset (A : Set U) : Vertex U := ⟨A,Subtype.val⟩

-- [proof->req~setmap-semantic-graph~1]
theorem ofSubset_valid (A : Set U) : (ofSubset A).Valid := by
  rintro ⟨x⟩ ⟨y⟩ h
  congr
  exact Subtype.ext h

-- [proof->req~setmap-semantic-graph~1]
theorem ofSubset_extent (A : Set U) : (ofSubset A).extent = A := by
  ext u
  constructor
  · rintro ⟨⟨x⟩,rfl⟩
    exact x.property
  · intro hu
    exact ⟨⟨⟨u,hu⟩⟩,rfl⟩

end Vertex

-- [impl->req~setmap-semantic-graph~1]
-- [impl->req~span-representation~1]
structure Arrow (U : Type u) where
  source : Vertex U
  target : Vertex U
  Support : Type (max u w)
  Identity : Type (max u w)
  sourceMap : Support → source.Carrier
  targetMap : Support → target.Carrier
  keyMap : Support → Identity

namespace Arrow
variable {U : Type u}

abbrev Head (a : Arrow.{u,w} U) := Box a.Support
abbrev Key (a : Arrow.{u,w} U) := Box a.Identity

def raw (a : Arrow.{u,w} U) : Span.{u,u,max u w} a.source.Carrier a.target.Carrier where
  Link := a.Head
  source x := a.sourceMap x.value
  target x := a.targetMap x.value

def key (a : Arrow.{u,w} U) (x : a.Head) : a.Key := ⟨a.keyMap x.value⟩

-- [impl->req~setmap-semantic-graph~1]
structure Valid (a : Arrow.{u,w} U) : Prop where
  source_valid : a.source.Valid
  target_valid : a.target.Valid
  source_respects : ∀ x y, a.key x = a.key y → a.raw.source x = a.raw.source y
  target_respects : ∀ x y, a.key x = a.key y → a.raw.target x = a.raw.target y

def presentation (a : Arrow.{u,w} U) (ha : a.Valid) : Presentation a.raw a.Key :=
  ⟨a.key,ha.source_respects,ha.target_respects⟩

-- [impl->req~setmap-semantic-graph~1]
noncomputable def decode (a : Arrow.{u,w} U) (ha : a.Valid) :
    Span.{u,u,max u w} a.source.extent a.target.extent :=
  BendInclusion.ambientSpan (a.presentation ha) a.source.embed a.target.embed

/-- Every represented link is still exactly one original semantic key. -/
-- [proof->req~span-representation~1]
theorem head_equality (a : Arrow.{u,w} U) (ha : a.Valid) (x y : a.Head) :
    (a.presentation ha).present x = (a.presentation ha).present y ↔ a.key x = a.key y :=
  (a.presentation ha).present_eq_iff x y

-- [proof->req~setmap-semantic-graph~1]
theorem source_action (a : Arrow.{u,w} U) (ha : a.Valid) (x : a.Head) :
    ((a.decode ha).source ((a.presentation ha).present x)).val = a.source.embed (a.sourceMap x.value) :=
  congrArg a.source.embed ((a.presentation ha).source_present x)

-- [proof->req~setmap-semantic-graph~1]
theorem target_action (a : Arrow.{u,w} U) (ha : a.Valid) (x : a.Head) :
    ((a.decode ha).target ((a.presentation ha).present x)).val = a.target.embed (a.targetMap x.value) :=
  congrArg a.target.embed ((a.presentation ha).target_present x)

/-- Forget only subset certificates, retaining the complete link carrier. -/
def ambient {A B : Set U} (q : Span.{u,u,max u w} A B) : Span.{u,u,max u w} U U where
  Link := q.Link
  source x := (q.source x).val
  target x := (q.target x).val

-- [proof->req~span-representation~1]
def ambientIso {A B : Set U} {q r : Span.{u,u,max u w} A B} (e : Span.Iso q r) :
    Span.Iso (ambient q) (ambient r) :=
  ⟨e.equiv,fun x => congrArg Subtype.val (e.source_eq x),fun x => congrArg Subtype.val (e.target_eq x)⟩

/-- With endpoint subsets fixed, an ambient link isomorphism is exactly a typed one. -/
-- [proof->req~span-representation~1]
def typedIso {A B : Set U} {q r : Span.{u,u,max u w} A B}
    (e : Span.Iso (ambient q) (ambient r)) : Span.Iso q r :=
  ⟨e.equiv,fun x => Subtype.ext (e.source_eq x),fun x => Subtype.ext (e.target_eq x)⟩

/-- Every bounded ordinary span is presented with its original links as keys. -/
-- [impl->req~setmap-semantic-graph~1]
def ofSpan {A B : Set U} (q : Span.{u,u,max u w} A B) : Arrow.{u,w} U where
  source := Vertex.ofSubset A
  target := Vertex.ofSubset B
  Support := q.Link
  Identity := q.Link
  sourceMap x := ⟨q.source x⟩
  targetMap x := ⟨q.target x⟩
  keyMap := id

-- [proof->req~setmap-semantic-graph~1]
theorem ofSpan_valid {A B : Set U} (q : Span.{u,u,max u w} A B) : (ofSpan q).Valid where
  source_valid := Vertex.ofSubset_valid A
  target_valid := Vertex.ofSubset_valid B
  source_respects _ _ h := congrArg (ofSpan q).raw.source h
  target_respects _ _ h := congrArg (ofSpan q).raw.target h

-- [proof->req~span-representation~1]
noncomputable def ofSpanIso {A B : Set U} (q : Span.{u,u,max u w} A B) :
    Span.Iso (ambient ((ofSpan q).decode (ofSpan_valid q))) (ambient q) where
  equiv :=
    { toFun x := x.val.value
      invFun x := ((ofSpan q).presentation (ofSpan_valid q)).present ⟨x⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }
  source_eq x := by
    obtain ⟨x,rfl⟩ := ((ofSpan q).presentation (ofSpan_valid q)).present_surjective x
    exact ((ofSpan q).source_action (ofSpan_valid q) x).symm
  target_eq x := by
    obtain ⟨x,rfl⟩ := ((ofSpan q).presentation (ofSpan_valid q)).present_surjective x
    exact ((ofSpan q).target_action (ofSpan_valid q) x).symm

-- [proof->req~span-representation~1]
theorem ofSpan_original_link {A B : Set U} (q : Span.{u,u,max u w} A B) (x : q.Link) :
    (ofSpanIso q).equiv (((ofSpan q).presentation (ofSpan_valid q)).present ⟨x⟩) = x := rfl

end Arrow

/-- The raw descriptor graph has literal descriptor incidence. -/
-- [impl->req~dpgraph-core~1]
def rawGraph (U : Type u) : BendMorphism.Graph.{u+1,max u w+1} where
  Vertex := Vertex U
  Edge := Arrow.{u,w} U
  source := Arrow.source
  target := Arrow.target

variable {U : Type u} {G : BendMorphism.Graph.{v,e}} {H : BendMorphism.Graph.{v',e'}}

/-- Admission visits all vertices, not just those encountered at arrow endpoints. -/
-- [impl->req~setmap-semantic-graph~1]
structure Admission (c : BendMorphism.Code G (rawGraph.{u,w} U)) : Prop where
  vertices : ∀ x, (c.vertex x).Valid
  arrows : ∀ e, (c.edge e).Valid

/-- Mathematical counterpart of live, individually observed admission witnesses. -/
structure AdmissionWitness (c : BendMorphism.Code G (rawGraph.{u,w} U)) where
  vertices : ∀ x, { v : Vertex U // v = c.vertex x ∧ v.Valid }
  arrows : ∀ e, { a : Arrow.{u,w} U // a = c.edge e ∧ a.Valid }

-- [proof->req~setmap-semantic-graph~1]
theorem admission_exact (c : BendMorphism.Code G (rawGraph.{u,w} U)) :
    Nonempty (AdmissionWitness c) ↔ Admission c := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun x => ?_,fun e => ?_⟩
    · exact (h.vertices x).property.1 ▸ (h.vertices x).property.2
    · exact (h.arrows e).property.1 ▸ (h.arrows e).property.2
  · intro h
    exact ⟨⟨fun x => ⟨c.vertex x,rfl,h.vertices x⟩,fun e => ⟨c.edge e,rfl,h.arrows e⟩⟩⟩

-- [impl->req~setmap-semantic-graph~1]
structure Binding (G : BendMorphism.Graph.{v,e}) (U : Type u) where
  map : BendMorphism.Map G (rawGraph.{u,w} U)
  admitted : Admission map.code

namespace Binding

variable {G : BendMorphism.Graph.{v,e}} {H : BendMorphism.Graph.{v',e'}}

/-- Native raw map projection retains every original vertex and edge action. -/
def underlying (b : Binding.{u,w,v,e} G U) : BendMorphism.Map G (rawGraph.{u,w} U) := b.map

/-- Reindex endpoint subset certificates while preserving links and U values. -/
def relocate {A B C D : Set U} (q : Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) :
    Span.{u,u,max u w} C D where
  Link := q.Link
  source l := ⟨(q.source l).val,hs ▸ (q.source l).property⟩
  target l := ⟨(q.target l).val,ht ▸ (q.target l).property⟩

-- [proof->req~span-representation~1]
theorem relocate_ambient {A B C D : Set U} (q : Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) :
    Arrow.ambient (relocate q hs ht) = Arrow.ambient q := rfl

/-- Decode an admitted full binding into the actual bounded subset/span graph. -/
-- [impl->req~setmap-semantic-graph~1]
noncomputable def decode (b : Binding.{u,w,v,e} G U) :
    G.carrier ⥤q Predicates.semanticGraph.{u,w} U where
  obj x := (b.map.code.vertex x).extent
  map {_x _y} edge :=
    relocate ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
      (congrArg Vertex.extent ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
      (congrArg Vertex.extent ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))

-- [proof->req~setmap-semantic-graph~1]
theorem decode_vertex (b : Binding.{u,w,v,e} G U) (x : G.Vertex) :
    b.decode.obj x = (b.map.code.vertex x).extent := rfl

-- [proof->req~setmap-semantic-graph~1]
theorem decode_edge (b : Binding.{u,w,v,e} G U) {x y : G.carrier} (edge : x ⟶ y) :
    Arrow.ambient (b.decode.map edge) =
      Arrow.ambient ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val)) := rfl

-- [proof->req~span-representation~1]
theorem decode_link_equality (b : Binding.{u,w,v,e} G U) {x y : G.carrier} (edge : x ⟶ y)
    (h k : (b.map.code.edge edge.val).Head) :
    ((b.map.code.edge edge.val).presentation (b.admitted.arrows edge.val)).present h =
      ((b.map.code.edge edge.val).presentation (b.admitted.arrows edge.val)).present k ↔
      (b.map.code.edge edge.val).key h = (b.map.code.edge edge.val).key k :=
  (b.map.code.edge edge.val).head_equality (b.admitted.arrows edge.val) h k

-- [proof->req~dpgraph-core~1]
theorem same_decode (b c : Binding.{u,w,v,e} G U) (he : b.map.Same c.map) : b.decode = c.decode := by
  have hm := (BendMorphism.Map.same_iff_eq b.map c.map).mp he
  cases b
  cases c
  cases hm
  rfl

/-- Precomposition uses the existing generic map operation and keeps full admission. -/
-- [impl->req~dpgraph-morphisms~1]
def precompose (b : Binding.{u,w,v',e'} H U) (f : BendMorphism.Map G H) : Binding.{u,w,v,e} G U where
  map := f.comp b.map
  admitted := ⟨fun x => b.admitted.vertices (f.code.vertex x),fun e => b.admitted.arrows (f.code.edge e)⟩

-- [proof->req~dpgraph-morphisms~1]
theorem precompose_actions (b : Binding.{u,w,v',e'} H U) (f : BendMorphism.Map G H) :
    (b.precompose f).map.code.vertex = b.map.code.vertex ∘ f.code.vertex ∧
    (b.precompose f).map.code.edge = b.map.code.edge ∘ f.code.edge := ⟨rfl,rfl⟩

-- [proof->req~setmap-semantic-graph~1]
theorem decode_precompose (b : Binding.{u,w,v',e'} H U) (f : BendMorphism.Map G H) :
    (b.precompose f).decode = f.toPrefunctor.comp b.decode := by
  apply Prefunctor.ext (fun _ => rfl)
  intro x y edge
  rfl

end Binding

/-- All ordinary diagrams admit original-link-preserving presentations. -/
-- [impl->req~setmap-semantic-graph~1]
def represent {Q : Quiv.{e,v}} (d : Q ⥤q Predicates.semanticGraph.{u,w} U) :
    Binding.{u,w,v,max v e} (BendMorphism.Graph.ofQuiver Q) U where
  map :=
    { code :=
        { vertex x := Vertex.ofSubset (d.obj x)
          edge e := Arrow.ofSpan (d.map e.2.2) }
      valid := ⟨fun _ => rfl,fun _ => rfl⟩ }
  admitted := ⟨fun x => Vertex.ofSubset_valid (d.obj x),fun e => Arrow.ofSpan_valid (d.map e.2.2)⟩

noncomputable def decodeOriginal {Q : Quiv.{e,v}}
    (b : Binding.{u,w,v,max v e} (BendMorphism.Graph.ofQuiver Q) U) : Q ⥤q Predicates.semanticGraph.{u,w} U :=
  (BendMorphism.Graph.fromOriginal Q).comp b.decode

-- [proof->req~setmap-semantic-graph~1]
theorem represent_vertex {Q : Quiv.{e,v}} (d : Q ⥤q Predicates.semanticGraph.{u,w} U) (x : Q) :
    (decodeOriginal (represent d)).obj x = d.obj x := Vertex.ofSubset_extent (d.obj x)

/-- The recovered arrow has exactly the original link identities and endpoints. -/
-- [proof->req~setmap-semantic-graph~1]
noncomputable def represent_edge {Q : Quiv.{e,v}} (d : Q ⥤q Predicates.semanticGraph.{u,w} U)
    {x y : Q} (edge : x ⟶ y) :
    Span.Iso (Arrow.ambient ((decodeOriginal (represent d)).map edge)) (Arrow.ambient (d.map edge)) :=
  Arrow.ofSpanIso (d.map edge)

-- [proof->req~span-representation~1]
theorem represent_original_link {Q : Quiv.{e,v}} (d : Q ⥤q Predicates.semanticGraph.{u,w} U)
    {x y : Q} (edge : x ⟶ y) (h : (d.map edge).Link) :
    (represent_edge d edge).equiv
      (((Arrow.ofSpan (d.map edge)).presentation (Arrow.ofSpan_valid (d.map edge))).present ⟨h⟩) = h := rfl

/-- Exact vertices plus a typed link bijection after matching endpoints.
No equality of raw span records or arbitrary-meaning invariance is asserted. -/
structure Represents {Q : Quiv.{e,v}} (b : Binding.{u,w,v,max v e} (BendMorphism.Graph.ofQuiver Q) U)
    (d : Q ⥤q Predicates.semanticGraph.{u,w} U) : Prop where
  vertices : ∀ x, (decodeOriginal b).obj x = d.obj x
  arrows : ∀ {x y : Q} (edge : x ⟶ y),
    Nonempty (Span.Iso (Arrow.ambient ((decodeOriginal b).map edge)) (Arrow.ambient (d.map edge)))

-- [proof->req~setmap-semantic-graph~1]
theorem every_diagram {Q : Quiv.{e,v}} (d : Q ⥤q Predicates.semanticGraph.{u,w} U) :
    ∃ b, Represents b d :=
  ⟨represent d,⟨represent_vertex d,fun edge => ⟨represent_edge d edge⟩⟩⟩


/-- Actual observations of both maps, distinct from incidence proof resources. -/
structure LiveMap (c : BendMorphism.Code G H) where
  vertices : ∀ x, {y : H.Vertex // y = c.vertex x}
  arrows : ∀ e, {a : H.Edge // a = c.edge e}

def liveMap (c : BendMorphism.Code G H) : LiveMap c :=
  ⟨fun x => ⟨c.vertex x,rfl⟩,fun e => ⟨c.edge e,rfl⟩⟩

/-- Separate affine consumers receive witnesses about exactly the same map. -/
structure RestrictionInputs (c : BendMorphism.Code G H) where
  valid : BendMorphism.Code.Realization c
  live : LiveMap c

-- [proof->req~setmap-semantic-graph~1]
theorem restrictionInputs_exact (c : BendMorphism.Code G H) :
    Nonempty (RestrictionInputs c) ↔ c.Valid :=
  ⟨fun ⟨h⟩ => (BendMorphism.Code.realization_iff_valid c).mp ⟨h.valid⟩,
   fun hc => ⟨⟨Classical.choice ((BendMorphism.Code.realization_iff_valid c).mpr hc),liveMap c⟩⟩⟩

-- [proof->req~setmap-semantic-graph~1]
def admissionRealizes {c : BendMorphism.Code G (rawGraph.{u,w} U)} (h : AdmissionWitness c) : LiveMap c :=
  ⟨fun x => ⟨(h.vertices x).val,(h.vertices x).property.1⟩,
   fun e => ⟨(h.arrows e).val,(h.arrows e).property.1⟩⟩

/-- The observed admitted vertex/arrow is retained, with its composition equation. -/
-- [proof->req~setmap-semantic-graph~1]
def restrictAdmission {f : BendMorphism.Code G H} {b : BendMorphism.Code H (rawGraph.{u,w} U)}
    (live : LiveMap f) (admitted : AdmissionWitness b) : AdmissionWitness (f.comp b) where
  vertices x :=
    let first := live.vertices x
    let second := admitted.vertices first.val
    ⟨second.val,second.property.1.trans (congrArg b.vertex first.property),second.property.2⟩
  arrows e :=
    let first := live.arrows e
    let second := admitted.arrows first.val
    ⟨second.val,second.property.1.trans (congrArg b.edge first.property),second.property.2⟩

-- [proof->req~dpgraph-core~1]
theorem binding_exact (c : BendMorphism.Code G (rawGraph.{u,w} U)) :
    Nonempty { b : Binding.{u,w,v,e} G U // b.map.code = c } ↔ c.Valid ∧ Admission c := by
  constructor
  · rintro ⟨⟨b,rfl⟩⟩
    exact ⟨b.map.valid,b.admitted⟩
  · rintro ⟨hc,ha⟩
    exact ⟨⟨⟨⟨c,hc⟩,ha⟩,rfl⟩⟩

/-- Ambient isomorphism plus exact vertex extents gives ordinary typed arrows. -/
-- [proof->req~setmap-semantic-graph~1]
theorem Represents.typed_arrows {Q : Quiv.{e,v}} {b : Binding.{u,w,v,max v e} (BendMorphism.Graph.ofQuiver Q) U}
    {d : Q ⥤q Predicates.semanticGraph.{u,w} U} (h : Represents b d)
    {x y : Q} (edge : x ⟶ y) :
    Nonempty (Span.Iso (Binding.relocate ((decodeOriginal b).map edge) (h.vertices x) (h.vertices y)) (d.map edge)) := by
  obtain ⟨e⟩ := h.arrows edge
  exact ⟨Arrow.typedIso e⟩

end DPGraph.BendAmbientGraph
