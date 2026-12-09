module

public import FormalCD.Metamodel.Discipline
public import FormalCD.BendMetamodelShape
public import DPGraph.BendPredicateInterpretation

/-!
# Name discipline over complete admitted presentations

SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8. Context supplies an
injective string encoding, name decoding and optional registry identities.
The ten obligations preserve actual name links and the link-preserving naming
square. No injectivity of user classifier names is imposed.

The registry, ambient domain and link universes are independent. Native Bend
retains its established single-universe interface. Live existential certificates
are mathematical presentation data, using only Lean's existing choice; this
correspondence makes no claim that native affine callbacks can be copied.
-/

@[expose] public section
universe p u w w'
namespace FormalCD.BendNameDiscipline
open CategoryTheory DPGraph BendAmbientGraph BendSupport BendPredicateInterpretation
open FormalCD.Metamodel

structure Code (U : Type u) (Id : Type p) where
  text : BendName.Name → U
  name : U → BendName.Name
  identifier : U → Option Id

namespace Code
variable {U : Type u} {Id : Type p} (c : Code U Id)

structure Valid : Prop where
  respects : ∀ a b, BendName.Same a b → c.text a = c.text b
  injective : ∀ a b, c.text a = c.text b → BendName.Same a b

structure Live where
  text_live : ∀ n, {u // u = c.text n}
  name_live : ∀ u, {n // n = c.name u}
  identifier_live : ∀ u, {i // i = c.identifier u}
  text_respects : ∀ a b, BendName.Same a b → c.text a = c.text b
  text_injective : ∀ a b, c.text a = c.text b → BendName.Same a b

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact : Nonempty c.Live ↔ c.Valid :=
  ⟨fun ⟨h⟩ => ⟨h.text_respects,h.text_injective⟩,
   fun h => ⟨⟨fun n => ⟨c.text n,rfl⟩,fun u => ⟨c.name u,rfl⟩,
     fun u => ⟨c.identifier u,rfl⟩,h.respects,h.injective⟩⟩⟩

-- [impl->req~formalcd-metamodel-disciplines~1]
def toContext (r : BendStructure.Registry Id) (h : c.Valid) : NameContext r.decode U where
  text := ⟨fun s => c.text (BendName.encode s),by
    intro a b eq
    have hn := (BendName.same_exact _ _).mp (h.injective _ _ eq)
    simpa only [BendName.decode_encode] using hn⟩
  name u := BendName.decode (c.name u)
  identifier := c.identifier

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem text_action (r : BendStructure.Registry Id) (h : c.Valid) (n : BendName.Name) :
    (c.toContext r h).text (BendName.decode n) = c.text n :=
  congrArg c.text (BendName.encode_decode n)

end Code

-- [impl->req~formalcd-metamodel-disciplines~1]
def ofContext {U : Type u} {R : FormalCD.Registry.{p}} (c : NameContext R U) : Code U R.Id :=
  ⟨fun n => c.text (BendName.decode n),fun u => BendName.encode (c.name u),c.identifier⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofContext_valid {U : Type u} {R : FormalCD.Registry.{p}} (c : NameContext R U) : (ofContext c).Valid :=
  ⟨fun _ _ h => congrArg c.text ((BendName.same_exact _ _).mp h),
   fun _ _ h => (BendName.same_exact _ _).mpr (c.text.injective h)⟩

/-- A complete nameShape packet: all nine vertices and all nine original edges.
This indexed mathematical form is the fixed native product, via its constructor
inventory; it contains no admission or discipline assumption. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Packet (U : Type u) where
  vertex : NameNode → Vertex U
  edge : ∀ {a b : NameNode}, NameEdge a b → BendPredicateInterpretation.Edge.{u,w} (vertex a) (vertex b)

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U)

structure Valid : Prop where
  vertices : ∀ v, (d.vertex v).Valid
  edges : ∀ {a b} (e : NameEdge a b), (d.edge e).Valid

-- [impl->req~formalcd-metamodel-disciplines~1]
noncomputable def diagram (h : d.Valid) : nameShape ⥤q Predicates.semanticGraph.{u,w} U where
  obj v := (d.vertex v).extent
  map e := (d.edge e).arrow.decode (h.edges e)

noncomputable def link {a b : NameNode} (h : d.Valid) (e : NameEdge a b) :=
  (d.edge e).semantic (h.edges e)

end Packet

namespace SupportEdge
variable {U : Type u} {a b : Vertex U} (e : BendPredicateInterpretation.Edge.{u,w} a b)

def supports : Span.{u,u,max u w} a.Carrier b.Carrier := ⟨e.Support,e.source,e.target⟩

def presentation (h : e.Valid) : Presentation (supports e) e.Identity where
  key := e.key
  source_respects x y eq := h.source_respects ⟨x⟩ ⟨y⟩ (congrArg Box.mk eq)
  target_respects x y eq := h.target_respects ⟨x⟩ ⟨y⟩ (congrArg Box.mk eq)

/-- Native Packet.Edge composition uses unwrapped supports. Ambient Arrow getters
box those supports; this relation preserves exactly the same original keys. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
def wrap (h : e.Valid) : BendIsomorphism.Iso (presentation e h) (e.arrow.presentation h) where
  relation x y := x = y.value
  forth x x' := ⟨(⟨x⟩,⟨x'⟩),rfl,rfl⟩
  back y y' := ⟨(y.value,y'.value),rfl,rfl⟩
  source_eq x y eq := congrArg e.source eq
  target_eq x y eq := congrArg e.target eq
  same_out x x' y y' hy hy' eq := by
    change Box.mk (e.key y.value) = Box.mk (e.key y'.value)
    exact congrArg Box.mk ((congrArg e.key hy.symm).trans (eq.trans (congrArg e.key hy')))
  same_in x x' y y' hy hy' eq :=
    (congrArg e.key hy).trans ((congrArg Box.value eq).trans (congrArg e.key hy'.symm))

end SupportEdge

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U) (h : d.Valid)

abbrev predefIn := SupportEdge.presentation (d.edge NameEdge.predefIn) (h.edges _)
abbrev classIn := SupportEdge.presentation (d.edge NameEdge.classIn) (h.edges _)
abbrev names := SupportEdge.presentation (d.edge NameEdge.name) (h.edges _)
abbrev predefName := SupportEdge.presentation (d.edge NameEdge.predefName) (h.edges _)
abbrev reservedIn := SupportEdge.presentation (d.edge NameEdge.predefStrIn) (h.edges _)

def left := ((d.predefIn h).comp (d.classIn h)).comp (d.names h)
def right := (d.predefName h).comp (d.reservedIn h)

/-- Exact native restriction, including all three/two nested key components. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
def Restriction := BendIsomorphism.Iso (d.left h) (d.right h)

noncomputable def leftIso : Span.Iso (d.left h).toSpan
    (((d.link h NameEdge.predefIn).comp (d.link h NameEdge.classIn)).comp (d.link h NameEdge.name)) :=
  (((d.predefIn h).comp (d.classIn h)).compositionIso (d.names h)).trans
    (((d.predefIn h).compositionIso (d.classIn h)).comp (Span.Iso.refl _)) |>.trans
    (((SupportEdge.wrap (d.edge NameEdge.predefIn) (h.edges _)).toSpanIso.comp
      (SupportEdge.wrap (d.edge NameEdge.classIn) (h.edges _)).toSpanIso).comp
      (SupportEdge.wrap (d.edge NameEdge.name) (h.edges _)).toSpanIso)

noncomputable def rightIso : Span.Iso (d.right h).toSpan
    ((d.link h NameEdge.predefName).comp (d.link h NameEdge.predefStrIn)) :=
  ((d.predefName h).compositionIso (d.reservedIn h)).trans
    ((SupportEdge.wrap (d.edge NameEdge.predefName) (h.edges _)).toSpanIso.comp
      (SupportEdge.wrap (d.edge NameEdge.predefStrIn) (h.edges _)).toSpanIso)


noncomputable def coord (v : NameNode) := (d.vertex v).extentEquiv (h.vertices v)

noncomputable def decodedLeftIso : Span.Iso
    ((((d.diagram h).map NameEdge.predefIn).comp ((d.diagram h).map NameEdge.classIn)).comp ((d.diagram h).map NameEdge.name))
    (Reindex.span (d.left h).toSpan (d.coord h .predef) (d.coord h .string)) :=
  (((Reindex.composition (d.link h NameEdge.predefIn) (d.link h NameEdge.classIn)
      (d.coord h .predef) (d.coord h .class) (d.coord h .classifier)).comp (Span.Iso.refl _)).trans
    (Reindex.composition ((d.link h NameEdge.predefIn).comp (d.link h NameEdge.classIn))
      (d.link h NameEdge.name) (d.coord h .predef) (d.coord h .classifier) (d.coord h .string))).trans
    (Reindex.isoForward (d.coord h .predef) (d.coord h .string) (d.leftIso h)).symm

noncomputable def decodedRightIso : Span.Iso
    (((d.diagram h).map NameEdge.predefName).comp ((d.diagram h).map NameEdge.predefStrIn))
    (Reindex.span (d.right h).toSpan (d.coord h .predef) (d.coord h .string)) :=
  (Reindex.composition (d.link h NameEdge.predefName) (d.link h NameEdge.predefStrIn)
    (d.coord h .predef) (d.coord h .predefStr) (d.coord h .string)).trans
    (Reindex.isoForward (d.coord h .predef) (d.coord h .string) (d.rightIso h)).symm

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem restriction_exact : Nonempty (d.Restriction h) ↔ Nonempty (Span.Iso
    ((((d.diagram h).map NameEdge.predefIn).comp ((d.diagram h).map NameEdge.classIn)).comp ((d.diagram h).map NameEdge.name))
    (((d.diagram h).map NameEdge.predefName).comp ((d.diagram h).map NameEdge.predefStrIn))) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(d.decodedLeftIso h).trans
      ((Reindex.isoForward (d.coord h .predef) (d.coord h .string) e.toSpanIso).trans (d.decodedRightIso h).symm)⟩
  · rintro ⟨e⟩
    exact ⟨BendIsomorphism.ofSpanIso (Reindex.isoBackward (d.coord h .predef) (d.coord h .string)
      ((d.decodedLeftIso h).symm.trans (e.trans (d.decodedRightIso h))))⟩

variable {Id : Type p} (c : Code U Id) (r : BendStructure.Registry Id)

/-- The ten propositions before live witness packaging; support quantification
is surjective onto exactly the semantic key image. -/
structure Law : Prop where
  names : ∀ l : (d.edge NameEdge.name).arrow.Head,
    (d.vertex .string).embed ((d.edge NameEdge.name).target l.value) =
      c.text (c.name ((d.vertex .classifier).embed ((d.edge NameEdge.name).source l.value)))
  predefined_names : ∀ u ∈ (d.vertex .class).extent, ∀ i,
    c.identifier u = some i → BendName.Same (c.name u) (r.name i)
  user_names : ∀ u ∈ (d.vertex .class).extent,
    c.identifier u = none → ¬ r.Reserved (c.name u)
  unique_identifier : ∀ u ∈ (d.vertex .class).extent, ∀ v ∈ (d.vertex .class).extent, ∀ i,
    c.identifier u = some i → c.identifier v = some i → u = v
  realized : ∀ u, u ∈ (d.vertex .predef).extent ↔
    u ∈ (d.vertex .class).extent ∧ ∃ i, c.identifier u = some i
  reserved : ∀ u, u ∈ (d.vertex .predefStr).extent ↔ ∃ i, c.text (r.name i) = u
  singleton_kind : ∀ u, u ∈ (d.vertex .sing).extent ↔
    u ∈ (d.vertex .class).extent ∧ ∃ i, c.identifier u = some i ∧ r.kind i = .singleton
  primitive_kind : ∀ u, u ∈ (d.vertex .dom).extent ↔
    u ∈ (d.vertex .class).extent ∧ ∃ i, c.identifier u = some i ∧ r.kind i = .primitive
  inclusion_names : ∀ u ∈ (d.vertex .incl).extent, BendName.Same (c.name u) (BendName.encode "isA")
  restriction : Nonempty (d.Restriction h)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem names_exact (hc : c.Valid) :
    (∀ l : (d.edge NameEdge.name).arrow.Head,
      (d.vertex .string).embed ((d.edge NameEdge.name).target l.value) =
        c.text (c.name ((d.vertex .classifier).embed ((d.edge NameEdge.name).source l.value)))) ↔
    (∀ l : ((d.diagram h).map NameEdge.name).Link,
      (((d.diagram h).map NameEdge.name).target l).val =
        (c.toContext r hc).text ((c.toContext r hc).name (((d.diagram h).map NameEdge.name).source l).val)) := by
  constructor
  · intro hn l
    obtain ⟨x,rfl⟩ := ((d.edge NameEdge.name).arrow.presentation (h.edges _)).present_surjective l
    exact (Arrow.target_action _ _ x).trans ((hn x).trans
      ((c.text_action r hc _).symm.trans (congrArg (fun u => (c.toContext r hc).text ((c.toContext r hc).name u))
        (Arrow.source_action _ _ x).symm)))
  · intro hn x
    exact (Arrow.target_action _ _ x).symm.trans
      ((hn (((d.edge NameEdge.name).arrow.presentation (h.edges _)).present x)).trans
        ((congrArg (fun u => (c.toContext r hc).text ((c.toContext r hc).name u))
          (Arrow.source_action _ _ x)).trans (c.text_action r hc _)))

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem law_exact (hc : c.Valid) : d.Law h c r ↔ NameDiscipline (c.toContext r hc) (d.diagram h) := by
  constructor
  · intro n
    refine ⟨(d.names_exact h c r hc).mp n.names,?_,?_,n.unique_identifier,n.realized,?_,
      n.singleton_kind,n.primitive_kind,?_,(d.restriction_exact h).mp n.restriction⟩
    · intro u hu i hi
      exact (BendName.same_exact _ _).mp (n.predefined_names u hu i hi)
    · intro u hu hi eq
      exact n.user_names u hu hi ((r.reserved_exact _).mpr eq)
    · intro u
      refine (n.reserved u).trans ⟨?_,?_⟩
      · rintro ⟨i,hi⟩; exact ⟨i,(c.text_action r hc (r.name i)).trans hi⟩
      · rintro ⟨i,hi⟩; exact ⟨i,(c.text_action r hc (r.name i)).symm.trans hi⟩
    · intro u hu
      have eq := (BendName.same_exact _ _).mp (n.inclusion_names u hu)
      exact eq.trans (BendName.decode_encode _)
  · intro n
    refine ⟨(d.names_exact h c r hc).mpr n.names,?_,?_,n.unique_identifier,n.realized,?_,
      n.singleton_kind,n.primitive_kind,?_,(d.restriction_exact h).mpr n.restriction⟩
    · intro u hu i hi
      exact (BendName.same_exact _ _).mpr (n.predefined_names u hu i hi)
    · intro u hu hi eq
      exact n.user_names u hu hi ((r.reserved_exact _).mp eq)
    · intro u
      refine (n.reserved u).trans ⟨?_,?_⟩
      · rintro ⟨i,hi⟩; exact ⟨i,(c.text_action r hc (r.name i)).symm.trans hi⟩
      · rintro ⟨i,hi⟩; exact ⟨i,(c.text_action r hc (r.name i)).trans hi⟩
    · intro u hu
      exact (BendName.same_exact _ _).mpr ((n.inclusion_names u hu).trans (BendName.decode_encode _).symm)


abbrev Member (n : NameNode) (u : U) := (d.vertex n).Contains u

theorem member_owned {n : NameNode} {u : U} (x : d.Member n u) : u ∈ (d.vertex n).extent :=
  ⟨x.val,x.property⟩
noncomputable def member {n : NameNode} {u : U} (hu : u ∈ (d.vertex n).extent) : d.Member n u :=
  ⟨Classical.choose hu,Classical.choose_spec hu⟩

/-- Native live directions retain actual carrier and optional identifier witnesses.
The final isomorphism is actual data, not a statement about endpoint relations. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
structure Live where
  names : ∀ l : (d.edge NameEdge.name).arrow.Head,
    (d.vertex .string).embed ((d.edge NameEdge.name).target l.value) =
      c.text (c.name ((d.vertex .classifier).embed ((d.edge NameEdge.name).source l.value)))
  predefined_names : ∀ u, d.Member .class u → ∀ i,
    c.identifier u = some i → BendName.Same (c.name u) (r.name i)
  user_names : ∀ u, d.Member .class u → c.identifier u = none → ∀ i,
    BendName.Same (r.name i) (c.name u) → False
  unique_identifier : ∀ u, d.Member .class u → ∀ v, d.Member .class v → ∀ i,
    c.identifier u = some i → c.identifier v = some i → u = v
  realized_forward : ∀ u, d.Member .predef u → d.Member .class u × {i // c.identifier u = some i}
  realized_backward : ∀ u, d.Member .class u → ∀ i, c.identifier u = some i → d.Member .predef u
  reserved_forward : ∀ u, d.Member .predefStr u → {i // c.text (r.name i) = u}
  reserved_backward : ∀ u i, c.text (r.name i) = u → d.Member .predefStr u
  singleton_forward : ∀ u, d.Member .sing u →
    d.Member .class u × {i // c.identifier u = some i ∧ r.kind i = .singleton}
  singleton_backward : ∀ u, d.Member .class u → ∀ i,
    c.identifier u = some i → r.kind i = .singleton → d.Member .sing u
  primitive_forward : ∀ u, d.Member .dom u →
    d.Member .class u × {i // c.identifier u = some i ∧ r.kind i = .primitive}
  primitive_backward : ∀ u, d.Member .class u → ∀ i,
    c.identifier u = some i → r.kind i = .primitive → d.Member .dom u
  inclusion_names : ∀ u, d.Member .incl u → BendName.Same (c.name u) (BendName.encode "isA")
  restriction : d.Restriction h

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_law_exact : Nonempty (d.Live h c r) ↔ d.Law h c r := by
  constructor
  · rintro ⟨n⟩
    refine ⟨n.names,fun u hu => n.predefined_names u (d.member hu),?_,
      fun u hu v hv => n.unique_identifier u (d.member hu) v (d.member hv),?_,?_,?_,?_,
      fun u hu => n.inclusion_names u (d.member hu),⟨n.restriction⟩⟩
    · intro u hu hi ⟨i,hn⟩
      exact n.user_names u (d.member hu) hi i hn
    · intro u
      constructor
      · intro hu
        let result := n.realized_forward u (d.member hu)
        exact ⟨d.member_owned result.1,⟨result.2.val,result.2.property⟩⟩
      · rintro ⟨hu,i,hi⟩
        exact d.member_owned (n.realized_backward u (d.member hu) i hi)
    · intro u
      constructor
      · intro hu
        exact ⟨(n.reserved_forward u (d.member hu)).val,(n.reserved_forward u (d.member hu)).property⟩
      · rintro ⟨i,hi⟩
        exact d.member_owned (n.reserved_backward u i hi)
    · intro u
      constructor
      · intro hu
        let result := n.singleton_forward u (d.member hu)
        exact ⟨d.member_owned result.1,⟨result.2.val,result.2.property⟩⟩
      · rintro ⟨hu,i,hi,hk⟩
        exact d.member_owned (n.singleton_backward u (d.member hu) i hi hk)
    · intro u
      constructor
      · intro hu
        let result := n.primitive_forward u (d.member hu)
        exact ⟨d.member_owned result.1,⟨result.2.val,result.2.property⟩⟩
      · rintro ⟨hu,i,hi,hk⟩
        exact d.member_owned (n.primitive_backward u (d.member hu) i hi hk)
  · intro n
    classical
    exact ⟨{
      names := n.names
      predefined_names := fun u hu => n.predefined_names u (d.member_owned hu)
      user_names := fun u hu hi i hn => n.user_names u (d.member_owned hu) hi ⟨i,hn⟩
      unique_identifier := fun u hu v hv => n.unique_identifier u (d.member_owned hu) v (d.member_owned hv)
      realized_forward := fun u hu =>
        let q := (n.realized u).mp (d.member_owned hu)
        ⟨d.member q.1,⟨Classical.choose q.2,Classical.choose_spec q.2⟩⟩
      realized_backward := fun u hu i hi => d.member ((n.realized u).mpr ⟨d.member_owned hu,i,hi⟩)
      reserved_forward := fun u hu =>
        let q := (n.reserved u).mp (d.member_owned hu)
        ⟨Classical.choose q,Classical.choose_spec q⟩
      reserved_backward := fun u i hi => d.member ((n.reserved u).mpr ⟨i,hi⟩)
      singleton_forward := fun u hu =>
        let q := (n.singleton_kind u).mp (d.member_owned hu)
        ⟨d.member q.1,⟨Classical.choose q.2,Classical.choose_spec q.2⟩⟩
      singleton_backward := fun u hu i hi hk => d.member ((n.singleton_kind u).mpr ⟨d.member_owned hu,i,hi,hk⟩)
      primitive_forward := fun u hu =>
        let q := (n.primitive_kind u).mp (d.member_owned hu)
        ⟨d.member q.1,⟨Classical.choose q.2,Classical.choose_spec q.2⟩⟩
      primitive_backward := fun u hu i hi hk => d.member ((n.primitive_kind u).mpr ⟨d.member_owned hu,i,hi,hk⟩)
      inclusion_names := fun u hu => n.inclusion_names u (d.member_owned hu)
      restriction := Classical.choice n.restriction }⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem live_exact (hc : c.Valid) :
    Nonempty (d.Live h c r) ↔ NameDiscipline (c.toContext r hc) (d.diagram h) :=
  (d.live_law_exact h c r).trans (d.law_exact h c r hc)


/-- The native packet's full raw map, before taking any subset/key images. -/
def rawDiagram : nameShape ⥤q (rawGraph.{u,w} U).carrier where
  obj := d.vertex
  map e := ⟨(d.edge e).arrow,rfl,rfl⟩

noncomputable def map : BendMorphism.Map BendMetamodelShape.nameShape (rawGraph.{u,w} U) :=
  BendMorphism.Map.fromPrefunctor (BendMetamodelShape.nameTo.comp d.rawDiagram)

include h in
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem admitted : Admission d.map.code where
  vertices v := h.vertices v
  arrows e := by cases e <;> exact h.edges _

noncomputable def binding : Binding.{u,w,0,0} BendMetamodelShape.nameShape U :=
  ⟨d.map,d.admitted h⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem binding_decode : BendMetamodelShape.nameFrom.comp (d.binding h).decode = d.diagram h := by
  apply Prefunctor.ext (by intro v; cases v <;> rfl)
  intro a b e
  cases e <;> rfl

end Packet

/-- Every admitted complete raw name binding has a shared-endpoint packet.
This uses full incidence, not inspection of one affine callback at many points. -/
noncomputable def ofBinding {U : Type u}
    (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) : Packet.{u,w} U where
  vertex := b.map.code.vertex
  edge := by
    intro a c e
    cases e with
    | predefStrIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .predefStrIn) (b.map.valid.1 .predefStrIn) (b.map.valid.2 .predefStrIn)
    | classIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .classIn) (b.map.valid.1 .classIn) (b.map.valid.2 .classIn)
    | mapIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .mapIn) (b.map.valid.1 .mapIn) (b.map.valid.2 .mapIn)
    | predefIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .predefIn) (b.map.valid.1 .predefIn) (b.map.valid.2 .predefIn)
    | singIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .singIn) (b.map.valid.1 .singIn) (b.map.valid.2 .singIn)
    | domIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .domIn) (b.map.valid.1 .domIn) (b.map.valid.2 .domIn)
    | inclIn => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .inclIn) (b.map.valid.1 .inclIn) (b.map.valid.2 .inclIn)
    | name => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .name) (b.map.valid.1 .name) (b.map.valid.2 .name)
    | predefName => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .predefName) (b.map.valid.1 .predefName) (b.map.valid.2 .predefName)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofBinding_valid {U : Type u} (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    (ofBinding b).Valid where
  vertices := b.admitted.vertices
  edges := by
    intro a c e
    cases e with
    | predefStrIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .predefStrIn) (b.map.valid.1 .predefStrIn) (b.map.valid.2 .predefStrIn)).symm) (b.admitted.arrows .predefStrIn)
    | classIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .classIn) (b.map.valid.1 .classIn) (b.map.valid.2 .classIn)).symm) (b.admitted.arrows .classIn)
    | mapIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .mapIn) (b.map.valid.1 .mapIn) (b.map.valid.2 .mapIn)).symm) (b.admitted.arrows .mapIn)
    | predefIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .predefIn) (b.map.valid.1 .predefIn) (b.map.valid.2 .predefIn)).symm) (b.admitted.arrows .predefIn)
    | singIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .singIn) (b.map.valid.1 .singIn) (b.map.valid.2 .singIn)).symm) (b.admitted.arrows .singIn)
    | domIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .domIn) (b.map.valid.1 .domIn) (b.map.valid.2 .domIn)).symm) (b.admitted.arrows .domIn)
    | inclIn => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .inclIn) (b.map.valid.1 .inclIn) (b.map.valid.2 .inclIn)).symm) (b.admitted.arrows .inclIn)
    | name => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .name) (b.map.valid.1 .name) (b.map.valid.2 .name)).symm) (b.admitted.arrows .name)
    | predefName => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .predefName) (b.map.valid.1 .predefName) (b.map.valid.2 .predefName)).symm) (b.admitted.arrows .predefName)


-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofBinding_map {U : Type u} (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    (ofBinding b).map.Same b.map := by
  constructor
  · intro v; rfl
  · intro e
    cases e <;> exact BendPredicateInterpretation.Edge.arrow_ofArrow _ _ _

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem ofBinding_diagram {U : Type u} (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    (ofBinding b).diagram (ofBinding_valid b) = BendMetamodelShape.nameFrom.comp b.decode :=
  ((ofBinding b).binding_decode (ofBinding_valid b)).symm.trans
    (congrArg (fun x => BendMetamodelShape.nameFrom.comp x)
      (Binding.same_decode ((ofBinding b).binding (ofBinding_valid b)) b (ofBinding_map b)))

/-- Exact mathematical image of the native primitive plus full-Graph.Same envelope.
No arbitrary-meaning invariance under span isomorphism is built into this wrapper. -/
-- [impl->req~formalcd-metamodel-disciplines~1]
def Meaning {U : Type u} {Id : Type p} (c : Code U Id) (r : BendStructure.Registry Id)
    (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) : Prop :=
  ∃ (d : Packet.{u,w} U) (h : d.Valid), d.map.Same b.map ∧ Nonempty (d.Live h c r)

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_exact {U : Type u} {Id : Type p} (c : Code U Id) (r : BendStructure.Registry Id)
    (hc : c.Valid) (b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) :
    Meaning c r b ↔ NameDiscipline (c.toContext r hc) (BendMetamodelShape.nameFrom.comp b.decode) := by
  constructor
  · rintro ⟨d,h,same,proof⟩
    have exactDiagram : d.diagram h = BendMetamodelShape.nameFrom.comp b.decode :=
      (d.binding_decode h).symm.trans
        (congrArg (fun x => BendMetamodelShape.nameFrom.comp x) (Binding.same_decode (d.binding h) b same))
    exact exactDiagram ▸ ((d.live_exact h c r hc).mp proof)
  · intro proof
    refine ⟨ofBinding b,ofBinding_valid b,ofBinding_map b,?_⟩
    apply ((ofBinding b).live_exact (ofBinding_valid b) c r hc).mpr
    exact (ofBinding_diagram b).symm ▸ proof

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem meaning_respects {U : Type u} {Id : Type p} (c : Code U Id) (r : BendStructure.Registry Id)
    (b z : Binding.{u,w,0,0} BendMetamodelShape.nameShape U) (same : b.map.Same z.map) :
    Meaning c r b ↔ Meaning c r z := by
  have hm := (BendMorphism.Map.same_iff_eq b.map z.map).mp same
  cases b; cases z; cases hm
  rfl


/-- Every ordinary context at the fixed registry is represented, with exactly
its string action, decoded names and optional identifiers. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem every_context {U : Type u} {Id : Type p} (r : BendStructure.Registry Id)
    (c : NameContext r.decode U) :
    (ofContext c).toContext r (ofContext_valid c) = c := by
  cases c with
  | mk text name identifier =>
    dsimp only [ofContext,Code.toContext]
    congr 1
    · apply Function.Embedding.ext
      intro n
      exact congrArg text (BendName.decode_encode n)
    · funext u
      exact BendName.decode_encode (name u)

/-- The selected name discipline respects original-link-preserving isomorphism
at identical ambient subsets. This is proved for its ten clauses; no closure law
for arbitrary predicate meanings is assumed. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem selected_iso {U : Type u} {R : FormalCD.Registry.{p}} (c : NameContext R U)
    (d : nameShape ⥤q Predicates.semanticGraph.{u,w} U)
    (e : nameShape ⥤q Predicates.semanticGraph.{u,w'} U)
    (vertices : d.obj = e.obj)
    (arrows : ∀ {x y} (f : x ⟶ y), Nonempty (Span.Iso
      (Binding.relocate (d.map f) (congrFun vertices x) (congrFun vertices y)) (e.map f))) :
    NameDiscipline c d ↔ NameDiscipline c e := by
  classical
  rcases d with ⟨dv,de⟩
  rcases e with ⟨ev,ee⟩
  dsimp only at vertices
  cases vertices
  have iso : ∀ {x y} (f : x ⟶ y), Span.Iso (de f) (ee f) := fun f => Classical.choice (arrows f)
  have left := ((iso NameEdge.predefIn).comp (iso NameEdge.classIn)).comp (iso NameEdge.name)
  have right := (iso NameEdge.predefName).comp (iso NameEdge.predefStrIn)
  constructor
  · intro h
    refine ⟨?_,h.predefined_names,h.user_names,h.unique_identifier,h.realized,h.reserved,
      h.singleton_kind,h.primitive_kind,h.inclusion_names,?_⟩
    · intro l
      have hn := h.names ((iso NameEdge.name).symm.equiv l)
      simpa only [(iso NameEdge.name).symm.target_eq l,
        (iso NameEdge.name).symm.source_eq l] using hn
    · obtain ⟨square⟩ := h.restriction
      exact ⟨left.symm.trans (square.trans right)⟩
  · intro h
    refine ⟨?_,h.predefined_names,h.user_names,h.unique_identifier,h.realized,h.reserved,
      h.singleton_kind,h.primitive_kind,h.inclusion_names,?_⟩
    · intro l
      have hn := h.names ((iso NameEdge.name).equiv l)
      simpa only [(iso NameEdge.name).target_eq l,(iso NameEdge.name).source_eq l] using hn
    · obtain ⟨square⟩ := h.restriction
      exact ⟨left.trans (square.trans right.symm)⟩

-- [impl->req~formalcd-metamodel-disciplines~1]
noncomputable def represent {U : Type u}
    (d : nameShape ⥤q Predicates.semanticGraph.{u,w} U) :
    Binding.{u,w,0,0} BendMetamodelShape.nameShape U :=
  (BendAmbientGraph.represent d).precompose BendMetamodelShape.nameEquiv.toMap

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem from_original_total :
    BendMetamodelShape.nameFrom.comp BendMetamodelShape.nameEquiv.toMap.toPrefunctor =
      BendMorphism.Graph.fromOriginal nameShape := by
  unfold BendMetamodelShape.nameFrom BendMetamodelShape.Bridge.backward
  rw [Prefunctor.comp_assoc,← BendMorphism.Map.to_comp,
    BendMetamodelShape.nameEquiv.right_inverse,BendMorphism.Map.to_id,Prefunctor.comp_id]

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem represent_decode {U : Type u}
    (d : nameShape ⥤q Predicates.semanticGraph.{u,w} U) :
    BendMetamodelShape.nameFrom.comp (represent d).decode =
      BendAmbientGraph.decodeOriginal (BendAmbientGraph.represent d) := by
  unfold represent
  rw [Binding.decode_precompose,← Prefunctor.comp_assoc,from_original_total]
  rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem representation_exact {U : Type u} {Id : Type p} (c : Code U Id)
    (r : BendStructure.Registry Id) (hc : c.Valid)
    (d : nameShape ⥤q Predicates.semanticGraph.{u,w} U) :
    Meaning c r (represent d) ↔ NameDiscipline (c.toContext r hc) d := by
  rw [meaning_exact c r hc,represent_decode]
  exact selected_iso _ _ d (funext (BendAmbientGraph.represent_vertex d))
    (fun e => ⟨Arrow.typedIso (BendAmbientGraph.represent_edge d e)⟩)

/-- Every ordinary bounded diagram is represented with its exact vertex extents,
all original link identities and exactly its name-discipline truth. -/
-- [proof->req~formalcd-metamodel-disciplines~1]
theorem every_diagram {U : Type u} {Id : Type p} (c : Code U Id)
    (r : BendStructure.Registry Id) (hc : c.Valid)
    (d : nameShape ⥤q Predicates.semanticGraph.{u,w} U) :
    ∃ b : Binding.{u,w,0,0} BendMetamodelShape.nameShape U,
      (∀ x, (BendMetamodelShape.nameFrom.comp b.decode).obj x = d.obj x) ∧
      (∀ {x y} (e : x ⟶ y), Nonempty (Span.Iso
        (Arrow.ambient ((BendMetamodelShape.nameFrom.comp b.decode).map e))
        (Arrow.ambient (d.map e)))) ∧
      (Meaning c r b ↔ NameDiscipline (c.toContext r hc) d) := by
  refine ⟨represent d,?_,?_,representation_exact c r hc d⟩
  · rw [represent_decode]
    exact BendAmbientGraph.represent_vertex d
  · rw [represent_decode]
    exact fun e => ⟨BendAmbientGraph.represent_edge d e⟩

end FormalCD.BendNameDiscipline
