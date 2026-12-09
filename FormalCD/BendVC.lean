module

public import FormalCD.Telematics.VC
public import FormalCD.BendInteger
public import FormalCD.BendIntegerOrder
public import FormalCD.BendVocabulary
public import DPGraph.BendPredicateInterpretation

/-!
# Guarded version comparison on complete admitted presentations

SoSyM Figure 8 line 9 and §4.2.3, Figure 21a–b/§6.1.2 and Appendix 6;
Q7 selects display.version ≥ server.version, with equality and absent-server
vacuity. Integer-domain equality remains mandatory even when there is no server.
The native packet retains all four vertices, all four arrows and their original
semantic link keys. The mathematical ambient and link universes are independent;
native Bend retains one Data universe. Live witnesses describe fixed functions
and are not an executable choice principle for arbitrary predicates.

The extensional interpretation retains its ordinary single-callback interface.
Extraction is a separate live proof protocol: four independently supplied full
binding-equality callbacks and repeated endpoint/injectivity certificates concern
one fixed admitted packet. Their existence is proved equivalent to the unchanged
meaning and actual formula satisfaction. This does not assert a native operation
that copies one affine satisfaction witness into the extraction protocol.
-/

@[expose] public section
universe u w w' v e
namespace FormalCD.BendVC
open CategoryTheory DPGraph DPGraph.BendAmbientGraph DPGraph.BendPredicateInterpretation
open FormalCD.Telematics

-- [impl->req~formalcd-vc-semantics~1]
inductive EdgeId where
  | server | i1 | i2 | version
  deriving DecidableEq

def source : EdgeId → Telematics.Node
  | .server => .display
  | .i1 => .ecu
  | .i2 => .display
  | .version => .comp

def target : EdgeId → Telematics.Node
  | .server => .ecu
  | .i1 | .i2 => .comp
  | .version => .int

def shape : BendMorphism.Graph := ⟨Telematics.Node,EdgeId,source,target⟩

-- [proof->req~formalcd-vc-semantics~1]
def shapeEquiv : BendPredicateSignature.GraphEquiv shape (BendMorphism.Graph.ofQuiver vcShape) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .server => ⟨.display,.ecu,.server⟩
        | .i1 => ⟨.ecu,.comp,.i1⟩
        | .i2 => ⟨.display,.comp,.i2⟩
        | .version => ⟨.comp,.int,.version⟩
      invFun e := by
        rcases e with ⟨a,b,e⟩
        cases e with
        | server => exact .server
        | i1 => exact .i1
        | i2 => exact .i2
        | version => exact .version
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩; cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl

def toOriginal : shape.carrier ⥤q vcShape :=
  shapeEquiv.toMap.toPrefunctor.comp (BendMorphism.Graph.toOriginal vcShape)
def fromOriginal : vcShape ⥤q shape.carrier :=
  (BendMorphism.Graph.fromOriginal vcShape).comp shapeEquiv.fromMap.toPrefunctor

-- [proof->req~formalcd-vc-semantics~1]
theorem native_roundtrip : toOriginal.comp fromOriginal = Prefunctor.id shape.carrier := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (BendMorphism.Graph.toOriginal vcShape),
    BendMorphism.Graph.flattened_roundtrip,Prefunctor.id_comp,← BendMorphism.Map.to_comp,
    shapeEquiv.left_inverse,BendMorphism.Map.to_id]

-- [proof->req~formalcd-vc-semantics~1]
theorem original_roundtrip : fromOriginal.comp toOriginal = Prefunctor.id vcShape := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc shapeEquiv.fromMap.toPrefunctor,
    ← BendMorphism.Map.to_comp,shapeEquiv.right_inverse,BendMorphism.Map.to_id,
    Prefunctor.id_comp,BendMorphism.Graph.original_roundtrip]

/-- The indexed mathematical form of the native four-vertex/four-edge product. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Packet (U : Type u) where
  vertex : Telematics.Node → Vertex U
  edge : ∀ {a b : Telematics.Node}, Telematics.VCEdge a b → BendPredicateInterpretation.Edge.{u,w} (vertex a) (vertex b)

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U)

structure Valid : Prop where
  vertices : ∀ v, (d.vertex v).Valid
  edges : ∀ {a b} (e : Telematics.VCEdge a b), (d.edge e).Valid

noncomputable def diagram (h : d.Valid) : vcShape ⥤q Predicates.semanticGraph.{u,w} U where
  obj v := (d.vertex v).extent
  map e := (d.edge e).arrow.decode (h.edges e)

end Packet

namespace Support
variable {U : Type u} {A C B : Vertex U}

/-- Actual inclusion and version links, with their matching intermediate object. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Inherited (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B)
    (a : A.Carrier) (n : BendInteger.Integer) where
  inclusionLink : inc.Support
  versionLink : version.Support
  source_eq : inc.source inclusionLink = a
  matching : inc.target inclusionLink = version.source versionLink
  decoded : n = r.decode (B.embed (version.target versionLink))

-- [proof->req~formalcd-vc-semantics~1]
theorem inherited_exact (r : BendInteger.Code U) (hr : r.Valid)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B)
    (hi : inc.Valid) (hv : version.Valid) (a : A.Carrier) (n : BendInteger.Integer) :
    Nonempty (Inherited r inc version a n) ↔
      Telematics.InheritedVersion (r.toOrdinary hr) (inc.arrow.decode hi) (version.arrow.decode hv)
        (A.extentEquiv hi.source_valid a) (BendInteger.toInt n) := by
  constructor
  · rintro ⟨⟨i,v,hs,hm,hn⟩⟩
    refine ⟨(inc.arrow.presentation hi).present ⟨i⟩,
      (version.arrow.presentation hv).present ⟨v⟩,?_,?_,?_⟩
    · apply Subtype.ext
      exact (inc.arrow.source_action hi ⟨i⟩).trans (congrArg A.embed hs)
    · apply Subtype.ext
      exact (version.arrow.source_action hv ⟨v⟩).trans
        ((congrArg C.embed hm.symm).trans (inc.arrow.target_action hi ⟨i⟩).symm)
    · change BendInteger.toInt (r.decode _) = BendInteger.toInt n
      rw [version.arrow.target_action hv ⟨v⟩]
      exact congrArg BendInteger.toInt hn.symm
  · rintro ⟨i,v,hs,hm,hn⟩
    obtain ⟨⟨i⟩,rfl⟩ := (inc.arrow.presentation hi).present_surjective i
    obtain ⟨⟨v⟩,rfl⟩ := (version.arrow.presentation hv).present_surjective v
    refine ⟨⟨i,v,?_,?_,?_⟩⟩
    · apply hi.source_valid
      exact (inc.arrow.source_action hi ⟨i⟩).symm.trans (congrArg Subtype.val hs)
    · apply hi.target_valid
      exact (inc.arrow.target_action hi ⟨i⟩).symm.trans
        ((congrArg Subtype.val hm).symm.trans (version.arrow.source_action hv ⟨v⟩))
    · apply BendInteger.integerEquiv.injective
      change BendInteger.toInt n = BendInteger.toInt (r.decode _)
      symm
      change BendInteger.toInt (r.decode _) = BendInteger.toInt n at hn
      rwa [version.arrow.target_action hv ⟨v⟩] at hn

/-- Ambient Arrow getters wrap hidden supports and keys. This is the actual
carrier used by Raw.display/ecu; wrapping adds no semantic identity. -/
def box (e : BendPredicateInterpretation.Edge.{u,w} A C) : BendPredicateInterpretation.Edge.{u,w} A C where
  Support := Box e.Support
  Identity := Box e.Identity
  source x := e.source x.value
  target x := e.target x.value
  key x := ⟨e.key x.value⟩

theorem box_valid (e : BendPredicateInterpretation.Edge.{u,w} A C) (h : e.Valid) : (box e).Valid where
  source_valid := h.source_valid
  target_valid := h.target_valid
  source_respects x y eq := h.source_respects ⟨x.value.value⟩ ⟨y.value.value⟩ (congrArg Box.mk (congrArg (fun z => z.value.value) eq))
  target_respects x y eq := h.target_respects ⟨x.value.value⟩ ⟨y.value.value⟩ (congrArg Box.mk (congrArg (fun z => z.value.value) eq))

-- [proof->req~formalcd-vc-semantics~1]
def inheritedBoxEquiv (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (a : A.Carrier) (n : BendInteger.Integer) :
    Inherited r (box inc) (box version) a n ≃ Inherited r inc version a n where
  toFun x := ⟨x.inclusionLink.value,x.versionLink.value,x.source_eq,x.matching,x.decoded⟩
  invFun x := ⟨⟨x.inclusionLink⟩,⟨x.versionLink⟩,x.source_eq,x.matching,x.decoded⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end Support

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U)

/-- The generic witness model instantiated at native Raw's boxed Arrow.Head. -/
def box : Packet.{u,w} U where
  vertex := d.vertex
  edge e := Support.box (d.edge e)

theorem box_valid (h : d.Valid) : d.box.Valid where
  vertices := h.vertices
  edges e := Support.box_valid (d.edge e) (h.edges e)

def select : (e : EdgeId) → Telematics.VCEdge (source e) (target e)
  | .server => .server
  | .i1 => .i1
  | .i2 => .i2
  | .version => .version

def map : BendMorphism.Map shape (rawGraph.{u,w} U) where
  code.vertex := d.vertex
  code.edge e := (d.edge (select e)).arrow
  valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩

def binding (h : d.Valid) : Binding.{u,w,0,0} shape U where
  map := d.map
  admitted.vertices := h.vertices
  admitted.arrows e := h.edges (select e)

-- [proof->req~formalcd-vc-semantics~1]
theorem binding_decode (h : d.Valid) : fromOriginal.comp (d.binding h).decode = d.diagram h := by
  apply Prefunctor.ext (F := fromOriginal.comp (d.binding h).decode) (G := d.diagram h) (fun _ => rfl)
  intro a b e
  cases e <;> rfl

/-- Predicate truth before native live-resource packaging. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Law (r : BendInteger.Code U) : Prop where
  domain : (d.vertex .int).extent = r.domain.extent
  comparison : ∀ s : (d.edge Telematics.VCEdge.server).Support,
    ∀ nd ne : BendInteger.Integer,
    Nonempty (Support.Inherited r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version)
      ((d.edge Telematics.VCEdge.server).source s) nd) →
    Nonempty (Support.Inherited r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version)
      ((d.edge Telematics.VCEdge.server).target s) ne) →
    BendInteger.toInt ne ≤ BendInteger.toInt nd

-- [proof->req~formalcd-vc-semantics~1]
theorem source_present (h : d.Valid) (s : (d.edge Telematics.VCEdge.server).Support) :
    ((d.diagram h).map Telematics.VCEdge.server).source
      (((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present ⟨s⟩) =
    (d.vertex .display).extentEquiv (h.vertices _) ((d.edge Telematics.VCEdge.server).source s) :=
  Subtype.ext ((d.edge Telematics.VCEdge.server).arrow.source_action (h.edges _) ⟨s⟩)

-- [proof->req~formalcd-vc-semantics~1]
theorem target_present (h : d.Valid) (s : (d.edge Telematics.VCEdge.server).Support) :
    ((d.diagram h).map Telematics.VCEdge.server).target
      (((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present ⟨s⟩) =
    (d.vertex .ecu).extentEquiv (h.vertices _) ((d.edge Telematics.VCEdge.server).target s) :=
  Subtype.ext ((d.edge Telematics.VCEdge.server).arrow.target_action (h.edges _) ⟨s⟩)

-- [proof->req~formalcd-vc-semantics~1]
theorem law_exact (h : d.Valid) (r : BendInteger.Code U) (hr : r.Valid) :
    d.Law r ↔ Telematics.VCMeaning (r.toOrdinary hr) (d.diagram h) := by
  constructor
  · intro law
    refine ⟨law.domain.trans (r.domain_exact hr),?_⟩
    intro s nd ne hd he
    obtain ⟨⟨s⟩,rfl⟩ := ((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present_surjective s
    rw [d.source_present h s] at hd
    rw [d.target_present h s] at he
    have hd' := (Support.inherited_exact r hr (d.edge Telematics.VCEdge.i2)
      (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)
      ((d.edge Telematics.VCEdge.server).source s) (BendInteger.fromInt nd)).mpr (by
        simpa only [diagram,BendPredicateInterpretation.Edge.arrow,BendInteger.to_from] using hd)
    have he' := (Support.inherited_exact r hr (d.edge Telematics.VCEdge.i1)
      (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)
      ((d.edge Telematics.VCEdge.server).target s) (BendInteger.fromInt ne)).mpr (by
        simpa only [diagram,BendPredicateInterpretation.Edge.arrow,BendInteger.to_from] using he)
    simpa only [BendInteger.to_from] using law.comparison s _ _ hd' he'
  · intro law
    refine ⟨law.1.trans (r.domain_exact hr).symm,?_⟩
    intro s nd ne hd he
    apply law.2 (((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present ⟨s⟩)
    · rw [d.source_present h s]
      exact (Support.inherited_exact r hr _ _ (h.edges _) (h.edges _) _ _).mp hd
    · rw [d.target_present h s]
      exact (Support.inherited_exact r hr _ _ (h.edges _) (h.edges _) _ _).mp he

end Packet

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U)

/-- The native VC certificate: the complete integer-domain correspondence and
actual comparisons of actual inherited-link witnesses. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Live (r : BendInteger.Code U) where
  domain : Vertex.SameExtent (d.vertex .int) r.domain
  comparison : ∀ s : (d.edge Telematics.VCEdge.server).Support,
    ∀ nd ne : BendInteger.Integer,
    Support.Inherited r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version)
      ((d.edge Telematics.VCEdge.server).source s) nd →
    Support.Inherited r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version)
      ((d.edge Telematics.VCEdge.server).target s) ne →
    BendIntegerOrder.Leq ne nd

-- [proof->req~formalcd-vc-semantics~1]
theorem live_law (r : BendInteger.Code U) : Nonempty (d.Live r) ↔ d.Law r := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.domain.extent_eq,?_⟩
    rintro s nd ne ⟨hd⟩ ⟨he⟩
    exact (BendIntegerOrder.le_exact ne nd).mp ⟨h.comparison s nd ne hd he⟩
  · intro h
    classical
    exact ⟨⟨Vertex.sameExtentOfEq h.domain,fun s nd ne hd he =>
      Classical.choice ((BendIntegerOrder.le_exact ne nd).mpr (h.comparison s nd ne ⟨hd⟩ ⟨he⟩))⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem box_live_exact (r : BendInteger.Code U) : Nonempty (d.box.Live r) ↔ Nonempty (d.Live r) := by
  constructor
  · rintro ⟨v⟩
    exact ⟨⟨v.domain,fun s nd ne hd he => v.comparison ⟨s⟩ nd ne
      ((Support.inheritedBoxEquiv r _ _ _ _).symm hd) ((Support.inheritedBoxEquiv r _ _ _ _).symm he)⟩⟩
  · rintro ⟨v⟩
    exact ⟨⟨v.domain,fun s nd ne hd he => v.comparison s.value nd ne
      (Support.inheritedBoxEquiv r _ _ _ _ hd) (Support.inheritedBoxEquiv r _ _ _ _ he)⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem live_exact (h : d.Valid) (r : BendInteger.Code U) (hr : r.Valid) :
    Nonempty (d.Live r) ↔ Telematics.VCMeaning (r.toOrdinary hr) (d.diagram h) :=
  (d.live_law r).trans (d.law_exact h r hr)

-- [proof->req~formalcd-vc-semantics~1]
theorem absent_server (_h : d.Valid) (r : BendInteger.Code U) (hr : r.Valid)
    (empty : IsEmpty (d.edge Telematics.VCEdge.server).Support) :
    Nonempty (d.Live r) ↔ (d.vertex .int).extent = (r.toOrdinary hr).domain := by
  rw [d.live_law]
  constructor
  · intro law; exact law.domain.trans (r.domain_exact hr)
  · intro domain
    exact ⟨domain.trans (r.domain_exact hr).symm,fun s => (empty.false s).elim⟩

end Packet

namespace Support
variable {U : Type u} {A C B : Vertex U}

-- [impl->req~formalcd-vc-semantics~1]
structure Value (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (a : A.Carrier) where
  integer : BendInteger.Integer
  witness : Inherited r inc version a integer
  unique : ∀ m, Inherited r inc version a m → m = integer

-- [proof->req~formalcd-vc-semantics~1]
theorem value_unique (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (a : A.Carrier)
    (x y : Value r inc version a) : x.integer = y.integer := y.unique _ x.witness

variable (r : BendInteger.Code U) (hr : r.Valid)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B)
    (hi : inc.Valid) (hv : version.Valid)
    (included : Predicates.Inclusion (inc.arrow.decode hi))
    (total : Predicates.Total (version.arrow.decode hv))
    (single : Predicates.SingleValued (version.arrow.decode hv))

include single

/-- The chosen ordinary value is unique, so its choice of link cannot affect
any native Value witness. No native choice operator is inferred. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem inherited_iff_value (a : A.Carrier) (n : BendInteger.Integer) :
    Nonempty (Inherited r inc version a n) ↔ BendInteger.toInt n =
      Telematics.versionValue (r.toOrdinary hr) (version.arrow.decode hv) total
        (Telematics.asComponent included (A.extentEquiv hi.source_valid a)) :=
  (inherited_exact r hr inc version hi hv a n).trans
    (Telematics.inherited_iff_value (r.toOrdinary hr) _ _ included total single _ _)

-- [proof->req~formalcd-vc-semantics~1]
theorem value_action (a : A.Carrier) (v : Value r inc version a) :
    BendInteger.toInt v.integer =
      Telematics.versionValue (r.toOrdinary hr) (version.arrow.decode hv) total
        (Telematics.asComponent included (A.extentEquiv hi.source_valid a)) :=
  (inherited_iff_value r hr inc version hi hv included total single a v.integer).mp ⟨v.witness⟩

include hr hi hv included total

/-- Existing inclusion and total/single laws supply exactly the native live
functional navigation packet. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem values_exist : Nonempty (∀ a : A.Carrier, Value r inc version a) := by
  classical
  refine ⟨fun a => ?_⟩
  let n := BendInteger.fromInt (Telematics.versionValue (r.toOrdinary hr) (version.arrow.decode hv) total
    (Telematics.asComponent included (A.extentEquiv hi.source_valid a)))
  have hn := (inherited_iff_value r hr inc version hi hv included total single a n).mpr
    (BendInteger.to_from _)
  refine ⟨n,Classical.choice hn,?_⟩
  intro m hm
  apply BendInteger.integerEquiv.injective
  exact ((inherited_iff_value r hr inc version hi hv included total single a m).mp ⟨hm⟩).trans
    (BendInteger.to_from _).symm

end Support

/-- Full incidence turns every admitted raw VC binding into the explicit packet.
This mathematical construction is not a native copying operation on callbacks. -/
-- [impl->req~formalcd-vc-semantics~1]
noncomputable def ofBinding {U : Type u} (b : Binding.{u,w,0,0} shape U) : Packet.{u,w} U where
  vertex := b.map.code.vertex
  edge := by
    intro a c e
    cases e with
    | server => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .server) (b.map.valid.1 .server) (b.map.valid.2 .server)
    | i1 => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .i1) (b.map.valid.1 .i1) (b.map.valid.2 .i1)
    | i2 => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .i2) (b.map.valid.1 .i2) (b.map.valid.2 .i2)
    | version => exact BendPredicateInterpretation.Edge.ofArrow (b.map.code.edge .version) (b.map.valid.1 .version) (b.map.valid.2 .version)

-- [proof->req~formalcd-vc-semantics~1]
theorem ofBinding_valid {U : Type u} (b : Binding.{u,w,0,0} shape U) : (ofBinding b).Valid where
  vertices := b.admitted.vertices
  edges := by
    intro a c e
    cases e with
    | server => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .server) (b.map.valid.1 .server) (b.map.valid.2 .server)).symm) (b.admitted.arrows .server)
    | i1 => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .i1) (b.map.valid.1 .i1) (b.map.valid.2 .i1)).symm) (b.admitted.arrows .i1)
    | i2 => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .i2) (b.map.valid.1 .i2) (b.map.valid.2 .i2)).symm) (b.admitted.arrows .i2)
    | version => exact Eq.mp (congrArg Arrow.Valid (BendPredicateInterpretation.Edge.arrow_ofArrow (b.map.code.edge .version) (b.map.valid.1 .version) (b.map.valid.2 .version)).symm) (b.admitted.arrows .version)

-- [proof->req~formalcd-vc-semantics~1]
theorem ofBinding_map {U : Type u} (b : Binding.{u,w,0,0} shape U) :
    (ofBinding b).map.Same b.map := by
  constructor
  · intro v; rfl
  · intro e
    cases e <;> exact BendPredicateInterpretation.Edge.arrow_ofArrow _ _ _

-- [proof->req~formalcd-vc-semantics~1]
theorem ofBinding_diagram {U : Type u} (b : Binding.{u,w,0,0} shape U) :
    (ofBinding b).diagram (ofBinding_valid b) = fromOriginal.comp b.decode :=
  ((ofBinding b).binding_decode (ofBinding_valid b)).symm.trans
    (congrArg (fun x => fromOriginal.comp x)
      (Binding.same_decode ((ofBinding b).binding (ofBinding_valid b)) b (ofBinding_map b)))

/-- Native full-binding equality envelope around the actual admitted primitive.
The witness retains all vertex and arrow actions. -/
-- [impl->req~formalcd-vc-semantics~1]
def Meaning {U : Type u} (r : BendInteger.Code U)
    (b : BendMorphism.Code shape (rawGraph.{u,w} U)) : Prop :=
  ∃ (d : Packet.{u,w} U) (_h : d.Valid), d.map.code.Same b ∧ Nonempty (d.box.Live r)

-- [proof->req~formalcd-vc-semantics~1]
theorem meaning_exact {U : Type u} (r : BendInteger.Code U) (hr : r.Valid)
    (b : Binding.{u,w,0,0} shape U) :
    Meaning r b.map.code ↔ Telematics.VCMeaning (r.toOrdinary hr) (fromOriginal.comp b.decode) := by
  constructor
  · rintro ⟨d,h,same,proof⟩
    have exactDiagram : d.diagram h = fromOriginal.comp b.decode :=
      (d.binding_decode h).symm.trans
        (congrArg (fun x => fromOriginal.comp x) (Binding.same_decode (d.binding h) b same))
    exact exactDiagram ▸ ((d.live_exact h r hr).mp ((d.box_live_exact r).mp proof))
  · intro proof
    refine ⟨ofBinding b,ofBinding_valid b,ofBinding_map b,?_⟩
    apply ((ofBinding b).box_live_exact r).mpr
    apply ((ofBinding b).live_exact (ofBinding_valid b) r hr).mpr
    exact (ofBinding_diagram b).symm ▸ proof

-- [proof->req~dpgraph-interpretation~1]
theorem meaning_respects {U : Type u} (r : BendInteger.Code U)
    (a b : BendMorphism.Code shape (rawGraph.{u,w} U)) (same : a.Same b) :
    Meaning r a ↔ Meaning r b := by
  have equal := (BendMorphism.Code.same_iff_eq a b).mp same
  cases equal
  rfl

/-- This particular relation preserves both original inherited links under a
link-preserving isomorphism. It does not quotient arbitrary predicate meanings. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem inherited_iso {U : Type u} (r : IntegerRealization U) {A C B : Set U}
    {i : Span.{u,u,max u w} A C} {v : Span.{u,u,max u w} C B}
    {i' : Span.{u,u,max u w'} A C} {v' : Span.{u,u,max u w'} C B}
    (ei : Span.Iso i i') (ev : Span.Iso v v') (a : A) (n : Int) :
    Telematics.InheritedVersion r i v a n ↔ Telematics.InheritedVersion r i' v' a n := by
  constructor
  · rintro ⟨x,y,hs,hm,hn⟩
    exact ⟨ei.equiv x,ev.equiv y,(ei.source_eq x).trans hs,
      (ev.source_eq y).trans (hm.trans (ei.target_eq x).symm),
      (congrArg (fun b : B => r.decode b.val) (ev.target_eq y)).trans hn⟩
  · rintro ⟨x,y,hs,hm,hn⟩
    exact ⟨ei.symm.equiv x,ev.symm.equiv y,(ei.symm.source_eq x).trans hs,
      (ev.symm.source_eq y).trans (hm.trans (ei.symm.target_eq x).symm),
      (congrArg (fun b : B => r.decode b.val) (ev.symm.target_eq y)).trans hn⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem selected_iso {U : Type u} (r : IntegerRealization U)
    (d : vcShape ⥤q Predicates.semanticGraph.{u,w} U)
    (e : vcShape ⥤q Predicates.semanticGraph.{u,w'} U)
    (vertices : d.obj = e.obj)
    (arrows : ∀ {x y} (f : x ⟶ y), Nonempty (Span.Iso
      (Binding.relocate (d.map f) (congrFun vertices x) (congrFun vertices y)) (e.map f))) :
    Telematics.VCMeaning r d ↔ Telematics.VCMeaning r e := by
  classical
  rcases d with ⟨dv,de⟩
  rcases e with ⟨ev,ee⟩
  dsimp only at vertices
  cases vertices
  have iso : ∀ {x y} (f : x ⟶ y), Span.Iso (de f) (ee f) := fun f => Classical.choice (arrows f)
  constructor
  · rintro ⟨domain,h⟩
    refine ⟨domain,?_⟩
    intro s nd ne hd he
    apply h ((iso Telematics.VCEdge.server).symm.equiv s) nd ne
    · rw [(iso Telematics.VCEdge.server).symm.source_eq s]
      exact (inherited_iso r (iso Telematics.VCEdge.i2) (iso Telematics.VCEdge.version) _ _).mpr hd
    · rw [(iso Telematics.VCEdge.server).symm.target_eq s]
      exact (inherited_iso r (iso Telematics.VCEdge.i1) (iso Telematics.VCEdge.version) _ _).mpr he
  · rintro ⟨domain,h⟩
    refine ⟨domain,?_⟩
    intro s nd ne hd he
    apply h ((iso Telematics.VCEdge.server).equiv s) nd ne
    · rw [(iso Telematics.VCEdge.server).source_eq s]
      exact (inherited_iso r (iso Telematics.VCEdge.i2) (iso Telematics.VCEdge.version) _ _).mp hd
    · rw [(iso Telematics.VCEdge.server).target_eq s]
      exact (inherited_iso r (iso Telematics.VCEdge.i1) (iso Telematics.VCEdge.version) _ _).mp he

-- [impl->req~formalcd-vc-semantics~1]
noncomputable def represent {U : Type u} (d : vcShape ⥤q Predicates.semanticGraph.{u,w} U) :
    Binding.{u,w,0,0} shape U := (BendAmbientGraph.represent d).precompose shapeEquiv.toMap

-- [proof->req~formalcd-vc-semantics~1]
theorem from_original_total : fromOriginal.comp shapeEquiv.toMap.toPrefunctor =
    BendMorphism.Graph.fromOriginal vcShape := by
  unfold fromOriginal
  rw [Prefunctor.comp_assoc,← BendMorphism.Map.to_comp,shapeEquiv.right_inverse,
    BendMorphism.Map.to_id,Prefunctor.comp_id]

-- [proof->req~formalcd-vc-semantics~1]
theorem represent_decode {U : Type u} (d : vcShape ⥤q Predicates.semanticGraph.{u,w} U) :
    fromOriginal.comp (represent d).decode = BendAmbientGraph.decodeOriginal (BendAmbientGraph.represent d) := by
  unfold represent
  rw [Binding.decode_precompose,← Prefunctor.comp_assoc,from_original_total]
  rfl

-- [proof->req~formalcd-vc-semantics~1]
theorem representation_exact {U : Type u} (r : BendInteger.Code U) (hr : r.Valid)
    (d : vcShape ⥤q Predicates.semanticGraph.{u,w} U) :
    Meaning r (represent d).map.code ↔ Telematics.VCMeaning (r.toOrdinary hr) d := by
  rw [meaning_exact r hr,represent_decode]
  exact selected_iso _ _ d (funext (BendAmbientGraph.represent_vertex d))
    (fun e => ⟨Arrow.typedIso (BendAmbientGraph.represent_edge d e)⟩)

-- [proof->req~formalcd-vc-semantics~1]
theorem every_diagram {U : Type u} (r : BendInteger.Code U) (hr : r.Valid)
    (d : vcShape ⥤q Predicates.semanticGraph.{u,w} U) :
    ∃ b : Binding.{u,w,0,0} shape U,
      (∀ x, (fromOriginal.comp b.decode).obj x = d.obj x) ∧
      (∀ {x y} (e : x ⟶ y), Nonempty (Span.Iso
        (Arrow.ambient ((fromOriginal.comp b.decode).map e)) (Arrow.ambient (d.map e)))) ∧
      (Meaning r b.map.code ↔ Telematics.VCMeaning (r.toOrdinary hr) d) := by
  refine ⟨represent d,?_,?_,representation_exact r hr d⟩
  · intro x
    rw [represent_decode]
    exact BendAmbientGraph.represent_vertex d x
  · intro x y e
    rw [represent_decode]
    exact ⟨BendAmbientGraph.represent_edge d e⟩


namespace Support
variable {U : Type u} {A B : Vertex U} (e : BendPredicateInterpretation.Edge.{u,w} A B)

def raw : Span.{u,u,max u w} A.Carrier B.Carrier := ⟨e.Support,e.source,e.target⟩

def presentation (h : e.Valid) : BendSupport.Presentation (raw e) e.Identity where
  key := e.key
  source_respects x y eq := h.source_respects ⟨x⟩ ⟨y⟩ (congrArg Box.mk eq)
  target_respects x y eq := h.target_respects ⟨x⟩ ⟨y⟩ (congrArg Box.mk eq)

/-- Wrapping hidden native carriers changes neither keys nor endpoints. -/
-- [proof->req~formalcd-vc-semantics~1]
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

noncomputable def decodeIso (h : e.Valid) : Span.Iso
    (BendInclusion.ambientSpan (presentation e h) A.embed B.embed) (e.arrow.decode h) where
  equiv := (wrap e h).toSpanIso.equiv
  source_eq x := Subtype.ext (congrArg A.embed ((wrap e h).toSpanIso.source_eq x))
  target_eq x := Subtype.ext (congrArg B.embed ((wrap e h).toSpanIso.target_eq x))

-- [proof->req~formalcd-vc-semantics~1]
theorem inclusion_exact (h : e.Valid) :
    Nonempty (BendInclusion.Inclusion (presentation e h) A.embed B.embed) ↔
      Predicates.Inclusion (e.arrow.decode h) :=
  (BendInclusion.ambient_exact (presentation e h) ⟨A.embed,h.source_valid⟩ ⟨B.embed,h.target_valid⟩).trans
    (Predicates.inclusion_iff (decodeIso e h))

-- [proof->req~formalcd-vc-semantics~1]
theorem multiplicity_exact (h : e.Valid) (range : Predicates.Range) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity range (presentation e h)) ↔
      Predicates.TargetMultiplicity range (e.arrow.decode h) :=
  (BendMultiplicityBounds.target_exact range (presentation e h)).trans
    ((Predicates.targetMultiplicity_iff range (wrap e h).toSpanIso).trans
      (Reindex.targetMultiplicity range (e.semantic h)
        (A.extentEquiv h.source_valid) (B.extentEquiv h.target_valid)).symm)

variable {C : Vertex U}

/-- Exactly the native navigation constructor's fixed-map resources. The two
respect witnesses duplicate the already admitted laws; value realization returns
the result of the same fixed decoding function. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Inputs (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B)
    (hi : inc.Valid) (hv : version.Valid) where
  inclusion : BendInclusion.Inclusion (presentation inc hi) A.embed C.embed
  versionBounds : BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ (presentation version hv)
  inclusionRespect : ∀ x y, inc.key x = inc.key y → inc.source x = inc.source y ∧ inc.target x = inc.target y
  versionRespect : ∀ x y, version.key x = version.key y → version.source x = version.source y ∧ version.target x = version.target y
  values : ∀ v : version.Support, {n : BendInteger.Integer // n = r.decode (B.embed (version.target v))}

-- [proof->req~formalcd-vc-semantics~1]
theorem inputs_exact (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (hi : inc.Valid) (hv : version.Valid) :
    Nonempty (Inputs r inc version hi hv) ↔
      Predicates.Inclusion (inc.arrow.decode hi) ∧
        Predicates.TargetMultiplicity ⟨1,.finite 1⟩ (version.arrow.decode hv) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨(inclusion_exact inc hi).mp ⟨i.inclusion⟩,(multiplicity_exact version hv _).mp ⟨i.versionBounds⟩⟩
  · rintro ⟨included,bounds⟩
    obtain ⟨i⟩ := (inclusion_exact inc hi).mpr included
    obtain ⟨v⟩ := (multiplicity_exact version hv _).mpr bounds
    exact ⟨⟨i,v,
      fun x y eq => ⟨(presentation inc hi).source_respects x y eq,(presentation inc hi).target_respects x y eq⟩,
      fun x y eq => ⟨(presentation version hv).source_respects x y eq,(presentation version hv).target_respects x y eq⟩,
      fun x => ⟨r.decode (B.embed (version.target x)),rfl⟩⟩⟩

end Support

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U)

/-- The guard retains the actual server support and both endpoint equations. -/
structure Server (a : (d.vertex .display).Carrier) (b : (d.vertex .ecu).Carrier) where
  link : (d.edge Telematics.VCEdge.server).Support
  source_eq : (d.edge Telematics.VCEdge.server).source link = a
  target_eq : (d.edge Telematics.VCEdge.server).target link = b

structure Compared (r : BendInteger.Code U)
    (a : (d.vertex .display).Carrier) (b : (d.vertex .ecu).Carrier) where
  displayValue : Support.Value r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version) a
  ecuValue : Support.Value r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version) b
  comparison : BendIntegerOrder.Leq ecuValue.integer displayValue.integer

def Guarded (r : BendInteger.Code U) :=
  ∀ a b, d.Server a b → d.Compared r a b

/-- Two independently owned navigation packets describe the same version map. -/
structure Inputs (r : BendInteger.Code U) (h : d.Valid) where
  displayInputs : Support.Inputs r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)
  ecuInputs : Support.Inputs r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)

-- [proof->req~formalcd-vc-semantics~1]
theorem inputs_exact (r : BendInteger.Code U) (h : d.Valid) : Nonempty (d.Inputs r h) ↔
    Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i1) ∧
    Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i2) ∧
    Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((d.diagram h).map Telematics.VCEdge.version) := by
  constructor
  · rintro ⟨i⟩
    have hi1 := (Support.inputs_exact r _ _ (h.edges _) (h.edges _)).mp ⟨i.ecuInputs⟩
    have hi2 := (Support.inputs_exact r _ _ (h.edges _) (h.edges _)).mp ⟨i.displayInputs⟩
    exact ⟨hi1.1,hi2.1,hi1.2⟩
  · rintro ⟨hi1,hi2,hv⟩
    obtain ⟨i1⟩ := (Support.inputs_exact r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)).mpr ⟨hi1,hv⟩
    obtain ⟨i2⟩ := (Support.inputs_exact r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)).mpr ⟨hi2,hv⟩
    exact ⟨⟨i2,i1⟩⟩

variable (h : d.Valid) (r : BendInteger.Code U) (hr : r.Valid)
    (hi1 : Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i1))
    (hi2 : Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i2))
    (hv : Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((d.diagram h).map Telematics.VCEdge.version))

noncomputable def versionValue (a : (d.vertex .comp).extent) : Int :=
  Telematics.versionValue (r.toOrdinary hr) ((d.diagram h).map Telematics.VCEdge.version)
    (Telematics.one_one_total_single _ hv).1 a

/-- Same guarded comparison as the original theorem, restricted to its four
used arrows; the unused reverse display edge is not a premise. -/
def DecodedGuard : Prop := ∀ a b, ((d.diagram h).map Telematics.VCEdge.server).red a b →
  d.versionValue h r hr hv (Telematics.asComponent hi1 b) ≤
  d.versionValue h r hr hv (Telematics.asComponent hi2 a)

-- [proof->req~formalcd-vc-semantics~1]
theorem guarded_exact : Nonempty (d.Guarded r) ↔ d.DecodedGuard h r hr hi1 hi2 hv := by
  constructor
  · rintro ⟨guard⟩ a b ⟨s,hs,ht⟩
    obtain ⟨⟨s⟩,rfl⟩ := ((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present_surjective s
    have ha := (d.source_present h s).symm.trans hs
    have hb := (d.target_present h s).symm.trans ht
    let values := guard _ _ ⟨s,rfl,rfl⟩
    have hn := (BendIntegerOrder.le_exact _ _).mp ⟨values.comparison⟩
    have hde := Support.value_action r hr (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version)
      (h.edges _) (h.edges _) hi2 (Telematics.one_one_total_single _ hv).1
      (Telematics.one_one_total_single _ hv).2 _ values.displayValue
    have hec := Support.value_action r hr (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version)
      (h.edges _) (h.edges _) hi1 (Telematics.one_one_total_single _ hv).1
      (Telematics.one_one_total_single _ hv).2 _ values.ecuValue
    rw [hec,hde] at hn
    change d.versionValue h r hr hv _ ≤ d.versionValue h r hr hv _ at hn
    simpa only [ha,hb,versionValue,diagram,BendPredicateInterpretation.Edge.arrow] using hn
  · intro guard
    classical
    obtain ⟨dv⟩ := Support.values_exist r hr (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version)
      (h.edges _) (h.edges _) hi2 (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2
    obtain ⟨ev⟩ := Support.values_exist r hr (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version)
      (h.edges _) (h.edges _) hi1 (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2
    refine ⟨fun a b server => ⟨dv a,ev b,?_⟩⟩
    apply Classical.choice
    apply (BendIntegerOrder.le_exact _ _).mpr
    rw [Support.value_action r hr _ _ (h.edges _) (h.edges _) hi1
      (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ (ev b),
      Support.value_action r hr _ _ (h.edges _) (h.edges _) hi2
      (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ (dv a)]
    apply guard
    refine ⟨((d.edge Telematics.VCEdge.server).arrow.presentation (h.edges _)).present ⟨server.link⟩,?_,?_⟩
    · exact (d.source_present h server.link).trans (congrArg _ server.source_eq)
    · exact (d.target_present h server.link).trans (congrArg _ server.target_eq)

include h hi1 hi2 hv

-- [proof->req~formalcd-vc-semantics~1]
theorem vc_guarded : Nonempty (d.Live r) ↔
    (d.vertex .int).extent = (r.toOrdinary hr).domain ∧ Nonempty (d.Guarded r) := by
  rw [d.live_exact h r hr,d.guarded_exact h r hr hi1 hi2 hv]
  constructor
  · rintro ⟨domain,law⟩
    refine ⟨domain,?_⟩
    intro a b ⟨s,hs,ht⟩
    apply law s
    · apply (Telematics.inherited_iff_value (r.toOrdinary hr) _ _ hi2
        (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ _).mpr
      exact congrArg (fun x => d.versionValue h r hr hv (Telematics.asComponent hi2 x)) hs.symm
    · apply (Telematics.inherited_iff_value (r.toOrdinary hr) _ _ hi1
        (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ _).mpr
      exact congrArg (fun x => d.versionValue h r hr hv (Telematics.asComponent hi1 x)) ht.symm
  · rintro ⟨domain,guard⟩
    refine ⟨domain,?_⟩
    intro s nd ne hd he
    rw [(Telematics.inherited_iff_value (r.toOrdinary hr) _ _ hi2
      (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ _).mp hd,
      (Telematics.inherited_iff_value (r.toOrdinary hr) _ _ hi1
      (Telematics.one_one_total_single _ hv).1 (Telematics.one_one_total_single _ hv).2 _ _).mp he]
    exact guard _ _ ⟨s,rfl,rfl⟩

end Packet

/-- The example carrier has the additional reverse display arrow; VC's binding
retains exactly its four specified arrows. -/
-- [impl->req~formalcd-vc-semantics~1]
inductive DiagramEdge where
  | i1 | i2 | server | display | version
  deriving DecidableEq

def diagramSource : DiagramEdge → Telematics.Node
  | .i1 | .display => .ecu
  | .i2 | .server => .display
  | .version => .comp

def diagramTarget : DiagramEdge → Telematics.Node
  | .i1 | .i2 => .comp
  | .server => .ecu
  | .display => .display
  | .version => .int

def diagramShape : BendMorphism.Graph := ⟨Telematics.Node,DiagramEdge,diagramSource,diagramTarget⟩

-- [proof->req~formalcd-vc-semantics~1]
def diagramEquiv : BendPredicateSignature.GraphEquiv diagramShape (BendMorphism.Graph.ofQuiver Telematics.graph) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .i1 => ⟨.ecu,.comp,.i1⟩
        | .i2 => ⟨.display,.comp,.i2⟩
        | .server => ⟨.display,.ecu,.server⟩
        | .display => ⟨.ecu,.display,.display⟩
        | .version => ⟨.comp,.int,.version⟩
      invFun e := by
        rcases e with ⟨a,b,e⟩
        cases e with
        | i1 => exact .i1
        | i2 => exact .i2
        | server => exact .server
        | display => exact .display
        | version => exact .version
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩; cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl

def diagramToOriginal : diagramShape.carrier ⥤q Telematics.graph :=
  diagramEquiv.toMap.toPrefunctor.comp (BendMorphism.Graph.toOriginal Telematics.graph)
def diagramFromOriginal : Telematics.graph ⥤q diagramShape.carrier :=
  (BendMorphism.Graph.fromOriginal Telematics.graph).comp diagramEquiv.fromMap.toPrefunctor

theorem diagram_native_roundtrip : diagramToOriginal.comp diagramFromOriginal = Prefunctor.id diagramShape.carrier := by
  unfold diagramToOriginal diagramFromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (BendMorphism.Graph.toOriginal Telematics.graph),
    BendMorphism.Graph.flattened_roundtrip,Prefunctor.id_comp,← BendMorphism.Map.to_comp,
    diagramEquiv.left_inverse,BendMorphism.Map.to_id]

theorem diagram_original_roundtrip : diagramFromOriginal.comp diagramToOriginal = Prefunctor.id Telematics.graph := by
  unfold diagramToOriginal diagramFromOriginal
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc diagramEquiv.fromMap.toPrefunctor,
    ← BendMorphism.Map.to_comp,diagramEquiv.right_inverse,BendMorphism.Map.to_id,
    Prefunctor.id_comp,BendMorphism.Graph.original_roundtrip]

-- [impl->req~formalcd-vc-semantics~1]
def binding : BendMorphism.Map shape diagramShape where
  code.vertex := id
  code.edge
    | .server => .server
    | .i1 => .i1
    | .i2 => .i2
    | .version => .version
  valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem binding_exact : fromOriginal.comp binding.toPrefunctor =
    Telematics.vcBinding.comp diagramFromOriginal := by
  apply Prefunctor.ext (F := fromOriginal.comp binding.toPrefunctor)
    (G := Telematics.vcBinding.comp diagramFromOriginal) (fun _ => rfl)
  intro a b e
  cases e <;> rfl

abbrev Symbol := Sum Predicates.Symbol Telematics.Extra
abbrev arities : Symbol → BendMorphism.Graph := BendVocabulary.extensionArity (fun _ : Telematics.Extra => shape)

-- [impl->req~formalcd-signature-extension~1]
def description := BendVocabulary.extension (fun _ : Telematics.Extra => shape)
theorem description_valid : description.Valid := BendVocabulary.extension_valid _
noncomputable def vocabulary := description.toVocabulary description_valid

-- [impl->req~formalcd-vc-semantics~1]
def formula : Formula vocabulary.signature diagramShape.carrier := ⟨.inr .vc,binding.toPrefunctor⟩

noncomputable def arityToOriginal : (p : Symbol) → (arities p).carrier ⥤q Telematics.vocabulary.signature.arity p
  | .inl p => BendPredicateSignature.toOriginal p
  | .inr .vc => toOriginal
noncomputable def arityFromOriginal : (p : Symbol) → Telematics.vocabulary.signature.arity p ⥤q (arities p).carrier
  | .inl p => BendPredicateSignature.fromOriginal p
  | .inr .vc => fromOriginal

-- [proof->req~formalcd-signature-extension~1]
theorem arity_native_roundtrip (p : Symbol) :
    (arityToOriginal p).comp (arityFromOriginal p) = Prefunctor.id (arities p).carrier := by
  cases p with
  | inl p => exact BendPredicateSignature.native_roundtrip p
  | inr p => cases p; exact native_roundtrip

-- [proof->req~formalcd-signature-extension~1]
theorem arity_original_roundtrip (p : Symbol) :
    (arityFromOriginal p).comp (arityToOriginal p) = Prefunctor.id (Telematics.vocabulary.signature.arity p) := by
  cases p with
  | inl p => exact BendPredicateSignature.original_roundtrip p
  | inr p => cases p; exact original_roundtrip

/-- These actions transport every vertex and arrow of every full formula. -/
noncomputable def formulaToOriginal (f : Formula vocabulary.signature diagramShape.carrier) :
    Formula Telematics.vocabulary.signature Telematics.graph :=
  ⟨f.symbol,(arityFromOriginal f.symbol).comp (f.binding.comp diagramToOriginal)⟩
noncomputable def formulaFromOriginal (f : Formula Telematics.vocabulary.signature Telematics.graph) :
    Formula vocabulary.signature diagramShape.carrier :=
  ⟨f.symbol,(arityToOriginal f.symbol).comp (f.binding.comp diagramFromOriginal)⟩

-- [proof->req~formalcd-signature-extension~1]
theorem formula_original_roundtrip (f : Formula Telematics.vocabulary.signature Telematics.graph) :
    formulaToOriginal (formulaFromOriginal f) = f := by
  rcases f with ⟨p,b⟩
  change Symbol at p
  apply congrArg (fun c => (⟨p,c⟩ : Formula Telematics.vocabulary.signature Telematics.graph))
  change (arityFromOriginal p).comp ((arityToOriginal p).comp (b.comp diagramFromOriginal) |>.comp diagramToOriginal) = b
  calc
    _ = ((arityFromOriginal p).comp (arityToOriginal p)).comp
        (b.comp (diagramFromOriginal.comp diagramToOriginal)) := by simp only [Prefunctor.comp_assoc]
    _ = b := by rw [arity_original_roundtrip,diagram_original_roundtrip,Prefunctor.id_comp,Prefunctor.comp_id]

-- [proof->req~formalcd-signature-extension~1]
theorem formula_native_roundtrip (f : Formula vocabulary.signature diagramShape.carrier) :
    formulaFromOriginal (formulaToOriginal f) = f := by
  rcases f with ⟨p,b⟩
  change Symbol at p
  change (arities p).carrier ⥤q diagramShape.carrier at b
  apply congrArg (fun c => (⟨p,c⟩ : Formula vocabulary.signature diagramShape.carrier))
  change (arityToOriginal p).comp ((arityFromOriginal p).comp (b.comp diagramToOriginal) |>.comp diagramFromOriginal) = b
  calc
    _ = ((arityToOriginal p).comp (arityFromOriginal p)).comp
        (b.comp (diagramToOriginal.comp diagramFromOriginal)) := by simp only [Prefunctor.comp_assoc]
    _ = b := by rw [arity_native_roundtrip,diagram_native_roundtrip,Prefunctor.id_comp,Prefunctor.comp_id]

-- [proof->req~formalcd-signature-extension~1]
noncomputable def formulaEquiv : Formula vocabulary.signature diagramShape.carrier ≃
    Formula Telematics.vocabulary.signature Telematics.graph :=
  ⟨formulaToOriginal,formulaFromOriginal,formula_native_roundtrip,formula_original_roundtrip⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem formula_exact : formulaToOriginal formula = Telematics.vc := by
  apply congrArg (fun b => (⟨Sum.inr Telematics.Extra.vc,b⟩ : Formula Telematics.vocabulary.signature Telematics.graph))
  change fromOriginal.comp (binding.toPrefunctor.comp diagramToOriginal) = Telematics.vcBinding
  rw [← Prefunctor.comp_assoc,binding_exact,Prefunctor.comp_assoc,
    diagram_original_roundtrip,Prefunctor.comp_id]

variable {U : Type u}

-- [impl->req~formalcd-vc-semantics~1]
noncomputable def meaning (r : BendInteger.Code U) (p : Symbol)
    (b : BendMorphism.Code (arities p) (rawGraph.{u,w} U)) : Prop :=
  match p with
  | .inl p => Nonempty (BendPredicateInterpretation.Evidence p b)
  | .inr .vc => Meaning r b

-- [impl->req~dpgraph-interpretation~1]
noncomputable def interpretation (r : BendInteger.Code U) :
    Interpretation vocabulary.signature (rawGraph.{u,w} U).carrier where
  meaning p := {b | meaning r p (BendMorphism.Map.fromPrefunctor (G := arities p) (H := rawGraph U) b).code}

-- [proof->req~dpgraph-interpretation~1]
theorem interpretation_action (r : BendInteger.Code U) (p : Symbol)
    (b : BendMorphism.Map (arities p) (rawGraph.{u,w} U)) :
    b.toPrefunctor ∈ (interpretation r).meaning p ↔ meaning r p b.code := by
  change meaning r p (BendMorphism.Map.fromPrefunctor b.toPrefunctor).code ↔ _
  rw [BendMorphism.Map.from_to]

-- [proof->req~formalcd-signature-extension~1]
theorem builtin_exact (r : BendInteger.Code U) (p : Predicates.Symbol)
    (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    meaning r (.inl p) b.map.code ↔
      (BendPredicateSignature.fromOriginal p).comp b.decode ∈ (Predicates.interpretation U).meaning p :=
  BendPredicateInterpretation.evidence_exact b

-- [proof->req~formalcd-vc-semantics~1]
theorem satisfies_vc (r : BendInteger.Code U) (hr : r.Valid)
    (m : Binding.{u,w,0,0} diagramShape U) :
    (interpretation r).Satisfies m.map.toPrefunctor formula ↔
      Telematics.VCMeaning (r.toOrdinary hr) (Telematics.vcBinding.comp (diagramFromOriginal.comp m.decode)) := by
  change meaning r (.inr .vc) (binding.comp m.map).code ↔ _
  have hh := meaning_exact r hr (m.precompose binding)
  rw [Binding.decode_precompose,← Prefunctor.comp_assoc,binding_exact,Prefunctor.comp_assoc] at hh
  exact hh

-- [proof->req~formalcd-vc-semantics~1]
theorem satisfies_vc_iff_guarded (r : BendInteger.Code U) (hr : r.Valid)
    (m : Binding.{u,w,0,0} diagramShape U)
    (domain : (diagramFromOriginal.comp m.decode).obj .int = (r.toOrdinary hr).domain)
    (hi1 : Predicates.Inclusion ((diagramFromOriginal.comp m.decode).map Telematics.Edge.i1))
    (hi2 : Predicates.Inclusion ((diagramFromOriginal.comp m.decode).map Telematics.Edge.i2))
    (hv : Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((diagramFromOriginal.comp m.decode).map Telematics.Edge.version)) :
    (interpretation r).Satisfies m.map.toPrefunctor formula ↔
      Telematics.GuardedComparison (diagramFromOriginal.comp m.decode) hi1 hi2
        (Telematics.versionValue (r.toOrdinary hr) ((diagramFromOriginal.comp m.decode).map Telematics.Edge.version)
          (Telematics.one_one_total_single _ hv).1) :=
  (satisfies_vc r hr m).trans
    (Telematics.satisfies_vc_iff_guarded (r.toOrdinary hr) _ domain hi1 hi2 hv)


-- [proof->req~formalcd-signature-extension~1]
theorem builtins_unchanged (r : BendInteger.Code U) (p : Predicates.Symbol)
    (b : (BendPredicateSignature.arity p).carrier ⥤q (rawGraph.{u,w} U).carrier) :
    b ∈ (interpretation r).meaning (.inl p) ↔
      b ∈ (BendPredicateInterpretation.interpretation U).meaning p := Iff.rfl

-- [proof->req~formalcd-vc-semantics~1]
theorem interpreted_binding_exact (r : BendInteger.Code U) (hr : r.Valid) (p : Symbol)
    (b : Binding.{u,w,0,0} (arities p) U) :
    meaning r p b.map.code ↔ (arityFromOriginal p).comp b.decode ∈
      (Telematics.interpretation (r.toOrdinary hr)).meaning p := by
  cases p with
  | inl p => exact builtin_exact r p b
  | inr p => cases p; exact meaning_exact r hr b

/-- Exact typed satisfaction for every complete formula on the example carrier,
including all built-in payloads and all vertex/arrow images. -/
-- [proof->req~formalcd-vc-semantics~1]
-- [proof->req~formalcd-signature-extension~1]
theorem formula_satisfaction_exact (r : BendInteger.Code U) (hr : r.Valid)
    (m : Binding.{u,w,0,0} diagramShape U)
    (f : Formula vocabulary.signature diagramShape.carrier) :
    (interpretation r).Satisfies m.map.toPrefunctor f ↔
      (Telematics.interpretation (r.toOrdinary hr)).Satisfies (diagramFromOriginal.comp m.decode)
        (formulaToOriginal f) := by
  rcases f with ⟨p,b⟩
  change Symbol at p
  change (arities p).carrier ⥤q diagramShape.carrier at b
  let bm : BendMorphism.Map (arities p) diagramShape := BendMorphism.Map.fromPrefunctor b
  have hh := interpreted_binding_exact r hr p (m.precompose bm)
  rw [Binding.decode_precompose,BendMorphism.Map.to_from] at hh
  change meaning r p (BendMorphism.Map.fromPrefunctor (b.comp m.map.toPrefunctor)).code ↔
    ((arityFromOriginal p).comp (b.comp diagramToOriginal)).comp (diagramFromOriginal.comp m.decode) ∈ _
  have left : (BendMorphism.Map.fromPrefunctor (b.comp m.map.toPrefunctor)).code =
      (bm.comp m.map).code := by
    rw [← BendMorphism.Map.to_from b,← BendMorphism.Map.to_comp,BendMorphism.Map.from_to]
  rw [left]
  have right : ((arityFromOriginal p).comp (b.comp diagramToOriginal)).comp (diagramFromOriginal.comp m.decode) =
      (arityFromOriginal p).comp (b.comp m.decode) := by
    simp only [Prefunctor.comp_assoc,← Prefunctor.comp_assoc diagramToOriginal,
      diagram_native_roundtrip,Prefunctor.id_comp]
  rw [right]
  exact hh


namespace Support
variable {U : Type u} {A C B : Vertex U} (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (a : A.Carrier)

/-- The returned integer and each original support are unchanged by unboxing. -/
def unboxValue (v : Value r (box inc) (box version) a) : Value r inc version a :=
  ⟨v.integer,inheritedBoxEquiv r inc version a v.integer v.witness,
    fun m h => v.unique m ((inheritedBoxEquiv r inc version a m).symm h)⟩
def boxValue (v : Value r inc version a) : Value r (box inc) (box version) a :=
  ⟨v.integer,(inheritedBoxEquiv r inc version a v.integer).symm v.witness,
    fun m h => v.unique m (inheritedBoxEquiv r inc version a m h)⟩

abbrev NativeInputs (hi : inc.Valid) (hv : version.Valid) :=
  Inputs r (box inc) (box version) (box_valid inc hi) (box_valid version hv)

-- [proof->req~formalcd-vc-semantics~1]
theorem native_inputs_exact (hi : inc.Valid) (hv : version.Valid) :
    Nonempty (NativeInputs r inc version hi hv) ↔
      Predicates.Inclusion (inc.arrow.decode hi) ∧
      Predicates.TargetMultiplicity ⟨1,.finite 1⟩ (version.arrow.decode hv) := by
  have incExact := BendInclusion.ambient_exact (inc.arrow.presentation hi)
    ⟨A.embed,hi.source_valid⟩ ⟨C.embed,hi.target_valid⟩
  have verExact := (BendMultiplicityBounds.target_exact ⟨1,.finite 1⟩ (version.arrow.presentation hv)).trans
    (Reindex.targetMultiplicity ⟨1,.finite 1⟩ (version.semantic hv)
      (C.extentEquiv hv.source_valid) (B.extentEquiv hv.target_valid)).symm
  constructor
  · rintro ⟨x⟩
    exact ⟨incExact.mp ⟨x.inclusion⟩,verExact.mp ⟨x.versionBounds⟩⟩
  · rintro ⟨included,bounds⟩
    obtain ⟨i⟩ := incExact.mpr included
    obtain ⟨v⟩ := verExact.mpr bounds
    exact ⟨⟨i,v,
      fun x y eq => ⟨hi.source_respects x y eq,hi.target_respects x y eq⟩,
      fun x y eq => ⟨hv.source_respects x y eq,hv.target_respects x y eq⟩,
      fun x => ⟨r.decode (B.embed (version.target x.value)),rfl⟩⟩⟩

end Support

namespace Packet
variable {U : Type u} (d : Packet.{u,w} U) (r : BendInteger.Code U)

-- [proof->req~formalcd-vc-semantics~1]
theorem box_guarded_exact : Nonempty (d.box.Guarded r) ↔ Nonempty (d.Guarded r) := by
  constructor
  · rintro ⟨guard⟩
    refine ⟨fun a b h => ?_⟩
    let result := guard a b ⟨⟨h.link⟩,h.source_eq,h.target_eq⟩
    exact ⟨Support.unboxValue r _ _ a result.displayValue,
      Support.unboxValue r _ _ b result.ecuValue,result.comparison⟩
  · rintro ⟨guard⟩
    refine ⟨fun a b h => ?_⟩
    let result := guard a b ⟨h.link.value,h.source_eq,h.target_eq⟩
    exact ⟨Support.boxValue r _ _ a result.displayValue,
      Support.boxValue r _ _ b result.ecuValue,result.comparison⟩

/-- Actual Raw/Value resource types use the boxed heads; both packets concern
identical fixed descriptors. -/
abbrev NativeInputs (h : d.Valid) := d.box.Inputs r (d.box_valid h)

-- [proof->req~formalcd-vc-semantics~1]
theorem native_inputs_exact (h : d.Valid) : Nonempty (d.NativeInputs r h) ↔
    Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i1) ∧
    Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i2) ∧
    Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((d.diagram h).map Telematics.VCEdge.version) := by
  constructor
  · rintro ⟨i⟩
    have hi1 := (Support.native_inputs_exact r _ _ (h.edges _) (h.edges _)).mp ⟨i.ecuInputs⟩
    have hi2 := (Support.native_inputs_exact r _ _ (h.edges _) (h.edges _)).mp ⟨i.displayInputs⟩
    exact ⟨hi1.1,hi2.1,hi1.2⟩
  · rintro ⟨hi1,hi2,hv⟩
    obtain ⟨i1⟩ := (Support.native_inputs_exact r (d.edge Telematics.VCEdge.i1) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)).mpr ⟨hi1,hv⟩
    obtain ⟨i2⟩ := (Support.native_inputs_exact r (d.edge Telematics.VCEdge.i2) (d.edge Telematics.VCEdge.version) (h.edges _) (h.edges _)).mpr ⟨hi2,hv⟩
    exact ⟨⟨i2,i1⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem native_vc_guarded (h : d.Valid) (hr : r.Valid)
    (hi1 : Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i1))
    (hi2 : Predicates.Inclusion ((d.diagram h).map Telematics.VCEdge.i2))
    (hv : Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((d.diagram h).map Telematics.VCEdge.version)) :
    Nonempty (d.box.Live r) ↔
      (d.vertex .int).extent = (r.toOrdinary hr).domain ∧ Nonempty (d.box.Guarded r) := by
  rw [d.box_live_exact,d.box_guarded_exact]
  exact d.vc_guarded h r hr hi1 hi2 hv

end Packet

/-- Literal observations are a nondependent product of all eight descriptors.
They avoid any native claim that equal endpoint certificates identify packets. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Observation (U : Type u) where
  comp : Vertex U
  ecu : Vertex U
  display : Vertex U
  integers : Vertex U
  server : Arrow.{u,w} U
  i1 : Arrow.{u,w} U
  i2 : Arrow.{u,w} U
  version : Arrow.{u,w} U

namespace Observation
variable {U : Type u}

def ofBinding (b : BendMorphism.Code shape (rawGraph.{u,w} U)) : Observation.{u,w} U :=
  ⟨b.vertex .comp,b.vertex .ecu,b.vertex .display,b.vertex .int,
    b.edge .server,b.edge .i1,b.edge .i2,b.edge .version⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem equal_exact (b c : BendMorphism.Code shape (rawGraph.{u,w} U)) :
    ofBinding b = ofBinding c ↔ b.Same c := by
  constructor
  · intro h
    constructor
    · intro v
      cases v
      · exact congrArg Observation.comp h
      · exact congrArg Observation.ecu h
      · exact congrArg Observation.display h
      · exact congrArg Observation.integers h
    · intro e
      cases e
      · exact congrArg Observation.server h
      · exact congrArg Observation.i1 h
      · exact congrArg Observation.i2 h
      · exact congrArg Observation.version h
  · intro h
    exact congrArg ofBinding ((BendMorphism.Code.same_iff_eq b c).mp h)

/-- Four independently owned callbacks for the same fixed maps. Ordinary
existence is exactly one equality, not a stronger semantic relation. -/
structure Copies (b c : BendMorphism.Code shape (rawGraph.{u,w} U)) where
  first : b.Same c
  second : b.Same c
  third : b.Same c
  fourth : b.Same c

-- [proof->req~formalcd-vc-semantics~1]
theorem copies_exact (b c : BendMorphism.Code shape (rawGraph.{u,w} U)) :
    Nonempty (Copies b c) ↔ b.Same c :=
  ⟨fun ⟨h⟩ => h.first,fun h => ⟨⟨h,h,h,h⟩⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem copies_observations (b c : BendMorphism.Code shape (rawGraph.{u,w} U)) :
    Nonempty (Copies b c) ↔ ofBinding b = ofBinding c :=
  (copies_exact b c).trans (equal_exact b c).symm

end Observation


/-- Ambient navigation forgets only endpoint coordinates. Both actual support
values remain in the packet, and the intermediate equality is an ambient one. -/
structure AmbientInherited (r : BendInteger.Code U) (inc version : Arrow.{u,w} U)
    (a : U) (n : BendInteger.Integer) where
  inclusionLink : inc.Head
  versionLink : version.Head
  source_eq : inc.source.embed (inc.sourceMap inclusionLink.value) = a
  matching : inc.target.embed (inc.targetMap inclusionLink.value) =
    version.source.embed (version.sourceMap versionLink.value)
  decoded : n = r.decode (version.target.embed (version.targetMap versionLink.value))

namespace AmbientInherited
variable {U : Type u} {A C B : Vertex U} (r : BendInteger.Code U)
    (inc : BendPredicateInterpretation.Edge.{u,w} A C)
    (version : BendPredicateInterpretation.Edge.{u,w} C B) (a : A.Carrier) (n : BendInteger.Integer)

def forward (x : Support.Inherited r (Support.box inc) (Support.box version) a n) :
    AmbientInherited r inc.arrow version.arrow (A.embed a) n :=
  ⟨x.inclusionLink,x.versionLink,congrArg A.embed x.source_eq,congrArg C.embed x.matching,x.decoded⟩

def backward (sourceInjective : A.Valid) (componentInjective : C.Valid)
    (x : AmbientInherited r inc.arrow version.arrow (A.embed a) n) :
    Support.Inherited r (Support.box inc) (Support.box version) a n :=
  ⟨x.inclusionLink,x.versionLink,sourceInjective x.source_eq,componentInjective x.matching,x.decoded⟩

-- [proof->req~formalcd-vc-semantics~1]
def equivalence (sourceInjective : A.Valid) (componentInjective : C.Valid) :
    Support.Inherited r (Support.box inc) (Support.box version) a n ≃
      AmbientInherited r inc.arrow version.arrow (A.embed a) n where
  toFun := forward r inc version a n
  invFun := backward r inc version a n sourceInjective componentInjective
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- A live result of the same fixed endpoint function, not an independent
choice of endpoint or an additional mathematical premise. -/
abbrev Realizes {X : Type u} {Y : Type w} (f : X → Y) :=
  ∀ x, {y : Y // y = f x}

def realize {X : Type u} {Y : Type w} (f : X → Y) : Realizes f :=
  fun x => ⟨f x,rfl⟩

structure Endpoints {X Y : Vertex U} (e : BendPredicateInterpretation.Edge.{u,w} X Y) where
  source : Realizes (Support.box e).source
  target : Realizes (Support.box e).target

def endpoints {X Y : Vertex U} (e : BendPredicateInterpretation.Edge.{u,w} X Y) : Endpoints e :=
  ⟨realize _,realize _⟩

/-- Exactly the live per-view native reflection packet. The embedding laws
are admission laws; all three evaluators return the fixed original endpoints. -/
structure Reflection where
  sourceInjective : A.Valid
  componentInjective : C.Valid
  inclusion : Endpoints inc
  versionSource : Realizes (Support.box version).source

-- [proof->req~formalcd-vc-semantics~1]
theorem reflection_exact : Nonempty (Reflection inc version) ↔ A.Valid ∧ C.Valid :=
  ⟨fun ⟨x⟩ => ⟨x.sourceInjective,x.componentInjective⟩,
    fun h => ⟨⟨h.1,h.2,endpoints inc,realize _⟩⟩⟩

/-- Reflection uses the actual returned endpoints before applying live
injectivity. The returned support links are precisely the supplied links. -/
-- [proof->req~formalcd-vc-semantics~1]
def backwardLive (live : Reflection inc version)
    (x : AmbientInherited r inc.arrow version.arrow (A.embed a) n) :
    Support.Inherited r (Support.box inc) (Support.box version) a n := by
  let sa := live.inclusion.source x.inclusionLink
  let tc := live.inclusion.target x.inclusionLink
  let vc := live.versionSource x.versionLink
  refine ⟨x.inclusionLink,x.versionLink,?_,?_,x.decoded⟩
  · exact sa.property.symm.trans (live.sourceInjective
      ((congrArg A.embed sa.property).trans x.source_eq))
  · exact tc.property.symm.trans ((live.componentInjective
      ((congrArg C.embed tc.property).trans
        (x.matching.trans (congrArg C.embed vc.property).symm))).trans vc.property)

/-- A separately realized source supplies the live input to reflection; the
output is transported back to the fixed endpoint without changing its links. -/
-- [proof->req~formalcd-vc-semantics~1]
def reflectSource (actual : A.Carrier) (same : actual = a)
    (live : Reflection inc version)
    (x : AmbientInherited r inc.arrow version.arrow (A.embed a) n) :
    Support.Inherited r (Support.box inc) (Support.box version) a n := by
  subst a
  exact backwardLive r inc version actual n live x

-- [proof->req~formalcd-vc-semantics~1]
theorem backwardLive_links (live : Reflection inc version)
    (x : AmbientInherited r inc.arrow version.arrow (A.embed a) n) :
    (backwardLive r inc version a n live x).inclusionLink = x.inclusionLink ∧
      (backwardLive r inc version a n live x).versionLink = x.versionLink := ⟨rfl,rfl⟩

end AmbientInherited

namespace Observation
variable {U : Type u}

/-- Independently owned live resources for the admitted fixed endpoints.
The two component witnesses concern the same embedding. Their separate ownership
is a proof-consumption protocol, not a new semantic restriction. -/
structure Reflection (p : Packet.{u,w} U) where
  server : AmbientInherited.Endpoints (p.edge Telematics.VCEdge.server)
  display : AmbientInherited.Reflection (p.edge Telematics.VCEdge.i2) (p.edge Telematics.VCEdge.version)
  ecu : AmbientInherited.Reflection (p.edge Telematics.VCEdge.i1) (p.edge Telematics.VCEdge.version)

-- [proof->req~formalcd-vc-semantics~1]
theorem reflection_exact (p : Packet.{u,w} U) : Nonempty (Reflection p) ↔
    (p.vertex .display).Valid ∧ (p.vertex .ecu).Valid ∧ (p.vertex .comp).Valid := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.display.sourceInjective,x.ecu.sourceInjective,x.display.componentInjective⟩
  · rintro ⟨hd,he,hc⟩
    exact ⟨⟨AmbientInherited.endpoints _,
      ⟨hd,hc,AmbientInherited.endpoints _,AmbientInherited.realize _⟩,
      ⟨he,hc,AmbientInherited.endpoints _,AmbientInherited.realize _⟩⟩⟩

def reflection (p : Packet.{u,w} U) (hp : p.Valid) : Reflection p :=
  ⟨AmbientInherited.endpoints _,
    ⟨hp.vertices _,hp.vertices _,AmbientInherited.endpoints _,AmbientInherited.realize _⟩,
    ⟨hp.vertices _,hp.vertices _,AmbientInherited.endpoints _,AmbientInherited.realize _⟩⟩

structure Meaning (r : BendInteger.Code U) (o : Observation.{u,w} U) where
  domain : Vertex.SameExtent o.integers r.domain
  comparison : ∀ s : o.server.Head, ∀ nd ne : BendInteger.Integer,
    AmbientInherited r o.i2 o.version (o.server.source.embed (o.server.sourceMap s.value)) nd →
    AmbientInherited r o.i1 o.version (o.server.target.embed (o.server.targetMap s.value)) ne →
    BendIntegerOrder.Leq ne nd

-- [proof->req~formalcd-vc-semantics~1]
def forward (r : BendInteger.Code U) (p : Packet.{u,w} U) (reflect : Reflection p)
    (raw : p.box.Live r) : Meaning r (ofBinding p.map.code) :=
  ⟨raw.domain,fun s nd ne hd he => raw.comparison s nd ne
    (AmbientInherited.reflectSource r _ _ _ _
      (reflect.server.source s).val (reflect.server.source s).property reflect.display hd)
    (AmbientInherited.reflectSource r _ _ _ _
      (reflect.server.target s).val (reflect.server.target s).property reflect.ecu he)⟩

-- [proof->req~formalcd-vc-semantics~1]
def backward (r : BendInteger.Code U) (p : Packet.{u,w} U)
    (ambient : Meaning r (ofBinding p.map.code)) : p.box.Live r :=
  ⟨ambient.domain,fun s nd ne hd he => ambient.comparison s nd ne
    (AmbientInherited.forward r _ _ _ _ hd) (AmbientInherited.forward r _ _ _ _ he)⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem meaning_exact (r : BendInteger.Code U) (p : Packet.{u,w} U) (hp : p.Valid) :
    Nonempty (Meaning r (ofBinding p.map.code)) ↔ Nonempty (p.box.Live r) :=
  ⟨fun ⟨x⟩ => ⟨backward r p x⟩,fun ⟨x⟩ => ⟨forward r p (reflection p hp) x⟩⟩

end Observation

/-- Separate live extraction protocol for the unchanged extensional Meaning.
Its four equalities are independently supplied about one retained packet and
one fixed binding. Nonemptiness is exactly ordinary satisfaction; this theorem
is not a native operation copying the single callback stored by Meaning. -/
-- [impl->req~formalcd-vc-semantics~1]
structure Extraction (r : BendInteger.Code U)
    (b : BendMorphism.Code shape (rawGraph.{u,w} U)) where
  packet : Packet.{u,w} U
  admitted : packet.Valid
  proof : packet.box.Live r
  reflection : Observation.Reflection packet
  equalities : Observation.Copies packet.map.code b

-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_exact (r : BendInteger.Code U)
    (b : BendMorphism.Code shape (rawGraph.{u,w} U)) :
    Nonempty (Extraction r b) ↔ Meaning r b := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.packet,x.admitted,x.equalities.first,⟨x.proof⟩⟩
  · rintro ⟨p,admitted,same,⟨proof⟩⟩
    exact ⟨⟨p,admitted,proof,Observation.reflection p admitted,⟨same,same,same,same⟩⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
def Extraction.fixed (r : BendInteger.Code U) (p : Packet.{u,w} U) (hp : p.Valid)
    (reflection : Observation.Reflection p) (proof : p.box.Live r) : Extraction r p.map.code :=
  ⟨p,hp,proof,reflection,⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩⟩⟩

/-- Native reflection transports the nondependent observation record, keeping
the selected packet's original links; it needs no packet-certificate equality. -/
-- [proof->req~formalcd-vc-semantics~1]
def Extraction.atPacket (r : BendInteger.Code U) (p : Packet.{u,w} U)
    (x : Extraction r p.map.code) : p.box.Live r :=
  Observation.backward r p ((Observation.copies_observations x.packet.map.code p.map.code).mp ⟨x.equalities⟩ ▸
    Observation.forward r x.packet x.reflection x.proof)

/-- The exact fixed-packet law does not require integer-realization validity;
that context is needed only to identify the decoded ordinary interpretation. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_fixed_exact (r : BendInteger.Code U) (p : Packet.{u,w} U) (hp : p.Valid) :
    Nonempty (Extraction r p.map.code) ↔ Nonempty (p.box.Live r) :=
  ⟨fun ⟨x⟩ => ⟨x.atPacket r p⟩,
    fun ⟨x⟩ => ⟨Extraction.fixed r p hp (Observation.reflection p hp) x⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_ordinary_exact (r : BendInteger.Code U) (hr : r.Valid)
    (b : Binding.{u,w,0,0} shape U) :
    Nonempty (Extraction r b.map.code) ↔
      Telematics.VCMeaning (r.toOrdinary hr) (fromOriginal.comp b.decode) :=
  (extraction_exact r b.map.code).trans (meaning_exact r hr b)

-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_satisfaction_exact (r : BendInteger.Code U) (m : Binding.{u,w,0,0} diagramShape U) :
    Nonempty (Extraction r (binding.comp m.map).code) ↔
      (interpretation r).Satisfies m.map.toPrefunctor formula :=
  extraction_exact r (binding.comp m.map).code

/-- The live protocol also projects to actual typed satisfaction over arbitrary
independent target vertex and edge universes, not only the five-edge example. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_full_satisfaction_exact (r : BendInteger.Code U)
    {G : BendMorphism.Graph.{v,e}} (b : BendMorphism.Map shape G)
    (m : Binding.{u,w,v,e} G U) :
    Nonempty (Extraction r (b.comp m.map).code) ↔
      (interpretation r).Satisfies m.map.toPrefunctor
        (⟨.inr .vc,b.toPrefunctor⟩ : Formula vocabulary.signature G.carrier) := by
  change Nonempty (Extraction r (b.comp m.map).code) ↔
    Meaning r (BendMorphism.Map.fromPrefunctor (b.toPrefunctor.comp m.map.toPrefunctor)).code
  rw [← BendMorphism.Map.to_comp,BendMorphism.Map.from_to]
  exact extraction_exact r _

-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_full_ordinary_exact (r : BendInteger.Code U) (hr : r.Valid)
    {G : BendMorphism.Graph.{v,e}} (b : BendMorphism.Map shape G)
    (m : Binding.{u,w,v,e} G U) :
    Nonempty (Extraction r (b.comp m.map).code) ↔
      Telematics.VCMeaning (r.toOrdinary hr) (fromOriginal.comp (b.toPrefunctor.comp m.decode)) := by
  have h := extraction_ordinary_exact r hr (m.precompose b)
  rw [Binding.decode_precompose] at h
  exact h

/-- At a fixed admitted packet, extraction retains exactly its existing raw
meaning. Transported certificates introduce no new semantic recognition premise. -/
-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_packet_exact (r : BendInteger.Code U) (hr : r.Valid)
    (p : Packet.{u,w} U) (hp : p.Valid) :
    Nonempty (Extraction r p.map.code) ↔ Nonempty (p.box.Live r) := by
  have hx := extraction_ordinary_exact r hr (p.binding hp)
  rw [p.binding_decode hp] at hx
  exact hx.trans ((p.box_live_exact r).trans (p.live_exact hp r hr)).symm

-- [proof->req~formalcd-vc-semantics~1]
theorem extraction_guarded_exact (r : BendInteger.Code U) (hr : r.Valid)
    (p : Packet.{u,w} U) (hp : p.Valid)
    (hi1 : Predicates.Inclusion ((p.diagram hp).map Telematics.VCEdge.i1))
    (hi2 : Predicates.Inclusion ((p.diagram hp).map Telematics.VCEdge.i2))
    (hv : Predicates.TargetMultiplicity ⟨1,.finite 1⟩ ((p.diagram hp).map Telematics.VCEdge.version)) :
    Nonempty (Extraction r p.map.code) ↔
      (p.vertex .int).extent = (r.toOrdinary hr).domain ∧ Nonempty (p.box.Guarded r) :=
  (extraction_packet_exact r hr p hp).trans (p.native_vc_guarded r hp hr hi1 hi2 hv)

end FormalCD.BendVC
