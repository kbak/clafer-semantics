module

public import DPGraph.BendAmbientGraph
public import DPGraph.BendPredicateSignature
public import DPGraph.BendRestriction
public import DPGraph.Predicates.Interpretation
public import DPGraph.BendBagKey
public import DPGraph.BendCoverage
public import DPGraph.BendMultiplicityBounds
public import DPGraph.BendSpanPredicates
public import DPGraph.BendUnary

/-!
# Concrete predicate interpretation on admitted full bindings

SoSyM Table 3/A.1, §6.1.1–2, B.4/B.5 and Theorem 3; disjointness uses the
accepted common-target correction. The selected primitive meanings retain link
identity, all argument occurrences and isolated vertices. Endpoint transport
below is proved for these built-ins only: arbitrary generic predicate meanings
are not assumed invariant under a change of presentation.

Mathematical packaging uses ordinary choice and proof irrelevance already in
Lean; it does not assert that native affine callbacks can be copied. Native
packets supply actual shared endpoint descriptions, full live admission and
primitive witnesses. The equality envelope then changes only the full binding.
-/

@[expose] public section

universe u v z w w' u' v' z'

namespace DPGraph.BendPredicateInterpretation

open CategoryTheory

namespace Reindex

variable {A : Type u} {B : Type v} {C : Type z}
  {A' : Type u'} {B' : Type v'} {C' : Type z'}

/-- Change endpoint coordinates, retaining every original link. -/
def span (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') : Span.{u',v',w} A' B' :=
  ⟨q.Link,a ∘ q.source,b ∘ q.target⟩

-- [proof->req~predicate-interpretation~1]
def fiber (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') (x : A) :
    q.toFamily.Index x ≃ (span q a b).toFamily.Index (a x) where
  toFun l := ⟨l.val,congrArg a l.property⟩
  invFun l := ⟨l.val,a.injective l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem fiber_val (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B')
    (x : A) (l : q.toFamily.Index x) : (fiber q a b x l).val = l.val := rfl

-- [proof->req~predicate-unary-maps~1]
theorem total (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') :
    Predicates.Total (span q a b) ↔ Predicates.Total q := by
  constructor
  · intro h x
    obtain ⟨l,hl⟩ := h (a x)
    exact ⟨l,a.injective hl⟩
  · intro h x
    obtain ⟨l,hl⟩ := h (a.symm x)
    exact ⟨l,(congrArg a hl).trans (a.apply_symm_apply x)⟩

-- [proof->req~predicate-unary-maps~1]
theorem single (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') :
    Predicates.SingleValued (span q a b) ↔ Predicates.SingleValued q :=
  ⟨fun h _ _ he => h (congrArg a he),fun h _ _ he => h (a.injective he)⟩

-- [proof->req~predicate-unary-maps~1]
theorem setValued (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') :
    Predicates.SetValued (span q a b) ↔ Predicates.SetValued q := by
  constructor
  · intro h x y he
    exact h (Prod.ext (congrArg a (congrArg Prod.fst he)) (congrArg b (congrArg Prod.snd he)))
  · intro h x y he
    exact h (Prod.ext (a.injective (congrArg Prod.fst he)) (b.injective (congrArg Prod.snd he)))

-- [proof->req~predicate-multiplicity~1]
theorem targetMultiplicity (range : Predicates.Range) (q : Span.{u,v,w} A B)
    (a : A ≃ A') (b : B ≃ B') :
    Predicates.TargetMultiplicity range (span q a b) ↔ Predicates.TargetMultiplicity range q := by
  constructor
  · intro h x
    exact (Predicates.inRange_iff range (fiber q a b x)).mpr (h (a x))
  · intro h x
    have hx := (Predicates.inRange_iff range (fiber q a b (a.symm x))).mp (h (a.symm x))
    simpa only [Equiv.apply_symm_apply] using hx

-- [proof->req~predicate-multiplicity~1]
theorem sourceMultiplicity (range : Predicates.Range) (q : Span.{u,v,w} A B)
    (a : A ≃ A') (b : B ≃ B') :
    Predicates.SourceMultiplicity range (span q a b) ↔ Predicates.SourceMultiplicity range q :=
  targetMultiplicity range q.inverse b a

/-- Endpoint transport also preserves the literal target value of a bag witness. -/
def bagForward (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') {x y : A}
    (h : Predicates.BagEquiv q x y) : Predicates.BagEquiv (span q a b) (a x) (a y) where
  equiv := (fiber q a b x).symm.trans (h.equiv.trans (fiber q a b y))
  target_eq l := congrArg b (h.target_eq ((fiber q a b x).symm l))

def bagBackward (q : Span.{u,v,w} A B) (a : A ≃ A') (b : B ≃ B') {x y : A}
    (h : Predicates.BagEquiv (span q a b) (a x) (a y)) : Predicates.BagEquiv q x y where
  equiv := (fiber q a b x).trans (h.equiv.trans (fiber q a b y).symm)
  target_eq l := b.injective (h.target_eq (fiber q a b x l))

-- [proof->req~predicate-key~1]
theorem key {n : Nat} {D : Fin n → Type v} {D' : Fin n → Type v'}
    (q : ∀ i, Span.{u,v,w} A (D i)) (a : A ≃ A') (b : ∀ i, D i ≃ D' i) :
    Predicates.Key (fun i => span (q i) a (b i)) ↔ Predicates.Key q := by
  constructor
  · intro h x y he
    apply a.injective
    exact h (a x) (a y) (fun i => (he i).map (bagForward (q i) a (b i)))
  · intro h x y he
    have hh : a.symm x = a.symm y := h (a.symm x) (a.symm y) (fun i => by
      have hi := he i
      rw [← a.apply_symm_apply x,← a.apply_symm_apply y] at hi
      exact hi.map (bagBackward (q i) a (b i)))
    exact a.symm.injective hh

-- [proof->req~predicate-cover~1]
theorem cover {n : Nat} {D : Fin n → Type u} {D' : Fin n → Type u'}
    (q : ∀ i, Span.{u,v,w} (D i) B) (a : ∀ i, D i ≃ D' i) (b : B ≃ B') :
    Predicates.Cover (fun i => span (q i) (a i) b) ↔ Predicates.Cover q := by
  constructor
  · intro h y
    obtain ⟨i,l,hl⟩ := h (b y)
    exact ⟨i,l,b.injective hl⟩
  · intro h y
    obtain ⟨i,l,hl⟩ := h (b.symm y)
    exact ⟨i,l,(congrArg b hl).trans (b.apply_symm_apply y)⟩

-- [proof->req~predicate-disjointness~1]
theorem disjoint {n : Nat} {D : Fin n → Type u} {D' : Fin n → Type u'}
    (q : ∀ i, Span.{u,v,w} (D i) B) (a : ∀ i, D i ≃ D' i) (b : B ≃ B') :
    Predicates.Disjoint (fun i => span (q i) (a i) b) ↔ Predicates.Disjoint q :=
  ⟨fun h i j hij l m he => h i j hij l m (congrArg b he),
   fun h i j hij l m he => h i j hij l m (b.injective he)⟩

def isoForward {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (a : A ≃ A') (b : B ≃ B') (e : Span.Iso q r) : Span.Iso (span q a b) (span r a b) :=
  ⟨e.equiv,fun l => congrArg a (e.source_eq l),fun l => congrArg b (e.target_eq l)⟩

def isoBackward {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B}
    (a : A ≃ A') (b : B ≃ B') (e : Span.Iso (span q a b) (span r a b)) : Span.Iso q r :=
  ⟨e.equiv,fun l => a.injective (e.source_eq l),fun l => b.injective (e.target_eq l)⟩

-- [proof->req~predicate-inverse~1]
theorem inverse (q : Span.{u,v,w} A B) (r : Span.{v,u,w'} B A)
    (a : A ≃ A') (b : B ≃ B') :
    Predicates.Inverse (span q a b) (span r b a) ↔ Predicates.Inverse q r :=
  ⟨fun h => h.map (isoBackward b a),fun h => h.map (isoForward b a)⟩

-- [proof->req~predicate-commutation~1]
def composition (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') :
    Span.Iso ((span q a b).comp (span r b c)) (span (q.comp r) a c) where
  equiv :=
    { toFun l := ⟨l.val,b.injective l.property⟩
      invFun l := ⟨l.val,congrArg b l.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~predicate-commutation~1]
theorem commutation (q : Span.{u,v,w} A B) (r : Span.{v,z,w'} B C)
    (s : Span.{u,z,w} A C) (a : A ≃ A') (b : B ≃ B') (c : C ≃ C') :
    Predicates.Commutation (span q a b) (span r b c) (span s a c) ↔
      Predicates.Commutation q r s := by
  constructor
  · rintro ⟨h⟩
    exact ⟨isoBackward a c ((composition q r a b c).symm.trans h)⟩
  · rintro ⟨h⟩
    exact ⟨(composition q r a b c).trans (isoForward a c h)⟩

end Reindex

open BendAmbientGraph Predicates.Arity

/-- One typed native edge; its carrier need not be finite or equality-decidable. -/
structure Edge {U : Type u} (s t : Vertex U) where
  Support : Type (max u w)
  Identity : Type (max u w)
  source : Support → s.Carrier
  target : Support → t.Carrier
  key : Support → Identity

namespace Edge
variable {U : Type u} {s t : Vertex U}

def arrow (e : Edge.{u,w} s t) : Arrow.{u,w} U :=
  ⟨s,t,e.Support,e.Identity,e.source,e.target,e.key⟩

abbrev Valid (e : Edge.{u,w} s t) := e.arrow.Valid

noncomputable def semantic (e : Edge.{u,w} s t) (h : e.Valid) :
    Span.{u,u,max u w} s.Carrier t.Carrier := (e.arrow.presentation h).toSpan

-- [proof->req~predicate-interpretation~1]
theorem decode_reindex (e : Edge.{u,w} s t) (h : e.Valid) :
    e.arrow.decode h = Reindex.span (e.semantic h)
      (s.extentEquiv h.source_valid) (t.extentEquiv h.target_valid) := rfl

/-- Reexpress stored endpoint equalities as shared endpoint types. -/
def ofArrow (e : Arrow.{u,w} U) {s t : Vertex U} (hs : e.source = s) (ht : e.target = t) : Edge.{u,w} s t :=
  hs ▸ ht ▸ ⟨e.Support,e.Identity,e.sourceMap,e.targetMap,e.keyMap⟩

-- [proof->req~predicate-interpretation~1]
theorem arrow_ofArrow (e : Arrow.{u,w} U) {s t : Vertex U} (hs : e.source = s) (ht : e.target = t) :
    (ofArrow e hs ht).arrow = e := by
  subst s t
  cases e
  rfl

end Edge

/-- Endpoint-coherent full packet. Finite shapes are products; family shapes
retain the center, every member vertex and the entire indexed edge family. -/
-- [impl->req~predicate-interpretation~1]
structure Packet (U : Type u) (p : Predicates.Symbol) where
  vertex : Predicates.signature.arity p → Vertex U
  edge : ∀ {x y}, (x ⟶ y) → Edge.{u,w} (vertex x) (vertex y)

namespace Packet
variable {U : Type u} {p : Predicates.Symbol}

structure Valid (d : Packet.{u,w} U p) : Prop where
  vertices : ∀ x, (d.vertex x).Valid
  edges : ∀ {x y} (e : x ⟶ y), (d.edge e).Valid

/-- Exact raw vertex/edge descriptions, before taking extents or key images. -/
def rawDiagram (d : Packet.{u,w} U p) :
    Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier where
  obj := d.vertex
  map e := ⟨(d.edge e).arrow,rfl,rfl⟩

noncomputable def code (d : Packet.{u,w} U p) :
    BendMorphism.Map (BendPredicateSignature.arity p) (rawGraph.{u,w} U) :=
  (BendPredicateSignature.bindingEquiv p (rawGraph U)).symm d.rawDiagram

/-- Native dispatch acts on the exact key-image span of each original edge. -/
noncomputable def link {x y : Predicates.signature.arity p}
    (d : Packet.{u,w} U p) (h : d.Valid) (e : x ⟶ y) := (d.edge e).semantic (h.edges e)

noncomputable def diagram (d : Packet.{u,w} U p) (h : d.Valid) :
    Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U where
  obj x := (d.vertex x).extent
  map e := (d.edge e).arrow.decode (h.edges e)

/-- All eleven clauses reuse the previously established native meanings.
The family indexing uses the exact structural-index/Fin correspondence. -/
-- [impl->req~predicate-interpretation~1]
noncomputable def Primitive : (p : Predicates.Symbol) → (d : Packet.{u,w} U p) → d.Valid → Prop
  | .inverse,d,h => Nonempty (BendSpanPredicates.Inverse
      ((d.edge OppositeEdge.forward).arrow.presentation (h.edges _))
      ((d.edge OppositeEdge.backward).arrow.presentation (h.edges _)))
  | .commutation,d,h => Nonempty (BendSpanPredicates.Commutation
      ((d.edge TriangleEdge.first).arrow.presentation (h.edges _))
      ((d.edge TriangleEdge.second).arrow.presentation (h.edges _))
      ((d.edge TriangleEdge.direct).arrow.presentation (h.edges _)))
  | .key _,d,h => BendBagKey.Key (A := (d.vertex .center).Carrier) (fun i => (d.edge (OutEdge.edge i)).arrow.presentation (h.edges _))
  | .cover _,d,_ => Nonempty (BendCoverage.Cover (B := (d.vertex .center).Carrier) (fun i => (d.edge (InEdge.edge i)).arrow.raw))
  | .disjoint _,d,_ => BendCoverage.Disjoint (B := (d.vertex .center).Carrier) (fun i => (d.edge (InEdge.edge i)).arrow.raw)
  | .setValued,d,h => BendUnary.SetValued ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _))
  | .total,d,h => BendUnary.Total ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _))
  | .singleValued,d,h => BendUnary.SingleValued ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _))
  | .inclusion,d,h => Nonempty (BendInclusion.Inclusion
      ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _)) (d.vertex .source).embed (d.vertex .target).embed)
  | .targetMultiplicity r,d,h => Nonempty (BendMultiplicityBounds.TargetMultiplicity r
      ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _)))
  | .sourceMultiplicity r,d,h => Nonempty (BendMultiplicityBounds.SourceMultiplicity r
      ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _)))

-- [proof->req~predicate-interpretation~1]
theorem primitive_exact (d : Packet.{u,w} U p) (h : d.Valid) :
    Primitive p d h ↔ d.diagram h ∈ (Predicates.interpretation U).meaning p := by
  cases p <;> simp only [Primitive, Predicates.interpretation, Set.mem_ofPred_eq, diagram, Edge.decode_reindex]
  case inverse =>
    exact (BendSpanPredicates.inverse_exact _ _).trans
      (Reindex.inverse (d.link h OppositeEdge.forward) (d.link h OppositeEdge.backward)
        ((d.vertex .left).extentEquiv (h.vertices _))
        ((d.vertex .right).extentEquiv (h.vertices _))).symm
  case commutation =>
    exact (BendSpanPredicates.commutation_exact _ _ _).trans
      (Reindex.commutation (d.link h TriangleEdge.first) (d.link h TriangleEdge.second)
        (d.link h TriangleEdge.direct)
        ((d.vertex .first).extentEquiv (h.vertices _))
        ((d.vertex .middle).extentEquiv (h.vertices _))
        ((d.vertex .last).extentEquiv (h.vertices _))).symm
  case key n =>
    exact (BendBagKey.key_exact _).trans
      (Reindex.key (fun i => d.link h (OutEdge.edge i))
        ((d.vertex .center).extentEquiv (h.vertices _))
        (fun i => (d.vertex (.member i)).extentEquiv (h.vertices _))).symm
  case cover n =>
    exact (BendCoverage.cover_exact (B := (d.vertex .center).Carrier) (fun i => (d.edge (InEdge.edge i)).arrow.presentation (h.edges _))).trans
      (Reindex.cover (fun i => d.link h (InEdge.edge i))
        (fun i => (d.vertex (.member i)).extentEquiv (h.vertices _))
        ((d.vertex .center).extentEquiv (h.vertices _))).symm
  case disjoint n =>
    exact (BendCoverage.disjoint_exact (B := (d.vertex .center).Carrier) (fun i => (d.edge (InEdge.edge i)).arrow.presentation (h.edges _))).trans
      (Reindex.disjoint (fun i => d.link h (InEdge.edge i))
        (fun i => (d.vertex (.member i)).extentEquiv (h.vertices _))
        ((d.vertex .center).extentEquiv (h.vertices _))).symm
  case setValued =>
    exact (BendUnary.setValued_exact _).trans
      (Reindex.setValued (d.link h UnaryEdge.arrow)
        ((d.vertex .source).extentEquiv (h.vertices _))
        ((d.vertex .target).extentEquiv (h.vertices _))).symm
  case total =>
    exact (BendUnary.total_exact _).trans
      (Reindex.total (d.link h UnaryEdge.arrow)
        ((d.vertex .source).extentEquiv (h.vertices _))
        ((d.vertex .target).extentEquiv (h.vertices _))).symm
  case singleValued =>
    exact (BendUnary.singleValued_exact _).trans
      (Reindex.single (d.link h UnaryEdge.arrow)
        ((d.vertex .source).extentEquiv (h.vertices _))
        ((d.vertex .target).extentEquiv (h.vertices _))).symm
  case inclusion =>
    exact BendInclusion.ambient_exact ((d.edge UnaryEdge.arrow).arrow.presentation (h.edges _))
      ⟨(d.vertex .source).embed,h.vertices _⟩ ⟨(d.vertex .target).embed,h.vertices _⟩
  case targetMultiplicity r =>
    exact (BendMultiplicityBounds.target_exact r _).trans
      (Reindex.targetMultiplicity r (d.link h UnaryEdge.arrow)
        ((d.vertex .source).extentEquiv (h.vertices _))
        ((d.vertex .target).extentEquiv (h.vertices _))).symm
  case sourceMultiplicity r =>
    exact (BendMultiplicityBounds.source_exact r _).trans
      (Reindex.sourceMultiplicity r (d.link h UnaryEdge.arrow)
        ((d.vertex .source).extentEquiv (h.vertices _))
        ((d.vertex .target).extentEquiv (h.vertices _))).symm

/-- A full raw binding can always be unpacked into directly coherent endpoints.
This is a mathematical existence fact, not duplication of a native callback. -/
def ofDiagram (d : Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier) : Packet.{u,w} U p where
  vertex := d.obj
  edge e := Edge.ofArrow (d.map e).val (d.map e).property.1 (d.map e).property.2

-- [proof->req~predicate-interpretation~1]
theorem raw_ofDiagram (d : Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier) :
    (ofDiagram d).rawDiagram = d := by
  apply Prefunctor.ext (F := (ofDiagram d).rawDiagram) (G := d) (fun _ => rfl)
  intro x y e
  apply Subtype.ext
  exact Edge.arrow_ofArrow _ _ _

end Packet

/-- Admission includes all vertices, independently of incidence. -/
structure Admitted {Q : Quiv.{z,v}}
    (d : Q ⥤q (rawGraph.{u,w} U).carrier) : Prop where
  vertices : ∀ x, (d.obj x).Valid
  arrows : ∀ {x y} (e : x ⟶ y), (d.map e).val.Valid

noncomputable def decodeDiagram {U : Type u} {Q : Quiv.{z,v}}
    (d : Q ⥤q (rawGraph.{u,w} U).carrier) (h : Admitted d) :
    Q ⥤q Predicates.semanticGraph.{u,w} U where
  obj x := (d.obj x).extent
  map e := Binding.relocate ((d.map e).val.decode (h.arrows e))
    (congrArg Vertex.extent (d.map e).property.1)
    (congrArg Vertex.extent (d.map e).property.2)

theorem decodeDiagram_congr {U : Type u} {Q : Quiv.{z,v}}
    {d e : Q ⥤q (rawGraph.{u,w} U).carrier} (hh : d = e) (hd : Admitted d) (he : Admitted e) :
    decodeDiagram d hd = decodeDiagram e he := by
  cases hh
  rfl

namespace Packet
variable {U : Type u} {p : Predicates.Symbol}

theorem admitted (d : Packet.{u,w} U p) (h : d.Valid) : Admitted d.rawDiagram :=
  ⟨h.vertices,h.edges⟩

-- [proof->req~predicate-interpretation~1]
theorem decode_rawDiagram (d : Packet.{u,w} U p) (h : d.Valid) :
    decodeDiagram d.rawDiagram (d.admitted h) = d.diagram h := rfl

theorem ofDiagramValid (d : Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier)
    (h : Admitted d) : (ofDiagram d).Valid where
  vertices := h.vertices
  edges e := by
    change (Edge.ofArrow (d.map e).val (d.map e).property.1 (d.map e).property.2).arrow.Valid
    exact (Edge.arrow_ofArrow (d.map e).val (d.map e).property.1 (d.map e).property.2).symm ▸ h.arrows e

-- [proof->req~predicate-interpretation~1]
theorem ofDiagram_decode (d : Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier)
    (h : Admitted d) : (ofDiagram d).diagram (ofDiagramValid d h) = decodeDiagram d h := by
  exact (decode_rawDiagram _ _).symm.trans (decodeDiagram_congr (raw_ofDiagram d) _ _)

end Packet

variable {U : Type u} {p : Predicates.Symbol}

/-- Original typed-arity view of a native total-edge binding. -/
noncomputable def original (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    Predicates.signature.arity p ⥤q (rawGraph.{u,w} U).carrier :=
  BendPredicateSignature.bindingEquiv p (rawGraph U) b.map

theorem originalAdmitted (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) : Admitted (original b) :=
  ⟨fun _ => b.admitted.vertices _,fun _ => b.admitted.arrows _⟩

-- [proof->req~predicate-interpretation~1]
theorem original_decode (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    decodeDiagram (original b) (originalAdmitted b) =
      (BendPredicateSignature.fromOriginal p).comp b.decode := rfl

noncomputable def unpack (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) : Packet.{u,w} U p :=
  Packet.ofDiagram (original b)

theorem unpackValid (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) : (unpack b).Valid :=
  Packet.ofDiagramValid (original b) (originalAdmitted b)

-- [proof->req~predicate-interpretation~1]
theorem unpack_code (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) : (unpack b).code = b.map := by
  apply (BendPredicateSignature.bindingEquiv p (rawGraph U)).injective
  change (BendPredicateSignature.bindingEquiv p (rawGraph U))
    ((BendPredicateSignature.bindingEquiv p (rawGraph U)).symm (unpack b).rawDiagram) = _
  rw [Equiv.apply_symm_apply]
  exact Packet.raw_ofDiagram (original b)

-- [proof->req~predicate-interpretation~1]
theorem unpack_decode (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    (unpack b).diagram (unpackValid b) = (BendPredicateSignature.fromOriginal p).comp b.decode :=
  (Packet.ofDiagram_decode (original b) (originalAdmitted b)).trans (original_decode b)

namespace Packet

/-- Packet admission is exactly the full native map and vertex/arrow admission. -/
noncomputable def binding (d : Packet.{u,w} U p) (h : d.Valid) :
    Binding.{u,w,0,0} (BendPredicateSignature.arity p) U where
  map := d.code
  admitted := ⟨fun _ => h.vertices _,fun _ => h.edges _⟩

-- [proof->req~predicate-interpretation~1]
theorem original_binding (d : Packet.{u,w} U p) (h : d.Valid) :
    original (d.binding h) = d.rawDiagram :=
  (BendPredicateSignature.bindingEquiv p (rawGraph U)).apply_symm_apply d.rawDiagram

-- [proof->req~predicate-interpretation~1]
theorem binding_decode (d : Packet.{u,w} U p) (h : d.Valid) :
    (BendPredicateSignature.fromOriginal p).comp (d.binding h).decode = d.diagram h := by
  exact (original_decode _).symm.trans
    ((decodeDiagram_congr (original_binding d h) _ _).trans (decode_rawDiagram d h))

end Packet

/-- Native Primitive's concrete packet, direct full-code equality and admission. -/
-- [impl->req~predicate-interpretation~1]
structure PrimitiveEvidence (p : Predicates.Symbol)
    (binding : BendMorphism.Code (BendPredicateSignature.arity p) (rawGraph.{u,w} U)) where
  packet : Packet.{u,w} U p
  same : packet.code.code = binding
  admitted : packet.Valid
  holds : Packet.Primitive p packet admitted

/-- Native Witness's complete diagram and equality of both binding actions. -/
-- [impl->req~predicate-interpretation~1]
structure Evidence (p : Predicates.Symbol)
    (binding : BendMorphism.Code (BendPredicateSignature.arity p) (rawGraph.{u,w} U)) where
  diagram : BendMorphism.Code (BendPredicateSignature.arity p) (rawGraph.{u,w} U)
  primitive : PrimitiveEvidence p diagram
  equal : diagram.Same binding

namespace Evidence
variable {binding next : BendMorphism.Code (BendPredicateSignature.arity p) (rawGraph.{u,w} U)}

noncomputable def introduce (d : Packet.{u,w} U p) (h : d.Valid) (hp : Packet.Primitive p d h) : Evidence p d.code.code :=
  ⟨d.code.code,⟨d,rfl,h,hp⟩,⟨fun _ => rfl,fun _ => rfl⟩⟩

-- [proof->req~dpgraph-interpretation~1]
def transport (eq : binding.Same next) (e : Evidence p binding) : Evidence p next :=
  ⟨e.diagram,e.primitive,⟨fun x => (e.equal.1 x).trans (eq.1 x),fun x => (e.equal.2 x).trans (eq.2 x)⟩⟩

-- [proof->req~predicate-interpretation~1]
theorem packet_same (e : Evidence p binding) : e.primitive.packet.code.code.Same binding := by
  rw [e.primitive.same]
  exact e.equal

/-- Hidden witness packets cannot admit invalid arrows or omit isolated vertices. -/
-- [proof->req~setmap-semantic-graph~1]
theorem admits (e : Evidence p binding) : binding.Valid ∧ BendAmbientGraph.Admission binding := by
  have he := (BendMorphism.Code.same_iff_eq _ _).mp e.packet_same
  rw [← he]
  exact ⟨e.primitive.packet.code.valid,(e.primitive.packet.binding e.primitive.admitted).admitted⟩

end Evidence

/-- Equality-witness membership is exactly the original concrete interpretation
on every admitted full binding, in both directions. -/
-- [proof->req~predicate-interpretation~1]
theorem evidence_exact (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    Nonempty (Evidence p b.map.code) ↔
      (BendPredicateSignature.fromOriginal p).comp b.decode ∈ (Predicates.interpretation U).meaning p := by
  constructor
  · rintro ⟨e⟩
    have he : (e.primitive.packet.binding e.primitive.admitted).decode = b.decode :=
      Binding.same_decode _ _ e.packet_same
    have hd := Packet.binding_decode e.primitive.packet e.primitive.admitted
    rw [he] at hd
    rw [hd]
    exact (Packet.primitive_exact _ _).mp e.primitive.holds
  · intro h
    have hp : Packet.Primitive p (unpack b) (unpackValid b) :=
      (Packet.primitive_exact _ _).mpr (by rw [unpack_decode]; exact h)
    have he := Evidence.introduce (unpack b) (unpackValid b) hp
    rw [unpack_code] at he
    exact ⟨he⟩

-- [proof->req~dpgraph-interpretation~1]
theorem evidence_respects {a b : BendMorphism.Code (BendPredicateSignature.arity p) (rawGraph.{u,w} U)}
    (eq : a.Same b) : Nonempty (Evidence p a) ↔ Nonempty (Evidence p b) :=
  ⟨fun h => h.map (Evidence.transport eq),
    fun h => h.map (Evidence.transport ⟨fun x => (eq.1 x).symm,fun x => (eq.2 x).symm⟩)⟩

/-- Mathematical form of Concrete.interpretation, using the existing generic API. -/
-- [impl->req~dpgraph-interpretation~1]
noncomputable def interpretation (U : Type u) :
    Interpretation BendPredicateSignature.signature (rawGraph.{u,w} U).carrier where
  meaning p := {d | Nonempty (Evidence p (BendMorphism.Map.fromPrefunctor
    (G := BendPredicateSignature.arity p) (H := rawGraph U) d).code)}

-- [proof->req~predicate-interpretation~1]
theorem interpretation_exact (b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U) :
    b.map.toPrefunctor ∈ (interpretation U).meaning p ↔
      (BendPredicateSignature.fromOriginal p).comp b.decode ∈ (Predicates.interpretation U).meaning p := by
  change Nonempty (Evidence p (BendMorphism.Map.fromPrefunctor b.map.toPrefunctor).code) ↔ _
  rw [BendMorphism.Map.from_to]
  exact evidence_exact b

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction_exact {G : BendMorphism.Graph.{v,z}}
    (f : BendMorphism.Map (BendPredicateSignature.arity p) G) (m : Binding.{u,w,v,z} G U) :
    (interpretation U).Satisfies m.map.toPrefunctor ⟨p,f.toPrefunctor⟩ ↔
      ((BendPredicateSignature.fromOriginal p).comp f.toPrefunctor).comp m.decode ∈
        (Predicates.interpretation U).meaning p := by
  change f.toPrefunctor.comp m.map.toPrefunctor ∈ (interpretation U).meaning p ↔ _
  rw [← BendMorphism.Map.to_comp]
  have hh := interpretation_exact (m.precompose f)
  rw [Binding.decode_precompose,← Prefunctor.comp_assoc] at hh
  exact hh

/-- Translation is the existing full-binding theorem instantiated at these meanings. -/
-- [proof->req~dpgraph-interpretation~1]
theorem translation {G : Quiv.{z,v}} {H : Quiv.{z',v'}}
    (φ : Formula BendPredicateSignature.signature G) (f : G ⥤q H)
    (m : H ⥤q (rawGraph.{u,w} U).carrier) :
    (interpretation U).Satisfies m (φ.translate f) ↔ (interpretation U).Satisfies (f.comp m) φ :=
  (interpretation U).satisfies_translate φ f m

/-- Whole-model restriction still requires declaration preservation. -/
-- [proof->req~dpgraph-model-reduct~1]
noncomputable def reduct {S : DPGraph.{0,0,0,z,v} BendPredicateSignature.signature}
    {T : DPGraph.{0,0,0,z',v'} BendPredicateSignature.signature}
    (f : Hom S T) (m : (interpretation U).Model T) : (interpretation U).Model S :=
  (interpretation U).reduct f m

-- [proof->req~dpgraph-model-reduct~1]
theorem reduct_action {S : DPGraph.{0,0,0,z,v} BendPredicateSignature.signature}
    {T : DPGraph.{0,0,0,z',v'} BendPredicateSignature.signature}
    (f : Hom S T) (m : (interpretation U).Model T) :
    (reduct f m).val = f.toPrefunctor.comp m.val := rfl

/-- Only the selected built-ins are insensitive to original-link-preserving
span isomorphism after equal literal endpoint subsets have been identified. -/
-- [proof->req~predicate-interpretation~1]
theorem selected_iso
    (d : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U)
    (e : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w'} U)
    (vertices : d.obj = e.obj)
    (arrows : ∀ {x y} (f : x ⟶ y), Nonempty (Span.Iso
      (Binding.relocate (d.map f) (congrFun vertices x) (congrFun vertices y)) (e.map f))) :
    d ∈ (Predicates.interpretation U).meaning p ↔ e ∈ (Predicates.interpretation U).meaning p := by
  classical
  rcases d with ⟨dv,de⟩
  rcases e with ⟨ev,ee⟩
  dsimp only at vertices
  cases vertices
  have iso : ∀ {x y} (f : x ⟶ y), Span.Iso (de f) (ee f) := fun f => Classical.choice (arrows f)
  cases p <;> simp only [Predicates.interpretation,Set.mem_ofPred_eq]
  case inverse => exact Predicates.inverse_iff (iso OppositeEdge.forward) (iso OppositeEdge.backward)
  case commutation => exact Predicates.commutation_iff (iso TriangleEdge.first) (iso TriangleEdge.second) (iso TriangleEdge.direct)
  case key n => exact Predicates.key_iff (fun i => iso (OutEdge.edge i))
  case cover n => exact Predicates.cover_iff (fun i => iso (InEdge.edge i))
  case disjoint n => exact Predicates.disjoint_iff (fun i => iso (InEdge.edge i))
  case setValued => exact Predicates.setValued_iff (iso UnaryEdge.arrow)
  case total => exact Predicates.total_iff (iso UnaryEdge.arrow)
  case singleValued => exact Predicates.singleValued_iff (iso UnaryEdge.arrow)
  case inclusion => exact Predicates.inclusion_iff (iso UnaryEdge.arrow)
  case targetMultiplicity r => exact Predicates.targetMultiplicity_iff r (iso UnaryEdge.arrow)
  case sourceMultiplicity r => exact Predicates.sourceMultiplicity_iff r (iso UnaryEdge.arrow)

/-- Every ordinary bounded diagram has a full native presentation; no subset
membership decision, object finiteness or head finiteness is required. -/
-- [impl->req~predicate-interpretation~1]
noncomputable def represent
    (d : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U) :
    Binding.{u,w,0,0} (BendPredicateSignature.arity p) U :=
  (BendAmbientGraph.represent d).precompose (BendPredicateSignature.arityEquiv p).toMap

-- [proof->req~predicate-arities~1]
theorem from_original_total :
    (BendPredicateSignature.fromOriginal p).comp (BendPredicateSignature.arityEquiv p).toMap.toPrefunctor =
      BendMorphism.Graph.fromOriginal (Predicates.signature.arity p) := by
  unfold BendPredicateSignature.fromOriginal
  rw [Prefunctor.comp_assoc,← BendMorphism.Map.to_comp,
    (BendPredicateSignature.arityEquiv p).right_inverse,BendMorphism.Map.to_id,Prefunctor.comp_id]

-- [proof->req~predicate-interpretation~1]
theorem represent_decode
    (d : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U) :
    (BendPredicateSignature.fromOriginal p).comp (represent d).decode =
      BendAmbientGraph.decodeOriginal (BendAmbientGraph.represent d) := by
  unfold represent
  rw [Binding.decode_precompose,← Prefunctor.comp_assoc,from_original_total]
  rfl

-- [proof->req~predicate-interpretation~1]
theorem representation_exact
    (d : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U) :
    Nonempty (Evidence p (represent d).map.code) ↔ d ∈ (Predicates.interpretation U).meaning p := by
  rw [evidence_exact,represent_decode]
  exact selected_iso _ d (funext (BendAmbientGraph.represent_vertex d))
    (fun e => ⟨Arrow.typedIso (BendAmbientGraph.represent_edge d e)⟩)

/-- Both the exact vertex extents and all original links accompany completeness. -/
-- [proof->req~predicate-interpretation~1]
theorem every_diagram
    (d : Predicates.signature.arity p ⥤q Predicates.semanticGraph.{u,w} U) :
    ∃ b : Binding.{u,w,0,0} (BendPredicateSignature.arity p) U,
      (∀ x, ((BendPredicateSignature.fromOriginal p).comp b.decode).obj x = d.obj x) ∧
      (∀ {x y} (e : x ⟶ y), Nonempty (Span.Iso
        (Arrow.ambient (((BendPredicateSignature.fromOriginal p).comp b.decode).map e))
        (Arrow.ambient (d.map e)))) ∧
      (Nonempty (Evidence p b.map.code) ↔ d ∈ (Predicates.interpretation U).meaning p) := by
  refine ⟨represent d,?_,?_,representation_exact d⟩
  · rw [represent_decode]
    exact BendAmbientGraph.represent_vertex d
  · rw [represent_decode]
    exact fun e => ⟨BendAmbientGraph.represent_edge d e⟩

end DPGraph.BendPredicateInterpretation
