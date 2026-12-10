module

public import Clafer.Constraints.IntegerNavigation
public import Clafer.BendConstraintTyping
public import FormalCD.BendIntegerOrder
public import DPGraph.BendAmbientGraph
public import DPGraph.BendNavigation
public import DPGraph.BendPredicateInterpretation

/-!
# Integer operands from navigation and Appendix 6 version comparison correspondence

SoSyM D.3–D.4, §5.3, §5.5 and Appendix 6 (PDF p.34), with accepted Q7
(`display.version >= server.version`, expressed as `not (display.version < server.version)`),
mirroring `bend/Clafer/constraint_integer/`.

Proves mathematical correspondence between Bend's finite-table integer support
binding, predicate-level partial extraction, relational version comparison,
Appendix 6 fragment, and affine 2-copy version-navigation model and canonical
`Clafer.Constraints.{IntegerBinding, VersionNavigation}`:
- `BendModelCode` (finite `AllD` vertex vector and edge table over
  `BendConstraintSupport.Support`) and `BendIntegerBinding` (reusing
  `FormalCD.BendInteger`, `DPGraph.BendAmbientGraph`, and `DPGraph.BendInclusion`),
  with bidirectional `toOrdinary` / `ofOrdinary` correspondence and exact
  obligation equivalence against `Clafer.Constraints.IntegerBinding`,
- constructive widening containment transport (`widenContains`, `widen_subset_exact`)
  and typed integer-singleton extraction (`singleton_defined_exact`),
- predicate-level extraction (`PredExtracts`, `PredWellDefined`, `PredResult`),
  structural strict order `intLt` with `intLt_not_eq_le`, and relational
  `CompareVersionsValid` with exact correspondence to
  `VersionNavigation.compareVersions`,
- Appendix 6 `Fragment` correspondence (`fragment`, `support`, `constraint`,
  `boundary`, `default_multiplicities`, `support_resolved`, `constraint_input`),
- `BendVersionModel` with affine 2-copy elimination (`paired_model_exact`),
  `version_singleton_exact`, `server_singleton_exact`, `operands_defined_exact`,
  and `comparison_defined_exact`.
-/

@[expose] public noncomputable section

universe u w

namespace Clafer.BendConstraintInteger

open CategoryTheory DPGraph DPGraph.Predicates
open DPGraph.BendSupport DPGraph.BendMorphism DPGraph.BendPredicateSignature
open DPGraph.BendAmbientGraph DPGraph.BendInclusion DPGraph.BendMultiplicityBounds
open DPGraph.BendNavigation DPGraph.BendPredicateInterpretation
open FormalCD FormalCD.BendInteger FormalCD.BendIntegerOrder
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.Constraints

/-! ## Section 1: Relocation helpers for ambient spans -/

private theorem relocate_inclusion_iff {U : Type u} {A B C D : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) :
    Predicates.Inclusion (Binding.relocate q hs ht) ↔ Predicates.Inclusion q := by
  cases hs; cases ht; rfl

private theorem relocate_targetMultiplicity_iff {U : Type u} {A B C D : Set U}
    (range : Predicates.Range) (q : DPGraph.Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) :
    Predicates.TargetMultiplicity range (Binding.relocate q hs ht) ↔
      Predicates.TargetMultiplicity range q := by
  cases hs; cases ht; rfl

private theorem relocate_navigationImage {U : Type u} {A B C D : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) (P : Set U) :
    navigationImage (Binding.relocate q hs ht) P = navigationImage q P := by
  cases hs; cases ht; rfl

private theorem binding_decode_inclusion_iff {G : BendMorphism.Graph.{0,0}} {U : Type u}
    (b : BendAmbientGraph.Binding.{u,w,0,0} G U) {x y : G.carrier} (edge : x ⟶ y) :
    Predicates.Inclusion (b.decode.map edge) ↔
      Predicates.Inclusion ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val)) :=
  relocate_inclusion_iff ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))

private theorem binding_decode_targetMultiplicity_iff {G : BendMorphism.Graph.{0,0}} {U : Type u}
    (range : Predicates.Range) (b : BendAmbientGraph.Binding.{u,w,0,0} G U)
    {x y : G.carrier} (edge : x ⟶ y) :
    Predicates.TargetMultiplicity range (b.decode.map edge) ↔
      Predicates.TargetMultiplicity range
        ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val)) :=
  relocate_targetMultiplicity_iff range
    ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))

private theorem binding_decode_navigationImage {G : BendMorphism.Graph.{0,0}} {U : Type u}
    (b : BendAmbientGraph.Binding.{u,w,0,0} G U) {x y : G.carrier} (edge : x ⟶ y) (P : Set U) :
    navigationImage (b.decode.map edge) P =
      navigationImage ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val)) P :=
  relocate_navigationImage ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))
    P

private theorem arrow_decode_eq_reindex {U : Type u} (a : BendAmbientGraph.Arrow.{u,w} U)
    (ha : a.Valid) :
    a.decode ha =
      Reindex.span (a.presentation ha).toSpan
        (a.source.extentEquiv ha.source_valid)
        (a.target.extentEquiv ha.target_valid) :=
  rfl

private theorem arrow_targetMultiplicity_iff {U : Type u}
    (range : Predicates.Range) (a : BendAmbientGraph.Arrow.{u,w} U) (ha : a.Valid) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity range (a.presentation ha)) ↔
      Predicates.TargetMultiplicity range (a.decode ha) := by
  rw [BendMultiplicityBounds.target_exact, arrow_decode_eq_reindex a ha,
    Reindex.targetMultiplicity]

private theorem arrow_inclusion_iff {U : Type u}
    (a : BendAmbientGraph.Arrow.{u,w} U) (ha : a.Valid) :
    Nonempty (BendInclusion.Inclusion (a.presentation ha) a.source.embed a.target.embed) ↔
      Predicates.Inclusion (a.decode ha) :=
  BendInclusion.ambient_exact (a.presentation ha)
    ⟨a.source.embed, ha.source_valid⟩ ⟨a.target.embed, ha.target_valid⟩

private theorem arrow_navigationImage_exact {U : Type u}
    (a : BendAmbientGraph.Arrow.{u,w} U) (ha : a.Valid) (P : Set U) (y : U) :
    Nonempty (NavigationImage a.raw a.source.embed a.target.embed P y) ↔
      y ∈ navigationImage (a.decode ha) P :=
  BendNavigation.ambient_navigation_exact (a.presentation ha)
    ⟨a.source.embed, ha.source_valid⟩ ⟨a.target.embed, ha.target_valid⟩ P y

/-! ## Section 2: Finite Support Model Code and Integer Binding Correspondence -/

-- [impl->req~clafer-integer-extraction~1]
/-- Finite vertex vector and edge table mapping a Bend constraint support `s`
into the raw ambient descriptor graph `BendAmbientGraph.rawGraph.{u,w} U`. -/
structure BendModelCode (s : BendConstraintSupport.Support) (U : Type u) where
  vertices : AllD (fun _ => BendAmbientGraph.Vertex U) s.classes
  edges : AllD (fun _ => BendAmbientGraph.Arrow.{u,w} U) s.maps

namespace BendModelCode

variable {s : BendConstraintSupport.Support} {U : Type u}

def vertex (c : BendModelCode.{u,w} s U) (x : s.Vertex) : BendAmbientGraph.Vertex U :=
  allDAt x c.vertices

def edge (c : BendModelCode.{u,w} s U) (e : s.Edge) : BendAmbientGraph.Arrow.{u,w} U :=
  allDAt e c.edges

def toCode (c : BendModelCode.{u,w} s U) :
    BendMorphism.Code s.graph (BendAmbientGraph.rawGraph.{u,w} U) where
  vertex := c.vertex
  edge := c.edge

def ofCode (c : BendMorphism.Code s.graph (BendAmbientGraph.rawGraph.{u,w} U)) :
    BendModelCode.{u,w} s U where
  vertices := allDOfFn (P := fun _ => BendAmbientGraph.Vertex U) s.classes c.vertex
  edges := allDOfFn (P := fun _ => BendAmbientGraph.Arrow.{u,w} U) s.maps c.edge

@[simp] theorem ofCode_toCode (c : BendModelCode.{u,w} s U) :
    ofCode c.toCode = c := by
  cases c with
  | mk vs es =>
    dsimp [ofCode, toCode]
    congr 1
    · exact allDOfFn_allDAt (P := fun _ => BendAmbientGraph.Vertex U) vs
    · exact allDOfFn_allDAt (P := fun _ => BendAmbientGraph.Arrow.{u,w} U) es

@[simp] theorem toCode_ofCode
    (c : BendMorphism.Code s.graph (BendAmbientGraph.rawGraph.{u,w} U)) :
    (ofCode c).toCode = c := by
  cases c with
  | mk vf ef =>
    dsimp [ofCode, toCode, vertex, edge]
    congr 1
    · funext x
      exact allDAt_allDOfFn (P := fun _ => BendAmbientGraph.Vertex U) s.classes vf x
    · funext e
      exact allDAt_allDOfFn (P := fun _ => BendAmbientGraph.Arrow.{u,w} U) s.maps ef e

-- [proof->req~clafer-integer-extraction~1]
/-- Finite vertex vectors and edge tables are equivalent to morphism codes into
the ambient descriptor graph. -/
def codeEquiv (s : BendConstraintSupport.Support) (U : Type u) :
    BendModelCode.{u,w} s U ≃
      BendMorphism.Code s.graph (BendAmbientGraph.rawGraph.{u,w} U) :=
  ⟨toCode, ofCode, ofCode_toCode, toCode_ofCode⟩

def toBinding (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode) :
    BendAmbientGraph.Binding.{u,w,0,0} s.graph U where
  map := ⟨c.toCode, hv⟩
  admitted := ha

-- [impl->req~clafer-integer-extraction~1]
/-- Decode a valid admitted finite model code into a canonical prefunctor
`s.decode.graph ⥤q semanticGraph.{u,w} U`. -/
def decodePrefunctor (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode) :
    s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U :=
  s.fromDecodeGraph.comp (c.toBinding hv ha).decode

theorem decodePrefunctor_obj (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    (v : s.decode.Vertex) :
    (c.decodePrefunctor hv ha).obj v = (c.vertex (encodeVertex v)).extent :=
  rfl

theorem decodePrefunctor_obj_decode (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    (x : s.Vertex) :
    (c.decodePrefunctor hv ha).obj (decodeVertex x) = (c.vertex x).extent := by
  rw [decodePrefunctor_obj, encodeVertex_decodeVertex]

theorem decodePrefunctor_map_ambient (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    {u' v' : s.decode.Vertex} (a : s.decode.Arrow u' v') :
    BendAmbientGraph.Arrow.ambient ((c.decodePrefunctor hv ha).map a) =
      BendAmbientGraph.Arrow.ambient
        ((c.edge (encodeEdge a.val)).decode (ha.arrows (encodeEdge a.val))) :=
  rfl

theorem decodePrefunctor_arrow_inclusion_iff (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    (e : s.Edge) :
    Predicates.Inclusion ((c.decodePrefunctor hv ha).map (s.decode.arrow (decodeEdge e))) ↔
      Nonempty (BendInclusion.Inclusion
        ((c.edge e).presentation (ha.arrows e))
        (c.edge e).source.embed (c.edge e).target.embed) := by
  have hrel := binding_decode_inclusion_iff (c.toBinding hv ha)
    (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e)))
  refine hrel.trans ((arrow_inclusion_iff _ _).symm.trans ?_)
  have hcongr : ∀ {e₁ e₂ : s.Edge}, e₁ = e₂ →
      (Nonempty (BendInclusion.Inclusion ((c.edge e₁).presentation (ha.arrows e₁))
          (c.edge e₁).source.embed (c.edge e₁).target.embed) ↔
        Nonempty (BendInclusion.Inclusion ((c.edge e₂).presentation (ha.arrows e₂))
          (c.edge e₂).source.embed (c.edge e₂).target.embed)) := by
    rintro _ _ rfl; exact Iff.rfl
  exact hcongr (encodeEdge_decodeEdge e)

theorem decodePrefunctor_arrow_targetMultiplicity_iff (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    (range : Predicates.Range) (e : s.Edge) :
    Predicates.TargetMultiplicity range
        ((c.decodePrefunctor hv ha).map (s.decode.arrow (decodeEdge e))) ↔
      Nonempty (BendMultiplicityBounds.TargetMultiplicity range
        ((c.edge e).presentation (ha.arrows e))) := by
  have hrel := binding_decode_targetMultiplicity_iff range (c.toBinding hv ha)
    (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e)))
  refine hrel.trans ((arrow_targetMultiplicity_iff range _ _).symm.trans ?_)
  have hcongr : ∀ {e₁ e₂ : s.Edge}, e₁ = e₂ →
      (Nonempty (BendMultiplicityBounds.TargetMultiplicity range
          ((c.edge e₁).presentation (ha.arrows e₁))) ↔
        Nonempty (BendMultiplicityBounds.TargetMultiplicity range
          ((c.edge e₂).presentation (ha.arrows e₂)))) := by
    rintro _ _ rfl; exact Iff.rfl
  exact hcongr (encodeEdge_decodeEdge e)

theorem decodePrefunctor_arrow_navigationImage (c : BendModelCode.{u,w} s U)
    (hv : c.toCode.Valid) (ha : BendAmbientGraph.Admission c.toCode)
    (e : s.Edge) (P : Set U) :
    navigationImage ((c.decodePrefunctor hv ha).map (s.decode.arrow (decodeEdge e))) P =
      {y | Nonempty (NavigationImage (c.edge e).raw
        (c.edge e).source.embed (c.edge e).target.embed P y)} := by
  have hrel := binding_decode_navigationImage (c.toBinding hv ha)
    (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e))) P
  refine hrel.trans ?_
  ext y
  refine (arrow_navigationImage_exact _ _ P y).symm.trans ?_
  have hcongr : ∀ {e₁ e₂ : s.Edge}, e₁ = e₂ →
      (Nonempty (NavigationImage (c.edge e₁).raw
          (c.edge e₁).source.embed (c.edge e₁).target.embed P y) ↔
        Nonempty (NavigationImage (c.edge e₂).raw
          (c.edge e₂).source.embed (c.edge e₂).target.embed P y)) := by
    rintro _ _ rfl; exact Iff.rfl
  exact hcongr (encodeEdge_decodeEdge e)

-- [impl->req~clafer-integer-extraction~1]
/-- Represent any ordinary semantic support prefunctor `m` as a finite Bend
vertex vector and edge table preserving exact vertex extents and link keys. -/
def ofPrefunctor (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U) :
    BendModelCode.{u,w} s U where
  vertices := allDOfFn (P := fun _ => BendAmbientGraph.Vertex U) s.classes fun x =>
    BendAmbientGraph.Vertex.ofSubset (m.obj (decodeVertex x))
  edges := allDOfFn (P := fun _ => BendAmbientGraph.Arrow.{u,w} U) s.maps fun e =>
    BendAmbientGraph.Arrow.ofSpan
      (m.map (⟨decodeEdge e, decode_mapSource_eq s e, decode_mapTarget_eq s e⟩ :
        s.decode.Arrow (decodeVertex (s.mapSource e)) (decodeVertex (s.mapTarget e))))

theorem ofPrefunctor_vertex (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U)
    (x : s.Vertex) :
    (ofPrefunctor m).vertex x = BendAmbientGraph.Vertex.ofSubset (m.obj (decodeVertex x)) :=
  allDAt_allDOfFn (P := fun _ => BendAmbientGraph.Vertex U) s.classes _ x

theorem ofPrefunctor_edge (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U)
    (e : s.Edge) :
    (ofPrefunctor m).edge e =
      BendAmbientGraph.Arrow.ofSpan
        (m.map (⟨decodeEdge e, decode_mapSource_eq s e, decode_mapTarget_eq s e⟩ :
          s.decode.Arrow (decodeVertex (s.mapSource e)) (decodeVertex (s.mapTarget e)))) :=
  allDAt_allDOfFn (P := fun _ => BendAmbientGraph.Arrow.{u,w} U) s.maps _ e

-- [proof->req~clafer-integer-extraction~1]
theorem ofPrefunctor_valid (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U) :
    (ofPrefunctor m).toCode.Valid := by
  constructor
  · intro e
    change ((ofPrefunctor m).edge e).source = (ofPrefunctor m).vertex (s.mapSource e)
    rw [ofPrefunctor_edge, ofPrefunctor_vertex]
    rfl
  · intro e
    change ((ofPrefunctor m).edge e).target = (ofPrefunctor m).vertex (s.mapTarget e)
    rw [ofPrefunctor_edge, ofPrefunctor_vertex]
    rfl

-- [proof->req~clafer-integer-extraction~1]
theorem ofPrefunctor_admitted (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U) :
    BendAmbientGraph.Admission (ofPrefunctor m).toCode where
  vertices x := by
    change ((ofPrefunctor m).vertex x).Valid
    rw [ofPrefunctor_vertex]
    exact BendAmbientGraph.Vertex.ofSubset_valid _
  arrows e := by
    change ((ofPrefunctor m).edge e).Valid
    rw [ofPrefunctor_edge]
    exact BendAmbientGraph.Arrow.ofSpan_valid _

-- [proof->req~clafer-integer-extraction~1]
theorem ofPrefunctor_decode_obj (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U)
    (v : s.decode.Vertex) :
    ((ofPrefunctor m).decodePrefunctor (ofPrefunctor_valid m) (ofPrefunctor_admitted m)).obj v =
      m.obj v := by
  rw [decodePrefunctor_obj, ofPrefunctor_vertex, BendAmbientGraph.Vertex.ofSubset_extent,
    decodeVertex_encodeVertex]

theorem ambient_decode_congr {a₁ a₂ : BendAmbientGraph.Arrow.{u,w} U} (h : a₁ = a₂)
    (h₁ : a₁.Valid) (h₂ : a₂.Valid) :
    BendAmbientGraph.Arrow.ambient (a₁.decode h₁) =
      BendAmbientGraph.Arrow.ambient (a₂.decode h₂) := by
  cases h; rfl

theorem map_ambient_congr {s : Clafer.Constraints.Support}
    (m : s.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U)
    {u₁ u₂ v₁ v₂ : s.Vertex} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (a₁ : s.Arrow u₁ v₁) (a₂ : s.Arrow u₂ v₂) (he : a₁.val = a₂.val) :
    BendAmbientGraph.Arrow.ambient (m.map a₁) = BendAmbientGraph.Arrow.ambient (m.map a₂) := by
  subst hu; subst hv
  cases Subtype.ext he
  rfl

-- [proof->req~clafer-integer-extraction~1]
def ofPrefunctor_decode_map_iso (m : s.decode.graph ⥤q DPGraph.Predicates.semanticGraph.{u,w} U)
    {u' v' : s.decode.Vertex} (a : s.decode.Arrow u' v') :
    DPGraph.Span.Iso
      (BendAmbientGraph.Arrow.ambient
        (((ofPrefunctor m).decodePrefunctor (ofPrefunctor_valid m) (ofPrefunctor_admitted m)).map a))
      (BendAmbientGraph.Arrow.ambient (m.map a)) := by
  rw [decodePrefunctor_map_ambient]
  let a' : s.decode.Arrow
      (decodeVertex (s.mapSource (encodeEdge a.val)))
      (decodeVertex (s.mapTarget (encodeEdge a.val))) :=
    ⟨decodeEdge (encodeEdge a.val), decode_mapSource_eq s (encodeEdge a.val),
      decode_mapTarget_eq s (encodeEdge a.val)⟩
  have hspan :
      BendAmbientGraph.Arrow.ambient
          (((ofPrefunctor m).edge (encodeEdge a.val)).decode
            ((ofPrefunctor_admitted m).arrows (encodeEdge a.val))) =
        BendAmbientGraph.Arrow.ambient
          ((BendAmbientGraph.Arrow.ofSpan (m.map a')).decode
            (BendAmbientGraph.Arrow.ofSpan_valid (m.map a'))) :=
    ambient_decode_congr (ofPrefunctor_edge m (encodeEdge a.val)) _ _
  rw [hspan]
  have hs : decodeVertex (s.mapSource (encodeEdge a.val)) = u' := by
    rw [← decode_mapSource_eq, decodeEdge_encodeEdge]
    exact a.property.1
  have ht : decodeVertex (s.mapTarget (encodeEdge a.val)) = v' := by
    rw [← decode_mapTarget_eq, decodeEdge_encodeEdge]
    exact a.property.2
  have hmap :
      BendAmbientGraph.Arrow.ambient (m.map a') =
        BendAmbientGraph.Arrow.ambient (m.map a) :=
    map_ambient_congr m hs ht a' a (decodeEdge_encodeEdge a.val)
  rw [← hmap]
  exact BendAmbientGraph.Arrow.ofSpanIso (m.map a')

end BendModelCode

-- [impl->req~clafer-integer-extraction~1]
/-- Bend semantic support binding over a finite vertex vector and edge table,
combining `FormalCD.BendInteger.Code`, `BendAmbientGraph.Vertex.SameExtent`,
and `DPGraph.BendInclusion.Inclusion`. -/
structure BendIntegerBinding (s : BendConstraintSupport.Support) (U : Type u) where
  realization : FormalCD.BendInteger.Code U
  realization_valid : realization.Valid
  model : BendModelCode.{u,w} s U
  model_valid : model.toCode.Valid
  admitted : BendAmbientGraph.Admission model.toCode
  same_id : ∀ x y : s.Vertex, s.classId x = s.classId y →
    BendAmbientGraph.Vertex.SameExtent (model.vertex x) (model.vertex y)
  inclusion : ∀ e : s.Edge, s.mapKind e = .inclusion →
    BendInclusion.Inclusion
      ((model.edge e).presentation (admitted.arrows e))
      (model.edge e).source.embed
      (model.edge e).target.embed
  integer_domain : ∀ x : s.Vertex, s.isInteger x = true →
    BendAmbientGraph.Vertex.SameExtent (model.vertex x) realization.domain

namespace BendIntegerBinding

variable {s : BendConstraintSupport.Support} {U : Type u}

-- [impl->req~clafer-integer-extraction~1]
/-- Decode a Bend integer binding into a canonical `Clafer.Constraints.IntegerBinding`. -/
def toOrdinary (b : BendIntegerBinding.{u,w} s U) :
    Clafer.Constraints.IntegerBinding.{u,w} s.decode U where
  realization := b.realization.toOrdinary b.realization_valid
  model := b.model.decodePrefunctor b.model_valid b.admitted
  same_id u v hid :=
    (b.same_id (encodeVertex u) (encodeVertex v) hid).extent_eq
  inclusion e hk := by
    have hk' : s.mapKind (encodeEdge e) = .inclusion := by
      simpa [BendConstraintSupport.Support.decode, BendConstraintSupport.MapRef.decode,
        BendConstraintSupport.Support.mapKind] using hk
    have hinc :=
      (b.model.decodePrefunctor_arrow_inclusion_iff b.model_valid b.admitted (encodeEdge e)).mpr
        ⟨b.inclusion (encodeEdge e) hk'⟩
    have he : decodeEdge (encodeEdge e) = e := decodeEdge_encodeEdge e
    have hcast : ∀ {e₁ e₂ : s.decode.Edge} (h : e₁ = e₂),
        Predicates.Inclusion ((b.model.decodePrefunctor b.model_valid b.admitted).map (s.decode.arrow e₁)) →
        Predicates.Inclusion ((b.model.decodePrefunctor b.model_valid b.admitted).map (s.decode.arrow e₂)) := by
      rintro _ _ rfl h; exact h
    exact hcast he hinc
  integer_domain u hint := by
    have hint' : s.isInteger (encodeVertex u) = true := hint
    exact (b.integer_domain (encodeVertex u) hint').extent_eq.trans
      (b.realization.domain_exact b.realization_valid)

theorem inclusion_of_ambientIso {A B A' B' : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (r : DPGraph.Span.{u,u,max u w} A' B')
    (hA : A = A') (hB : B = B')
    (hiso : DPGraph.Span.Iso (BendAmbientGraph.Arrow.ambient q) (BendAmbientGraph.Arrow.ambient r))
    (hr : Predicates.Inclusion r) : Predicates.Inclusion q := by
  subst hA; subst hB
  let iso := BendAmbientGraph.Arrow.typedIso hiso
  refine ⟨⟨fun l₁ l₂ he => iso.equiv.injective (hr.1.1 ((iso.source_eq l₁).trans (he.trans (iso.source_eq l₂).symm))),
    fun a => by
      obtain ⟨l, hl⟩ := hr.1.2 a
      refine ⟨iso.equiv.symm l, ?_⟩
      have hs := iso.source_eq (iso.equiv.symm l)
      simp only [Equiv.apply_symm_apply] at hs
      exact hs.symm.trans hl⟩,
    fun l => ?_⟩
  exact (congrArg Subtype.val (iso.target_eq l)).symm.trans
    ((hr.2 (iso.equiv l)).trans (congrArg Subtype.val (iso.source_eq l)))

-- [impl->req~clafer-integer-extraction~1]
/-- Represent any canonical `Clafer.Constraints.IntegerBinding` as a
`BendIntegerBinding` with the exact realization, vertex extents, and link keys. -/
def ofOrdinary (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U) :
    BendIntegerBinding.{u,w} s U where
  realization := FormalCD.BendInteger.Code.fromOrdinary b.realization
  realization_valid := FormalCD.BendInteger.Code.fromOrdinary_valid b.realization
  model := BendModelCode.ofPrefunctor b.model
  model_valid := BendModelCode.ofPrefunctor_valid b.model
  admitted := BendModelCode.ofPrefunctor_admitted b.model
  same_id x y hid := by
    apply BendAmbientGraph.Vertex.sameExtentOfEq
    rw [BendModelCode.ofPrefunctor_vertex, BendModelCode.ofPrefunctor_vertex,
      BendAmbientGraph.Vertex.ofSubset_extent, BendAmbientGraph.Vertex.ofSubset_extent]
    exact b.same_id (decodeVertex x) (decodeVertex y)
      (by rw [Support.decode_classId, Support.decode_classId]; exact hid)
  inclusion e hk := by
    have hinc : Predicates.Inclusion
        (((BendModelCode.ofPrefunctor b.model).decodePrefunctor
          (BendModelCode.ofPrefunctor_valid b.model)
          (BendModelCode.ofPrefunctor_admitted b.model)).map (s.decode.arrow (decodeEdge e))) :=
      inclusion_of_ambientIso
        (((BendModelCode.ofPrefunctor b.model).decodePrefunctor
          (BendModelCode.ofPrefunctor_valid b.model)
          (BendModelCode.ofPrefunctor_admitted b.model)).map (s.decode.arrow (decodeEdge e)))
        (b.model.map (s.decode.arrow (decodeEdge e)))
        (BendModelCode.ofPrefunctor_decode_obj b.model _)
        (BendModelCode.ofPrefunctor_decode_obj b.model _)
        (BendModelCode.ofPrefunctor_decode_map_iso b.model (s.decode.arrow (decodeEdge e)))
        (b.inclusion (decodeEdge e) (by rw [Support.decode_mapKind]; exact hk))
    exact Classical.choice
      ((BendModelCode.decodePrefunctor_arrow_inclusion_iff _ _ _ e).mp hinc)
  integer_domain x hint := by
    apply BendAmbientGraph.Vertex.sameExtentOfEq
    rw [BendModelCode.ofPrefunctor_vertex, BendAmbientGraph.Vertex.ofSubset_extent,
      FormalCD.BendInteger.Code.domain_exact _ (FormalCD.BendInteger.Code.fromOrdinary_valid _),
      FormalCD.BendInteger.Code.ordinary_roundtrip]
    exact b.integer_domain (decodeVertex x) (by rw [Support.decode_integer]; exact hint)

-- [proof->req~clafer-integer-extraction~1]
theorem ofOrdinary_toOrdinary_realization
    (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U) :
    (ofOrdinary b).toOrdinary.realization = b.realization :=
  FormalCD.BendInteger.Code.ordinary_roundtrip b.realization

-- [proof->req~clafer-integer-extraction~1]
theorem ofOrdinary_toOrdinary_obj
    (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U) (v : s.decode.Vertex) :
    (ofOrdinary b).toOrdinary.model.obj v = b.model.obj v :=
  BendModelCode.ofPrefunctor_decode_obj b.model v

-- [proof->req~clafer-integer-extraction~1]
def ofOrdinary_toOrdinary_map_iso
    (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U)
    {u' v' : s.decode.Vertex} (a : s.decode.Arrow u' v') :
    DPGraph.Span.Iso
      (BendAmbientGraph.Arrow.ambient ((ofOrdinary b).toOrdinary.model.map a))
      (BendAmbientGraph.Arrow.ambient (b.model.map a)) :=
  BendModelCode.ofPrefunctor_decode_map_iso b.model a

-- [proof->req~clafer-integer-extraction~1]
/-- Exact existence equivalence between Bend integer support bindings and
canonical `Clafer.Constraints.IntegerBinding`. -/
theorem integerBinding_exact (s : BendConstraintSupport.Support) (U : Type u) :
    Nonempty (BendIntegerBinding.{u,w} s U) ↔
      Nonempty (Clafer.Constraints.IntegerBinding.{u,w} s.decode U) :=
  ⟨fun ⟨b⟩ => ⟨b.toOrdinary⟩, fun ⟨b⟩ => ⟨ofOrdinary b⟩⟩

-- [proof->req~clafer-integer-extraction~1]
/-- Pointwise equivalence of all three `BendIntegerBinding` obligations against
the canonical `Clafer.Constraints.IntegerBinding` obligations for a fixed
valid integer code `r` and admitted finite model code `m`. -/
theorem conditions_exact (r : FormalCD.BendInteger.Code U) (hr : r.Valid)
    (m : BendModelCode.{u,w} s U) (hv : m.toCode.Valid)
    (ha : BendAmbientGraph.Admission m.toCode) :
    (Nonempty (∀ x y : s.Vertex, s.classId x = s.classId y →
        BendAmbientGraph.Vertex.SameExtent (m.vertex x) (m.vertex y)) ∧
      Nonempty (∀ e : s.Edge, s.mapKind e = .inclusion →
        BendInclusion.Inclusion ((m.edge e).presentation (ha.arrows e))
          (m.edge e).source.embed (m.edge e).target.embed) ∧
      Nonempty (∀ x : s.Vertex, s.isInteger x = true →
        BendAmbientGraph.Vertex.SameExtent (m.vertex x) r.domain)) ↔
    ((∀ u v : s.decode.Vertex, s.decode.classId u = s.decode.classId v →
        (m.decodePrefunctor hv ha).obj u = (m.decodePrefunctor hv ha).obj v) ∧
      (∀ e : s.decode.Edge, (s.decode.mapRef e).kind = .inclusion →
        Predicates.Inclusion ((m.decodePrefunctor hv ha).map (s.decode.arrow e))) ∧
      (∀ u : s.decode.Vertex, s.decode.integer u = true →
        (m.decodePrefunctor hv ha).obj u = (r.toOrdinary hr).domain)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hsame⟩, ⟨hinc⟩, ⟨hint⟩⟩
    let b : BendIntegerBinding.{u,w} s U :=
      ⟨r, hr, m, hv, ha, hsame, hinc, hint⟩
    exact ⟨b.toOrdinary.same_id, b.toOrdinary.inclusion, b.toOrdinary.integer_domain⟩
  · rintro ⟨hsame, hinc, hint⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun x y hid => BendAmbientGraph.Vertex.sameExtentOfEq ?_⟩
      simpa only [BendModelCode.decodePrefunctor_obj_decode] using
        hsame (decodeVertex x) (decodeVertex y)
          (by rw [Support.decode_classId, Support.decode_classId]; exact hid)
    · refine ⟨fun e hk => Classical.choice ?_⟩
      exact (m.decodePrefunctor_arrow_inclusion_iff hv ha e).mp
        (hinc (decodeEdge e) (by rw [Support.decode_mapKind]; exact hk))
    · refine ⟨fun x hx => BendAmbientGraph.Vertex.sameExtentOfEq ?_⟩
      rw [r.domain_exact hr]
      simpa only [BendModelCode.decodePrefunctor_obj_decode] using
        hint (decodeVertex x) (by rw [Support.decode_integer]; exact hx)

def widenInclusionStep (b : BendIntegerBinding.{u,w} s U)
    {x y : s.Vertex} (e : s.Edge) (hk : s.mapKind e = .inclusion)
    (hsrc : s.mapSource e = x) (hdst : s.mapTarget e = y) {u : U}
    (hx : (b.model.vertex x).Contains u) : (b.model.vertex y).Contains u :=
  have hvs : (b.model.edge e).source = b.model.vertex x :=
    (b.model_valid.1 e).trans (congrArg b.model.vertex hsrc)
  have hvt : (b.model.edge e).target = b.model.vertex y :=
    (b.model_valid.2 e).trans (congrArg b.model.vertex hdst)
  let srcObj : (b.model.edge e).source.Carrier := hvs.symm ▸ hx.val
  have hsrcVal : (b.model.edge e).source.embed srcObj = u := by
    have hcast : ∀ {v₁ v₂ : BendAmbientGraph.Vertex U} (h : v₁ = v₂)
        (z : v₂.Carrier), v₁.embed (h.symm ▸ z) = v₂.embed z := by
      rintro _ _ rfl _; rfl
    exact (hcast hvs hx.val).trans hx.property
  let atSrc := b.inclusion e hk srcObj
  let tgtObj : (b.model.vertex y).Carrier := hvt ▸ atSrc.target
  ⟨tgtObj, by
    have hcast : ∀ {v₁ v₂ : BendAmbientGraph.Vertex U} (h : v₁ = v₂)
        (z : v₁.Carrier), v₂.embed (h ▸ z) = v₁.embed z := by
      rintro _ _ rfl _; rfl
    exact (hcast hvt atSrc.target).trans (atSrc.literal.trans hsrcVal)⟩

-- [impl->req~clafer-integer-extraction~1]
/-- Constructive ambient containment transport along a Bend widening derivation,
implemented directly via `Widen.rec` without equation-compiler recursion. -/
def widenContains (b : BendIntegerBinding.{u,w} s U)
    {x y : s.Vertex} (w : BendConstraintSupport.Widen s x y) {u : U} :
    (b.model.vertex x).Contains u → (b.model.vertex y).Contains u :=
  @BendConstraintSupport.Widen.rec s
    (fun x y _ => ∀ u, (b.model.vertex x).Contains u → (b.model.vertex y).Contains u)
    (fun {x y} hid _ hx =>
      let step := (b.same_id x y hid).forth hx.val
      ⟨step.val, step.property.symm.trans hx.property⟩)
    (fun {_ _} e hk hsrc hdst _ hx => b.widenInclusionStep e hk hsrc hdst hx)
    (fun {_} _ {_} _ _ ih1 ih2 u hx => ih2 u (ih1 u hx))
    x y w u

-- [proof->req~clafer-integer-extraction~1]
/-- Exact correspondence between live Bend vertex-containment transport and
canonical ambient subset inclusion. -/
theorem widen_subset_iff (b : BendIntegerBinding.{u,w} s U) (x y : s.Vertex) :
    Nonempty (∀ u, (b.model.vertex x).Contains u → (b.model.vertex y).Contains u) ↔
      Set.Subset (b.toOrdinary.model.obj (decodeVertex x))
        (b.toOrdinary.model.obj (decodeVertex y)) := by
  have hxEq : (b.toOrdinary.model.obj (decodeVertex x) : Set U) = (b.model.vertex x).extent :=
    b.model.decodePrefunctor_obj_decode b.model_valid b.admitted x
  have hyEq : (b.toOrdinary.model.obj (decodeVertex y) : Set U) = (b.model.vertex y).extent :=
    b.model.decodePrefunctor_obj_decode b.model_valid b.admitted y
  constructor
  · rintro ⟨f⟩ u hu
    have hu' : u ∈ (b.model.vertex x).extent := hxEq ▸ hu
    obtain ⟨hx⟩ := (BendAmbientGraph.Vertex.contains_exact _ u).mpr hu'
    exact hyEq.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ u).mp ⟨f u hx⟩
  · intro hsub
    refine ⟨fun u hx => Classical.choice ?_⟩
    have hmem : Set.Mem (b.toOrdinary.model.obj (decodeVertex x)) u :=
      hxEq.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ u).mp ⟨hx⟩
    have hmem' : u ∈ (b.model.vertex y).extent := hyEq ▸ hsub hmem
    exact (BendAmbientGraph.Vertex.contains_exact _ u).mpr hmem'

-- [proof->req~clafer-integer-extraction~1]
/-- Every Bend widening derivation yields both constructive containment
transport and the canonical `IntegerBinding.widen_subset` inclusion. -/
theorem widen_subset_exact (b : BendIntegerBinding.{u,w} s U)
    {x y : s.Vertex} (w : BendConstraintSupport.Widen s x y) :
    Nonempty (∀ u, (b.model.vertex x).Contains u → (b.model.vertex y).Contains u) ∧
    Set.Subset (b.toOrdinary.model.obj (decodeVertex x))
      (b.toOrdinary.model.obj (decodeVertex y)) :=
  ⟨⟨fun _ hx => b.widenContains w hx⟩, b.toOrdinary.widen_subset (decodeWiden w)⟩

-- [proof->req~clafer-integer-extraction~1]
/-- A typed integer-vertex object supplies the realization domain hypothesis
for singleton extraction, matching canonical `IntegerBinding.singleton_defined`. -/
theorem singleton_defined_exact (b : BendIntegerBinding.{u,w} s U)
    {v : s.Vertex} (primitive : s.isInteger v = true) {u : U}
    (hu : (b.model.vertex v).Contains u) :
    Nonempty (FormalCD.BendInteger.Extracts b.realization
      (FormalCD.BendInteger.singleton u) (b.realization.decode u)) ∧
    b.toOrdinary.realization.extract {u} = some (b.toOrdinary.realization.decode u) := by
  have hvEq : (b.toOrdinary.model.obj (decodeVertex v) : Set U) = (b.model.vertex v).extent :=
    b.model.decodePrefunctor_obj_decode b.model_valid b.admitted v
  have hmem : Set.Mem (b.toOrdinary.model.obj (decodeVertex v)) u :=
    hvEq.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ u).mp ⟨hu⟩
  have hprim' : s.decode.integer (decodeVertex v) = true := by
    rw [decode_isInteger_eq]; exact primitive
  have hord := b.toOrdinary.singleton_defined hprim' hmem
  refine ⟨?_, hord⟩
  have hex : (b.toOrdinary.realization).extract (FormalCD.BendInteger.singleton u).extent =
      (some (b.realization.decode u)).map FormalCD.BendInteger.toInt := by
    rw [FormalCD.BendInteger.singleton_extent, hord]
    rfl
  exact (FormalCD.BendInteger.result_exact b.realization b.realization_valid
    (FormalCD.BendInteger.singleton u) (some (b.realization.decode u))).mpr hex

def edgeImage (b : BendIntegerBinding.{u,w} s U) (e : s.Edge) (P : Set U) : Set U :=
  {y | Nonempty (NavigationImage (b.model.edge e).raw
    (b.model.edge e).source.embed (b.model.edge e).target.embed P y)}

theorem edgeImage_exact (b : BendIntegerBinding.{u,w} s U) (e : s.Edge) (P : Set U) :
    b.edgeImage e P =
      navigationImage (b.toOrdinary.model.map (s.decode.arrow (decodeEdge e))) P :=
  (b.model.decodePrefunctor_arrow_navigationImage b.model_valid b.admitted e P).symm

end BendIntegerBinding

/-! ## Section 3: Predicate-Level Extraction, Structural Order, and Relational Version Comparison -/

-- [impl->req~clafer-integer-extraction~1]
/-- Predicate-level integer extraction: subset `P` contains `r.encode n` and
contains no other ambient object. -/
structure PredExtracts {U : Type u} (r : FormalCD.BendInteger.Code U)
    (P : Set U) (n : FormalCD.BendInteger.Integer) : Type u where
  member : r.encode n ∈ P
  only : ∀ u, u ∈ P → u = r.encode n

-- [impl->req~clafer-integer-extraction~1]
/-- Predicate-level well-definedness: subset `P` is a singleton `{point}` whose
object belongs to the integer realization's domain. -/
structure PredWellDefined {U : Type u} (r : FormalCD.BendInteger.Code U) (P : Set U) : Type u where
  point : U
  member : point ∈ P
  only : ∀ u, u ∈ P → u = point
  inDomain : r.InDomain point

-- [impl->req~clafer-integer-extraction~1]
/-- Predicate-level partial extraction result: `some n` extracts `n`; `none`
refutes well-definedness. -/
def PredResult {U : Type u} (r : FormalCD.BendInteger.Code U) (P : Set U) :
    Option FormalCD.BendInteger.Integer → Type u
  | none => PredWellDefined r P → Empty
  | some n => PredExtracts r P n

-- [proof->req~clafer-integer-extraction~1]
theorem predExtracts_iff_eq {U : Type u} (r : FormalCD.BendInteger.Code U)
    (P : Set U) (n : FormalCD.BendInteger.Integer) :
    Nonempty (PredExtracts r P n) ↔ P = {r.encode n} := by
  constructor
  · rintro ⟨h⟩
    ext u
    exact ⟨h.only u, fun hu => (Set.mem_singleton_iff.mp hu).symm ▸ h.member⟩
  · intro h
    exact ⟨⟨h ▸ Set.mem_singleton _, fun u hu => Set.mem_singleton_iff.mp (h ▸ hu)⟩⟩

-- [proof->req~clafer-integer-extraction~1]
theorem predExtracts_exact {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) (n : FormalCD.BendInteger.Integer) :
    Nonempty (PredExtracts r P n) ↔
      (r.toOrdinary valid).Extracts P (FormalCD.BendInteger.toInt n) := by
  rw [predExtracts_iff_eq]
  change P = {r.encode n} ↔
    P = {r.encode (FormalCD.BendInteger.fromInt (FormalCD.BendInteger.toInt n))}
  rw [FormalCD.BendInteger.from_to]

-- [proof->req~clafer-integer-extraction~1]
theorem predWellDefined_exact {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) :
    Nonempty (PredWellDefined r P) ↔ (r.toOrdinary valid).WellDefined P := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.point, ?_, (r.inDomain_exact valid w.point).mp ⟨w.inDomain⟩⟩
    ext u
    exact ⟨w.only u, fun hu => (Set.mem_singleton_iff.mp hu).symm ▸ w.member⟩
  · rintro ⟨x, hx, hdom⟩
    obtain ⟨inDom⟩ := (r.inDomain_exact valid x).mpr hdom
    exact ⟨⟨x, hx ▸ Set.mem_singleton _, fun u hu => Set.mem_singleton_iff.mp (hx ▸ hu), inDom⟩⟩

-- [proof->req~clafer-integer-extraction~1]
theorem predResult_exact {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) (res : Option FormalCD.BendInteger.Integer) :
    Nonempty (PredResult r P res) ↔
      (r.toOrdinary valid).extract P = res.map FormalCD.BendInteger.toInt := by
  cases res with
  | some n =>
    exact (predExtracts_exact r valid P n).trans
      ((r.toOrdinary valid).extract_eq_some_iff P _).symm
  | none =>
    rw [Option.map_none, (r.toOrdinary valid).extract_none_iff, ← predWellDefined_exact r valid P]
    constructor
    · rintro ⟨h⟩ ⟨w⟩
      exact Empty.elim (h w)
    · intro h
      exact ⟨fun w => False.elim (h ⟨w⟩)⟩

-- [proof->req~clafer-integer-extraction~1]
theorem predExtracts_unique {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) {a b : FormalCD.BendInteger.Integer}
    (ha : PredExtracts r P a) (hb : PredExtracts r P b) : a = b :=
  FormalCD.BendInteger.integerEquiv.injective
    ((r.toOrdinary valid).extracts_unique
      ((predExtracts_exact r valid P a).mp ⟨ha⟩)
      ((predExtracts_exact r valid P b).mp ⟨hb⟩))

-- [proof->req~clafer-integer-extraction~1]
theorem predResult_unique {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) {a b : Option FormalCD.BendInteger.Integer}
    (ha : PredResult r P a) (hb : PredResult r P b) : a = b := by
  have same :=
    ((predResult_exact r valid P a).mp ⟨ha⟩).symm.trans ((predResult_exact r valid P b).mp ⟨hb⟩)
  cases a <;> cases b <;>
    simp_all only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq]
  rename_i a b
  exact FormalCD.BendInteger.integerEquiv.injective same

-- [proof->req~clafer-integer-extraction~1]
theorem predWellDefined_iff {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (P : Set U) :
    Nonempty (PredWellDefined r P) ↔ ∃ n, Nonempty (PredExtracts r P n) := by
  rw [predWellDefined_exact r valid, (r.toOrdinary valid).wellDefined_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨FormalCD.BendInteger.fromInt n, (predExtracts_exact r valid P _).mpr ?_⟩
    simpa only [FormalCD.BendInteger.to_from] using h
  · rintro ⟨n, h⟩
    exact ⟨FormalCD.BendInteger.toInt n, (predExtracts_exact r valid P n).mp h⟩

-- [proof->req~clafer-integer-extraction~1]
/-- Vertex-level `FormalCD.BendInteger.Result` and predicate-level `PredResult`
on `v.extent` are equivalent. -/
theorem predResult_vertex_exact {U : Type u} (r : FormalCD.BendInteger.Code U) (valid : r.Valid)
    (v : BendAmbientGraph.Vertex U) (res : Option FormalCD.BendInteger.Integer) :
    Nonempty (FormalCD.BendInteger.Result r v res) ↔ Nonempty (PredResult r v.extent res) :=
  (FormalCD.BendInteger.result_exact r valid v res).trans (predResult_exact r valid v.extent res).symm

-- [impl->req~clafer-version-navigation~1]
/-- Structural strict integer less-than on `FormalCD.BendInteger.Integer` (`d < e`). -/
def intLt : FormalCD.BendInteger.Integer → FormalCD.BendInteger.Integer → Bool
  | .nonnegative m, .nonnegative n => FormalCD.BendIntegerOrder.compareNat (m + 1) n
  | .negative m, .negative n => FormalCD.BendIntegerOrder.compareNat (n + 1) m
  | .negative _, .nonnegative _ => true
  | .nonnegative _, .negative _ => false

-- [proof->req~clafer-version-navigation~1]
theorem intLt_exact (d e : FormalCD.BendInteger.Integer) :
    intLt d e = true ↔ FormalCD.BendInteger.toInt d < FormalCD.BendInteger.toInt e := by
  cases d <;> cases e <;>
    simp [intLt, FormalCD.BendIntegerOrder.compareNat_exact,
      FormalCD.BendInteger.toInt, Int.negSucc_eq] <;> omega

-- [proof->req~clafer-version-navigation~1]
/-- Negated strict less-than (`not (d < e)`) equals `e <= d`, validating the
accepted Q7 direction (`display.version >= server.version`). -/
theorem intLt_not_eq_le (d e : FormalCD.BendInteger.Integer) :
    (!intLt d e) = FormalCD.BendIntegerOrder.compare e d := by
  cases h : FormalCD.BendIntegerOrder.compare e d with
  | true =>
    have hle := (FormalCD.BendIntegerOrder.compare_exact e d).mp h
    cases hlt : intLt d e with
    | false => rfl
    | true =>
      have hlt' := (intLt_exact d e).mp hlt
      omega
  | false =>
    have hnot : ¬ (FormalCD.BendInteger.toInt e ≤ FormalCD.BendInteger.toInt d) := by
      intro hle
      have hc := (FormalCD.BendIntegerOrder.compare_exact e d).mpr hle
      rw [hc] at h
      cases h
    have hlt' : FormalCD.BendInteger.toInt d < FormalCD.BendInteger.toInt e := by omega
    rw [(intLt_exact d e).mpr hlt']
    rfl

private theorem compare_eq_decide_le (e d : FormalCD.BendInteger.Integer) :
    FormalCD.BendIntegerOrder.compare e d =
      decide (FormalCD.BendInteger.toInt e ≤ FormalCD.BendInteger.toInt d) := by
  cases h : FormalCD.BendIntegerOrder.compare e d with
  | true =>
    have hle := (FormalCD.BendIntegerOrder.compare_exact e d).mp h
    simp [hle]
  | false =>
    have hnot : ¬ (FormalCD.BendInteger.toInt e ≤ FormalCD.BendInteger.toInt d) := by
      intro hle
      have hc := (FormalCD.BendIntegerOrder.compare_exact e d).mpr hle
      rw [hc] at h
      cases h
    simp [hnot]

-- [impl->req~clafer-version-navigation~1]
/-- Relational specification of Appendix 6's partial version comparison
`display.version >= server.version` (`not (display.version < server.version)`):
`some b` requires extracting both operands and matching `compare e d = b`;
`none` requires refuting well-definedness of at least one operand. -/
inductive CompareVersionsValid {U : Type u} (r : FormalCD.BendInteger.Code U)
    (D E : Set U) : Option Bool → Type u where
  | defined (d e : FormalCD.BendInteger.Integer)
      (hd : PredExtracts r D d) (he : PredExtracts r E e) :
      CompareVersionsValid r D E (some (FormalCD.BendIntegerOrder.compare e d))
  | missingDisplay (hd : PredWellDefined r D → Empty) :
      CompareVersionsValid r D E none
  | missingServer (he : PredWellDefined r E → Empty) :
      CompareVersionsValid r D E none

-- [proof->req~clafer-version-navigation~1]
/-- Exact correspondence between Bend's relational `CompareVersionsValid` and
canonical `VersionNavigation.compareVersions`. -/
theorem compareVersionsValid_exact {U : Type u} (r : FormalCD.BendInteger.Code U)
    (valid : r.Valid) (D E : Set U) (res : Option Bool) :
    Nonempty (CompareVersionsValid r D E res) ↔
      VersionNavigation.compareVersions (r.toOrdinary valid) D E = res := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | defined d e hd he =>
      have hD : (r.toOrdinary valid).extract D = some (FormalCD.BendInteger.toInt d) :=
        (predResult_exact r valid D (some d)).mp ⟨hd⟩
      have hE : (r.toOrdinary valid).extract E = some (FormalCD.BendInteger.toInt e) :=
        (predResult_exact r valid E (some e)).mp ⟨he⟩
      simp only [VersionNavigation.compareVersions, hD, hE, Bind.bind, Option.bind,
        Pure.pure, Option.some.injEq]
      exact (compare_eq_decide_le e d).symm
    | missingDisplay hd =>
      have hD : (r.toOrdinary valid).extract D = none :=
        (predResult_exact r valid D none).mp ⟨hd⟩
      simp [VersionNavigation.compareVersions, hD]
    | missingServer he =>
      have hE : (r.toOrdinary valid).extract E = none :=
        (predResult_exact r valid E none).mp ⟨he⟩
      unfold VersionNavigation.compareVersions
      cases (r.toOrdinary valid).extract D <;> simp [hE]
  · intro h
    cases hD : (r.toOrdinary valid).extract D with
    | none =>
      have hres : res = none := by
        simpa [VersionNavigation.compareVersions, hD] using h.symm
      subst hres
      obtain ⟨hd⟩ := (predResult_exact r valid D none).mpr hD
      exact ⟨.missingDisplay hd⟩
    | some nd =>
      cases hE : (r.toOrdinary valid).extract E with
      | none =>
        have hres : res = none := by
          simpa [VersionNavigation.compareVersions, hD, hE] using h.symm
        subst hres
        obtain ⟨he⟩ := (predResult_exact r valid E none).mpr hE
        exact ⟨.missingServer he⟩
      | some ne =>
        have hres : res = some (decide (ne ≤ nd)) := by
          simpa [VersionNavigation.compareVersions, hD, hE] using h.symm
        subst hres
        let d := FormalCD.BendInteger.fromInt nd
        let e := FormalCD.BendInteger.fromInt ne
        have hD' : (r.toOrdinary valid).extract D = (some d).map FormalCD.BendInteger.toInt := by
          simpa [d] using hD
        have hE' : (r.toOrdinary valid).extract E = (some e).map FormalCD.BendInteger.toInt := by
          simpa [e] using hE
        obtain ⟨hd⟩ := (predResult_exact r valid D (some d)).mpr hD'
        obtain ⟨he⟩ := (predResult_exact r valid E (some e)).mpr hE'
        have hcmp : FormalCD.BendIntegerOrder.compare e d = decide (ne ≤ nd) := by
          rw [compare_eq_decide_le]
          simp [d, e]
        rw [← hcmp]
        exact ⟨.defined d e hd he⟩

-- [proof->req~clafer-version-navigation~1]
theorem compareVersionsValid_unique {U : Type u} (r : FormalCD.BendInteger.Code U)
    (valid : r.Valid) (D E : Set U) {a b : Option Bool}
    (ha : CompareVersionsValid r D E a) (hb : CompareVersionsValid r D E b) : a = b :=
  ((compareVersionsValid_exact r valid D E a).mp ⟨ha⟩).symm.trans
    ((compareVersionsValid_exact r valid D E b).mp ⟨hb⟩)

-- [proof->req~clafer-version-navigation~1]
theorem compareVersions_not_less_exact {U : Type u} (r : FormalCD.BendInteger.Code U)
    (valid : r.Valid) (d e : FormalCD.BendInteger.Integer) :
    Nonempty (CompareVersionsValid r {r.encode d} {r.encode e} (some (!intLt d e))) ∧
    VersionNavigation.compareVersions (r.toOrdinary valid) {r.encode d} {r.encode e} =
      some (!intLt d e) := by
  have hrel : Nonempty (CompareVersionsValid r {r.encode d} {r.encode e} (some (!intLt d e))) := by
    rw [intLt_not_eq_le]
    exact ⟨.defined d e
      ⟨Set.mem_singleton _, fun _ hu => Set.mem_singleton_iff.mp hu⟩
      ⟨Set.mem_singleton _, fun _ hu => Set.mem_singleton_iff.mp hu⟩⟩
  exact ⟨hrel, (compareVersionsValid_exact r valid _ _ _).mp hrel⟩

/-! ## Section 4: Appendix 6 Fragment Correspondence -/

namespace Fragment

def rootDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.rootDecl

def intDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.intDecl

def compDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.compDecl

def versionDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.versionDecl

def ecuDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.ecuDecl

def displayDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.displayDecl

def serverDecl : BendResolvedSyntax.Declaration :=
  BendResolvedSyntax.Declaration.encode VersionNavigation.serverDecl

-- [impl->req~clafer-version-navigation~1]
/-- Appendix 6 AST fragment in Bend resolved syntax. -/
def fragment : BendResolvedSyntax.AST :=
  BendResolvedSyntax.AST.encode VersionNavigation.fragment

-- [proof->req~clafer-version-navigation~1]
theorem fragment_decode : fragment.decode = VersionNavigation.fragment :=
  BendResolvedSyntax.AST.decode_encode VersionNavigation.fragment

-- [proof->req~clafer-version-navigation~1]
theorem fragment_wellFormed : Nonempty (BendInputValidity.WellFormed fragment.decode) :=
  (BendInputValidity.native_exact fragment).mpr (fragment_decode ▸ VersionNavigation.fragment_wellFormed)

-- [proof->req~clafer-version-navigation~1]
/-- Both `version` and `server` have effective multiplicity 1..1 in Appendix 6. -/
theorem default_multiplicities :
    versionDecl.multiplicity.effective = Clafer.one ∧
    serverDecl.multiplicity.effective = Clafer.one :=
  VersionNavigation.default_multiplicities

abbrev vDisplay : Index 6 := .zero
abbrev vEcu : Index 6 := .next .zero
abbrev vComp : Index 6 := .next (.next .zero)
abbrev vVersion : Index 6 := .next (.next (.next .zero))
abbrev vServer : Index 6 := .next (.next (.next (.next .zero)))
abbrev vInt : Index 6 := .next (.next (.next (.next (.next .zero))))

abbrev eDisplayIsA : Index 6 := .zero
abbrev eEcuIsA : Index 6 := .next .zero
abbrev eVersionHead : Index 6 := .next (.next .zero)
abbrev eVersionDref : Index 6 := .next (.next (.next .zero))
abbrev eServerHead : Index 6 := .next (.next (.next (.next .zero)))
abbrev eServerDref : Index 6 := .next (.next (.next (.next (.next .zero))))

-- [impl->req~clafer-version-navigation~1]
/-- Appendix 6 support table: display, ECU, comp, version-ref, server-ref, int. -/
def support : BendConstraintSupport.Support where
  classes :=
    [⟨⟨5⟩, false⟩,
     ⟨⟨4⟩, false⟩,
     ⟨⟨2⟩, false⟩,
     ⟨⟨3⟩, false⟩,
     ⟨⟨6⟩, false⟩,
     ⟨⟨1⟩, true⟩]
  maps :=
    [⟨⟨5⟩, .inclusion, vDisplay, vComp, FormalCD.BendName.encode "isA"⟩,
     ⟨⟨4⟩, .inclusion, vEcu, vComp, FormalCD.BendName.encode "isA"⟩,
     ⟨⟨3⟩, .head, vComp, vVersion, FormalCD.BendName.encode "version"⟩,
     ⟨⟨3⟩, .dereference, vVersion, vInt, FormalCD.BendName.encode "dref"⟩,
     ⟨⟨6⟩, .head, vDisplay, vServer, FormalCD.BendName.encode "server"⟩,
     ⟨⟨6⟩, .dereference, vServer, vEcu, FormalCD.BendName.encode "dref"⟩]
  context := vDisplay

-- [proof->req~clafer-version-navigation~1]
theorem support_decode : support.decode = VersionNavigation.support := by
  have henc : BendConstraintSupport.Support.encode VersionNavigation.support = support := by
    apply BendConstraintSupport.Support.ext' (by decide)
    · rfl
    · rfl
  rw [← henc, BendConstraintSupport.Support.decode_encode]

-- [proof->req~clafer-version-navigation~1]
theorem support_resolved : Nonempty (BendConstraintSupport.Resolved fragment support) := by
  rw [BendConstraintSupport.resolved_exact, fragment_decode, support_decode]
  exact VersionNavigation.support_resolved

def displayWiden : BendConstraintSupport.Widen support vDisplay vComp :=
  .inclusion eDisplayIsA rfl rfl rfl

def ecuWiden : BendConstraintSupport.Widen support vEcu vComp :=
  .inclusion eEcuIsA rfl rfl rfl

-- [impl->req~clafer-version-navigation~1]
def version {Γ : List (BendConstraintTyping.Local support)}
    (c : BendConstraintTyping.Expr support Γ (.collection (.objects vComp))) :
    BendConstraintTyping.Expr support Γ .integer :=
  .integerOf (x := vInt) rfl
    (.image (.image c (BendConstraintTyping.Expr.map (s := support) eVersionHead))
      (BendConstraintTyping.Expr.map (s := support) eVersionDref))

def displayVersion {Γ : List (BendConstraintTyping.Local support)} :
    BendConstraintTyping.Expr support Γ .integer :=
  version (.widenObjects displayWiden .this)

def serverVersion {Γ : List (BendConstraintTyping.Local support)} :
    BendConstraintTyping.Expr support Γ .integer :=
  version (.widenObjects ecuWiden
    (.image (.image .this (BendConstraintTyping.Expr.map (s := support) eServerHead))
      (BendConstraintTyping.Expr.map (s := support) eServerDref)))

/-- Accepted Q7 direction: `display.version >= server.version`. -/
def comparison : BendConstraintTyping.Expr support [] .boolean :=
  .not (.less displayVersion serverVersion)

-- [impl->req~clafer-version-navigation~1]
def constraint : BendConstraintTyping.Constraint :=
  ⟨support, [], comparison⟩

-- [impl->req~clafer-version-navigation~1]
def boundary : BendResolvedSyntax.Constraint :=
  BendResolvedSyntax.Constraint.encode VersionNavigation.boundary

-- [proof->req~clafer-version-navigation~1]
theorem boundary_decode : boundary.decode = VersionNavigation.boundary :=
  BendResolvedSyntax.Constraint.decode_encode VersionNavigation.boundary

private def castWiden {s : Clafer.Constraints.Support} {a₁ a₂ b₁ b₂ : s.Vertex}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (w : Clafer.Constraints.Widen s a₁ b₁) :
    Clafer.Constraints.Widen s a₂ b₂ :=
  ha ▸ hb ▸ w

private def mkVersionConstraint (s : Clafer.Constraints.Support)
    (hcc : s.classCount = 6) (hmc : s.mapCount = 6)
    (hctx : s.context = (0 : Fin 6).cast hcc.symm)
    (hint : s.integer ((5 : Fin 6).cast hcc.symm) = true)
    (hm0k : (s.mapRef ((0 : Fin 6).cast hmc.symm)).kind = .inclusion)
    (hm0s : (s.mapRef ((0 : Fin 6).cast hmc.symm)).source = (0 : Fin 6).cast hcc.symm)
    (hm0t : (s.mapRef ((0 : Fin 6).cast hmc.symm)).target = (2 : Fin 6).cast hcc.symm)
    (hm1k : (s.mapRef ((1 : Fin 6).cast hmc.symm)).kind = .inclusion)
    (hm1s : (s.mapRef ((1 : Fin 6).cast hmc.symm)).source = (1 : Fin 6).cast hcc.symm)
    (hm1t : (s.mapRef ((1 : Fin 6).cast hmc.symm)).target = (2 : Fin 6).cast hcc.symm)
    (hm2s : (s.mapRef ((2 : Fin 6).cast hmc.symm)).source = (2 : Fin 6).cast hcc.symm)
    (hm2t : (s.mapRef ((2 : Fin 6).cast hmc.symm)).target = (3 : Fin 6).cast hcc.symm)
    (hm3s : (s.mapRef ((3 : Fin 6).cast hmc.symm)).source = (3 : Fin 6).cast hcc.symm)
    (hm3t : (s.mapRef ((3 : Fin 6).cast hmc.symm)).target = (5 : Fin 6).cast hcc.symm)
    (hm4s : (s.mapRef ((4 : Fin 6).cast hmc.symm)).source = (0 : Fin 6).cast hcc.symm)
    (hm4t : (s.mapRef ((4 : Fin 6).cast hmc.symm)).target = (4 : Fin 6).cast hcc.symm)
    (hm5s : (s.mapRef ((5 : Fin 6).cast hmc.symm)).source = (4 : Fin 6).cast hcc.symm)
    (hm5t : (s.mapRef ((5 : Fin 6).cast hmc.symm)).target = (1 : Fin 6).cast hcc.symm) :
    Clafer.Constraints.Constraint :=
  let v0 : s.Vertex := (0 : Fin 6).cast hcc.symm
  let v1 : s.Vertex := (1 : Fin 6).cast hcc.symm
  let v2 : s.Vertex := (2 : Fin 6).cast hcc.symm
  let v3 : s.Vertex := (3 : Fin 6).cast hcc.symm
  let v4 : s.Vertex := (4 : Fin 6).cast hcc.symm
  let v5 : s.Vertex := (5 : Fin 6).cast hcc.symm
  let wDisp : Clafer.Constraints.Widen s v0 v2 :=
    castWiden hm0s hm0t (Clafer.Constraints.Widen.inclusion ((0 : Fin 6).cast hmc.symm) hm0k)
  let wEcu : Clafer.Constraints.Widen s v1 v2 :=
    castWiden hm1s hm1t (Clafer.Constraints.Widen.inclusion ((1 : Fin 6).cast hmc.symm) hm1k)
  let m2 : Clafer.Constraints.Expr s [] (.collection (.relation v2 v3)) :=
    BendConstraintTyping.Expr.cExprCast
      (congrArg Clafer.Constraints.Ty.collection (congrArg₂ Clafer.Constraints.Collection.relation hm2s hm2t))
      (Clafer.Constraints.Expr.map ((2 : Fin 6).cast hmc.symm))
  let m3 : Clafer.Constraints.Expr s [] (.collection (.relation v3 v5)) :=
    BendConstraintTyping.Expr.cExprCast
      (congrArg Clafer.Constraints.Ty.collection (congrArg₂ Clafer.Constraints.Collection.relation hm3s hm3t))
      (Clafer.Constraints.Expr.map ((3 : Fin 6).cast hmc.symm))
  let m4 : Clafer.Constraints.Expr s [] (.collection (.relation v0 v4)) :=
    BendConstraintTyping.Expr.cExprCast
      (congrArg Clafer.Constraints.Ty.collection (congrArg₂ Clafer.Constraints.Collection.relation hm4s hm4t))
      (Clafer.Constraints.Expr.map ((4 : Fin 6).cast hmc.symm))
  let m5 : Clafer.Constraints.Expr s [] (.collection (.relation v4 v1)) :=
    BendConstraintTyping.Expr.cExprCast
      (congrArg Clafer.Constraints.Ty.collection (congrArg₂ Clafer.Constraints.Collection.relation hm5s hm5t))
      (Clafer.Constraints.Expr.map ((5 : Fin 6).cast hmc.symm))
  let thisExpr : Clafer.Constraints.Expr s [] (.collection (.objects v0)) :=
    BendConstraintTyping.Expr.cExprCast
      (congrArg (fun v => Clafer.Constraints.Ty.collection (.objects v)) hctx)
      Clafer.Constraints.Expr.this
  let ver (c : Clafer.Constraints.Expr s [] (.collection (.objects v2))) :
      Clafer.Constraints.Expr s [] .integer :=
    .integerOf hint (.image (.image c m2) m3)
  let dVer := ver (.widenObjects wDisp thisExpr)
  let sVer := ver (.widenObjects wEcu (.image (.image thisExpr m4) m5))
  ⟨s, [], .not (.less dVer sVer)⟩

private theorem mkVersionConstraint_congr {s₁ s₂ : Clafer.Constraints.Support} (hs : s₁ = s₂)
    (hcc₁ hmc₁ hctx₁ hint₁ hm0k₁ hm0s₁ hm0t₁ hm1k₁ hm1s₁ hm1t₁ hm2s₁ hm2t₁ hm3s₁ hm3t₁
      hm4s₁ hm4t₁ hm5s₁ hm5t₁)
    (hcc₂ hmc₂ hctx₂ hint₂ hm0k₂ hm0s₂ hm0t₂ hm1k₂ hm1s₂ hm1t₂ hm2s₂ hm2t₂ hm3s₂ hm3t₂
      hm4s₂ hm4t₂ hm5s₂ hm5t₂) :
    mkVersionConstraint s₁ hcc₁ hmc₁ hctx₁ hint₁ hm0k₁ hm0s₁ hm0t₁ hm1k₁ hm1s₁ hm1t₁
      hm2s₁ hm2t₁ hm3s₁ hm3t₁ hm4s₁ hm4t₁ hm5s₁ hm5t₁ =
    mkVersionConstraint s₂ hcc₂ hmc₂ hctx₂ hint₂ hm0k₂ hm0s₂ hm0t₂ hm1k₂ hm1s₂ hm1t₂
      hm2s₂ hm2t₂ hm3s₂ hm3t₂ hm4s₂ hm4t₂ hm5s₂ hm5t₂ := by
  subst hs; rfl

-- [proof->req~clafer-version-navigation~1]
theorem constraint_decode : constraint.decode = VersionNavigation.constraint := by
  have h1 : constraint.decode =
      mkVersionConstraint support.decode
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl := by
    dsimp [constraint, BendConstraintTyping.Constraint.decode, mkVersionConstraint,
      comparison, displayVersion, serverVersion, version, displayWiden, ecuWiden,
      BendConstraintTyping.Expr.decode, BendConstraintTyping.decodeWiden,
      BendConstraintSupport.Widen.decode, BendConstraintSupport.Widen.constraintsWiden_cast,
      BendConstraintTyping.Expr.cExprCast, castWiden]
    rfl
  have h2 : VersionNavigation.constraint =
      mkVersionConstraint VersionNavigation.support
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl := by
    dsimp [VersionNavigation.constraint, mkVersionConstraint,
      VersionNavigation.comparison, VersionNavigation.displayVersion,
      VersionNavigation.serverVersion, VersionNavigation.version,
      VersionNavigation.displayWiden, VersionNavigation.ecuWiden,
      BendConstraintTyping.Expr.cExprCast, castWiden]
  rw [h1, h2]
  exact mkVersionConstraint_congr support_decode
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

-- [proof->req~clafer-version-navigation~1]
theorem constraint_input : Nonempty (constraint.Input fragment boundary) := by
  rw [BendConstraintTyping.Constraint.input_exact, fragment_decode, boundary_decode,
    constraint_decode]
  exact VersionNavigation.constraint_input

end Fragment

/-! ## Section 5: Appendix 6 Bend Version Model and Affine 2-Copy Elimination -/

-- [proof->req~clafer-version-navigation~1]
/-- Eliminates Bend's affine 2-copy model supply: supplying two independent
copies of a mathematical model is equivalent to supplying a single model. -/
theorem paired_model_exact {M : Type*} : Nonempty (M × M) ↔ Nonempty M :=
  ⟨fun ⟨m, _⟩ => ⟨m⟩, fun ⟨m⟩ => ⟨m, m⟩⟩

-- [impl->req~clafer-version-navigation~1]
/-- Bend version-navigation model over `Fragment.support`, carrying
`BendMultiplicityBounds.TargetMultiplicity` witnesses for the 1..1 default
`version` and `server` heads and their 1..1 dereferences. -/
structure BendVersionModel (U : Type u) extends
    BendIntegerBinding.{u,w} Fragment.support U where
  version_head : BendMultiplicityBounds.TargetMultiplicity
    VersionNavigation.versionDecl.multiplicity.effective
    ((model.edge Fragment.eVersionHead).presentation (admitted.arrows Fragment.eVersionHead))
  version_dref : BendMultiplicityBounds.TargetMultiplicity Clafer.one
    ((model.edge Fragment.eVersionDref).presentation (admitted.arrows Fragment.eVersionDref))
  server_head : BendMultiplicityBounds.TargetMultiplicity
    VersionNavigation.serverDecl.multiplicity.effective
    ((model.edge Fragment.eServerHead).presentation (admitted.arrows Fragment.eServerHead))
  server_dref : BendMultiplicityBounds.TargetMultiplicity Clafer.one
    ((model.edge Fragment.eServerDref).presentation (admitted.arrows Fragment.eServerDref))

namespace BendVersionModel

variable {U : Type u}

def castIntegerBinding {s₁ s₂ : Clafer.Constraints.Support} (h : s₁ = s₂)
    (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U) :
    Clafer.Constraints.IntegerBinding.{u,w} s₂ U :=
  h ▸ b

theorem castIntegerBinding_realization {s₁ s₂ : Clafer.Constraints.Support}
    (h : s₁ = s₂) (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U) :
    (castIntegerBinding h b).realization = b.realization := by
  cases h; rfl

theorem castIntegerBinding_obj {s₁ s₂ : Clafer.Constraints.Support}
    (h : s₁ = s₂) (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U)
    (hc₁ : s₁.classCount = 6) (hc₂ : s₂.classCount = 6) (i : Fin 6) :
    (castIntegerBinding h b).model.obj (i.cast hc₂.symm) = b.model.obj (i.cast hc₁.symm) := by
  cases h; rfl

theorem castIntegerBinding_arrow_targetMultiplicity {s₁ s₂ : Clafer.Constraints.Support}
    (h : s₁ = s₂) (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U)
    (hm₁ : s₁.mapCount = 6) (hm₂ : s₂.mapCount = 6)
    (range : Predicates.Range) (i : Fin 6) :
    Predicates.TargetMultiplicity range
        ((castIntegerBinding h b).model.map (s₂.arrow (i.cast hm₂.symm))) ↔
      Predicates.TargetMultiplicity range (b.model.map (s₁.arrow (i.cast hm₁.symm))) := by
  cases h; rfl

theorem castIntegerBinding_arrow_navigationImage {s₁ s₂ : Clafer.Constraints.Support}
    (h : s₁ = s₂) (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U)
    (hm₁ : s₁.mapCount = 6) (hm₂ : s₂.mapCount = 6) (i : Fin 6) (P : Set U) :
    navigationImage ((castIntegerBinding h b).model.map (s₂.arrow (i.cast hm₂.symm))) P =
      navigationImage (b.model.map (s₁.arrow (i.cast hm₁.symm))) P := by
  cases h; rfl

-- [impl->req~clafer-version-navigation~1]
/-- Decode a `BendVersionModel` into a canonical `VersionNavigation.Model`. -/
def toOrdinary (m : BendVersionModel.{u,w} U) : VersionNavigation.Model.{u,w} U where
  toIntegerBinding := castIntegerBinding Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding)
  version_head :=
    (castIntegerBinding_arrow_targetMultiplicity Fragment.support_decode
      (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl _ 2).mpr
      ((m.model.decodePrefunctor_arrow_targetMultiplicity_iff m.model_valid m.admitted _
        Fragment.eVersionHead).mpr ⟨m.version_head⟩)
  version_dref :=
    (castIntegerBinding_arrow_targetMultiplicity Fragment.support_decode
      (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl _ 3).mpr
      ((m.model.decodePrefunctor_arrow_targetMultiplicity_iff m.model_valid m.admitted _
        Fragment.eVersionDref).mpr ⟨m.version_dref⟩)
  server_head :=
    (castIntegerBinding_arrow_targetMultiplicity Fragment.support_decode
      (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl _ 4).mpr
      ((m.model.decodePrefunctor_arrow_targetMultiplicity_iff m.model_valid m.admitted _
        Fragment.eServerHead).mpr ⟨m.server_head⟩)
  server_dref :=
    (castIntegerBinding_arrow_targetMultiplicity Fragment.support_decode
      (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl _ 5).mpr
      ((m.model.decodePrefunctor_arrow_targetMultiplicity_iff m.model_valid m.admitted _
        Fragment.eServerDref).mpr ⟨m.server_dref⟩)

private theorem targetMultiplicity_of_ambientIso {A B A' B' : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (r : DPGraph.Span.{u,u,max u w} A' B')
    (hA : A = A') (hB : B = B')
    (hiso : DPGraph.Span.Iso (BendAmbientGraph.Arrow.ambient q) (BendAmbientGraph.Arrow.ambient r))
    (range : Predicates.Range) :
    Predicates.TargetMultiplicity range q ↔ Predicates.TargetMultiplicity range r := by
  subst hA; subst hB
  exact Predicates.targetMultiplicity_iff range (BendAmbientGraph.Arrow.typedIso hiso)

-- [impl->req~clafer-version-navigation~1]
/-- Represent any canonical `VersionNavigation.Model` as a `BendVersionModel`. -/
def ofOrdinary (m : VersionNavigation.Model.{u,w} U) : BendVersionModel.{u,w} U :=
  let bOrd : Clafer.Constraints.IntegerBinding.{u,w} Fragment.support.decode U :=
    castIntegerBinding Fragment.support_decode.symm m.toIntegerBinding
  let bBend : BendIntegerBinding.{u,w} Fragment.support U :=
    BendIntegerBinding.ofOrdinary bOrd
  have hmult : ∀ (i : Fin 6) (e : Fragment.support.Edge) (range : Predicates.Range),
      decodeEdge e = i →
      Predicates.TargetMultiplicity range (m.model.map (VersionNavigation.support.arrow i)) →
      Nonempty (BendMultiplicityBounds.TargetMultiplicity range
        ((bBend.model.edge e).presentation (bBend.admitted.arrows e))) := by
    intro i e range he htm
    have h1 : Predicates.TargetMultiplicity range
        (bOrd.model.map (Fragment.support.decode.arrow i)) :=
      (castIntegerBinding_arrow_targetMultiplicity Fragment.support_decode.symm
        m.toIntegerBinding rfl rfl range i).mpr htm
    have h2 : Predicates.TargetMultiplicity range
        (bBend.toOrdinary.model.map (Fragment.support.decode.arrow (decodeEdge e))) := by
      rw [he]
      exact (targetMultiplicity_of_ambientIso
        (bBend.toOrdinary.model.map (Fragment.support.decode.arrow i))
        (bOrd.model.map (Fragment.support.decode.arrow i))
        (BendIntegerBinding.ofOrdinary_toOrdinary_obj bOrd _)
        (BendIntegerBinding.ofOrdinary_toOrdinary_obj bOrd _)
        (BendIntegerBinding.ofOrdinary_toOrdinary_map_iso bOrd
          (Fragment.support.decode.arrow i))
        range).mpr h1
    exact (bBend.model.decodePrefunctor_arrow_targetMultiplicity_iff
      bBend.model_valid bBend.admitted range e).mp h2
  { toBendIntegerBinding := bBend
    version_head := Classical.choice (hmult 2 Fragment.eVersionHead _ rfl m.version_head)
    version_dref := Classical.choice (hmult 3 Fragment.eVersionDref _ rfl m.version_dref)
    server_head := Classical.choice (hmult 4 Fragment.eServerHead _ rfl m.server_head)
    server_dref := Classical.choice (hmult 5 Fragment.eServerDref _ rfl m.server_dref) }

-- [proof->req~clafer-version-navigation~1]
theorem versionModel_exact (U : Type u) :
    Nonempty (BendVersionModel.{u,w} U) ↔ Nonempty (VersionNavigation.Model.{u,w} U) :=
  ⟨fun ⟨m⟩ => ⟨m.toOrdinary⟩, fun ⟨m⟩ => ⟨ofOrdinary m⟩⟩

-- [proof->req~clafer-version-navigation~1]
theorem paired_versionModel_exact (U : Type u) :
    Nonempty (BendVersionModel.{u,w} U × BendVersionModel.{u,w} U) ↔
      Nonempty (VersionNavigation.Model.{u,w} U) :=
  paired_model_exact.trans (versionModel_exact U)

theorem toOrdinary_realization (m : BendVersionModel.{u,w} U) :
    m.toOrdinary.realization = m.realization.toOrdinary m.realization_valid :=
  castIntegerBinding_realization Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding)

theorem toOrdinary_obj (m : BendVersionModel.{u,w} U) (i : Fin 6) :
    m.toOrdinary.model.obj i = (m.model.vertex (indexOfFin i)).extent :=
  castIntegerBinding_obj Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl i

def displayPoint (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    Set.Elem (m.toOrdinary.model.obj (0 : VersionNavigation.support.Vertex)) :=
  ⟨(m.model.vertex Fragment.vDisplay).embed d,
    (toOrdinary_obj m 0).symm ▸ ⟨d, rfl⟩⟩

def compPoint (m : BendVersionModel.{u,w} U)
    (c : (m.model.vertex Fragment.vComp).Carrier) :
    Set.Elem (m.toOrdinary.model.obj (2 : VersionNavigation.support.Vertex)) :=
  ⟨(m.model.vertex Fragment.vComp).embed c,
    (toOrdinary_obj m 2).symm ▸ ⟨c, rfl⟩⟩

-- [impl->req~clafer-version-navigation~1]
def versionObjects (m : BendVersionModel.{u,w} U) (P : Set U) : Set U :=
  m.toBendIntegerBinding.edgeImage Fragment.eVersionDref
    (m.toBendIntegerBinding.edgeImage Fragment.eVersionHead P)

-- [impl->req~clafer-version-navigation~1]
def serverObjects (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) : Set U :=
  m.toBendIntegerBinding.edgeImage Fragment.eServerDref
    (m.toBendIntegerBinding.edgeImage Fragment.eServerHead
      {(m.model.vertex Fragment.vDisplay).embed d})

theorem versionObjects_exact (m : BendVersionModel.{u,w} U) (P : Set U) :
    m.versionObjects P = m.toOrdinary.versionObjects P := by
  unfold versionObjects VersionNavigation.Model.versionObjects
  rw [m.toBendIntegerBinding.edgeImage_exact Fragment.eVersionDref,
    m.toBendIntegerBinding.edgeImage_exact Fragment.eVersionHead]
  have h3 := castIntegerBinding_arrow_navigationImage Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl 3
  have h2 := castIntegerBinding_arrow_navigationImage Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl 2
  exact (h3 _).symm.trans (congrArg _ (h2 P).symm)

theorem serverObjects_exact (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    m.serverObjects d = m.toOrdinary.serverObjects (m.displayPoint d) := by
  unfold serverObjects VersionNavigation.Model.serverObjects displayPoint
  rw [m.toBendIntegerBinding.edgeImage_exact Fragment.eServerDref,
    m.toBendIntegerBinding.edgeImage_exact Fragment.eServerHead]
  have h5 := castIntegerBinding_arrow_navigationImage Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl 5
  have h4 := castIntegerBinding_arrow_navigationImage Fragment.support_decode
    (BendIntegerBinding.toOrdinary m.toBendIntegerBinding) rfl rfl 4
  exact (h5 _).symm.trans (congrArg _ (h4 _).symm)

-- [proof->req~clafer-version-navigation~1]
/-- Two-step `version` navigation from any `comp` object yields a singleton
element of the `int` vertex, agreeing with `VersionNavigation.Model.version_singleton`. -/
theorem version_singleton_exact (m : BendVersionModel.{u,w} U)
    (c : (m.model.vertex Fragment.vComp).Carrier) :
    ∃ x : (m.model.vertex Fragment.vInt).Carrier,
      m.versionObjects {(m.model.vertex Fragment.vComp).embed c} =
        {(m.model.vertex Fragment.vInt).embed x} ∧
      m.toOrdinary.versionObjects {(m.compPoint c).val} =
        {(m.model.vertex Fragment.vInt).embed x} := by
  obtain ⟨x, hx⟩ := m.toOrdinary.version_singleton (m.compPoint c)
  have hmem : x.val ∈ (m.model.vertex Fragment.vInt).extent :=
    (toOrdinary_obj m 5) ▸ x.property
  obtain ⟨x', hx'⟩ := hmem
  refine ⟨x', ?_, ?_⟩
  · rw [versionObjects_exact]
    exact hx.trans (congrArg (fun z : U => ({z} : Set U)) hx'.symm)
  · exact hx.trans (congrArg (fun z : U => ({z} : Set U)) hx'.symm)

-- [proof->req~clafer-version-navigation~1]
/-- Two-step `server` navigation from any `display` object yields a singleton
element of the `ECU` vertex, agreeing with `VersionNavigation.Model.server_singleton`. -/
theorem server_singleton_exact (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    ∃ e : (m.model.vertex Fragment.vEcu).Carrier,
      m.serverObjects d = {(m.model.vertex Fragment.vEcu).embed e} ∧
      m.toOrdinary.serverObjects (m.displayPoint d) =
        {(m.model.vertex Fragment.vEcu).embed e} := by
  obtain ⟨e, he⟩ := m.toOrdinary.server_singleton (m.displayPoint d)
  have hmem : e.val ∈ (m.model.vertex Fragment.vEcu).extent :=
    (toOrdinary_obj m 1) ▸ e.property
  obtain ⟨e', he'⟩ := hmem
  refine ⟨e', ?_, ?_⟩
  · rw [serverObjects_exact]
    exact he.trans (congrArg (fun z : U => ({z} : Set U)) he'.symm)
  · exact he.trans (congrArg (fun z : U => ({z} : Set U)) he'.symm)

-- [proof->req~clafer-version-navigation~1]
/-- Both Appendix 6 operands are predicate-level well-defined for every display
object, agreeing exactly with `VersionNavigation.Model.operands_defined`. -/
theorem operands_defined_exact (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    (Nonempty (PredWellDefined m.realization
        (m.versionObjects {(m.model.vertex Fragment.vDisplay).embed d})) ∧
      Nonempty (PredWellDefined m.realization
        (m.versionObjects (m.serverObjects d)))) ∧
    (m.toOrdinary.realization.WellDefined (m.toOrdinary.versionObjects {(m.displayPoint d).val}) ∧
      m.toOrdinary.realization.WellDefined
        (m.toOrdinary.versionObjects (m.toOrdinary.serverObjects (m.displayPoint d)))) := by
  have hord := m.toOrdinary.operands_defined (m.displayPoint d)
  refine ⟨⟨?_, ?_⟩, hord⟩
  · rw [predWellDefined_exact m.realization m.realization_valid,
      versionObjects_exact, ← toOrdinary_realization]
    exact hord.1
  · rw [predWellDefined_exact m.realization m.realization_valid,
      versionObjects_exact, serverObjects_exact, ← toOrdinary_realization]
    exact hord.2

-- [proof->req~clafer-version-navigation~1]
/-- Appendix 6's partial version comparison is defined (returns `some result`)
for every display object in both Bend's relational `CompareVersionsValid` and
canonical `VersionNavigation.compareVersions`, with identical Boolean result. -/
theorem comparison_defined_exact (m : BendVersionModel.{u,w} U)
    (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    ∃ result : Bool,
      Nonempty (CompareVersionsValid m.realization
        (m.versionObjects {(m.model.vertex Fragment.vDisplay).embed d})
        (m.versionObjects (m.serverObjects d))
        (some result)) ∧
      VersionNavigation.compareVersions m.toOrdinary.realization
        (m.toOrdinary.versionObjects {(m.displayPoint d).val})
        (m.toOrdinary.versionObjects (m.toOrdinary.serverObjects (m.displayPoint d))) =
        some result := by
  obtain ⟨res, hres⟩ := m.toOrdinary.comparison_defined (m.displayPoint d)
  refine ⟨res, ?_, hres⟩
  rw [compareVersionsValid_exact m.realization m.realization_valid,
    versionObjects_exact, versionObjects_exact, serverObjects_exact, ← toOrdinary_realization]
  exact hres

end BendVersionModel

end Clafer.BendConstraintInteger
