module

public import Clafer.Constraints.DenotationInvariance
public import Clafer.Constraints.DenotationRenaming
public import Clafer.Constraints.DenotationSupport
public import Clafer.Constraints.RepeatedDenotation
public import Clafer.Constraints.Predicate
public import Clafer.BendConstraintDenotation

/-!
# Constraint invariance, renaming, repeated denotation and predicate meaning correspondence for Bend

SoSyM §6.2.2, Appendix B.1/B.5, Appendix D.2–D.4, and Appendix 6 (PDF p.34),
mirroring `bend/Clafer/constraint_predicates/`.

Proves mathematical correspondence between Bend's constraint invariance,
lexical alpha-renaming, support-footprint congruence, external-binder closure,
derived predicate interpretation, and repeated-map denotation layer and
canonical `Clafer.Constraints.{DenotationInvariance, DenotationRenaming,
DenotationSupport, RepeatedDenotation, Predicate}`:
- `BendLinkEquivalence` ↔ `Clafer.Constraints.LinkEquivalence` and
  `linkEquiv_reduction_exact`,
- `BendCoherent` ↔ `Clafer.Constraints.IntegerBinding.Coherent`
  (`coherent_exact`, `repeated_map_denotation_exact`),
- `BendDenoteCongr`, `BendEnvironmentCongr`, and
  `widening_path_irrelevant_exact`,
- `BendRenaming` (`Renamer` + `RenamedCtx` ↔ `Local.rename` / `Var.rename` /
  `Environment.rename` / `Expr.rename`, `env_rename_lookup_exact`,
  `env_rename_push_exact`, `denote_rename_exact`),
- `BendSupportCongr` (`SupportAgree` ↔ `Expr.denote_support_congr`),
- `BendDomainsClose` (`domainsClose_exact`), `BendConstraintHolds`
  (`constraintHolds_exact`), and `BendPredicateMeaning` (via `Witness.Evidence`
  and `BendMorphism.Code.Same`, proving `predicate_respects_exact`,
  `predicate_meaning_exact`, and `closed_constraint_exact`),
- `BendRepeatedDenotation` (`duplicated_support`, `distinct_occurrences`,
  `same_resolved_identity`, `same_links`, `repeated_meaning`, `repeated_union`).
-/

@[expose] public noncomputable section

universe u w

namespace Clafer.BendConstraintPredicates

open CategoryTheory DPGraph DPGraph.Predicates
open DPGraph.BendSupport DPGraph.BendMorphism DPGraph.BendPredicateSignature
open DPGraph.BendAmbientGraph DPGraph.BendNavigation
open FormalCD FormalCD.BendInteger FormalCD.BendName
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendConstraintInteger Clafer.BendConstraintDenotation
open Clafer.Constraints

/-! ## Section 1: Link Equivalence and Reduction (`BendLinkEquivalence`) -/

-- [impl->req~clafer-constraint-semantic-laws~1]
/-- Equality of resolved map identity in Bend preserves the original semantic
link occurrences (modulo key identity) together with their literal ambient `U`
endpoints, even across distinct vertex presentations or repeated support
occurrences. -/
structure BendLinkEquivalence {U : Type u}
    (a b : BendAmbientGraph.Arrow.{u,w} U) where
  relation : a.Head → b.Head → Prop
  forth : ∀ x x', { y : b.Head × b.Head // relation x y.1 ∧ relation x' y.2 }
  back : ∀ y y', { x : a.Head × a.Head // relation x.1 y ∧ relation x.2 y' }
  source_eq : ∀ x y, relation x y →
    a.source.embed (a.raw.source x) = b.source.embed (b.raw.source y)
  target_eq : ∀ x y, relation x y →
    a.target.embed (a.raw.target x) = b.target.embed (b.raw.target y)
  same_out : ∀ x x' y y', relation x y → relation x' y' →
    a.key x = a.key x' → b.key y = b.key y'
  same_in : ∀ x x' y y', relation x y → relation x' y' →
    b.key y = b.key y' → a.key x = a.key x'

namespace BendLinkEquivalence

variable {U : Type u} {a b c : BendAmbientGraph.Arrow.{u,w} U}

def image (e : BendLinkEquivalence a b) (x : a.Head) : b.Head :=
  (e.forth x x).val.1

def preimage (e : BendLinkEquivalence a b) (y : b.Head) : a.Head :=
  (e.back y y).val.1

theorem image_related (e : BendLinkEquivalence a b) (x : a.Head) :
    e.relation x (e.image x) :=
  (e.forth x x).property.1

theorem preimage_related (e : BendLinkEquivalence a b) (y : b.Head) :
    e.relation (e.preimage y) y :=
  (e.back y y).property.1

theorem image_respects (e : BendLinkEquivalence a b) {x x' : a.Head}
    (h : a.key x = a.key x') : b.key (e.image x) = b.key (e.image x') :=
  e.same_out _ _ _ _ (e.image_related x) (e.image_related x') h

theorem preimage_respects (e : BendLinkEquivalence a b) {y y' : b.Head}
    (h : b.key y = b.key y') : a.key (e.preimage y) = a.key (e.preimage y') :=
  e.same_in _ _ _ _ (e.preimage_related y) (e.preimage_related y') h

theorem preimage_image (e : BendLinkEquivalence a b) (x : a.Head) :
    a.key (e.preimage (e.image x)) = a.key x :=
  e.same_in _ _ _ _ (e.preimage_related (e.image x)) (e.image_related x) rfl

theorem image_preimage (e : BendLinkEquivalence a b) (y : b.Head) :
    b.key (e.image (e.preimage y)) = b.key y :=
  e.same_out _ _ _ _ (e.image_related (e.preimage y)) (e.preimage_related y) rfl

-- [impl->req~clafer-constraint-semantic-laws~1]
def refl (a : BendAmbientGraph.Arrow.{u,w} U) (ha : a.Valid) :
    BendLinkEquivalence a a where
  relation x y := a.key x = a.key y
  forth x x' := ⟨(x, x'), rfl, rfl⟩
  back y y' := ⟨(y, y'), rfl, rfl⟩
  source_eq _ _ h := congrArg a.source.embed (ha.source_respects _ _ h)
  target_eq _ _ h := congrArg a.target.embed (ha.target_respects _ _ h)
  same_out _ _ _ _ h h' hx := h.symm.trans (hx.trans h')
  same_in _ _ _ _ h h' hy := h.trans (hy.trans h'.symm)

-- [impl->req~clafer-constraint-semantic-laws~1]
def symm (e : BendLinkEquivalence a b) : BendLinkEquivalence b a where
  relation y x := e.relation x y
  forth := e.back
  back := e.forth
  source_eq _ _ h := (e.source_eq _ _ h).symm
  target_eq _ _ h := (e.target_eq _ _ h).symm
  same_out _ _ _ _ h h' hy := e.same_in _ _ _ _ h h' hy
  same_in _ _ _ _ h h' hx := e.same_out _ _ _ _ h h' hx

-- [impl->req~clafer-constraint-semantic-laws~1]
def trans (e : BendLinkEquivalence a b) (f : BendLinkEquivalence b c) :
    BendLinkEquivalence a c where
  relation x z := ∃ y, e.relation x y ∧ f.relation y z
  forth x x' :=
    let mid := e.forth x x'
    let out := f.forth mid.val.1 mid.val.2
    ⟨out.val, ⟨mid.val.1, mid.property.1, out.property.1⟩,
      ⟨mid.val.2, mid.property.2, out.property.2⟩⟩
  back z z' :=
    let mid := f.back z z'
    let out := e.back mid.val.1 mid.val.2
    ⟨out.val, ⟨mid.val.1, out.property.1, mid.property.1⟩,
      ⟨mid.val.2, out.property.2, mid.property.2⟩⟩
  source_eq := by
    rintro x z ⟨y, he, hf⟩
    exact (e.source_eq _ _ he).trans (f.source_eq _ _ hf)
  target_eq := by
    rintro x z ⟨y, he, hf⟩
    exact (e.target_eq _ _ he).trans (f.target_eq _ _ hf)
  same_out := by
    rintro x x' z z' ⟨y, he, hf⟩ ⟨y', he', hf'⟩ hx
    exact f.same_out _ _ _ _ hf hf' (e.same_out _ _ _ _ he he' hx)
  same_in := by
    rintro x x' z z' ⟨y, he, hf⟩ ⟨y', he', hf'⟩ hz
    exact e.same_in _ _ _ _ he he' (f.same_in _ _ _ _ hf hf' hz)

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Decode a Bend link equivalence between valid ambient arrows into a canonical
`Clafer.Constraints.LinkEquivalence` between their decoded spans. -/
def toLinkEquivalence (ha : a.Valid) (hb : b.Valid)
    (e : BendLinkEquivalence a b) :
    Clafer.Constraints.LinkEquivalence (a.decode ha) (b.decode hb) :=
  let pa := a.presentation ha
  let pb := b.presentation hb
  { equiv :=
      { toFun := fun l => pb.present (e.image (pa.representative l))
        invFun := fun r => pa.present (e.preimage (pb.representative r))
        left_inv := fun l => by
          apply Subtype.ext
          exact (e.preimage_respects
              (pb.key_representative (pb.present (e.image (pa.representative l))))).trans
            ((e.preimage_image (pa.representative l)).trans (pa.key_representative l))
        right_inv := fun r => by
          apply Subtype.ext
          exact (e.image_respects
              (pa.key_representative (pa.present (e.preimage (pb.representative r))))).trans
            ((e.image_preimage (pb.representative r)).trans (pb.key_representative r)) }
    source := fun l => by
      have hsrc_b := b.source_action hb (e.image (pa.representative l))
      have hsrc_a := a.source_action ha (pa.representative l)
      have hrepr : pa.present (pa.representative l) = l :=
        Subtype.ext (pa.key_representative l)
      rw [hrepr] at hsrc_a
      exact hsrc_b.trans ((e.source_eq _ _ (e.image_related _)).symm.trans hsrc_a.symm)
    target := fun l => by
      have htgt_b := b.target_action hb (e.image (pa.representative l))
      have htgt_a := a.target_action ha (pa.representative l)
      have hrepr : pa.present (pa.representative l) = l :=
        Subtype.ext (pa.key_representative l)
      rw [hrepr] at htgt_a
      exact htgt_b.trans ((e.target_eq _ _ (e.image_related _)).symm.trans htgt_a.symm) }

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Represent any canonical `Clafer.Constraints.LinkEquivalence` between decoded
ambient arrows as a Bend `BendLinkEquivalence`. -/
def ofLinkEquivalence (ha : a.Valid) (hb : b.Valid)
    (e : Clafer.Constraints.LinkEquivalence (a.decode ha) (b.decode hb)) :
    BendLinkEquivalence a b :=
  let pa := a.presentation ha
  let pb := b.presentation hb
  { relation := fun x y => e.equiv (pa.present x) = pb.present y
    forth := fun x x' =>
      ⟨(pb.representative (e.equiv (pa.present x)),
        pb.representative (e.equiv (pa.present x'))),
       (Subtype.ext (pb.key_representative _)).symm,
       (Subtype.ext (pb.key_representative _)).symm⟩
    back := fun y y' =>
      ⟨(pa.representative (e.equiv.symm (pb.present y)),
        pa.representative (e.equiv.symm (pb.present y'))),
       (congrArg e.equiv (Subtype.ext (pa.key_representative _))).trans
         (e.equiv.apply_symm_apply _),
       (congrArg e.equiv (Subtype.ext (pa.key_representative _))).trans
         (e.equiv.apply_symm_apply _)⟩
    source_eq := fun x y h => by
      have hsa := a.source_action ha x
      have hsb := b.source_action hb y
      exact hsa.symm.trans ((e.source (pa.present x)).symm.trans
        ((congrArg (fun l => ((b.decode hb).source l).val) h).trans hsb))
    target_eq := fun x y h => by
      have hta := a.target_action ha x
      have htb := b.target_action hb y
      exact hta.symm.trans ((e.target (pa.present x)).symm.trans
        ((congrArg (fun l => ((b.decode hb).target l).val) h).trans htb))
    same_out := fun x x' y y' h h' hx =>
      (pb.present_eq_iff y y').mp
        (h.symm.trans ((congrArg e.equiv ((pa.present_eq_iff x x').mpr hx)).trans h'))
    same_in := fun x x' y y' h h' hy =>
      (pa.present_eq_iff x x').mp
        (e.equiv.injective (h.trans (((pb.present_eq_iff y y').mpr hy).trans h'.symm))) }

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact bidirectional correspondence between Bend's `BendLinkEquivalence` and
canonical `Clafer.Constraints.LinkEquivalence`. -/
theorem exact (ha : a.Valid) (hb : b.Valid) :
    Nonempty (BendLinkEquivalence a b) ↔
      Nonempty (Clafer.Constraints.LinkEquivalence (a.decode ha) (b.decode hb)) :=
  ⟨fun ⟨e⟩ => ⟨e.toLinkEquivalence ha hb⟩, fun ⟨e⟩ => ⟨ofLinkEquivalence ha hb e⟩⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- A Bend link equivalence induces identical ambient relations in both Bend's
`DPGraph.BendNavigation.relation` and canonical `ambientRelation`. -/
theorem linkEquiv_reduction_exact (ha : a.Valid) (hb : b.Valid)
    (e : BendLinkEquivalence a b) :
    DPGraph.BendNavigation.relation a.raw a.source.embed a.target.embed =
      DPGraph.BendNavigation.relation b.raw b.source.embed b.target.embed ∧
    ambientRelation (a.decode ha) = ambientRelation (b.decode hb) := by
  have hcanon : ambientRelation (a.decode ha) = ambientRelation (b.decode hb) :=
    (e.toLinkEquivalence ha hb).reduction
  have ha_rel := DPGraph.BendNavigation.ambient_relation_exact
    (a.presentation ha) ⟨a.source.embed, ha.source_valid⟩ ⟨a.target.embed, ha.target_valid⟩
  have hb_rel := DPGraph.BendNavigation.ambient_relation_exact
    (b.presentation hb) ⟨b.source.embed, hb.source_valid⟩ ⟨b.target.embed, hb.target_valid⟩
  exact ⟨ha_rel.trans (hcanon.trans hb_rel.symm), hcanon⟩

end BendLinkEquivalence

/-- Helper transferring canonical `LinkEquivalence` across `Binding.relocate`. -/
private def linkEquivRelocateLeft {U : Type u} {A B C D E F : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D)
    (r : DPGraph.Span.{u,u,max u w} E F) :
    Clafer.Constraints.LinkEquivalence (Binding.relocate q hs ht) r ≃
      Clafer.Constraints.LinkEquivalence q r where
  toFun e := ⟨e.equiv, e.source, e.target⟩
  invFun e := ⟨e.equiv, e.source, e.target⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def linkEquivRelocateRight {U : Type u} {A B C D E F : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B)
    (r : DPGraph.Span.{u,u,max u w} C D) (hs : C = E) (ht : D = F) :
    Clafer.Constraints.LinkEquivalence q (Binding.relocate r hs ht) ≃
      Clafer.Constraints.LinkEquivalence q r where
  toFun e := ⟨e.equiv, e.source, e.target⟩
  invFun e := ⟨e.equiv, e.source, e.target⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

private def linkEquivRefl {U : Type u} {A B : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) :
    Clafer.Constraints.LinkEquivalence q q :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

private def linkEquivSymm {U : Type u} {A B C D : Set U}
    {q : DPGraph.Span.{u,u,max u w} A B} {r : DPGraph.Span.{u,u,max u w} C D}
    (e : Clafer.Constraints.LinkEquivalence q r) :
    Clafer.Constraints.LinkEquivalence r q where
  equiv := e.equiv.symm
  source l := (e.source (e.equiv.symm l)).symm.trans (by simp)
  target l := (e.target (e.equiv.symm l)).symm.trans (by simp)

private def linkEquivTrans {U : Type u} {A B C D E F : Set U}
    {q : DPGraph.Span.{u,u,max u w} A B} {r : DPGraph.Span.{u,u,max u w} C D}
    {s : DPGraph.Span.{u,u,max u w} E F}
    (e : Clafer.Constraints.LinkEquivalence q r)
    (f : Clafer.Constraints.LinkEquivalence r s) :
    Clafer.Constraints.LinkEquivalence q s where
  equiv := e.equiv.trans f.equiv
  source l := (f.source (e.equiv l)).trans (e.source l)
  target l := (f.target (e.equiv l)).trans (e.target l)

private def linkEquivOfAmbientIso {U : Type u} {A B C D : Set U}
    {q : DPGraph.Span.{u,u,max u w} A B} {r : DPGraph.Span.{u,u,max u w} C D}
    (h : DPGraph.Span.Iso (BendAmbientGraph.Arrow.ambient q)
      (BendAmbientGraph.Arrow.ambient r)) :
    Clafer.Constraints.LinkEquivalence q r where
  equiv := h.equiv
  source l := h.source_eq l
  target l := h.target_eq l

private def decodedEdgeLinkEquiv {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (e : s.Edge) :
    Clafer.Constraints.LinkEquivalence
      (m.toOrdinary.model.map (s.decode.arrow (decodeEdge e)))
      ((m.model.edge e).decode (m.admitted.arrows e)) := by
  have hrel := linkEquivRelocateLeft
    ((m.model.edge (encodeEdge (decodeEdge e))).decode
      (m.admitted.arrows (encodeEdge (decodeEdge e))))
    (congrArg BendAmbientGraph.Vertex.extent
      ((m.model_valid.1 (encodeEdge (decodeEdge e))).trans
        (congrArg m.model.vertex (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e))).property.1)))
    (congrArg BendAmbientGraph.Vertex.extent
      ((m.model_valid.2 (encodeEdge (decodeEdge e))).trans
        (congrArg m.model.vertex (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e))).property.2)))
    ((m.model.edge e).decode (m.admitted.arrows e))
  refine hrel.symm ?_
  have hcast : ∀ {e₁ e₂ : s.Edge} (h : e₁ = e₂),
      Clafer.Constraints.LinkEquivalence
        ((m.model.edge e₁).decode (m.admitted.arrows e₁))
        ((m.model.edge e₂).decode (m.admitted.arrows e₂)) := by
    rintro _ _ rfl
    exact linkEquivRefl _
  exact hcast (encodeEdge_decodeEdge e)

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact link-equivalence correspondence on edges of a `BendIntegerBinding`. -/
theorem binding_linkEquivalence_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (e f : s.Edge) :
    Nonempty (BendLinkEquivalence (m.model.edge e) (m.model.edge f)) ↔
      Nonempty (Clafer.Constraints.LinkEquivalence
        (m.toOrdinary.model.map (s.decode.arrow (decodeEdge e)))
        (m.toOrdinary.model.map (s.decode.arrow (decodeEdge f)))) := by
  have hex := BendLinkEquivalence.exact
    (a := m.model.edge e) (b := m.model.edge f)
    (m.admitted.arrows e) (m.admitted.arrows f)
  refine hex.trans ⟨?_, ?_⟩
  · rintro ⟨h⟩
    exact ⟨linkEquivTrans (decodedEdgeLinkEquiv m e)
      (linkEquivTrans h (linkEquivSymm (decodedEdgeLinkEquiv m f)))⟩
  · rintro ⟨h⟩
    exact ⟨linkEquivTrans (linkEquivSymm (decodedEdgeLinkEquiv m e))
      (linkEquivTrans h (decodedEdgeLinkEquiv m f))⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Link equivalence between two support edges reduces to equal ambient
relations on both the Bend and canonical sides. -/
theorem linkEquiv_reduction_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) {e f : s.Edge}
    (h : BendLinkEquivalence (m.model.edge e) (m.model.edge f)) :
    BendCollection.edgeRelation m e = BendCollection.edgeRelation m f ∧
    ambientRelation (m.toOrdinary.model.map (s.decode.arrow (decodeEdge e))) =
      ambientRelation (m.toOrdinary.model.map (s.decode.arrow (decodeEdge f))) := by
  have hred := (h.linkEquiv_reduction_exact (m.admitted.arrows e) (m.admitted.arrows f)).1
  refine ⟨hred, ?_⟩
  rw [← BendCollection.edgeRelation_exact m e, ← BendCollection.edgeRelation_exact m f]
  exact hred

/-! ## Section 2: Coherence and Repeated-Map Denotation (`BendCoherent`) -/

-- [impl->req~clafer-constraint-environments~1]
/-- Coherence of a `BendIntegerBinding`: repeated support occurrences of the
same resolved `(owner, kind)` map carry equivalent original links and ambient
endpoints, independently of display names. -/
def BendCoherent {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) : Type (max u w) :=
  ∀ e f : s.Edge, s.mapOwner e = s.mapOwner f → s.mapKind e = s.mapKind f →
    BendLinkEquivalence (m.model.edge e) (m.model.edge f)

-- [proof->req~clafer-constraint-environments~1]
/-- Exact correspondence between Bend's `BendCoherent` and canonical
`Clafer.Constraints.IntegerBinding.Coherent`. -/
theorem coherent_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) :
    Nonempty (BendCoherent m) ↔ m.toOrdinary.Coherent := by
  constructor
  · rintro ⟨hc⟩ e' f' ho hk
    have ho' : s.mapOwner (encodeEdge e') = s.mapOwner (encodeEdge f') := by
      simpa only [← Support.decode_mapOwner, decodeEdge_encodeEdge] using ho
    have hk' : s.mapKind (encodeEdge e') = s.mapKind (encodeEdge f') := by
      simpa only [← Support.decode_mapKind, decodeEdge_encodeEdge] using hk
    have hlink := (binding_linkEquivalence_exact m (encodeEdge e') (encodeEdge f')).mp
      ⟨hc (encodeEdge e') (encodeEdge f') ho' hk'⟩
    have hcast : ∀ {a₁ a₂ b₁ b₂ : s.decode.Edge}, a₁ = a₂ → b₁ = b₂ →
        Nonempty (Clafer.Constraints.LinkEquivalence
          (m.toOrdinary.model.map (s.decode.arrow a₁))
          (m.toOrdinary.model.map (s.decode.arrow b₁))) →
        Nonempty (Clafer.Constraints.LinkEquivalence
          (m.toOrdinary.model.map (s.decode.arrow a₂))
          (m.toOrdinary.model.map (s.decode.arrow b₂))) := by
      rintro _ _ _ _ rfl rfl h; exact h
    exact hcast (decodeEdge_encodeEdge e') (decodeEdge_encodeEdge f') hlink
  · intro hc
    refine ⟨fun e f ho hk => Classical.choice ?_⟩
    rw [binding_linkEquivalence_exact m e f]
    exact hc (decodeEdge e) (decodeEdge f)
      (by rw [Support.decode_mapOwner, Support.decode_mapOwner]; exact ho)
      (by rw [Support.decode_mapKind, Support.decode_mapKind]; exact hk)

-- [proof->req~clafer-constraint-environments~1]
/-- `BendIntegerBinding.ofOrdinary` preserves and reflects coherence exactly. -/
theorem ofOrdinary_coherent_exact {s : BendConstraintSupport.Support} {U : Type u}
    (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U) :
    Nonempty (BendCoherent (BendIntegerBinding.ofOrdinary b)) ↔ b.Coherent := by
  rw [coherent_exact]
  constructor
  · intro h e f ho hk
    obtain ⟨hl⟩ := h e f ho hk
    have he := linkEquivOfAmbientIso
      (BendIntegerBinding.ofOrdinary_toOrdinary_map_iso b (s.decode.arrow e))
    have hf := linkEquivOfAmbientIso
      (BendIntegerBinding.ofOrdinary_toOrdinary_map_iso b (s.decode.arrow f))
    exact ⟨linkEquivTrans (linkEquivSymm he) (linkEquivTrans hl hf)⟩
  · intro h e f ho hk
    obtain ⟨hl⟩ := h e f ho hk
    have he := linkEquivOfAmbientIso
      (BendIntegerBinding.ofOrdinary_toOrdinary_map_iso b (s.decode.arrow e))
    have hf := linkEquivOfAmbientIso
      (BendIntegerBinding.ofOrdinary_toOrdinary_map_iso b (s.decode.arrow f))
    exact ⟨linkEquivTrans he (linkEquivTrans hl (linkEquivSymm hf))⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- In any coherent Bend binding, distinct support occurrences of the same
resolved map have identical relational and canonical denotations. -/
theorem repeated_map_denotation_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)}
    (m : BendIntegerBinding.{u,w} s U) (h : BendCoherent m)
    (ρ : BendEnvironment s U Γ) (e f : s.Edge)
    (ho : s.mapOwner e = s.mapOwner f) (hk : s.mapKind e = s.mapKind f)
    (R : Set (U × U)) :
    (Nonempty (BendDenotes m ρ (.map e) (.collection R)) ↔
      Nonempty (BendDenotes m ρ (.map f) (.collection R))) ∧
    (Clafer.Constraints.Expr.map (decodeEdge e)).denote m.toOrdinary ρ.toOrdinary =
      (Clafer.Constraints.Expr.map (decodeEdge f)).denote m.toOrdinary ρ.toOrdinary := by
  have hred := linkEquiv_reduction_exact m (h e f ho hk)
  refine ⟨?_, congrArg Option.some hred.2⟩
  rw [bendDenotes_exact, bendDenotes_exact]
  simp only [BendConstraintTyping.Expr.decode, decodeOutcome]
  have he : (BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s e)
      (Clafer.Constraints.Expr.map (decodeEdge e))).denote m.toOrdinary ρ.toOrdinary =
      Option.some (ambientRelation (m.toOrdinary.model.map (s.decode.arrow (decodeEdge e)))) := by
    have hcast : ∀ {x₁ y₁ x₂ y₂ : s.decode.Vertex}
        (ht : Clafer.Constraints.Ty.collection (.relation x₁ y₁) =
              Clafer.Constraints.Ty.collection (.relation x₂ y₂))
        (a : Clafer.Constraints.Expr s.decode (Γ.map BendConstraintTyping.Local.decode)
              (.collection (.relation x₁ y₁))),
        (BendConstraintTyping.Expr.cExprCast ht a).denote m.toOrdinary ρ.toOrdinary =
          a.denote m.toOrdinary ρ.toOrdinary := by
      intro x₁ y₁ x₂ y₂ ht a
      have hx : x₁ = x₂ := by cases ht; rfl
      have hy : y₁ = y₂ := by cases ht; rfl
      subst hx; subst hy; rfl
    exact hcast _ _
  have hf : (BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s f)
      (Clafer.Constraints.Expr.map (decodeEdge f))).denote m.toOrdinary ρ.toOrdinary =
      Option.some (ambientRelation (m.toOrdinary.model.map (s.decode.arrow (decodeEdge f)))) := by
    have hcast : ∀ {x₁ y₁ x₂ y₂ : s.decode.Vertex}
        (ht : Clafer.Constraints.Ty.collection (.relation x₁ y₁) =
              Clafer.Constraints.Ty.collection (.relation x₂ y₂))
        (a : Clafer.Constraints.Expr s.decode (Γ.map BendConstraintTyping.Local.decode)
              (.collection (.relation x₁ y₁))),
        (BendConstraintTyping.Expr.cExprCast ht a).denote m.toOrdinary ρ.toOrdinary =
          a.denote m.toOrdinary ρ.toOrdinary := by
      intro x₁ y₁ x₂ y₂ ht a
      have hx : x₁ = x₂ := by cases ht; rfl
      have hy : y₁ = y₂ := by cases ht; rfl
      subst hx; subst hy; rfl
    exact hcast _ _
  rw [he, hf, hred.2]

/-! ## Section 3: Model Congruence, Environment Congruence, and Widening Irrelevance -/

-- [impl->req~clafer-constraint-denotation~1]
/-- Observational agreement of two `BendIntegerBinding`s on their primitive
realization, every vertex extent, and every reduced edge relation. Admissibility
proofs and raw link representations are not observations. -/
structure BendDenoteCongr {s : BendConstraintSupport.Support} {U : Type u}
    (m n : BendIntegerBinding.{u,w} s U) : Prop where
  realization : m.realization = n.realization
  extents : ∀ x : s.Vertex, (m.model.vertex x).extent = (n.model.vertex x).extent
  relations : ∀ e : s.Edge, BendCollection.edgeRelation m e = BendCollection.edgeRelation n e

namespace BendDenoteCongr

variable {s : BendConstraintSupport.Support} {U : Type u}

theorem ofSameExtentAndLinkEquiv {m n : BendIntegerBinding.{u,w} s U}
    (hR : m.realization = n.realization)
    (hV : ∀ x : s.Vertex, Nonempty (BendAmbientGraph.Vertex.SameExtent (m.model.vertex x) (n.model.vertex x)))
    (hE : ∀ e : s.Edge, Nonempty (BendLinkEquivalence (m.model.edge e) (n.model.edge e))) :
    BendDenoteCongr m n where
  realization := hR
  extents x := (BendAmbientGraph.Vertex.sameExtent_exact _ _).mp (hV x)
  relations e := by
    obtain ⟨hl⟩ := hE e
    exact (hl.linkEquiv_reduction_exact (m.admitted.arrows e) (n.admitted.arrows e)).1

private theorem toOrdinary_realization_congr {U : Type u}
    {r₁ r₂ : FormalCD.BendInteger.Code U} (h : r₁ = r₂)
    (h₁ : r₁.Valid) (h₂ : r₂.Valid) :
    r₁.toOrdinary h₁ = r₂.toOrdinary h₂ := by
  cases h; rfl

-- [proof->req~clafer-constraint-denotation~1]
theorem exact (m n : BendIntegerBinding.{u,w} s U) :
    BendDenoteCongr m n ↔
      (m.toOrdinary.realization = n.toOrdinary.realization ∧
       (∀ u : s.decode.Vertex, m.toOrdinary.model.obj u = n.toOrdinary.model.obj u) ∧
       (∀ f : s.decode.Edge,
         ambientRelation (m.toOrdinary.model.map (s.decode.arrow f)) =
           ambientRelation (n.toOrdinary.model.map (s.decode.arrow f)))) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact toOrdinary_realization_congr h.realization m.realization_valid n.realization_valid
    · intro u
      change (m.model.decodePrefunctor m.model_valid m.admitted).obj u =
        (n.model.decodePrefunctor n.model_valid n.admitted).obj u
      rw [m.model.decodePrefunctor_obj m.model_valid m.admitted u,
        n.model.decodePrefunctor_obj n.model_valid n.admitted u]
      exact h.extents (encodeVertex u)
    · intro f
      have hm := BendCollection.edgeRelation_exact m (encodeEdge f)
      have hn := BendCollection.edgeRelation_exact n (encodeEdge f)
      have heq := hm.symm.trans ((h.relations (encodeEdge f)).trans hn)
      have hcast : ∀ {f₁ f₂ : s.decode.Edge}, f₁ = f₂ →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₁)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₁)) →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₂)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₂)) := by
        rintro _ _ rfl h'; exact h'
      exact hcast (decodeEdge_encodeEdge f) heq
  · rintro ⟨hR, hV, hE⟩
    refine ⟨?_, ?_, ?_⟩
    · have hm := FormalCD.BendInteger.Code.native_roundtrip m.realization m.realization_valid
      have hn := FormalCD.BendInteger.Code.native_roundtrip n.realization n.realization_valid
      exact hm.symm.trans ((congrArg FormalCD.BendInteger.Code.fromOrdinary hR).trans hn)
    · intro x
      rw [← m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x,
        ← n.model.decodePrefunctor_obj_decode n.model_valid n.admitted x]
      exact hV (decodeVertex x)
    · intro e
      rw [BendCollection.edgeRelation_exact m e, BendCollection.edgeRelation_exact n e]
      exact hE (decodeEdge e)

-- [proof->req~clafer-constraint-denotation~1]
/-- Observational model congruence preserves both Bend relational denotation and
canonical `Expr.denote`. -/
theorem denote_congr {Γ : List (BendConstraintTyping.Local s)}
    {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    {m n : BendIntegerBinding.{u,w} s U} (h : BendDenoteCongr m n)
    (ρ : BendEnvironment s U Γ) (out : BendOutcome U t) :
    (Nonempty (BendDenotes m ρ e out) ↔ Nonempty (BendDenotes n ρ e out)) ∧
    e.decode.denote m.toOrdinary ρ.toOrdinary = e.decode.denote n.toOrdinary ρ.toOrdinary := by
  obtain ⟨hR, hV, hE⟩ := (exact m n).mp h
  have hcanon := Clafer.Constraints.Expr.denote_congr e.decode m.toOrdinary n.toOrdinary hR hV hE ρ.toOrdinary
  refine ⟨?_, hcanon⟩
  rw [bendDenotes_exact, bendDenotes_exact, hcanon]

end BendDenoteCongr

-- [impl->req~clafer-constraint-environments~1]
/-- Extensional agreement of two Bend environments on `thisObj` and every
positional variable lookup. -/
structure BendEnvironmentCongr {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)}
    (ρ σ : BendEnvironment s U Γ) : Prop where
  thisEq : ρ.thisObj = σ.thisObj
  lookupEq : ∀ {x : s.Vertex} (v : BendConstraintTyping.Var Γ x), ρ.lookup v = σ.lookup v

namespace BendEnvironmentCongr

variable {s : BendConstraintSupport.Support} {U : Type u}
variable {Γ : List (BendConstraintTyping.Local s)}

-- [proof->req~clafer-constraint-environments~1]
theorem iff_eq (ρ σ : BendEnvironment s U Γ) :
    BendEnvironmentCongr ρ σ ↔ ρ = σ := by
  constructor
  · intro h
    apply BendEnvironment.ext h.thisEq
    rw [← EnvVals.ofFn_lookup ρ.vals, ← EnvVals.ofFn_lookup σ.vals]
    congr 1
    funext x v
    exact h.lookupEq v
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

-- [proof->req~clafer-constraint-environments~1]
theorem exact (ρ σ : BendEnvironment s U Γ) :
    BendEnvironmentCongr ρ σ ↔
      (ρ.toOrdinary.this = σ.toOrdinary.this ∧
       ∀ u (v : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u),
         ρ.toOrdinary.lookup v = σ.toOrdinary.lookup v) := by
  constructor
  · intro h
    rw [(iff_eq ρ σ).mp h]
    exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨ht, hl⟩
    have heq : ρ.toOrdinary = σ.toOrdinary := by
      apply Clafer.Constraints.Environment.ext ht
      funext u v
      exact hl u v
    exact (iff_eq ρ σ).mpr ((BendEnvironment.equiv s U Γ).injective heq)

-- [proof->req~clafer-constraint-environments~1]
/-- Extensional environment agreement preserves both Bend relational denotation
and canonical `Expr.denote`. -/
theorem environment_congr {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    (m : BendIntegerBinding.{u,w} s U)
    {ρ σ : BendEnvironment s U Γ} (h : BendEnvironmentCongr ρ σ)
    (out : BendOutcome U t) :
    (Nonempty (BendDenotes m ρ e out) ↔ Nonempty (BendDenotes m σ e out)) ∧
    e.decode.denote m.toOrdinary ρ.toOrdinary = e.decode.denote m.toOrdinary σ.toOrdinary := by
  have heq : ρ = σ := (iff_eq ρ σ).mp h
  subst heq
  exact ⟨Iff.rfl, rfl⟩

end BendEnvironmentCongr

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Choosing another valid inheritance widening path changes only the typing
witness, leaving both Bend relational denotation and canonical denotation
unchanged. -/
theorem widening_path_irrelevant_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {x y : s.Vertex}
    (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ)
    (h k : BendConstraintSupport.Widen s x y)
    (a : BendConstraintTyping.Expr s Γ (.collection (.objects x)))
    (out : BendOutcome U (.collection (.objects y))) :
    (Nonempty (BendDenotes m ρ (.widenObjects h a) out) ↔
      Nonempty (BendDenotes m ρ (.widenObjects k a) out)) ∧
    (BendConstraintTyping.Expr.widenObjects h a).decode.denote m.toOrdinary ρ.toOrdinary =
      (BendConstraintTyping.Expr.widenObjects k a).decode.denote m.toOrdinary ρ.toOrdinary := by
  have hcanon :
      (BendConstraintTyping.Expr.widenObjects h a).decode.denote m.toOrdinary ρ.toOrdinary =
        (BendConstraintTyping.Expr.widenObjects k a).decode.denote m.toOrdinary ρ.toOrdinary :=
    Clafer.Constraints.widening_path_irrelevant m.toOrdinary ρ.toOrdinary
      (decodeWiden h) (decodeWiden k) a.decode
  refine ⟨?_, hcanon⟩
  rw [bendDenotes_exact, bendDenotes_exact, hcanon]

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Widening-path irrelevance also holds for binary relation widening. -/
theorem widenRelation_path_irrelevant_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {x y x' y' : s.Vertex}
    (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ)
    (hs₁ hs₂ : BendConstraintSupport.Widen s x x')
    (ht₁ ht₂ : BendConstraintSupport.Widen s y y')
    (a : BendConstraintTyping.Expr s Γ (.collection (.relation x y)))
    (out : BendOutcome U (.collection (.relation x' y'))) :
    (Nonempty (BendDenotes m ρ (.widenRelation hs₁ ht₁ a) out) ↔
      Nonempty (BendDenotes m ρ (.widenRelation hs₂ ht₂ a) out)) ∧
    (BendConstraintTyping.Expr.widenRelation hs₁ ht₁ a).decode.denote m.toOrdinary ρ.toOrdinary =
      (BendConstraintTyping.Expr.widenRelation hs₂ ht₂ a).decode.denote m.toOrdinary ρ.toOrdinary := by
  refine ⟨?_, rfl⟩
  rw [bendDenotes_exact, bendDenotes_exact]
  rfl

/-! ## Section 4: Lexical Alpha-Renaming (`BendRenaming`) -/

namespace BendRenaming

-- [impl->req~clafer-constraint-environments~1]
/-- Display-name renamer on scalar-valid Bend names, corresponding by
`FormalCD.BendName.stringEquiv` to any `String → String` renamer. -/
structure Renamer where
  apply : FormalCD.BendName.Name → FormalCD.BendName.Name

namespace Renamer

def decode (f : Renamer) : String → String :=
  fun s => FormalCD.BendName.decode (f.apply (FormalCD.BendName.encode s))

def encode (f : String → String) : Renamer :=
  ⟨fun n => FormalCD.BendName.encode (f (FormalCD.BendName.decode n))⟩

@[simp] theorem decode_encode (f : String → String) : (encode f).decode = f := by
  funext s
  simp [decode, encode]

@[simp] theorem encode_decode (f : Renamer) : encode f.decode = f := by
  cases f with
  | mk g =>
    change Renamer.mk (fun n =>
      FormalCD.BendName.encode (FormalCD.BendName.decode
        (g (FormalCD.BendName.encode (FormalCD.BendName.decode n))))) = _
    simp [FormalCD.BendName.encode_decode]

-- [proof->req~clafer-constraint-environments~1]
def equiv : Renamer ≃ (String → String) :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Renamer

-- [impl->req~clafer-constraint-environments~1]
/-- Rename the display name of a Bend lexical binder while preserving its
resolved `BinderId` and element vertex. -/
def renameLocal {s : BendConstraintSupport.Support} (f : Renamer)
    (b : BendConstraintTyping.Local s) : BendConstraintTyping.Local s :=
  { b with name := f.apply b.name }

theorem renameLocal_decode {s : BendConstraintSupport.Support} (f : Renamer)
    (b : BendConstraintTyping.Local s) :
    (renameLocal f b).decode = b.decode.rename f.decode := by
  rcases b with ⟨id, nm, el⟩
  dsimp [renameLocal, BendConstraintTyping.Local.decode,
    Clafer.Constraints.Local.rename, Renamer.decode]
  rw [FormalCD.BendName.encode_decode]

-- [impl->req~clafer-constraint-environments~1]
/-- Pointwise renamed lexical context `Γ.map (renameLocal f)`. -/
def renameCtx {s : BendConstraintSupport.Support} (f : Renamer)
    (Γ : List (BendConstraintTyping.Local s)) : List (BendConstraintTyping.Local s) :=
  Γ.map (renameLocal f)

-- [impl->req~clafer-constraint-environments~1]
/-- Relational witness that `Γ'` is the display-name-renamed image of `Γ` under
`f`, mirroring Bend's affine `RenamedCtx` witness. -/
inductive RenamedCtx {s : BendConstraintSupport.Support} (f : Renamer) :
    List (BendConstraintTyping.Local s) → List (BendConstraintTyping.Local s) → Type where
  | nil : RenamedCtx f [] []
  | cons {b : BendConstraintTyping.Local s} {Γ Γ' : List (BendConstraintTyping.Local s)}
      (rest : RenamedCtx f Γ Γ') : RenamedCtx f (b :: Γ) (renameLocal f b :: Γ')

namespace RenamedCtx

/-- Build the canonical `RenamedCtx` witness via `List.rec` (no equation-compiler
recursion). -/
def ofCtx {s : BendConstraintSupport.Support} (f : Renamer)
    (Γ : List (BendConstraintTyping.Local s)) : RenamedCtx f Γ (renameCtx f Γ) :=
  @List.rec (BendConstraintTyping.Local s)
    (fun Γ => RenamedCtx f Γ (renameCtx f Γ))
    .nil
    (fun _ _ ih => .cons ih)
    Γ

theorem eq_renameCtx {s : BendConstraintSupport.Support} {f : Renamer}
    {Γ Γ' : List (BendConstraintTyping.Local s)} (h : RenamedCtx f Γ Γ') :
    Γ' = renameCtx f Γ := by
  induction h with
  | nil => rfl
  | cons _ ih => exact congrArg (List.cons _) ih

-- [proof->req~clafer-constraint-environments~1]
theorem exact {s : BendConstraintSupport.Support} (f : Renamer)
    (Γ Γ' : List (BendConstraintTyping.Local s)) :
    Nonempty (RenamedCtx f Γ Γ') ↔ Γ' = renameCtx f Γ :=
  ⟨fun ⟨h⟩ => h.eq_renameCtx, fun h => h ▸ ⟨ofCtx f Γ⟩⟩

end RenamedCtx

theorem renameCtx_decode {s : BendConstraintSupport.Support} (f : Renamer)
    (Γ : List (BendConstraintTyping.Local s)) :
    (renameCtx f Γ).map BendConstraintTyping.Local.decode =
      (Γ.map BendConstraintTyping.Local.decode).map (Clafer.Constraints.Local.rename f.decode) := by
  simp only [renameCtx, List.map_map]
  congr 1
  funext b
  exact renameLocal_decode f b

theorem freshIn_rename {s : BendConstraintSupport.Support} (f : Renamer)
    (b : BendConstraintTyping.Local s) (Γ : List (BendConstraintTyping.Local s)) :
    BendConstraintTyping.freshIn (renameLocal f b).id (renameCtx f Γ) =
      BendConstraintTyping.freshIn b.id Γ := by
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    change ((!decide ((renameLocal f a).id = b.id)) &&
        BendConstraintTyping.freshIn (renameLocal f b).id (renameCtx f rest)) =
      ((!decide (a.id = b.id)) && BendConstraintTyping.freshIn b.id rest)
    rw [ih]
    rfl

-- [impl->req~clafer-constraint-environments~1]
/-- Positional variable renaming via `Var.rec` (no equation-compiler recursion). -/
def renameVar {s : BendConstraintSupport.Support} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) :
    BendConstraintTyping.Var (renameCtx f Γ) x :=
  @BendConstraintTyping.Var.rec s
    (fun Γ x _ => BendConstraintTyping.Var (renameCtx f Γ) x)
    .here
    (fun _ ih => .there ih)
    Γ x v

@[simp] theorem renameVar_here {s : BendConstraintSupport.Support} (f : Renamer)
    {b : BendConstraintTyping.Local s} {Γ : List (BendConstraintTyping.Local s)} :
    renameVar f (@BendConstraintTyping.Var.here s b Γ) = .here := rfl

@[simp] theorem renameVar_there {s : BendConstraintSupport.Support} (f : Renamer)
    {b : BendConstraintTyping.Local s} {Γ : List (BendConstraintTyping.Local s)}
    {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    renameVar f (@BendConstraintTyping.Var.there s b Γ x v) = .there (renameVar f v) := rfl

/-- Transport `renameVar` along any `RenamedCtx` witness. -/
def renameVarWith {s : BendConstraintSupport.Support} {f : Renamer}
    {Γ Γ' : List (BendConstraintTyping.Local s)} (h : RenamedCtx f Γ Γ')
    {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    BendConstraintTyping.Var Γ' x :=
  BendConstraintTyping.Var.castVar h.eq_renameCtx.symm rfl (renameVar f v)

-- [impl->req~clafer-constraint-environments~1]
/-- Rename the lexical context of an `EnvVals` stack via `EnvVals.rec`, retaining
every singleton object value at its exact position. -/
def renameEnvVals {s : BendConstraintSupport.Support} {U : Type u} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} (vals : EnvVals U Γ) :
    EnvVals U (renameCtx f Γ) :=
  @EnvVals.rec s U (fun Γ _ => EnvVals U (renameCtx f Γ))
    .nil
    (fun head _ ih => .cons head ih)
    Γ vals

-- [impl->req~clafer-constraint-environments~1]
/-- Rename a `BendEnvironment` while keeping `thisObj` and all bound singletons
identical. -/
def renameEnv {s : BendConstraintSupport.Support} {U : Type u} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} (ρ : BendEnvironment s U Γ) :
    BendEnvironment s U (renameCtx f Γ) where
  thisObj := ρ.thisObj
  vals := renameEnvVals f ρ.vals

-- [impl->req~clafer-constraint-denotation~1]
/-- Rename all binder display names across a Bend expression via `Expr.rec`
(no equation-compiler recursion). -/
def renameExpr {s : BendConstraintSupport.Support} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t) :
    BendConstraintTyping.Expr s (renameCtx f Γ) t :=
  @BendConstraintTyping.Expr.rec s
    (fun Γ t _ => BendConstraintTyping.Expr s (renameCtx f Γ) t)
    (fun b => .boolean b)
    (fun n => .integer n)
    (fun k => .empty k)
    .this
    (fun x => .extent x)
    (fun v => .var (renameVar f v))
    (fun e => .map e)
    (fun _ _ ihl ihr => .and ihl ihr)
    (fun _ iha => .not iha)
    (fun _ _ ihl ihr => .equal ihl ihr)
    (fun _ _ ihl ihr => .less ihl ihr)
    (fun op _ _ ihl ihr => .arithmetic op ihl ihr)
    (fun hprim _ iha => .integerOf hprim iha)
    (fun _ iha => .cardinality iha)
    (fun op _ _ ihl ihr => .setOp op ihl ihr)
    (fun _ _ ihl ihr => .subset ihl ihr)
    (fun _ _ ihb ihr => .image ihb ihr)
    (fun _ _ ihl ihr => .join ihl ihr)
    (fun w _ iha => .widenObjects w iha)
    (fun ws wd _ iha => .widenRelation ws wd iha)
    (fun b hfresh _ _ ihd ihb =>
      .all (renameLocal f b) ((freshIn_rename f b _).trans hfresh) ihd ihb)
    Γ t e

private theorem renameEnvVals_lookup {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) (vals : EnvVals U Γ) :
    (renameEnvVals f vals).lookup (renameVar f v) = vals.lookup v := by
  induction v with
  | here =>
    cases vals with
    | cons h t => rfl
  | there w ih =>
    cases vals with
    | cons h t => exact ih t

-- [proof->req~clafer-constraint-environments~1]
/-- Exact variable-lookup invariance under display-name renaming on both Bend
and canonical environments. -/
theorem env_rename_lookup_exact {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    (renameEnv f ρ).lookup (renameVar f v) = ρ.lookup v ∧
    (ρ.toOrdinary.rename f.decode).lookup (v.decode.rename f.decode) =
      ρ.toOrdinary.lookup v.decode :=
  ⟨renameEnvVals_lookup f v ρ.vals,
   Clafer.Constraints.Environment.rename_lookup f.decode ρ.toOrdinary v.decode⟩

-- [proof->req~clafer-constraint-environments~1]
/-- Exact environment-push commutation with display-name renaming on both Bend
and canonical environments. -/
theorem env_rename_push_exact {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (b : BendConstraintTyping.Local s) (x : U) :
    renameEnv f (ρ.push b x) = (renameEnv f ρ).push (renameLocal f b) x ∧
    (ρ.toOrdinary.push b.decode x).rename f.decode =
      (ρ.toOrdinary.rename f.decode).push (b.decode.rename f.decode) x :=
  ⟨rfl, Clafer.Constraints.Environment.rename_push f.decode ρ.toOrdinary b.decode x⟩

private theorem cVar_rename_back_rename {s : Clafer.Constraints.Support}
    (f : String → String) (Γ : List (Clafer.Constraints.Local s))
    (x : s.Vertex) (v : Clafer.Constraints.Var (Γ.map (Clafer.Constraints.Local.rename f)) x) :
    (Clafer.Constraints.Environment.rename.back f Γ x v).rename f = v := by
  induction Γ with
  | nil => exact nomatch v
  | cons b rest ih =>
    cases v with
    | here => rfl
    | there w =>
      change Clafer.Constraints.Var.there
        ((Clafer.Constraints.Environment.rename.back f rest x w).rename f) = .there w
      rw [ih w]

-- [proof->req~clafer-constraint-environments~1]
theorem renameVar_decode_heq {s : BendConstraintSupport.Support} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) :
    (renameVar f v).decode ≍ v.decode.rename f.decode := by
  induction v with
  | @here b Γ =>
    change @Clafer.Constraints.Var.here s.decode (renameLocal f b).decode
        ((renameCtx f Γ).map BendConstraintTyping.Local.decode) ≍
      @Clafer.Constraints.Var.here s.decode (b.decode.rename f.decode)
        ((Γ.map BendConstraintTyping.Local.decode).map (Clafer.Constraints.Local.rename f.decode))
    rw [renameLocal_decode, renameCtx_decode]
  | @there b Γ x w ih =>
    change @Clafer.Constraints.Var.there s.decode (renameLocal f b).decode _ _
        (renameVar f w).decode ≍
      @Clafer.Constraints.Var.there s.decode (b.decode.rename f.decode) _ _
        (w.decode.rename f.decode)
    generalize (renameVar f w).decode = dw at ih ⊢
    revert dw ih
    rw [renameLocal_decode, renameCtx_decode]
    intro dw ih
    cases eq_of_heq ih
    rfl

private theorem cExprCast_rename {s : Clafer.Constraints.Support}
    {Γ : List (Clafer.Constraints.Local s)} {t₁ t₂ : Clafer.Constraints.Ty s}
    (ht : t₁ = t₂) (f : String → String) (e : Clafer.Constraints.Expr s Γ t₁) :
    (BendConstraintTyping.Expr.cExprCast ht e).rename f =
      BendConstraintTyping.Expr.cExprCast ht (e.rename f) := by
  cases ht; rfl

private theorem heq_of_ctx_eq {s : Clafer.Constraints.Support}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (hΓ : Γ₁ = Γ₂)
    {t u : Clafer.Constraints.Ty s}
    {a₁ : Clafer.Constraints.Expr s Γ₁ t} {a₂ : Clafer.Constraints.Expr s Γ₂ t}
    (ha : a₁ ≍ a₂)
    (F : ∀ Γ, Clafer.Constraints.Expr s Γ t → Clafer.Constraints.Expr s Γ u) :
    F Γ₁ a₁ ≍ F Γ₂ a₂ := by
  subst hΓ; cases eq_of_heq ha; exact HEq.rfl

private theorem heq₂_of_ctx_eq {s : Clafer.Constraints.Support}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (hΓ : Γ₁ = Γ₂)
    {t₁ t₂ u : Clafer.Constraints.Ty s}
    {a₁ : Clafer.Constraints.Expr s Γ₁ t₁} {a₂ : Clafer.Constraints.Expr s Γ₂ t₁}
    {b₁ : Clafer.Constraints.Expr s Γ₁ t₂} {b₂ : Clafer.Constraints.Expr s Γ₂ t₂}
    (ha : a₁ ≍ a₂) (hb : b₁ ≍ b₂)
    (F : ∀ Γ, Clafer.Constraints.Expr s Γ t₁ → Clafer.Constraints.Expr s Γ t₂ →
      Clafer.Constraints.Expr s Γ u) :
    F Γ₁ a₁ b₁ ≍ F Γ₂ a₂ b₂ := by
  subst hΓ; cases eq_of_heq ha; cases eq_of_heq hb; exact HEq.rfl

private theorem heq_all_of_ctx_eq {s : Clafer.Constraints.Support}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (hΓ : Γ₁ = Γ₂)
    {b₁ b₂ : Clafer.Constraints.Local s} (hb : b₁ = b₂)
    (hf₁ : ∀ old ∈ Γ₁, old.id ≠ b₁.id) (hf₂ : ∀ old ∈ Γ₂, old.id ≠ b₂.id)
    {d₁ : Clafer.Constraints.Expr s Γ₁ (.collection (.objects b₁.element))}
    {d₂ : Clafer.Constraints.Expr s Γ₂ (.collection (.objects b₂.element))}
    {e₁ : Clafer.Constraints.Expr s (b₁ :: Γ₁) .boolean}
    {e₂ : Clafer.Constraints.Expr s (b₂ :: Γ₂) .boolean}
    (hd : d₁ ≍ d₂) (he : e₁ ≍ e₂) :
    Clafer.Constraints.Expr.all b₁ hf₁ d₁ e₁ ≍ Clafer.Constraints.Expr.all b₂ hf₂ d₂ e₂ := by
  subst hΓ; subst hb; cases eq_of_heq hd; cases eq_of_heq he; exact HEq.rfl

-- [proof->req~clafer-constraint-denotation~1]
theorem renameExpr_decode_heq {s : BendConstraintSupport.Support} (f : Renamer)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t) :
    (renameExpr f e).decode ≍ e.decode.rename f.decode := by
  induction e with
  | @boolean Γ b =>
    change Clafer.Constraints.Expr.boolean (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) b ≍
      Clafer.Constraints.Expr.boolean (s := s.decode) b
    rw [renameCtx_decode]
  | @integer Γ n =>
    change Clafer.Constraints.Expr.integer (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) (toInt n) ≍
      Clafer.Constraints.Expr.integer (s := s.decode) (toInt n)
    rw [renameCtx_decode]
  | @empty Γ k =>
    change Clafer.Constraints.Expr.empty (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) k.decode ≍
      Clafer.Constraints.Expr.empty (s := s.decode) k.decode
    rw [renameCtx_decode]
  | @this Γ =>
    change Clafer.Constraints.Expr.this (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) ≍
      Clafer.Constraints.Expr.this (s := s.decode)
    rw [renameCtx_decode]
  | @extent Γ x =>
    change Clafer.Constraints.Expr.extent (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) (decodeVertex x) ≍
      Clafer.Constraints.Expr.extent (s := s.decode) (decodeVertex x)
    rw [renameCtx_decode]
  | @var Γ x v =>
    change Clafer.Constraints.Expr.var (renameVar f v).decode ≍
      Clafer.Constraints.Expr.var (v.decode.rename f.decode)
    have hv := renameVar_decode_heq f v
    generalize (renameVar f v).decode = dv at hv ⊢
    revert dv hv
    rw [renameCtx_decode]
    intro dv hv
    cases eq_of_heq hv
    rfl
  | @map Γ edge =>
    change BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s edge)
        (Clafer.Constraints.Expr.map (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) (decodeEdge edge)) ≍
      (BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s edge)
        (Clafer.Constraints.Expr.map (s := s.decode) (decodeEdge edge))).rename f.decode
    rw [cExprCast_rename]
    change BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s edge)
        (Clafer.Constraints.Expr.map (s := s.decode) (Γ := (renameCtx f Γ).map BendConstraintTyping.Local.decode) (decodeEdge edge)) ≍
      BendConstraintTyping.Expr.cExprCast (BendConstraintTyping.Expr.map_ty_eq s edge)
        (Clafer.Constraints.Expr.map (s := s.decode) (decodeEdge edge))
    rw [renameCtx_decode]
  | and _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .and)
  | not _ iha => exact heq_of_ctx_eq (renameCtx_decode f _) iha (fun _ => .not)
  | equal _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .equal)
  | less _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .less)
  | arithmetic op _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .arithmetic op)
  | integerOf hprim _ iha =>
    exact heq_of_ctx_eq (renameCtx_decode f _) iha (fun _ => .integerOf (by rw [decode_isInteger_eq]; exact hprim))
  | cardinality _ iha => exact heq_of_ctx_eq (renameCtx_decode f _) iha (fun _ => .cardinality)
  | setOp op _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .setOp op)
  | subset _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .subset)
  | image _ _ ihb ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihb ihr (fun _ => .image)
  | join _ _ ihl ihr => exact heq₂_of_ctx_eq (renameCtx_decode f _) ihl ihr (fun _ => .join)
  | widenObjects w _ iha => exact heq_of_ctx_eq (renameCtx_decode f _) iha (fun _ => .widenObjects (decodeWiden w))
  | widenRelation ws wd _ iha =>
    exact heq_of_ctx_eq (renameCtx_decode f _) iha (fun _ => .widenRelation (decodeWiden ws) (decodeWiden wd))
  | @all Γ b _ _ _ ihd ihb =>
    exact heq_all_of_ctx_eq (renameCtx_decode f Γ) (renameLocal_decode f b) _ _ ihd ihb

private def castCEnv {s : Clafer.Constraints.Support} {U : Type u}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (h : Γ₁ = Γ₂)
    (ρ : Clafer.Constraints.Environment s U Γ₁) :
    Clafer.Constraints.Environment s U Γ₂ :=
  h ▸ ρ

private theorem castCEnv_heq {s : Clafer.Constraints.Support} {U : Type u}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (h : Γ₁ = Γ₂)
    (ρ : Clafer.Constraints.Environment s U Γ₁) :
    castCEnv h ρ ≍ ρ := by
  cases h; exact HEq.rfl

-- [proof->req~clafer-constraint-environments~1]
theorem renameEnv_toOrdinary_heq {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) :
    (renameEnv f ρ).toOrdinary ≍ ρ.toOrdinary.rename f.decode := by
  have hcast_heq := castCEnv_heq (renameCtx_decode f Γ) (renameEnv f ρ).toOrdinary
  refine hcast_heq.symm.trans (heq_of_eq ?_)
  apply Clafer.Constraints.Environment.ext
  · have hthis : ∀ {Γ₁ Γ₂ : List (Clafer.Constraints.Local s.decode)} (h : Γ₁ = Γ₂)
        (σ : Clafer.Constraints.Environment s.decode U Γ₁),
        (castCEnv h σ).this = σ.this := by
      rintro _ _ rfl _; rfl
    exact hthis (renameCtx_decode f Γ) (renameEnv f ρ).toOrdinary
  · funext u v'
    let vOrig : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u :=
      Clafer.Constraints.Environment.rename.back f.decode
        (Γ.map BendConstraintTyping.Local.decode) u v'
    have hvOrig : vOrig.rename f.decode = v' :=
      cVar_rename_back_rename f.decode (Γ.map BendConstraintTyping.Local.decode) u v'
    let vBend : BendConstraintTyping.Var Γ (encodeVertex u) :=
      BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl
        (BendConstraintTyping.Var.encodeAux vOrig)
    have hvBend_dec : vBend.decode ≍ vOrig :=
      (BendConstraintTyping.Var.decode_castVar_heq _ _ _).trans
        (BendConstraintTyping.Var.decode_encodeAux_heq vOrig)
    have hren_dec : (renameVar f vBend).decode ≍ v' := by
      refine (renameVar_decode_heq f vBend).trans ?_
      rw [← hvOrig]
      have hcongr : ∀ {u₁ u₂ : s.decode.Vertex} (hu : u₁ = u₂)
          {w₁ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₁}
          {w₂ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₂},
          w₁ ≍ w₂ → w₁.rename f.decode ≍ w₂.rename f.decode := by
        rintro _ _ rfl _ _ hw
        cases eq_of_heq hw
        exact HEq.rfl
      exact hcongr (decodeVertex_encodeVertex u) hvBend_dec
    have hlookup_cast : ∀ {Γ₁ Γ₂ : List (Clafer.Constraints.Local s.decode)} (hΓ : Γ₁ = Γ₂)
        {u₁ u₂ : s.decode.Vertex} (hu : u₁ = u₂)
        (σ : Clafer.Constraints.Environment s.decode U Γ₁)
        (w₁ : Clafer.Constraints.Var Γ₁ u₁) (w₂ : Clafer.Constraints.Var Γ₂ u₂),
        w₁ ≍ w₂ → (castCEnv hΓ σ).lookup w₂ = σ.lookup w₁ := by
      rintro _ _ rfl _ _ rfl _ _ _ hw
      cases eq_of_heq hw
      rfl
    have h1 : (castCEnv (renameCtx_decode f Γ) (renameEnv f ρ).toOrdinary).lookup v' =
        (renameEnv f ρ).toOrdinary.lookup (renameVar f vBend).decode :=
      hlookup_cast (renameCtx_decode f Γ) (decodeVertex_encodeVertex u)
        (renameEnv f ρ).toOrdinary (renameVar f vBend).decode v' hren_dec
    rw [h1, BendEnvironment.toOrdinary_lookup_decode, (env_rename_lookup_exact f ρ vBend).1]
    have h2 : ρ.lookup vBend = ρ.toOrdinary.lookup vOrig := by
      rw [← BendEnvironment.toOrdinary_lookup_decode ρ vBend]
      have hcongr : ∀ {u₁ u₂ : s.decode.Vertex} (hu : u₁ = u₂)
          {w₁ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₁}
          {w₂ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₂},
          w₁ ≍ w₂ → ρ.toOrdinary.lookup w₁ = ρ.toOrdinary.lookup w₂ := by
        rintro _ _ rfl _ _ hw
        cases eq_of_heq hw
        rfl
      exact hcongr (decodeVertex_encodeVertex u) hvBend_dec
    exact h2

private theorem denote_of_heq {s : Clafer.Constraints.Support} {U : Type u}
    {Γ₁ Γ₂ : List (Clafer.Constraints.Local s)} (hΓ : Γ₁ = Γ₂) {t : Clafer.Constraints.Ty s}
    (m : Clafer.Constraints.IntegerBinding.{u,w} s U)
    (e₁ : Clafer.Constraints.Expr s Γ₁ t) (e₂ : Clafer.Constraints.Expr s Γ₂ t)
    (ρ₁ : Clafer.Constraints.Environment s U Γ₁) (ρ₂ : Clafer.Constraints.Environment s U Γ₂)
    (he : e₁ ≍ e₂) (hρ : ρ₁ ≍ ρ₂) :
    e₁.denote m ρ₁ = e₂.denote m ρ₂ := by
  subst hΓ
  cases eq_of_heq he
  cases eq_of_heq hρ
  rfl

-- [proof->req~clafer-constraint-denotation~1]
-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact lexical alpha-renaming invariance on both Bend relational denotation
and canonical `Clafer.Constraints.Expr.denote`, covering all constructors
including nested shadowing. -/
theorem denote_rename_exact {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ)
    (out : BendOutcome U t) :
    (Nonempty (BendDenotes m (renameEnv f ρ) (renameExpr f e) out) ↔
      Nonempty (BendDenotes m ρ e out)) ∧
    (e.decode.rename f.decode).denote m.toOrdinary (ρ.toOrdinary.rename f.decode) =
      e.decode.denote m.toOrdinary ρ.toOrdinary := by
  have hcanon := Clafer.Constraints.Expr.denote_rename f.decode e.decode m.toOrdinary ρ.toOrdinary
  refine ⟨?_, hcanon⟩
  rw [bendDenotes_exact, bendDenotes_exact]
  have hbridge := denote_of_heq (renameCtx_decode f Γ) m.toOrdinary
    (renameExpr f e).decode (e.decode.rename f.decode)
    (renameEnv f ρ).toOrdinary (ρ.toOrdinary.rename f.decode)
    (renameExpr_decode_heq f e) (renameEnv_toOrdinary_heq f ρ)
  rw [hbridge, hcanon]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem holds_rename_exact {s : BendConstraintSupport.Support} {U : Type u}
    (f : Renamer) {Γ : List (BendConstraintTyping.Local s)}
    (e : BendConstraintTyping.Expr s Γ .boolean)
    (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ) :
    BendHolds m (renameEnv f ρ) (renameExpr f e) ↔ BendHolds m ρ e :=
  (denote_rename_exact f e m ρ (.boolean (some true))).1

end BendRenaming

/-! ## Section 5: Support-Footprint Congruence (`BendSupportCongr`) -/

namespace BendSupportCongr

-- [impl->req~clafer-constraint-semantic-laws~1]
/-- Agreement of two Bend integer bindings on their primitive realization and
only the vertex extents and map relations actually observed by `e`. -/
structure SupportAgree {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    (m n : BendIntegerBinding.{u,w} s U) : Prop where
  realization : m.realization = n.realization
  extents : ∀ v : s.Vertex, BendFootprint.observesExtent v e = true →
    (m.model.vertex v).extent = (n.model.vertex v).extent
  relations : ∀ edge : s.Edge, BendFootprint.observesMap edge e = true →
    BendCollection.edgeRelation m edge = BendCollection.edgeRelation n edge

theorem SupportAgree.ofBendDenoteCongr {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    {m n : BendIntegerBinding.{u,w} s U} (h : BendDenoteCongr m n) :
    SupportAgree e m n where
  realization := h.realization
  extents v _ := h.extents v
  relations edge _ := h.relations edge

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact equivalence between Bend's `SupportAgree` and the hypotheses of
canonical `Clafer.Constraints.Expr.denote_support_congr`. -/
theorem supportAgree_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    (m n : BendIntegerBinding.{u,w} s U) :
    SupportAgree e m n ↔
      (m.toOrdinary.realization = n.toOrdinary.realization ∧
       (∀ u ∈ e.decode.extents, m.toOrdinary.model.obj u = n.toOrdinary.model.obj u) ∧
       (∀ f ∈ e.decode.maps,
         ambientRelation (m.toOrdinary.model.map (s.decode.arrow f)) =
           ambientRelation (n.toOrdinary.model.map (s.decode.arrow f)))) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact BendDenoteCongr.toOrdinary_realization_congr h.realization m.realization_valid n.realization_valid
    · intro u hu
      have hobs : BendFootprint.observesExtent (encodeVertex u) e = true :=
        (BendFootprint.observesExtent_exact (encodeVertex u) e).mpr
          (by rwa [decodeVertex_encodeVertex])
      change (m.model.decodePrefunctor m.model_valid m.admitted).obj u =
        (n.model.decodePrefunctor n.model_valid n.admitted).obj u
      rw [m.model.decodePrefunctor_obj m.model_valid m.admitted u,
        n.model.decodePrefunctor_obj n.model_valid n.admitted u]
      exact h.extents (encodeVertex u) hobs
    · intro f hf
      have hobs : BendFootprint.observesMap (encodeEdge f) e = true :=
        (BendFootprint.observesMap_exact (encodeEdge f) e).mpr
          (by rwa [decodeEdge_encodeEdge])
      have hm := BendCollection.edgeRelation_exact m (encodeEdge f)
      have hn := BendCollection.edgeRelation_exact n (encodeEdge f)
      have heq := hm.symm.trans ((h.relations (encodeEdge f) hobs).trans hn)
      have hcast : ∀ {f₁ f₂ : s.decode.Edge}, f₁ = f₂ →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₁)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₁)) →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₂)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₂)) := by
        rintro _ _ rfl h'; exact h'
      exact hcast (decodeEdge_encodeEdge f) heq
  · rintro ⟨hR, hV, hE⟩
    refine ⟨?_, ?_, ?_⟩
    · have hm := FormalCD.BendInteger.Code.native_roundtrip m.realization m.realization_valid
      have hn := FormalCD.BendInteger.Code.native_roundtrip n.realization n.realization_valid
      exact hm.symm.trans ((congrArg FormalCD.BendInteger.Code.fromOrdinary hR).trans hn)
    · intro v hv
      have hmem : decodeVertex v ∈ e.decode.extents :=
        (BendFootprint.observesExtent_exact v e).mp hv
      rw [← m.model.decodePrefunctor_obj_decode m.model_valid m.admitted v,
        ← n.model.decodePrefunctor_obj_decode n.model_valid n.admitted v]
      exact hV (decodeVertex v) hmem
    · intro edge hedge
      have hmem : decodeEdge edge ∈ e.decode.maps :=
        (BendFootprint.observesMap_exact edge e).mp hedge
      rw [BendCollection.edgeRelation_exact m edge, BendCollection.edgeRelation_exact n edge]
      exact hE (decodeEdge edge) hmem

-- [proof->req~clafer-constraint-denotation~1]
-- [proof->req~clafer-constraint-environments~1]
-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Changes to unobserved support extents or maps leave both Bend relational
denotation and canonical `Expr.denote` unchanged. -/
theorem denote_support_congr_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    {m n : BendIntegerBinding.{u,w} s U} (h : SupportAgree e m n)
    (ρ : BendEnvironment s U Γ) (out : BendOutcome U t) :
    (Nonempty (BendDenotes m ρ e out) ↔ Nonempty (BendDenotes n ρ e out)) ∧
    e.decode.denote m.toOrdinary ρ.toOrdinary = e.decode.denote n.toOrdinary ρ.toOrdinary := by
  obtain ⟨hR, hV, hE⟩ := (supportAgree_exact e m n).mp h
  have hcanon := Clafer.Constraints.Expr.denote_support_congr e.decode
    m.toOrdinary n.toOrdinary hR hV hE ρ.toOrdinary
  refine ⟨?_, hcanon⟩
  rw [bendDenotes_exact, bendDenotes_exact, hcanon]

end BendSupportCongr

/-! ## Section 6: External-Binder Closure, Constraint Satisfaction, and Derived Predicate Meanings -/

namespace BendDomainsClose

-- [impl->req~clafer-constraint-predicates~1]
/-- Universally close external lexical binders in their lexical order via
`Domains.rec` (no equation-compiler recursion). Outer domains are evaluated
before their binder enters scope, never fabricated from mere existence. -/
def close {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)}
    (domains : BendConstraintTyping.Domains s Γ)
    (body : BendConstraintTyping.Expr s Γ .boolean) :
    BendConstraintTyping.Expr s [] .boolean :=
  @BendConstraintTyping.Domains.rec s
    (fun Γ _ => BendConstraintTyping.Expr s Γ .boolean →
      BendConstraintTyping.Expr s [] .boolean)
    (fun body => body)
    (fun b _ fresh dom ih body => ih (.all b fresh dom body))
    Γ domains body

@[simp] theorem close_nil {s : BendConstraintSupport.Support}
    (body : BendConstraintTyping.Expr s [] .boolean) :
    close .nil body = body := rfl

@[simp] theorem close_cons {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)}
    (b : BendConstraintTyping.Local s) (outer : BendConstraintTyping.Domains s Γ)
    (fresh : BendConstraintTyping.freshIn b.id Γ = true)
    (dom : BendConstraintTyping.Expr s Γ (.collection (.objects b.element)))
    (body : BendConstraintTyping.Expr s (b :: Γ) .boolean) :
    close (.cons b outer fresh dom) body = close outer (.all b fresh dom body) := rfl

-- [proof->req~clafer-constraint-predicates~1]
/-- Exact syntactic correspondence between Bend's `Domains.rec` closure and
canonical `Clafer.Constraints.Domains.close`. -/
theorem domainsClose_exact {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)}
    (domains : BendConstraintTyping.Domains s Γ)
    (body : BendConstraintTyping.Expr s Γ .boolean) :
    (close domains body).decode = domains.decode.close body.decode := by
  induction domains with
  | nil => rfl
  | cons b outer fresh dom ih =>
    exact ih (.all b fresh dom body)

end BendDomainsClose

-- [impl->req~clafer-constraint-predicates~1]
/-- Satisfaction of a resolved Bend constraint with explicit external-binder
domains on a `BendIntegerBinding`: the closed body holds at every object of the
support's context class. Empty context classes impose no body obligation, and
undefined operations never hold. -/
def BendConstraintHolds (q : BendConstraintTyping.Constraint)
    (domains : BendConstraintTyping.Domains q.support q.locals)
    {U : Type u} (m : BendIntegerBinding.{u,w} q.support U) : Prop :=
  ∀ x : (m.model.vertex q.support.context).Carrier,
    BendHolds m (.closed ((m.model.vertex q.support.context).embed x))
      (BendDomainsClose.close domains q.body)

theorem bendConstraintHolds_iff_contains (q : BendConstraintTyping.Constraint)
    (domains : BendConstraintTyping.Domains q.support q.locals)
    {U : Type u} (m : BendIntegerBinding.{u,w} q.support U) :
    BendConstraintHolds q domains m ↔
      ∀ x : U, Nonempty ((m.model.vertex q.support.context).Contains x) →
        BendHolds m (.closed x) (BendDomainsClose.close domains q.body) := by
  constructor
  · rintro h x ⟨⟨c, rfl⟩⟩
    exact h c
  · intro h c
    exact h ((m.model.vertex q.support.context).embed c) ⟨⟨c, rfl⟩⟩

-- [proof->req~clafer-constraint-predicates~1]
/-- Exact correspondence between Bend constraint satisfaction and canonical
`Clafer.Constraints.Constraint.Holds`. -/
theorem constraintHolds_exact (q : BendConstraintTyping.Constraint)
    (domains : BendConstraintTyping.Domains q.support q.locals)
    {U : Type u} (m : BendIntegerBinding.{u,w} q.support U) :
    BendConstraintHolds q domains m ↔
      q.decode.Holds domains.decode m.toOrdinary := by
  have hctx : (m.toOrdinary.model.obj q.support.decode.context : Set U) =
      (m.model.vertex q.support.context).extent :=
    m.model.decodePrefunctor_obj_decode m.model_valid m.admitted q.support.context
  rw [bendConstraintHolds_iff_contains]
  constructor
  · intro h x hx
    have hmem : x ∈ (m.model.vertex q.support.context).extent := hctx ▸ hx
    obtain ⟨hc⟩ := (BendAmbientGraph.Vertex.contains_exact _ x).mpr hmem
    have hholds := (bendHolds_exact m (.closed x) (BendDomainsClose.close domains q.body)).mp
      (h x ⟨hc⟩)
    rw [BendDomainsClose.domainsClose_exact domains q.body,
      BendEnvironment.toOrdinary_closed] at hholds
    exact hholds
  · intro h x hx
    have hmem : Set.Mem (m.toOrdinary.model.obj q.support.decode.context) x :=
      hctx.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ x).mp hx
    have hord := h x hmem
    rw [bendHolds_exact, BendDomainsClose.domainsClose_exact domains q.body,
      BendEnvironment.toOrdinary_closed]
    exact hord

-- [proof->req~clafer-constraint-predicates~1]
/-- `BendConstraintHolds` on `BendIntegerBinding.ofOrdinary b` agrees directly
with canonical `Constraint.Holds` on `b`. -/
theorem constraintHolds_ofOrdinary (q : BendConstraintTyping.Constraint)
    (domains : BendConstraintTyping.Domains q.support q.locals)
    {U : Type u} (b : Clafer.Constraints.IntegerBinding.{u,w} q.support.decode U) :
    BendConstraintHolds q domains (BendIntegerBinding.ofOrdinary b) ↔
      q.decode.Holds domains.decode b := by
  rw [constraintHolds_exact]
  have hobj : (BendIntegerBinding.ofOrdinary b).toOrdinary.model.obj q.support.decode.context =
      b.model.obj q.support.decode.context :=
    BendIntegerBinding.ofOrdinary_toOrdinary_obj b q.support.decode.context
  constructor
  · intro h x hx
    have h1 := h x (hobj.symm ▸ hx)
    have h2 := (bendDenotes_ofOrdinary b (.closed x) (BendDomainsClose.close domains q.body)
      (.boolean (some true))).mp ((bendDenotes_exact _ _ _ _).mpr
        (by rw [BendDomainsClose.domainsClose_exact, BendEnvironment.toOrdinary_closed]; exact h1))
    rw [BendDomainsClose.domainsClose_exact, BendEnvironment.toOrdinary_closed] at h2
    exact h2
  · intro h x hx
    have h1 := h x (hobj ▸ hx)
    have h2 := (bendDenotes_exact (BendIntegerBinding.ofOrdinary b) (.closed x)
      (BendDomainsClose.close domains q.body) (.boolean (some true))).mp
      ((bendDenotes_ofOrdinary b (.closed x) (BendDomainsClose.close domains q.body)
        (.boolean (some true))).mpr
        (by rw [BendDomainsClose.domainsClose_exact, BendEnvironment.toOrdinary_closed]; exact h1))
    rw [BendDomainsClose.domainsClose_exact, BendEnvironment.toOrdinary_closed] at h2
    exact h2

namespace BendPredicateMeaning

-- [impl->req~clafer-constraint-predicates~1]
/-- Concrete source-constraint predicate evidence on a full support binding
`diagram : Code (sigArity qs q) (rawGraph.{u,w} U)` for a fixed integer
realization `R`. Requires exact realization agreement, full model admissibility,
link coherence across repeated maps, and source truth. -/
structure PrimitiveEvidence {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (q : ι)
    (diagram : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)) where
  binding : BendIntegerBinding.{u,w} (qs q).support U
  realization_eq : binding.realization = R
  code_eq : binding.model.toCode = diagram
  coherent : BendCoherent binding
  holds : BendConstraintHolds (qs q) (domains q) binding

namespace Witness

-- [impl->req~clafer-constraint-predicates~1]
/-- Witness-style predicate evidence wrapped in full-binding `BendMorphism.Code.Same`
(Bend's `Graph.Same`), mirroring `DPGraph.BendPredicateInterpretation.Evidence`. -/
structure Evidence {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (q : ι)
    (binding : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)) where
  diagram : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
    (BendAmbientGraph.rawGraph.{u,w} U)
  primitive : PrimitiveEvidence qs domains R q diagram
  equal : diagram.Same binding

namespace Evidence

variable {ι : Type} {qs : ι → BendConstraintTyping.Constraint}
variable {domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals}
variable {U : Type u} {R : FormalCD.BendInteger.Code U} {q : ι}

-- [impl->req~clafer-constraint-predicates~1]
def introduce (m : BendIntegerBinding.{u,w} (qs q).support U)
    (hR : m.realization = R) (hc : BendCoherent m)
    (hh : BendConstraintHolds (qs q) (domains q) m) :
    Evidence qs domains R q m.model.toCode :=
  ⟨m.model.toCode, ⟨m, hR, rfl, hc, hh⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

-- [proof->req~clafer-constraint-predicates~1]
def transport {a b : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)}
    (eq : a.Same b) (e : Evidence qs domains R q a) :
    Evidence qs domains R q b :=
  ⟨e.diagram, e.primitive,
   ⟨fun x => (e.equal.1 x).trans (eq.1 x), fun edge => (e.equal.2 edge).trans (eq.2 edge)⟩⟩

theorem code_same {b : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)}
    (e : Evidence qs domains R q b) :
    e.primitive.binding.model.toCode.Same b := by
  rw [e.primitive.code_eq]
  exact e.equal

-- [proof->req~clafer-constraint-predicates~1]
/-- Predicate evidence enforces full incidence validity and admission on every
vertex (including isolated vertices) and every arrow of `b`. -/
theorem admits {b : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)}
    (e : Evidence qs domains R q b) :
    b.Valid ∧ BendAmbientGraph.Admission b := by
  have heq := (BendMorphism.Code.same_iff_eq _ _).mp e.code_same
  rw [← heq]
  exact ⟨e.primitive.binding.model_valid, e.primitive.binding.admitted⟩

end Evidence

end Witness

abbrev Evidence := @Witness.Evidence

-- [proof->req~clafer-constraint-predicates~1]
/-- Derived source-constraint predicate meaning respects full-binding
pointwise equality `Code.Same` (`Graph.Same`) in both directions. -/
theorem predicate_respects_exact {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (q : ι)
    {a b : BendMorphism.Code (BendConstraintTyping.sigArity qs q)
      (BendAmbientGraph.rawGraph.{u,w} U)}
    (eq : a.Same b) :
    Nonempty (Witness.Evidence qs domains R q a) ↔
      Nonempty (Witness.Evidence qs domains R q b) :=
  ⟨fun h => h.map (Witness.Evidence.transport eq),
   fun h => h.map (Witness.Evidence.transport ⟨fun x => (eq.1 x).symm, fun e => (eq.2 e).symm⟩)⟩

-- [impl->req~clafer-constraint-predicates~1]
/-- Bend DPGraph interpretation of a family of resolved constraints `qs` with
explicit external domains `domains` and fixed integer realization `R`. -/
def interpretation {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) :
    DPGraph.Interpretation
      (BendMorphism.signatureOf (BendConstraintTyping.sigArity qs))
      (BendAmbientGraph.rawGraph.{u,w} U).carrier where
  meaning q := {d | Nonempty (Witness.Evidence qs domains R q
    (BendMorphism.Map.fromPrefunctor
      (G := BendConstraintTyping.sigArity qs q)
      (H := BendAmbientGraph.rawGraph.{u,w} U) d).code)}

private theorem binding_eq_of_code_eq {G : BendMorphism.Graph.{0,0}} {U : Type u}
    (b₁ b₂ : BendAmbientGraph.Binding.{u,w,0,0} G U) (h : b₁.map.code = b₂.map.code) :
    b₁ = b₂ := by
  cases b₁ with
  | mk m₁ a₁ =>
    cases b₂ with
    | mk m₂ a₂ =>
      cases m₁
      cases m₂
      dsimp at h
      subst h
      rfl

-- [proof->req~clafer-constraint-predicates~1]
/-- Exact bidirectional correspondence between Bend's `Witness.Evidence` on any
admitted full arity binding `b` and canonical `Clafer.Constraints.predicateInterpretation`.
Invalid support diagrams, incoherent repeated maps, wrong integer realizations,
undefined operations, and defined false bodies are rejected on both sides. -/
theorem predicate_meaning_exact {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (hR : R.Valid) (q : ι)
    (b : BendAmbientGraph.Binding.{u,w,0,0} (BendConstraintTyping.sigArity qs q) U) :
    Nonempty (Witness.Evidence qs domains R q b.map.code) ↔
      ((qs q).support.fromDecodeGraph).comp b.decode ∈
        (Clafer.Constraints.predicateInterpretation
          (fun k => (qs k).decode) (fun k => (domains k).decode)
          (R.toOrdinary hR)).meaning q := by
  constructor
  · rintro ⟨e⟩
    let m := e.primitive.binding
    have hcode : m.model.toCode = b.map.code :=
      (BendMorphism.Code.same_iff_eq _ _).mp e.code_same
    have hbind : m.model.toBinding m.model_valid m.admitted = b :=
      binding_eq_of_code_eq _ _ hcode
    have hmod : m.toOrdinary.model = ((qs q).support.fromDecodeGraph).comp b.decode := by
      change ((qs q).support.fromDecodeGraph).comp (m.model.toBinding m.model_valid m.admitted).decode = _
      rw [hbind]
    have hreal : m.toOrdinary.realization = R.toOrdinary hR :=
      BendDenoteCongr.toOrdinary_realization_congr e.primitive.realization_eq m.realization_valid hR
    have hcoh : m.toOrdinary.Coherent :=
      (coherent_exact m).mp ⟨e.primitive.coherent⟩
    have hholds : (qs q).decode.Holds (domains q).decode m.toOrdinary :=
      (constraintHolds_exact (qs q) (domains q) m).mp e.primitive.holds
    exact ⟨m.toOrdinary, hreal, hmod, hcoh, hholds⟩
  · rintro ⟨n, hnR, hnm, hnC, hnH⟩
    let c : BendModelCode.{u,w} (qs q).support U := BendModelCode.ofCode b.map.code
    have hc_code : c.toCode = b.map.code := BendModelCode.toCode_ofCode b.map.code
    have hc_valid : c.toCode.Valid := hc_code.symm ▸ b.map.valid
    have hc_adm : BendAmbientGraph.Admission c.toCode := hc_code.symm ▸ b.admitted
    have hc_bind : c.toBinding hc_valid hc_adm = b :=
      binding_eq_of_code_eq _ _ hc_code
    have hc_dec : c.decodePrefunctor hc_valid hc_adm = n.model := by
      change ((qs q).support.fromDecodeGraph).comp (c.toBinding hc_valid hc_adm).decode = n.model
      rw [hc_bind, ← hnm]
    have hcond := (BendIntegerBinding.conditions_exact R hR c hc_valid hc_adm).mpr
      ⟨by rw [hc_dec]; exact n.same_id,
       by rw [hc_dec]; exact n.inclusion,
       by rw [hc_dec, ← hnR]; exact n.integer_domain⟩
    obtain ⟨⟨hsame⟩, ⟨hinc⟩, ⟨hint⟩⟩ := hcond
    let m : BendIntegerBinding.{u,w} (qs q).support U :=
      ⟨R, hR, c, hc_valid, hc_adm, hsame, hinc, hint⟩
    have hm_ord : m.toOrdinary = n :=
      Clafer.Constraints.IntegerBinding.ext hnR.symm hc_dec
    have hm_coh : BendCoherent m :=
      Classical.choice ((coherent_exact m).mpr (hm_ord.symm ▸ hnC))
    have hm_holds : BendConstraintHolds (qs q) (domains q) m :=
      (constraintHolds_exact (qs q) (domains q) m).mpr (hm_ord.symm ▸ hnH)
    have hev : Witness.Evidence qs domains R q m.model.toCode :=
      Witness.Evidence.introduce m rfl hm_coh hm_holds
    have hsame_code : m.model.toCode.Same b.map.code :=
      (BendMorphism.Code.same_iff_eq _ _).mpr hc_code
    exact ⟨Witness.Evidence.transport hsame_code hev⟩

-- [proof->req~clafer-constraint-predicates~1]
/-- Interpretation-level membership correspondence for admitted bindings. -/
theorem interpretation_exact {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (hR : R.Valid) (q : ι)
    (b : BendAmbientGraph.Binding.{u,w,0,0} (BendConstraintTyping.sigArity qs q) U) :
    b.map.toPrefunctor ∈ (interpretation qs domains R).meaning q ↔
      ((qs q).support.fromDecodeGraph).comp b.decode ∈
        (Clafer.Constraints.predicateInterpretation
          (fun k => (qs k).decode) (fun k => (domains k).decode)
          (R.toOrdinary hR)).meaning q := by
  change Nonempty (Witness.Evidence qs domains R q
    (BendMorphism.Map.fromPrefunctor b.map.toPrefunctor).code) ↔ _
  rw [BendMorphism.Map.from_to]
  exact predicate_meaning_exact qs domains R hR q b

-- [proof->req~clafer-constraint-predicates~1]
/-- On any coherent `BendIntegerBinding` with the fixed realization `R`,
derived predicate membership is equivalent to independent source truth on both
the Bend and canonical sides, matching `Clafer.Constraints.predicate_meaning_iff`. -/
theorem predicate_meaning_iff_exact {ι : Type} (qs : ι → BendConstraintTyping.Constraint)
    (domains : ∀ q, BendConstraintTyping.Domains (qs q).support (qs q).locals)
    {U : Type u} (R : FormalCD.BendInteger.Code U) (hR : R.Valid) (q : ι)
    (m : BendIntegerBinding.{u,w} (qs q).support U)
    (hr : m.realization = R) (hc : BendCoherent m) :
    (Nonempty (Witness.Evidence qs domains R q m.model.toCode) ↔
      BendConstraintHolds (qs q) (domains q) m) ∧
    (m.toOrdinary.model ∈
      (Clafer.Constraints.predicateInterpretation
        (fun k => (qs k).decode) (fun k => (domains k).decode)
        (R.toOrdinary hR)).meaning q ↔
      (qs q).decode.Holds (domains q).decode m.toOrdinary) := by
  have hrOrd : m.toOrdinary.realization = R.toOrdinary hR := by
    change m.realization.toOrdinary m.realization_valid = R.toOrdinary hR
    cases hr
    rfl
  have hcanon := Clafer.Constraints.predicate_meaning_iff
    (fun k => (qs k).decode) (fun k => (domains k).decode)
    (R.toOrdinary hR) q m.toOrdinary hrOrd ((coherent_exact m).mp ⟨hc⟩)
  refine ⟨?_, hcanon⟩
  have hbind := predicate_meaning_exact qs domains R hR q (m.model.toBinding m.model_valid m.admitted)
  exact hbind.trans (hcanon.trans (constraintHolds_exact (qs q) (domains q) m).symm)

-- [proof->req~clafer-constraint-predicates~1]
/-- Closed-body specialization on both Bend and canonical semantics, matching
`Clafer.Constraints.closed_constraint_iff`. -/
theorem closed_constraint_exact (s : BendConstraintSupport.Support) {U : Type u}
    (body : BendConstraintTyping.Expr s [] .boolean)
    (m : BendIntegerBinding.{u,w} s U) :
    (BendConstraintHolds ⟨s, [], body⟩ .nil m ↔
      ∀ x : (m.model.vertex s.context).Carrier,
        BendHolds m (.closed ((m.model.vertex s.context).embed x)) body) ∧
    (BendConstraintHolds ⟨s, [], body⟩ .nil m ↔
      (Clafer.Constraints.Constraint.mk s.decode [] body.decode).Holds .nil m.toOrdinary) ∧
    ((Clafer.Constraints.Constraint.mk s.decode [] body.decode).Holds .nil m.toOrdinary ↔
      ∀ x, Set.Mem (m.toOrdinary.model.obj s.decode.context) x →
        body.decode.Holds m.toOrdinary (.closed x)) :=
  ⟨Iff.rfl,
   constraintHolds_exact ⟨s, [], body⟩ .nil m,
   Clafer.Constraints.closed_constraint_iff s.decode body.decode m.toOrdinary⟩

end BendPredicateMeaning

/-! ## Section 7: Repeated-Map Denotation Fixture (`BendRepeatedDenotation`) -/

namespace BendRepeatedDenotation

abbrev serverHeadRef : BendConstraintSupport.MapRef Fragment.support.classCount :=
  Fragment.support.mapRef Fragment.eServerHead

-- [impl->req~clafer-constraint-environments~1]
/-- Bend support retaining all six Appendix 6 classes with two distinct map
occurrences of the same resolved `server` head map. -/
def duplicated_support : BendConstraintSupport.Support where
  classes := Fragment.support.classes
  maps := [serverHeadRef, serverHeadRef]
  context := Fragment.vDisplay

abbrev e0 : duplicated_support.Edge := .zero
abbrev e1 : duplicated_support.Edge := .next .zero

-- [proof->req~clafer-constraint-environments~1]
theorem duplicated_support_decode :
    duplicated_support.decode = Clafer.Constraints.RepeatedDenotation.duplicatedSupport := by
  have henc : BendConstraintSupport.Support.encode
      Clafer.Constraints.RepeatedDenotation.duplicatedSupport = duplicated_support := by
    apply BendConstraintSupport.Support.ext' (by decide)
    · rfl
    · rfl
  rw [← henc, BendConstraintSupport.Support.decode_encode]

-- [proof->req~clafer-constraint-environments~1]
/-- Edges `e0` and `e1` are distinct support occurrences in both Bend and
canonical `RepeatedDenotation`. -/
theorem distinct_occurrences :
    e0 ≠ e1 ∧
    (0 : Clafer.Constraints.RepeatedDenotation.duplicatedSupport.Edge) ≠ 1 :=
  ⟨(fun h => nomatch h), Clafer.Constraints.RepeatedDenotation.distinct_occurrences⟩

-- [proof->req~clafer-constraint-environments~1]
/-- Both edges carry the exact same resolved map reference (owner, kind,
endpoints, and name). -/
theorem same_resolved_identity :
    duplicated_support.mapRef e0 = duplicated_support.mapRef e1 ∧
    Clafer.Constraints.RepeatedDenotation.duplicatedSupport.mapRef 0 =
      Clafer.Constraints.RepeatedDenotation.duplicatedSupport.mapRef 1 :=
  ⟨rfl, Clafer.Constraints.RepeatedDenotation.same_resolved_identity⟩

abbrev baseModel :
    BendIntegerBinding.{0,0} Fragment.support IntegerExamples.U :=
  (BendVersionModel.ofOrdinary (IntegerExamples.model 2 3)).toBendIntegerBinding

-- [impl->req~clafer-constraint-environments~1]
/-- Bend integer binding over `duplicated_support` assigning the exact same
`server` head arrow presentation to both occurrences `e0` and `e1`. -/
def model : BendIntegerBinding.{0,0} duplicated_support IntegerExamples.U where
  realization := baseModel.realization
  realization_valid := baseModel.realization_valid
  model :=
    { vertices := baseModel.model.vertices
      edges := .cons (baseModel.model.edge Fragment.eServerHead)
        (.cons (baseModel.model.edge Fragment.eServerHead) .nil) }
  model_valid := by
    constructor
    · intro e
      cases e with
      | zero => exact baseModel.model_valid.1 Fragment.eServerHead
      | next j =>
        cases j with
        | zero => exact baseModel.model_valid.1 Fragment.eServerHead
        | next k => exact nomatch k
    · intro e
      cases e with
      | zero => exact baseModel.model_valid.2 Fragment.eServerHead
      | next j =>
        cases j with
        | zero => exact baseModel.model_valid.2 Fragment.eServerHead
        | next k => exact nomatch k
  admitted :=
    { vertices := baseModel.admitted.vertices
      arrows := fun e =>
        match e with
        | .zero => baseModel.admitted.arrows Fragment.eServerHead
        | .next .zero => baseModel.admitted.arrows Fragment.eServerHead }
  same_id := baseModel.same_id
  inclusion := fun e hk =>
    match e with
    | .zero => nomatch hk
    | .next .zero => nomatch hk
  integer_domain := baseModel.integer_domain

-- [proof->req~clafer-constraint-environments~1]
/-- Both repeated support edges carry equivalent original links and ambient
endpoints, matching `RepeatedDenotation.same_links`. -/
theorem same_links :
    Nonempty (BendLinkEquivalence (model.model.edge e0) (model.model.edge e1)) ∧
    Nonempty (Clafer.Constraints.LinkEquivalence
      (Clafer.Constraints.RepeatedDenotation.model.model.map
        (Clafer.Constraints.RepeatedDenotation.duplicatedSupport.arrow 0))
      (Clafer.Constraints.RepeatedDenotation.model.model.map
        (Clafer.Constraints.RepeatedDenotation.duplicatedSupport.arrow 1))) :=
  ⟨⟨BendLinkEquivalence.refl (model.model.edge e0) (model.admitted.arrows e0)⟩,
   Clafer.Constraints.RepeatedDenotation.same_links⟩

-- [proof->req~clafer-constraint-environments~1]
def model_coherent : BendCoherent model := fun e f _ _ =>
  match e, f with
  | .zero, .zero => BendLinkEquivalence.refl (model.model.edge e0) (model.admitted.arrows e0)
  | .zero, .next .zero => BendLinkEquivalence.refl (model.model.edge e0) (model.admitted.arrows e0)
  | .next .zero, .zero => BendLinkEquivalence.refl (model.model.edge e0) (model.admitted.arrows e0)
  | .next .zero, .next .zero => BendLinkEquivalence.refl (model.model.edge e0) (model.admitted.arrows e0)

abbrev envDisplay : BendEnvironment duplicated_support IntegerExamples.U [] :=
  .closed IntegerExamples.display.val

-- [proof->req~clafer-appendix-f-expressions~1]
/-- Distinct occurrences of the same resolved `server` head map denote the exact
same binary relation in both Bend and canonical `RepeatedDenotation`. -/
theorem repeated_meaning (R : Set (IntegerExamples.U × IntegerExamples.U)) :
    (Nonempty (BendDenotes model envDisplay (.map e0) (.collection R)) ↔
      Nonempty (BendDenotes model envDisplay (.map e1) (.collection R))) ∧
    (Clafer.Constraints.Expr.map 0 :
      Clafer.Constraints.Expr Clafer.Constraints.RepeatedDenotation.duplicatedSupport [] _).denote
        Clafer.Constraints.RepeatedDenotation.model (.closed IntegerExamples.display.val) =
      (Clafer.Constraints.Expr.map 1 :
        Clafer.Constraints.Expr Clafer.Constraints.RepeatedDenotation.duplicatedSupport [] _).denote
          Clafer.Constraints.RepeatedDenotation.model (.closed IntegerExamples.display.val) :=
  ⟨(repeated_map_denotation_exact model model_coherent envDisplay e0 e1 rfl rfl R).1,
   Clafer.Constraints.RepeatedDenotation.repeated_meaning⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Union of two distinct occurrences of the same resolved map is idempotent
without duplicating set elements or discarding original span links. -/
theorem repeated_union (R : Set (IntegerExamples.U × IntegerExamples.U)) :
    (Nonempty (BendDenotes model envDisplay (.setOp .union (.map e0) (.map e1)) (.collection R)) ↔
      Nonempty (BendDenotes model envDisplay (.map e0) (.collection R))) ∧
    (Clafer.Constraints.Expr.setOp .union
      (Clafer.Constraints.Expr.map 0 :
        Clafer.Constraints.Expr Clafer.Constraints.RepeatedDenotation.duplicatedSupport []
          (.collection (.relation 0 4)))
      (Clafer.Constraints.Expr.map 1 :
        Clafer.Constraints.Expr Clafer.Constraints.RepeatedDenotation.duplicatedSupport []
          (.collection (.relation 0 4)))).denote
        Clafer.Constraints.RepeatedDenotation.model (.closed IntegerExamples.display.val) =
      (Clafer.Constraints.Expr.map 0 :
        Clafer.Constraints.Expr Clafer.Constraints.RepeatedDenotation.duplicatedSupport [] _).denote
          Clafer.Constraints.RepeatedDenotation.model (.closed IntegerExamples.display.val) := by
  refine ⟨?_, Clafer.Constraints.RepeatedDenotation.repeated_union⟩
  rw [bendDenotes_exact, bendDenotes_exact]
  have h01 := (linkEquiv_reduction_exact model (model_coherent e0 e1 rfl rfl)).2
  change Option.some (collectionOp .union
      (ambientRelation (model.toOrdinary.model.map
        (duplicated_support.decode.arrow (decodeEdge e0))))
      (ambientRelation (model.toOrdinary.model.map
        (duplicated_support.decode.arrow (decodeEdge e1))))) =
      Option.some R ↔
    Option.some (ambientRelation (model.toOrdinary.model.map
      (duplicated_support.decode.arrow (decodeEdge e0)))) = Option.some R
  rw [← h01, collectionOp, Set.union_self]

end BendRepeatedDenotation

end Clafer.BendConstraintPredicates
