module

public import Clafer.Compile.ConstraintMeaning
public import Clafer.BendCompileRealization
public import Clafer.BendConstraintPredicates

/-!
# Resolved constraint meaning through Compile and gluing correspondence for Bend

SoSyM §6.2.2–§6.2.5, B.4 Definition 10, B.5, Appendix 4 (D.4) and Appendices 5–6,
mirroring `bend/Clafer/compile_constraint_meaning/`.

Proves mathematical correspondence between Bend's compiled constraint-meaning
layer and canonical `Clafer.Compile.ConstraintMeaning` for any valid Bend
direct-subtype enumeration `enums : BendCompileRealization.SubtypeEnums i`:
- `BendAdmissible` (using `DPGraph.BendInclusion.Inclusion` on `Arrow.ofSpan`
  and `DPGraph.BendAmbientGraph.Vertex.SameExtent` against
  `(FormalCD.BendInteger.Code.fromOrdinary R).domain`) with exact iff
  `bendAdmissible_iff` against `Compile.ConstraintMeaning.Admissible`,
- support identity, inclusion and link-equivalence bridges (`vertex_same_id`,
  `mapOwner_same_id`, `boundArrow_same_id`, `vertex_integer`,
  `inclusion_of_identity`, `links_of_identity`),
- full-support model restriction `supportModel` and Bend integer binding
  `bendSupportModel` (`arity_binding`, `context_binding`, `support_coherent`,
  `bendSupportModel_coherent`, `bendSupportModel_holds_iff`),
- derived authored constraint interpretation `bendAuthored` routed through
  `BendConstraintPredicates.BendPredicateMeaning.Witness.Evidence` with exact
  equality `bendAuthored_eq` against `Compile.ConstraintMeaning.authored`,
- combined compiled interpretation `bendInterpretation` with exact equality
  `bendInterpretation_eq` against `Compile.ConstraintMeaning.interpretation`,
- formula-level and bank-level equivalences (`constraint_iff`,
  `admissible_of_local`, `glued_constraint_declared`, `glued_constraint_iff`,
  `compiled_model_iff`, `authored_iff`), and
- selected whole-model correspondence `whole_model` (plus `whole_model_bend`
  and `whole_model_canonical`) across any `enums : BendCompileRealization.SubtypeEnums i`.
-/

@[expose] public noncomputable section

universe w

namespace Clafer.BendCompileConstraintMeaning

open CategoryTheory MCS DPGraph DPGraph.Predicates
open DPGraph.BendAmbientGraph DPGraph.BendInclusion DPGraph.BendMorphism
open FormalCD FormalCD.BendInteger
open Clafer.Constraints
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendConstraintInteger Clafer.BendConstraintDenotation
open Clafer.BendConstraintPredicates
open Clafer.BendInheritedRealization Clafer.BendCompileRealization

section Helpers

def castSupportPrefunctor {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (d : s₁.graph ⥤q semanticGraph.{0, w} U) :
    s₂.graph ⥤q semanticGraph.{0, w} U := by
  subst hs
  exact d

def castIntegerBinding {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (b : Constraints.IntegerBinding.{0, w} s₁ U) :
    Constraints.IntegerBinding.{0, w} s₂ U := by
  subst hs
  exact b

def castDomainsWithSupport {s₁ s₂ : Constraints.Support} (hs : s₁ = s₂)
    (ls : List (Constraints.Local s₁)) (b : Constraints.Expr s₁ ls .boolean)
    (d : Constraints.Domains s₁ ls) :
    Constraints.Domains s₂
      (BendConstraintTyping.Constraint.castCConstraintSupport hs ls b).1 := by
  subst hs
  exact d

private theorem inclusion_of_ambientIso_iff {U : Type} {A B A' B' : Set U}
    (q : DPGraph.Span.{0, 0, w} A B) (r : DPGraph.Span.{0, 0, w} A' B')
    (hA : A = A') (hB : B = B')
    (hiso : DPGraph.Span.Iso (Arrow.ambient q) (Arrow.ambient r)) :
    Predicates.Inclusion q ↔ Predicates.Inclusion r :=
  ⟨BendIntegerBinding.inclusion_of_ambientIso r q hA.symm hB.symm hiso.symm,
   BendIntegerBinding.inclusion_of_ambientIso q r hA hB hiso⟩

private theorem ofSpan_inclusion_iff {U : Type} {A B : Set U}
    (q : DPGraph.Span.{0, 0, w} A B) :
    Nonempty (BendInclusion.Inclusion
        ((Arrow.ofSpan q).presentation (Arrow.ofSpan_valid q))
        (Arrow.ofSpan q).source.embed
        (Arrow.ofSpan q).target.embed) ↔
      Predicates.Inclusion q := by
  have h1 := BendInclusion.ambient_exact
    ((Arrow.ofSpan q).presentation (Arrow.ofSpan_valid q))
    ⟨(Arrow.ofSpan q).source.embed, (Arrow.ofSpan_valid q).source_valid⟩
    ⟨(Arrow.ofSpan q).target.embed, (Arrow.ofSpan_valid q).target_valid⟩
  have h2 := inclusion_of_ambientIso_iff
    ((Arrow.ofSpan q).decode (Arrow.ofSpan_valid q)) q
    (Vertex.ofSubset_extent A) (Vertex.ofSubset_extent B)
    (Arrow.ofSpanIso q)
  exact h1.trans h2

private theorem ofSubset_domain_sameExtent_iff {U : Type}
    (R : FormalCD.IntegerRealization U) (A : Set U) :
    Nonempty (Vertex.SameExtent (Vertex.ofSubset A)
        (FormalCD.BendInteger.Code.fromOrdinary R).domain) ↔
      A = R.domain := by
  rw [Vertex.sameExtent_exact, Vertex.ofSubset_extent,
    FormalCD.BendInteger.Code.domain_exact _ (FormalCD.BendInteger.Code.fromOrdinary_valid R),
    FormalCD.BendInteger.Code.ordinary_roundtrip]

private theorem castIntegerBinding_model {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (b : Constraints.IntegerBinding.{0, w} s₁ U) :
    (castIntegerBinding hs b).model = castSupportPrefunctor hs b.model := by
  subst hs
  rfl

private theorem castIntegerBinding_realization {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (b : Constraints.IntegerBinding.{0, w} s₁ U) :
    (castIntegerBinding hs b).realization = b.realization := by
  subst hs
  rfl

private theorem decode_context_cast {s₁ s₂ : Constraints.Support} (hs : s₁ = s₂) :
    s₁.context.cast (congrArg Constraints.Support.classCount hs) = s₂.context := by
  subst hs
  rfl

private theorem castIntegerBinding_symm_cancel {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (b : Constraints.IntegerBinding.{0, w} s₁ U) :
    castIntegerBinding hs.symm (castIntegerBinding hs b) = b := by
  subst hs
  rfl

private theorem castIntegerBinding_coherent_iff {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (b : Constraints.IntegerBinding.{0, w} s₁ U) :
    (castIntegerBinding hs b).Coherent ↔ b.Coherent := by
  subst hs
  exact Iff.rfl

private theorem castSupportPrefunctor_obj {s₁ s₂ : Constraints.Support} {U : Type}
    (hs : s₁ = s₂) (d : s₁.graph ⥤q semanticGraph.{0, w} U) (v : s₂.Vertex) :
    (castSupportPrefunctor hs d).obj v =
      d.obj (v.cast (congrArg Constraints.Support.classCount hs.symm)) := by
  subst hs
  rfl

private def linkEquiv_of_ambientIso {U : Type} {A B C D : Set U}
    {q : DPGraph.Span.{0, 0, w} A B} {r : DPGraph.Span.{0, 0, w} C D}
    (h : DPGraph.Span.Iso (Arrow.ambient q) (Arrow.ambient r)) :
    Constraints.LinkEquivalence q r where
  equiv := h.equiv
  source l := h.source_eq l
  target l := h.target_eq l

private def linkEquiv_trans {U : Type} {A B C D E F : Set U}
    {q : DPGraph.Span.{0, 0, w} A B} {r : DPGraph.Span.{0, 0, w} C D}
    {t : DPGraph.Span.{0, 0, w} E F}
    (e : Constraints.LinkEquivalence q r) (f : Constraints.LinkEquivalence r t) :
    Constraints.LinkEquivalence q t where
  equiv := e.equiv.trans f.equiv
  source l := (f.source (e.equiv l)).trans (e.source l)
  target l := (f.target (e.equiv l)).trans (e.target l)

private def linkEquiv_symm {U : Type} {A B C D : Set U}
    {q : DPGraph.Span.{0, 0, w} A B} {r : DPGraph.Span.{0, 0, w} C D}
    (e : Constraints.LinkEquivalence q r) :
    Constraints.LinkEquivalence r q where
  equiv := e.equiv.symm
  source l := (e.source (e.equiv.symm l)).symm.trans (by simp)
  target l := (e.target (e.equiv.symm l)).symm.trans (by simp)

private theorem ambientRelation_of_ambientIso {U : Type} {A B C D : Set U}
    {q : DPGraph.Span.{0, 0, w} A B} {r : DPGraph.Span.{0, 0, w} C D}
    (h : DPGraph.Span.Iso (Arrow.ambient q) (Arrow.ambient r)) :
    ambientRelation q = ambientRelation r := by
  ext p
  constructor
  · rintro ⟨l, hs, ht⟩
    exact ⟨h.equiv l, (h.source_eq l).trans hs, (h.target_eq l).trans ht⟩
  · rintro ⟨l, hs, ht⟩
    exact ⟨h.equiv.symm l, (h.symm.source_eq l).trans hs, (h.symm.target_eq l).trans ht⟩

/-- Predicate-meaning membership depends only on vertex extents and span
isomorphisms (preserving original links and endpoints), never on raw link
carrier presentations. -/
private theorem predicate_meaning_iso_iff {ι : Type}
    (qs : ι → Constraints.Constraint)
    (domains : ∀ q, Constraints.Domains (qs q).support (qs q).locals)
    {U : Type} (R : FormalCD.IntegerRealization U) (q : ι)
    {d₁ d₂ : (qs q).support.graph ⥤q semanticGraph.{0, w} U}
    (hobj : ∀ v, d₁.obj v = d₂.obj v)
    (hiso : ∀ {u v} (a : (qs q).support.Arrow u v),
      DPGraph.Span.Iso (Arrow.ambient (d₁.map a)) (Arrow.ambient (d₂.map a))) :
    d₁ ∈ (Constraints.predicateInterpretation.{0, w} qs domains R).meaning q ↔
      d₂ ∈ (Constraints.predicateInterpretation.{0, w} qs domains R).meaning q := by
  have forward : ∀ (a b : (qs q).support.graph ⥤q semanticGraph.{0, w} U),
      (∀ v, a.obj v = b.obj v) →
      (∀ {u v} (e : (qs q).support.Arrow u v),
        DPGraph.Span.Iso (Arrow.ambient (a.map e)) (Arrow.ambient (b.map e))) →
      a ∈ (Constraints.predicateInterpretation.{0, w} qs domains R).meaning q →
      b ∈ (Constraints.predicateInterpretation.{0, w} qs domains R).meaning q := by
    intro a b ho hi hm
    rcases hm with ⟨m, hR, hma, hcoh, hholds⟩
    subst hR
    subst hma
    let m' : Constraints.IntegerBinding.{0, w} (qs q).support U :=
      { realization := m.realization
        model := b
        same_id := fun u v hid => (ho u).symm.trans ((m.same_id u v hid).trans (ho v))
        inclusion := fun e hk =>
          (inclusion_of_ambientIso_iff
            (m.model.map ((qs q).support.arrow e))
            (b.map ((qs q).support.arrow e))
            (ho _) (ho _) (hi _)).mp (m.inclusion e hk)
        integer_domain := fun v hv => (ho v).symm.trans (m.integer_domain v hv) }
    have hcoh' : m'.Coherent := by
      intro e f hown hk
      obtain ⟨hl⟩ := hcoh e f hown hk
      exact ⟨linkEquiv_trans (linkEquiv_symm (linkEquiv_of_ambientIso (hi _)))
        (linkEquiv_trans hl (linkEquiv_of_ambientIso (hi _)))⟩
    have hholds' : (qs q).Holds (domains q) m' := by
      intro x hx
      have hx' : Set.Mem (m.model.obj (qs q).support.context) x := (ho _).symm ▸ hx
      have hden := Constraints.Expr.denote_congr ((domains q).close (qs q).body)
        m m' rfl ho (fun f => ambientRelation_of_ambientIso (hi ((qs q).support.arrow f)))
        (.closed x)
      unfold Constraints.Expr.Holds
      rw [← hden]
      exact hholds x hx'
    exact ⟨m', rfl, rfl, hcoh', hholds'⟩
  exact ⟨forward d₁ d₂ hobj hiso,
    forward d₂ d₁ (fun v => (hobj v).symm) (fun e => (hiso e).symm)⟩

/-- Encoded Bend constraint and domains decode back to the exact canonical
`Constraint.Holds` relation modulo support equality. -/
private theorem encoded_holds_aux
    (s : BendConstraintSupport.Support) (s' : Constraints.Support) (hs : s' = s.decode)
    (ls' : List (Constraints.Local s'))
    (b' : Constraints.Expr s' ls' .boolean)
    (d' : Constraints.Domains s' ls')
    {U : Type} (m : Constraints.IntegerBinding.{0, w} s.decode U) :
    (BendConstraintTyping.Constraint.encodeAt s
        (BendConstraintTyping.Constraint.castCConstraintSupport hs ls' b').1
        (BendConstraintTyping.Constraint.castCConstraintSupport hs ls' b').2).decode.Holds
      (BendConstraintTyping.Domains.encodeAux (castDomainsWithSupport hs ls' b' d')).decode m ↔
    (Constraints.Constraint.mk s' ls' b').Holds d' (castIntegerBinding hs.symm m) := by
  subst hs
  dsimp only [BendConstraintTyping.Constraint.castCConstraintSupport,
    BendConstraintTyping.Constraint.encodeAt, BendConstraintTyping.Constraint.decode,
    castDomainsWithSupport, castIntegerBinding]
  have hb := BendConstraintTyping.Expr.decode_encodeAux_heq b'
  have hd := BendConstraintTyping.Domains.decode_encodeAux_heq d'
  generalize (BendConstraintTyping.Expr.encodeAux b').decode = db at hb ⊢
  generalize (BendConstraintTyping.Domains.encodeAux d').decode = dd at hd ⊢
  revert dd hd db hb
  dsimp only [BendConstraintTyping.Ty.encode, BendConstraintTyping.Ty.decode]
  rw [BendConstraintTyping.localList_decode_encode]
  intro db hb dd hd
  cases eq_of_heq hb
  cases eq_of_heq hd
  exact Iff.rfl

private theorem encoded_predicate_meaning_aux
    (s : BendConstraintSupport.Support) (s' : Constraints.Support) (hs : s' = s.decode)
    (ls' : List (Constraints.Local s'))
    (b' : Constraints.Expr s' ls' .boolean)
    (d' : Constraints.Domains s' ls')
    {U : Type} (R : FormalCD.IntegerRealization U)
    (diagram : s'.graph ⥤q semanticGraph.{0, w} U) :
    (∃ m : Constraints.IntegerBinding.{0, w} s.decode U,
        m.realization = R ∧ m.model = castSupportPrefunctor hs diagram ∧ m.Coherent ∧
        (BendConstraintTyping.Constraint.encodeAt s
            (BendConstraintTyping.Constraint.castCConstraintSupport hs ls' b').1
            (BendConstraintTyping.Constraint.castCConstraintSupport hs ls' b').2).decode.Holds
          (BendConstraintTyping.Domains.encodeAux (castDomainsWithSupport hs ls' b' d')).decode m) ↔
      (∃ m : Constraints.IntegerBinding.{0, w} s' U,
        m.realization = R ∧ m.model = diagram ∧ m.Coherent ∧
        (Constraints.Constraint.mk s' ls' b').Holds d' m) := by
  constructor
  · rintro ⟨m, hR, hmod, hcoh, hholds⟩
    refine ⟨castIntegerBinding hs.symm m, ?_, ?_, ?_, ?_⟩
    · rw [castIntegerBinding_realization]; exact hR
    · rw [castIntegerBinding_model, hmod]
      subst hs; rfl
    · rw [castIntegerBinding_coherent_iff]; exact hcoh
    · exact (encoded_holds_aux s s' hs ls' b' d' m).mp hholds
  · rintro ⟨m, hR, hmod, hcoh, hholds⟩
    refine ⟨castIntegerBinding hs m, ?_, ?_, ?_, ?_⟩
    · rw [castIntegerBinding_realization]; exact hR
    · rw [castIntegerBinding_model, hmod]
    · rw [castIntegerBinding_coherent_iff]; exact hcoh
    · rw [encoded_holds_aux s s' hs ls' b' d' (castIntegerBinding hs m)]
      have hrt : castIntegerBinding hs.symm (castIntegerBinding hs m) = m := by
        subst hs; rfl
      rw [hrt]
      exact hholds

end Helpers

variable {a : AST} (i : Compile.Input a) {U : Type}

/-! ## Section 1: Bend Admissibility (`BendAdmissible`) -/

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend admissibility for a role-graph interpretation `m` relative to an
explicit integer realization `R` (SoSyM §6.2.2–§6.2.5, B.4 Definition 10, D.4).
Inclusion arrows satisfy Bend's constructive `BendInclusion.Inclusion` on
`Arrow.ofSpan`, and every primitive integer declaration extent satisfies
`BendAmbientGraph.Vertex.SameExtent` against `(Code.fromOrdinary R).domain`. -/
structure BendAdmissible (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) : Prop where
  inclusions : ∀ s : (Compile.family i).InclusionSlot,
    Nonempty (BendInclusion.Inclusion
      ((Arrow.ofSpan (m.map ((Compile.roles i).inclusion s))).presentation
        (Arrow.ofSpan_valid _))
      (Arrow.ofSpan (m.map ((Compile.roles i).inclusion s))).source.embed
      (Arrow.ofSpan (m.map ((Compile.roles i).inclusion s))).target.embed)
  integers : ∀ c, (a.at c).declaration.origin = .primitive .int →
    Nonempty (Vertex.SameExtent
      (Vertex.ofSubset (m.obj c))
      (FormalCD.BendInteger.Code.fromOrdinary R).domain)

-- [proof->req~clafer-constraint-preservation~1]
/-- Exact bidirectional equivalence between Bend admissibility and canonical
`Compile.ConstraintMeaning.Admissible`. -/
theorem bendAdmissible_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) :
    BendAdmissible i R m ↔ Compile.ConstraintMeaning.Admissible i R m := by
  constructor
  · intro h
    exact ⟨fun s => (ofSpan_inclusion_iff _).mp (h.inclusions s),
      fun c hc => (ofSubset_domain_sameExtent_iff R _).mp (h.integers c hc)⟩
  · intro h
    exact ⟨fun s => (ofSpan_inclusion_iff _).mpr (h.inclusions s),
      fun c hc => (ofSubset_domain_sameExtent_iff R _).mpr (h.integers c hc)⟩

/-! ## Section 2: Support Identity, Inclusion & Link-Equivalence Bridges -/

-- [proof->req~clafer-constraint-preservation~1]
theorem vertex_same_id (q : Compile.ConstraintId a) (v w : (Compile.support i q).Vertex)
    (h : (Compile.support i q).classId v = (Compile.support i q).classId w) :
    Compile.vertex i q v = Compile.vertex i q w :=
  Compile.ConstraintMeaning.vertex_same_id i q v w h

-- [proof->req~clafer-constraint-preservation~1]
theorem mapOwner_same_id (q : Compile.ConstraintId a) (e f : (Compile.support i q).Edge)
    (h : ((Compile.support i q).mapRef e).owner = ((Compile.support i q).mapRef f).owner) :
    Compile.mapOwner i q e = Compile.mapOwner i q f :=
  Compile.ConstraintMeaning.mapOwner_same_id i q e f h

-- [proof->req~clafer-constraint-preservation~1]
/-- Repeated support occurrences resolve to the exact same allocated compiled
map, independently of display labels and occurrence positions. -/
theorem boundArrow_same_id (q : Compile.ConstraintId a) (e f : (Compile.support i q).Edge)
    (ho : ((Compile.support i q).mapRef e).owner = ((Compile.support i q).mapRef f).owner)
    (hk : ((Compile.support i q).mapRef e).kind = ((Compile.support i q).mapRef f).kind) :
    (Compile.boundArrow i q e).val = (Compile.boundArrow i q f).val :=
  Compile.ConstraintMeaning.boundArrow_same_id i q e f ho hk

-- [proof->req~clafer-constraint-preservation~1]
/-- Integer-annotated support vertices resolve to an actual `.primitive .int`
declaration, never merely a class named `"int"`. -/
theorem vertex_integer (q : Compile.ConstraintId a) (v : (Compile.support i q).Vertex)
    (h : (Compile.support i q).integer v = true) :
    (a.at (Compile.vertex i q v)).declaration.origin = .primitive .int :=
  Compile.ConstraintMeaning.vertex_integer i q v h

-- [proof->req~clafer-constraint-preservation~1]
theorem inclusion_of_identity (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    {x y} (e : (Compile.roles i).Arrow x y)
    (hi : ∃ s, e.val = MCS.Family.MapId.inclusion s) :
    Predicates.Inclusion (m.map e) :=
  Compile.ConstraintMeaning.inclusion_of_identity i R m ((bendAdmissible_iff i R m).mp h) e hi

-- [proof->req~clafer-constraint-preservation~1]
/-- Equal allocated maps retain both canonical `LinkEquivalence` and Bend's
`BendLinkEquivalence` on `Arrow.ofSpan`, preserving original links and both
ambient endpoints. -/
theorem links_of_identity (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U)
    {x y x' y'} (e : (Compile.roles i).Arrow x y) (f : (Compile.roles i).Arrow x' y')
    (he : e.val = f.val) :
    Nonempty (Constraints.LinkEquivalence (m.map e) (m.map f)) ∧
    Nonempty (BendLinkEquivalence (Arrow.ofSpan (m.map e)) (Arrow.ofSpan (m.map f))) := by
  have hcanon := Compile.ConstraintMeaning.links_of_identity i m e f he
  refine ⟨hcanon, ?_⟩
  rcases e with ⟨e, rfl, rfl⟩
  rcases f with ⟨f, rfl, rfl⟩
  cases he
  exact ⟨BendLinkEquivalence.refl (Arrow.ofSpan (m.map ⟨e, rfl, rfl⟩))
    (Arrow.ofSpan_valid _)⟩

/-! ## Section 3: Encoded Support, `supportModel`, `bendSupportModel` & Coherence -/

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend support encoding of the compiled constraint `q`'s complete support. -/
abbrev bendSupport (q : Compile.ConstraintId a) : BendConstraintSupport.Support :=
  BendConstraintSupport.Support.encode (Compile.support i q)

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend typed constraint encoding of `i.constraint q`. -/
def bendConstraint (q : Compile.ConstraintId a) : BendConstraintTyping.Constraint :=
  BendConstraintTyping.Constraint.encode (i.constraint q)

@[simp] theorem bendConstraint_support (q : Compile.ConstraintId a) :
    (bendConstraint i q).support = bendSupport i q := rfl

@[simp] theorem bendConstraint_decode (q : Compile.ConstraintId a) :
    (bendConstraint i q).decode = i.constraint q :=
  BendConstraintTyping.Constraint.decode_encode (i.constraint q)

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend encoding of the explicitly supplied external-binder domains for `q`. -/
def bendDomains
    (domains : ∀ q, Constraints.Domains (i.constraint q).support (i.constraint q).locals)
    (q : Compile.ConstraintId a) :
    BendConstraintTyping.Domains (bendConstraint i q).support (bendConstraint i q).locals :=
  BendConstraintTyping.Domains.encodeAux
    (castDomainsWithSupport
      (BendConstraintSupport.Support.decode_encode (i.constraint q).support).symm
      (i.constraint q).locals (i.constraint q).body (domains q))

-- [impl->req~clafer-constraint-preservation~1]
/-- Canonical support binding obtained by restricting `m` along `Compile.binding i q`
under Bend admissibility `h : BendAdmissible i R m`. -/
def supportModel (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) : Constraints.IntegerBinding.{0, w} (Compile.support i q) U :=
  Compile.ConstraintMeaning.supportModel i R m ((bendAdmissible_iff i R m).mp h) q

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend finite-table `BendIntegerBinding` over `bendSupport i q`, constructed
directly from the actual generated `Compile.binding i q` restriction of `m`. -/
def bendSupportModel (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) : BendIntegerBinding.{0, w} (bendSupport i q) U :=
  BendIntegerBinding.ofOrdinary
    (castIntegerBinding (BendConstraintSupport.Support.decode_encode (Compile.support i q)).symm
      (supportModel i R m h q))

-- [proof->req~clafer-constraint-preservation~1]
/-- Arity binding is exact equality of the complete support graph map, not its
bag of arrows. -/
theorem arity_binding (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    (supportModel i R m h q).model = (Compile.binding i q).comp m := rfl

-- [proof->req~clafer-constraint-preservation~1]
/-- `bendSupportModel` agrees with `supportModel` on its realization and every
vertex extent (including isolated vertices). -/
theorem bendSupportModel_agrees (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    (bendSupportModel i R m h q).toOrdinary.realization = R ∧
    (∀ v : (bendSupport i q).Vertex,
      ((bendSupportModel i R m h q).model.vertex v).extent =
        m.obj (Compile.vertex i q
          ((BendConstraintTyping.decodeVertex v).cast
            (congrArg Constraints.Support.classCount
              (BendConstraintSupport.Support.decode_encode (Compile.support i q)))))) := by
  constructor
  · exact (BendIntegerBinding.ofOrdinary_toOrdinary_realization _).trans
      (castIntegerBinding_realization _ _)
  · intro v
    change ((BendModelCode.ofPrefunctor _).vertex v).extent = _
    rw [BendModelCode.ofPrefunctor_vertex, Vertex.ofSubset_extent,
      castIntegerBinding_model, castSupportPrefunctor_obj]
    rfl

-- [proof->req~clafer-constraint-preservation~1]
theorem context_binding (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    (supportModel i R m h q).model.obj (Compile.support i q).context = m.obj q.1 :=
  Compile.ConstraintMeaning.context_binding i R m ((bendAdmissible_iff i R m).mp h) q

-- [proof->req~clafer-constraint-preservation~1]
/-- Context vertex extent of `bendSupportModel` equals `m.obj q.1`. -/
theorem bendSupportModel_context_binding (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    ((bendSupportModel i R m h q).model.vertex (bendSupport i q).context).extent = m.obj q.1 := by
  have hctx := (bendSupportModel_agrees i R m h q).2 (bendSupport i q).context
  rw [hctx]
  have heq :
      (BendConstraintTyping.decodeVertex (bendSupport i q).context).cast
        (congrArg Constraints.Support.classCount
          (BendConstraintSupport.Support.decode_encode (Compile.support i q))) =
        (Compile.support i q).context :=
    decode_context_cast (BendConstraintSupport.Support.decode_encode (Compile.support i q))
  rw [heq]
  exact context_binding i R m h q

-- [proof->req~clafer-constraint-preservation~1]
theorem support_coherent (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) : (supportModel i R m h q).Coherent :=
  Compile.ConstraintMeaning.support_coherent i R m ((bendAdmissible_iff i R m).mp h) q

-- [proof->req~clafer-constraint-preservation~1]
/-- Coherence of `bendSupportModel` in Bend's `BendCoherent` sense. -/
theorem bendSupportModel_coherent (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    Nonempty (BendCoherent (bendSupportModel i R m h q)) := by
  unfold bendSupportModel
  rw [BendConstraintPredicates.ofOrdinary_coherent_exact, castIntegerBinding_coherent_iff]
  exact support_coherent i R m h q

-- [proof->req~clafer-constraint-preservation~1]
/-- Independent Bend source truth on `bendSupportModel` agrees identically with
canonical `Constraint.Holds` on `supportModel`. -/
theorem bendSupportModel_holds_iff
    (domains : ∀ q, Constraints.Domains (i.constraint q).support (i.constraint q).locals)
    (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    BendConstraintHolds (bendConstraint i q) (bendDomains i domains q)
        (bendSupportModel i R m h q) ↔
      (i.constraint q).Holds (domains q) (supportModel i R m h q) := by
  change BendConstraintHolds (bendConstraint i q) (bendDomains i domains q)
      (BendIntegerBinding.ofOrdinary
        (castIntegerBinding
          (BendConstraintSupport.Support.decode_encode (Compile.support i q)).symm
          (supportModel i R m h q))) ↔ _
  rw [BendConstraintPredicates.constraintHolds_ofOrdinary]
  let hs : (i.constraint q).support = (bendSupport i q).decode :=
    (BendConstraintSupport.Support.decode_encode (Compile.support i q)).symm
  have haux := encoded_holds_aux
    (bendSupport i q) (i.constraint q).support hs
    (i.constraint q).locals (i.constraint q).body (domains q)
    (castIntegerBinding hs (supportModel i R m h q))
  have hrt := castIntegerBinding_symm_cancel hs
    (supportModel i R m h q : Constraints.IntegerBinding.{0, w} (i.constraint q).support U)
  rw [hrt] at haux
  exact haux

/-! ## Section 4: Derived Interpretation, Gluing & Selected Whole-Model Correspondence -/

variable (domains : ∀ q, Constraints.Domains (i.constraint q).support (i.constraint q).locals)

-- [impl->req~clafer-constraint-preservation~1]
/-- Bend-derived interpretation of authored constraint symbols routed through
`BendConstraintPredicates.BendPredicateMeaning.Witness.Evidence`, with fixed
explicit external domains `domains` and primitive realization `R`. -/
def bendAuthored (R : FormalCD.IntegerRealization U) :
    Interpretation (Constraints.signature i.constraint) (semanticGraph.{0, w} U) where
  meaning q :=
    { diagram |
      Nonempty (BendPredicateMeaning.Witness.Evidence
        (bendConstraint i) (bendDomains i domains)
        (FormalCD.BendInteger.Code.fromOrdinary R) q
        (BendModelCode.ofPrefunctor
          (castSupportPrefunctor
            (BendConstraintSupport.Support.decode_encode (Compile.support i q)).symm
            diagram)).toCode) }

-- [proof->req~clafer-constraint-preservation~1]
/-- Exact extensional equality between Bend-derived `bendAuthored` and canonical
`Compile.ConstraintMeaning.authored`. -/
theorem bendAuthored_eq (R : FormalCD.IntegerRealization U) :
    bendAuthored.{w} i domains R = Compile.ConstraintMeaning.authored.{w} i domains R := by
  cases hauth : Compile.ConstraintMeaning.authored.{w} i domains R with
  | mk mf =>
    unfold bendAuthored
    congr 1
    funext q
    ext diagram
    have hmf : mf q = (Compile.ConstraintMeaning.authored.{w} i domains R).meaning q := by
      rw [hauth]
    rw [hmf]
    let diagram' : (bendSupport i q).decode.graph ⥤q semanticGraph.{0, w} U :=
      castSupportPrefunctor
        (BendConstraintSupport.Support.decode_encode (Compile.support i q)).symm
        diagram
    let b : BendAmbientGraph.Binding.{0, w, 0, 0}
        (BendConstraintTyping.sigArity (bendConstraint i) q) U :=
      (BendModelCode.ofPrefunctor diagram').toBinding
        (BendModelCode.ofPrefunctor_valid diagram')
        (BendModelCode.ofPrefunctor_admitted diagram')
    have h1 := BendPredicateMeaning.predicate_meaning_exact
      (bendConstraint i) (bendDomains i domains)
      (FormalCD.BendInteger.Code.fromOrdinary R)
      (FormalCD.BendInteger.Code.fromOrdinary_valid R) q b
    have h2 :
        ((bendConstraint i q).support.fromDecodeGraph).comp b.decode ∈
          (Constraints.predicateInterpretation.{0, w}
            (fun k => (bendConstraint i k).decode)
            (fun k => (bendDomains i domains k).decode)
            ((FormalCD.BendInteger.Code.fromOrdinary R).toOrdinary
              (FormalCD.BendInteger.Code.fromOrdinary_valid R))).meaning q ↔
        diagram' ∈
          (Constraints.predicateInterpretation.{0, w}
            (fun k => (bendConstraint i k).decode)
            (fun k => (bendDomains i domains k).decode)
            ((FormalCD.BendInteger.Code.fromOrdinary R).toOrdinary
              (FormalCD.BendInteger.Code.fromOrdinary_valid R))).meaning q :=
      predicate_meaning_iso_iff
        (fun k => (bendConstraint i k).decode)
        (fun k => (bendDomains i domains k).decode)
        ((FormalCD.BendInteger.Code.fromOrdinary R).toOrdinary
          (FormalCD.BendInteger.Code.fromOrdinary_valid R)) q
        (BendModelCode.ofPrefunctor_decode_obj diagram')
        (fun a => BendModelCode.ofPrefunctor_decode_map_iso diagram' a)
    have h3 :
        diagram' ∈
          (Constraints.predicateInterpretation.{0, w}
            (fun k => (bendConstraint i k).decode)
            (fun k => (bendDomains i domains k).decode)
            ((FormalCD.BendInteger.Code.fromOrdinary R).toOrdinary
              (FormalCD.BendInteger.Code.fromOrdinary_valid R))).meaning q ↔
        diagram ∈ (Compile.ConstraintMeaning.authored.{w} i domains R).meaning q := by
      rw [FormalCD.BendInteger.Code.ordinary_roundtrip]
      exact encoded_predicate_meaning_aux
        (bendSupport i q) (i.constraint q).support
        (BendConstraintSupport.Support.decode_encode (i.constraint q).support).symm
        (i.constraint q).locals (i.constraint q).body (domains q) R diagram
    exact h1.trans (h2.trans h3)

-- [impl->req~clafer-constraint-preservation~1]
/-- Canonical Bend-derived interpretation of the structural `Compile.vocabulary i`
combining built-in DPGraph predicates with `bendAuthored`. -/
def bendInterpretation (R : FormalCD.IntegerRealization U) :
    Interpretation (Compile.vocabulary i).signature (semanticGraph.{0, w} U) where
  meaning
    | .inl p => (DPGraph.Predicates.interpretation.{0, w} U).meaning p
    | .inr q => (bendAuthored.{w} i domains R).meaning q

-- [proof->req~clafer-constraint-preservation~1]
/-- Exact extensional equality between `bendInterpretation` and canonical
`Compile.ConstraintMeaning.interpretation`. -/
theorem bendInterpretation_eq (R : FormalCD.IntegerRealization U) :
    bendInterpretation.{w} i domains R =
      Compile.ConstraintMeaning.interpretation.{w} i domains R := by
  unfold bendInterpretation Compile.ConstraintMeaning.interpretation
  congr 1
  funext s
  rcases s with p | q
  · rfl
  · exact congrArg (fun I => I.meaning q) (bendAuthored_eq.{w} i domains R)

-- [proof->req~clafer-constraint-preservation~1]
/-- Formula-level satisfaction of a compiled authored constraint agrees with
independent canonical source truth on `supportModel`. -/
theorem constraint_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    (bendInterpretation.{w} i domains R).Satisfies m (Compile.formula i (.inr q)) ↔
      (i.constraint q).Holds (domains q) (supportModel i R m h q) := by
  rw [bendInterpretation_eq]
  exact Compile.ConstraintMeaning.constraint_iff i domains R m ((bendAdmissible_iff i R m).mp h) q

-- [proof->req~clafer-constraint-preservation~1]
/-- Formula-level satisfaction of a compiled authored constraint agrees with
Bend's independent `BendConstraintHolds` on `bendSupportModel`. -/
theorem bendConstraint_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m)
    (q : Compile.ConstraintId a) :
    (bendInterpretation.{w} i domains R).Satisfies m (Compile.formula i (.inr q)) ↔
      BendConstraintHolds (bendConstraint i q) (bendDomains i domains q)
        (bendSupportModel i R m h q) :=
  (constraint_iff i domains R m h q).trans (bendSupportModel_holds_iff i domains R m h q).symm

-- [proof->req~clafer-constraint-preservation~1]
/-- Local formula satisfaction discharges the inclusion obligations of
`BendAdmissible`, leaving explicit primitive-integer `SameExtent` realization. -/
theorem admissible_of_local (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U)
    (hm : (DPGraph.Predicates.interpretation.{0, w} U).IsModel
      (Compile.localFormulas (Compile.family i)).diagram m)
    (hi : ∀ c, (a.at c).declaration.origin = .primitive .int →
      Nonempty (Vertex.SameExtent
        (Vertex.ofSubset (m.obj c))
        (FormalCD.BendInteger.Code.fromOrdinary R).domain)) :
    BendAdmissible i R m :=
  (bendAdmissible_iff i R m).mpr
    (Compile.ConstraintMeaning.admissible_of_local i R m hm
      (fun c hc => (ofSubset_domain_sameExtent_iff R _).mp (hi c hc)))

-- [proof->req~clafer-constraint-preservation~1]
/-- Variant of `admissible_of_local` taking set equality `m.obj c = R.domain`. -/
theorem admissible_of_local_eq (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U)
    (hm : (DPGraph.Predicates.interpretation.{0, w} U).IsModel
      (Compile.localFormulas (Compile.family i)).diagram m)
    (hi : ∀ c, (a.at c).declaration.origin = .primitive .int → m.obj c = R.domain) :
    BendAdmissible i R m :=
  (bendAdmissible_iff i R m).mpr
    (Compile.ConstraintMeaning.admissible_of_local i R m hm hi)

-- [proof->req~clafer-constraint-preservation~1]
/-- Every promoted and translated authored constraint occurrence is declared in
the glued Bend realized FormalCD for any valid subtype enumeration `enums`. -/
theorem glued_constraint_declared (enums : SubtypeEnums i) (q : Compile.ConstraintId a) :
    (BendCompileRealization.promote i (Compile.promote i (Compile.formula i (.inr q)))).translate
        (Compile.groupLabel i) ∈
      (BendCompileRealization.glued i enums).declarations :=
  ⟨.inl (.inl (.inr q)), rfl⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Formula-level satisfaction of the promoted and glued authored constraint
occurrence on any target candidate `m` agrees with independent source truth on
its exact reduct `(Compile.groupLabel i).comp m`, for any valid `enums`. -/
theorem glued_constraint_iff (enums : SubtypeEnums i) (R : FormalCD.IntegerRealization U)
    (m : (BendCompileRealization.glued i enums).carrier ⥤q semanticGraph.{0, 0} U)
    (h : BendAdmissible i R ((Compile.groupLabel i).comp m)) (q : Compile.ConstraintId a) :
    (BendCompileRealization.interpretation i U (bendAuthored.{0} i domains R)).Satisfies m
      ((BendCompileRealization.promote i (Compile.promote i (Compile.formula i (.inr q)))).translate
        (Compile.groupLabel i)) ↔
      (i.constraint q).Holds (domains q)
        (supportModel i R ((Compile.groupLabel i).comp m) h q) := by
  rw [BendCompileRealization.interpretation_eq, bendAuthored_eq,
    BendCompileRealization.promote_eq]
  exact Compile.ConstraintMeaning.glued_constraint_iff i domains R m
    ((bendAdmissible_iff i R _).mp h) q

-- [proof->req~clafer-constraint-preservation~1]
/-- Bend-side glued formula equivalence expressing truth via `BendConstraintHolds`
on `bendSupportModel` for any valid `enums`. -/
theorem glued_constraint_bend_iff (enums : SubtypeEnums i) (R : FormalCD.IntegerRealization U)
    (m : (BendCompileRealization.glued i enums).carrier ⥤q semanticGraph.{0, 0} U)
    (h : BendAdmissible i R ((Compile.groupLabel i).comp m)) (q : Compile.ConstraintId a) :
    (BendCompileRealization.interpretation i U (bendAuthored.{0} i domains R)).Satisfies m
      ((BendCompileRealization.promote i (Compile.promote i (Compile.formula i (.inr q)))).translate
        (Compile.groupLabel i)) ↔
      BendConstraintHolds (bendConstraint i q) (bendDomains i domains q)
        (bendSupportModel i R ((Compile.groupLabel i).comp m) h q) :=
  (glued_constraint_iff i domains enums R m h q).trans
    (bendSupportModel_holds_iff i domains R ((Compile.groupLabel i).comp m) h q).symm

-- [impl->req~clafer-constraint-preservation~1]
/-- Simultaneous satisfaction of every attached source constraint under Bend
admissibility `h : BendAdmissible i R m`. -/
def SourceHolds (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m) : Prop :=
  ∀ q, (i.constraint q).Holds (domains q) (supportModel i R m h q)

-- [impl->req~clafer-constraint-preservation~1]
/-- Simultaneous satisfaction of every encoded Bend constraint via
`BendConstraintHolds` on `bendSupportModel`. -/
def BendSourceHolds (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m) : Prop :=
  ∀ q, BendConstraintHolds (bendConstraint i q) (bendDomains i domains q)
    (bendSupportModel i R m h q)

-- [proof->req~clafer-constraint-preservation~1]
theorem bendSourceHolds_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m) :
    BendSourceHolds i domains R m h ↔ SourceHolds i domains R m h :=
  forall_congr' (fun q => bendSupportModel_holds_iff i domains R m h q)

-- [proof->req~clafer-constraint-preservation~1]
theorem sourceHolds_canonical_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m) :
    SourceHolds i domains R m h ↔
      Compile.ConstraintMeaning.SourceHolds i domains R m ((bendAdmissible_iff i R m).mp h) :=
  Iff.rfl

-- [proof->req~clafer-constraint-preservation~1]
/-- Exhaustive decomposition of `Compile.compile i` modelhood under
`bendInterpretation` into local formula satisfaction and `SourceHolds`. -/
theorem compiled_model_iff (R : FormalCD.IntegerRealization U)
    (m : (Compile.roles i).graph ⥤q semanticGraph.{0, w} U) (h : BendAdmissible i R m) :
    (bendInterpretation.{w} i domains R).IsModel (Compile.compile i).formulas.diagram m ↔
      (DPGraph.Predicates.interpretation.{0, w} U).IsModel
        (Compile.localFormulas (Compile.family i)).diagram m ∧
      SourceHolds i domains R m h := by
  rw [bendInterpretation_eq]
  exact Compile.ConstraintMeaning.compiled_model_iff i domains R m
    ((bendAdmissible_iff i R m).mp h)

-- [proof->req~clafer-constraint-preservation~1]
/-- Retained `BendCompileRealization.AuthoredHolds` under `bendAuthored`
agrees identically with `SourceHolds` on `s.interpret`. -/
theorem authored_iff (R : FormalCD.IntegerRealization U)
    (s : Semantics.Configuration a.Occurrence U)
    (h : BendAdmissible.{0} i R (s.interpret (Semantics.EffectiveCore.erase i))) :
    BendCompileRealization.AuthoredHolds i (bendAuthored.{0} i domains R) s ↔
      SourceHolds i domains R (s.interpret (Semantics.EffectiveCore.erase i)) h := by
  rw [BendCompileRealization.authoredHolds_iff, bendAuthored_eq]
  exact Compile.ConstraintMeaning.authored_iff i domains R s
    ((bendAdmissible_iff i R _).mp h)

-- [proof->req~clafer-constraint-preservation~1]
/-- Selected whole-model correspondence for any valid Bend direct-subtype
enumeration `enums : BendCompileRealization.SubtypeEnums i` (SoSyM §6.2.2–§6.2.5,
B.4 Definition 10, B.5, Appendix 4 D.4, Appendices 5–6).

For a selected inherited core and a `BendAdmissible` shared-object
configuration `s`, explicit typedness, rootedness, declaration disjointness, and
modelhood of the canonically descended diagram on `BendCompileRealization.glued`
under `BendCompileRealization.interpretation` with `bendAuthored` hold iff
canonical `Semantics.Realization.Satisfies` and `SourceHolds` hold. -/
theorem whole_model (enums : SubtypeEnums i) (R : FormalCD.IntegerRealization U)
    (selected : (Semantics.Realization.Core.ofInput i).Selected)
    (s : Semantics.Configuration a.Occurrence U)
    (h : BendAdmissible.{0} i R (s.interpret (Semantics.EffectiveCore.erase i))) :
    (s.Typed (Semantics.EffectiveCore.erase i) ∧ s.Rooted (Semantics.EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (Semantics.EffectiveCore.erase i) ∧
      (BendCompileRealization.interpretation i U (bendAuthored.{0} i domains R)).IsModel
        (BendCompileRealization.glued i enums).toDPGraph
        (BendCompileRealization.descend i enums s)) ↔
    (Semantics.Realization.Satisfies (Semantics.Realization.Core.ofInput i) s ∧
      SourceHolds i domains R (s.interpret (Semantics.EffectiveCore.erase i)) h) := by
  rw [BendCompileRealization.whole_model_canonical i enums (bendAuthored.{0} i domains R)
      ((BendInheritedRealization.bendSelected_iff _).mpr selected) s,
    ← BendCompileRealization.authoredHolds_iff,
    authored_iff i domains R s h]

-- [proof->req~clafer-constraint-preservation~1]
/-- Pure Bend-layer whole-model correspondence stated with `BendSelected`,
`BendSatisfies`, and `BendSourceHolds` for any valid `enums`. -/
theorem whole_model_bend (enums : SubtypeEnums i) (R : FormalCD.IntegerRealization U)
    (selected : BendSelected (Semantics.Realization.Core.ofInput i))
    (s : Semantics.Configuration a.Occurrence U)
    (h : BendAdmissible.{0} i R (s.interpret (Semantics.EffectiveCore.erase i))) :
    (s.Typed (Semantics.EffectiveCore.erase i) ∧ s.Rooted (Semantics.EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (Semantics.EffectiveCore.erase i) ∧
      (BendCompileRealization.interpretation i U (bendAuthored.{0} i domains R)).IsModel
        (BendCompileRealization.glued i enums).toDPGraph
        (BendCompileRealization.descend i enums s)) ↔
    (BendSatisfies (Semantics.Realization.Core.ofInput i) s ∧
      BendSourceHolds i domains R (s.interpret (Semantics.EffectiveCore.erase i)) h) := by
  refine (whole_model i domains enums R
    ((BendInheritedRealization.bendSelected_iff _).mp selected) s h).trans ?_
  exact and_congr
    (BendInheritedRealization.bendSatisfies_iff (Semantics.Realization.Core.ofInput i) s).symm
    (bendSourceHolds_iff i domains R (s.interpret (Semantics.EffectiveCore.erase i)) h).symm

-- [proof->req~clafer-constraint-preservation~1]
/-- Enumeration-independent whole-model equivalence directly bridging Bend's
`glued`/`descend`/`bendAuthored` model condition to canonical
`Compile.Realization.glued`/`Compile.Realization.descend`/`Compile.ConstraintMeaning.authored`. -/
theorem whole_model_canonical (enums : SubtypeEnums i) (R : FormalCD.IntegerRealization U)
    (selected : (Semantics.Realization.Core.ofInput i).Selected)
    (s : Semantics.Configuration a.Occurrence U)
    (h : BendAdmissible.{0} i R (s.interpret (Semantics.EffectiveCore.erase i))) :
    (s.Typed (Semantics.EffectiveCore.erase i) ∧ s.Rooted (Semantics.EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (Semantics.EffectiveCore.erase i) ∧
      (BendCompileRealization.interpretation i U (bendAuthored.{0} i domains R)).IsModel
        (BendCompileRealization.glued i enums).toDPGraph
        (BendCompileRealization.descend i enums s)) ↔
    (s.Typed (Semantics.EffectiveCore.erase i) ∧ s.Rooted (Semantics.EffectiveCore.erase i) ∧
      s.DeclarationDisjoint (Semantics.EffectiveCore.erase i) ∧
      (Compile.Realization.interpretation i U
          (Compile.ConstraintMeaning.authored i domains R)).IsModel
        (Compile.Realization.glued i).toDPGraph
        (Compile.Realization.descend i s)) := by
  refine (whole_model i domains enums R selected s h).trans ?_
  exact (Compile.ConstraintMeaning.whole_model i domains R selected s
    ((bendAdmissible_iff i R _).mp h)).symm

end Clafer.BendCompileConstraintMeaning
