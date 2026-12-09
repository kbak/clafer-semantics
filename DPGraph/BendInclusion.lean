module

public import DPGraph.BendIsomorphism

/-!
# Literal inclusion over ambient subset embeddings

SoSyM A.1/Table 2 and §6.1.1. A source object has one semantic link whose
target is the same ambient object. A live local witness packages its support,
target, both endpoint equations and pairwise uniqueness of the link key.

Injective embeddings into an ambient type interpret arbitrary object carriers
as subsets. The resulting span keeps the represented key-image head. Every
ordinary subset is covered by its subtype embedding, without decidable
membership or a finite carrier. No native conversion of arbitrary affine
membership proofs into copyable object carriers is asserted.
-/

@[expose] public section

universe u v w w' i j z

namespace DPGraph.BendInclusion

open BendSupport

variable {A : Type u} {B : Type v} {U : Type z}
variable {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B} {I : Type i} {J : Type j}

-- [impl->req~predicate-unary-maps~1]
def Literal (q : Span.{u,v,w} A B) (fa : A → U) (fb : B → U) : Prop :=
  ∀ h, fb (q.target h) = fa (q.source h)

-- [impl->req~predicate-unary-maps~1]
structure At (p : Presentation q I) (fa : A → U) (fb : B → U) (a : A) where
  support : q.Link
  target : B
  source_eq : q.source support = a
  target_eq : q.target support = target
  literal : fb target = fa a
  unique : ∀ x y, q.source x = a → q.source y = a → p.key x = p.key y

def Inclusion (p : Presentation q I) (fa : A → U) (fb : B → U) :=
  ∀ a, At p fa fb a

def Basic (p : Presentation q I) (fa : A → U) (fb : B → U) : Prop :=
  BendUnary.Total p ∧ BendUnary.SingleValued p ∧ Literal q fa fb

namespace Inclusion

variable {p : Presentation q I} {fa : A → U} {fb : B → U}

-- [proof->req~predicate-unary-maps~1]
theorem total (h : Inclusion p fa fb) : BendUnary.Total p :=
  fun a => ⟨(h a).support,(h a).source_eq⟩

-- [proof->req~predicate-unary-maps~1]
theorem singleValued (h : Inclusion p fa fb) : BendUnary.SingleValued p :=
  fun x y he => (h (q.source x)).unique x y rfl he.symm

-- [proof->req~predicate-unary-maps~1]
theorem literal (h : Inclusion p fa fb) : Literal q fa fb := by
  intro x
  let witness := h (q.source x)
  have hk := witness.unique x witness.support rfl witness.source_eq
  exact (congrArg fb ((p.target_respects _ _ hk).trans witness.target_eq)).trans witness.literal

theorem basic (h : Inclusion p fa fb) : Basic p fa fb :=
  ⟨h.total,h.singleValued,h.literal⟩

/-- The supplied target itself witnesses membership in the target subset image. -/
-- [proof->req~predicate-unary-maps~1]
theorem target_exists (h : Inclusion p fa fb) (a : A) : ∃ b, fb b = fa a :=
  ⟨(h a).target,(h a).literal⟩

-- [proof->req~predicate-unary-maps~1]
theorem identity (h : Inclusion p fa fb) (a : A) :
    ∃! l : p.toSpan.Link, p.toSpan.source l = a ∧ fb (p.toSpan.target l) = fa a := by
  let witness := h a
  refine ⟨p.present witness.support,⟨(p.source_present _).trans witness.source_eq,?_⟩,?_⟩
  · exact (congrArg fb ((p.target_present _).trans witness.target_eq)).trans witness.literal
  · intro l hl
    apply Subtype.ext
    exact (p.key_representative l).symm.trans (witness.unique _ _ hl.1 witness.source_eq)

end Inclusion

-- [proof->req~predicate-unary-maps~1]
noncomputable def ofBasic {p : Presentation q I} {fa : A → U} {fb : B → U}
    (h : Basic p fa fb) : Inclusion p fa fb := fun a =>
  { support := Classical.choose (h.1 a)
    target := q.target (Classical.choose (h.1 a))
    source_eq := Classical.choose_spec (h.1 a)
    target_eq := rfl
    literal := (h.2.2 _).trans (congrArg fa (Classical.choose_spec (h.1 a)))
    unique := fun x y hx hy => h.2.1 x y (hx.trans hy.symm) }

-- [proof->req~predicate-unary-maps~1]
theorem inclusion_iff (p : Presentation q I) (fa : A → U) (fb : B → U) :
    Nonempty (Inclusion p fa fb) ↔ Basic p fa fb :=
  ⟨fun ⟨h⟩ => h.basic,fun h => ⟨ofBasic h⟩⟩

def image (f : A → U) : Set U := { u | ∃ a, f a = u }

/-- Both object carriers become subsets of the same U; the head universe stays i. -/
-- [impl->req~predicate-unary-maps~1]
noncomputable def ambientSpan (p : Presentation q I) (fa : A → U) (fb : B → U) :
    Span.{z,z,i} (image fa) (image fb) where
  Link := p.toSpan.Link
  source l := ⟨fa (p.toSpan.source l),p.toSpan.source l,rfl⟩
  target l := ⟨fb (p.toSpan.target l),p.toSpan.target l,rfl⟩

theorem ambient_total_iff (p : Presentation q I) (fa : A ↪ U) (fb : B ↪ U) :
    Predicates.Total (ambientSpan p fa fb) ↔ Predicates.Total p.toSpan := by
  constructor
  · intro h a
    obtain ⟨l,hl⟩ := h ⟨fa a,a,rfl⟩
    exact ⟨l,fa.injective (congrArg Subtype.val hl)⟩
  · intro h a
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨l,hl⟩ := h x
    exact ⟨l,Subtype.ext ((congrArg fa hl).trans hx)⟩

theorem ambient_singleValued_iff (p : Presentation q I) (fa : A ↪ U) (fb : B ↪ U) :
    Predicates.SingleValued (ambientSpan p fa fb) ↔ Predicates.SingleValued p.toSpan := by
  constructor
  · intro h x y he
    exact h (Subtype.ext (congrArg fa he))
  · intro h x y he
    exact h (fa.injective (congrArg Subtype.val he))

theorem ambient_literal_iff (p : Presentation q I) (fa : A → U) (fb : B → U) :
    (∀ l : (ambientSpan p fa fb).Link,
      ((ambientSpan p fa fb).target l).val = ((ambientSpan p fa fb).source l).val) ↔
      Literal q fa fb := by
  constructor
  · intro h x
    exact (congrArg fb (p.target_present x)).symm.trans
      ((h (p.present x)).trans (congrArg fa (p.source_present x)))
  · intro h x
    exact h (p.representative x)

-- [proof->req~predicate-unary-maps~1]
theorem basic_ambient_iff (p : Presentation q I) (fa : A ↪ U) (fb : B ↪ U) :
    Basic p fa fb ↔ Predicates.Inclusion (ambientSpan p fa fb) := by
  constructor
  · rintro ⟨ht,hs,hl⟩
    exact ⟨⟨(ambient_singleValued_iff p fa fb).mpr ((BendUnary.singleValued_exact p).mp hs),
      (ambient_total_iff p fa fb).mpr ((BendUnary.total_exact p).mp ht)⟩,
      (ambient_literal_iff p fa fb).mpr hl⟩
  · rintro ⟨⟨hs,ht⟩,hl⟩
    exact ⟨(BendUnary.total_exact p).mpr ((ambient_total_iff p fa fb).mp ht),
      (BendUnary.singleValued_exact p).mpr ((ambient_singleValued_iff p fa fb).mp hs),
      (ambient_literal_iff p fa fb).mp hl⟩

-- [proof->req~predicate-unary-maps~1]
theorem ambient_exact (p : Presentation q I) (fa : A ↪ U) (fb : B ↪ U) :
    Nonempty (Inclusion p fa fb) ↔ Predicates.Inclusion (ambientSpan p fa fb) :=
  (inclusion_iff p fa fb).trans (basic_ambient_iff p fa fb)

-- [proof->req~predicate-unary-maps~1]
theorem image_subset {p : Presentation q I} {fa : A → U} {fb : B → U}
    (h : Inclusion p fa fb) : image fa ⊆ image fb := by
  rintro u ⟨a,ha⟩
  exact ⟨(h a).target,(h a).literal.trans ha⟩

-- [proof->req~predicate-unary-maps~1]
theorem target_unique {p : Presentation q I} {fa : A ↪ U} {fb : B ↪ U}
    (h : Inclusion p fa fb) (a : A) : ∃! b : B, fb b = fa a :=
  ⟨(h a).target,(h a).literal,fun _ hb => fb.injective (hb.trans (h a).literal.symm)⟩

/-- Arbitrary subsets use their original objects, without testing membership. -/
def subsetEmbedding (S : Set U) : S ↪ U := ⟨Subtype.val,Subtype.val_injective⟩

-- [proof->req~predicate-unary-maps~1]
theorem subset_image (S : Set U) : image (subsetEmbedding S) = S := by
  apply Set.ext
  intro u
  constructor
  · rintro ⟨x,hx⟩
    exact hx ▸ x.property
  · intro hu
    exact ⟨⟨u,hu⟩,rfl⟩

-- [proof->req~predicate-unary-maps~1]
theorem subtype_exact {S T : Set U} (s : Span.{z,z,w} S T) :
    Nonempty (Inclusion (raw s) (subsetEmbedding S) (subsetEmbedding T)) ↔ Predicates.Inclusion s := by
  rw [inclusion_iff]
  constructor
  · rintro ⟨ht,hs,hl⟩
    exact ⟨⟨hs,ht⟩,hl⟩
  · rintro ⟨⟨hs,ht⟩,hl⟩
    exact ⟨ht,hs,hl⟩

namespace Inclusion

variable {p : Presentation q I} {t : Presentation r J} {fa : A → U} {fb : B → U}

/-- Transport retains the actual ambient target supplied at each source. -/
-- [proof->req~predicate-unary-maps~1]
def transport (e : BendIsomorphism.Iso p t) (h : Inclusion p fa fb) : Inclusion t fa fb := fun a =>
  { support := e.image (h a).support
    target := (h a).target
    source_eq := (e.source_eq _ _ (e.image_related _)).symm.trans (h a).source_eq
    target_eq := (e.target_eq _ _ (e.image_related _)).symm.trans (h a).target_eq
    literal := (h a).literal
    unique := by
      intro y y' hy hy'
      let xs := e.back y y'
      exact e.same_out _ _ _ _ xs.property.1 xs.property.2
        ((h a).unique _ _ ((e.source_eq _ _ xs.property.1).trans hy)
          ((e.source_eq _ _ xs.property.2).trans hy')) }

-- [proof->req~predicate-unary-maps~1]
theorem transport_target (e : BendIsomorphism.Iso p t) (h : Inclusion p fa fb) (a : A) :
    (h.transport e a).target = (h a).target := rfl

-- [proof->req~predicate-unary-maps~1]
theorem transport_related (e : BendIsomorphism.Iso p t) (h : Inclusion p fa fb) (a : A) :
    e.relation (h a).support (h.transport e a).support := e.image_related _

end Inclusion

-- [proof->req~predicate-unary-maps~1]
theorem invariance {p : Presentation q I} {t : Presentation r J}
    (e : BendIsomorphism.Iso p t) (fa : A → U) (fb : B → U) :
    Nonempty (Inclusion p fa fb) ↔ Nonempty (Inclusion t fa fb) :=
  ⟨fun ⟨h⟩ => ⟨h.transport e⟩,fun ⟨h⟩ => ⟨h.transport e.symm⟩⟩

end DPGraph.BendInclusion
