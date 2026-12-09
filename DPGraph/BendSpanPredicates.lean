module

public import DPGraph.BendIsomorphism

/-!
# Inverse and triangle predicates on represented links

SoSyM B.1 Definition 2, B.2.1–2 and Table 3, with the accepted Q1 correction.
Inversion swaps endpoints without changing link identity. Composition keeps
the pair of component identities, including parallel paths with equal outer
endpoints. The native witnessed predicates correspond exactly to the ordinary
span meanings, with no finiteness or decidable-membership assumption.

The action theorems compare the constructed isomorphisms through the semantic
head bridges. They concern the actual returned witnesses, not only existence
of some isomorphism. This is a mathematical correspondence, not a verified
translation of Bend source.
-/

@[expose] public section

universe u v z w w' w'' w₁ w₂ w₃ i i' j j' k k'

namespace DPGraph.BendSpanPredicates

open BendSupport BendIsomorphism

variable {A : Type u} {B : Type v} {C : Type z}

-- [impl->req~span-inversion~1]
def inverse {q : Span.{u,v,w} A B} {I : Type i} (p : Presentation q I) :
    Presentation q.inverse I where
  key := p.key
  source_respects := p.target_respects
  target_respects := p.source_respects

-- [proof->req~span-inversion~1]
theorem inverse_inverse {q : Span.{u,v,w} A B} {I : Type i} (p : Presentation q I) :
    inverse (inverse p) = p := rfl

/-- Descent and inversion retain exactly the same represented head. -/
-- [proof->req~span-inversion~1]
noncomputable def inverseIso {q : Span.{u,v,w} A B} {I : Type i}
    (p : Presentation q I) : Span.Iso (inverse p).toSpan p.toSpan.inverse where
  equiv := Equiv.refl _
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~span-inversion~1]
theorem inverse_present {q : Span.{u,v,w} A B} {I : Type i}
    (p : Presentation q I) (h : q.Link) :
    (inverseIso p).equiv ((inverse p).present h) = p.present h := rfl

-- [proof->req~span-inversion~1]
theorem inverse_red {q : Span.{u,v,w} A B} {I : Type i}
    (p : Presentation q I) (b : B) (a : A) :
    (inverse p).toSpan.red b a ↔ p.toSpan.red a b := by
  rw [(inverseIso p).red_eq]
  exact Span.red_inverse p.toSpan b a

-- [impl->req~span-inversion~1]
def inverseMap {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {I : Type i} {I' : Type i'} {p : Presentation q I} {p' : Presentation q' I'}
    (e : Iso p p') : Iso (inverse p) (inverse p') where
  relation := e.relation
  forth := e.forth
  back := e.back
  source_eq := e.target_eq
  target_eq := e.source_eq
  same_out := e.same_out
  same_in := e.same_in

-- [proof->req~span-inversion~1]
theorem inverse_action {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {I : Type i} {I' : Type i'} {p : Presentation q I} {p' : Presentation q' I'}
    (e : Iso p p') (x : (inverse p).toSpan.Link) :
    (inverseIso p').equiv ((inverseMap e).toSpanIso.equiv x) =
      e.toSpanIso.inverse.equiv ((inverseIso p).equiv x) := rfl

section Composition

variable {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
  {r : Span.{v,z,w'} B C} {r' : Span.{v,z,w₂} B C}
  {I : Type i} {I' : Type i'} {J : Type j} {J' : Type j'}
  {p : Presentation q I} {p' : Presentation q' I'}
  {t : Presentation r J} {t' : Presentation r' J'}

/-- Pair lifts retain both component links and transport their matching witness. -/
-- [impl->req~span-composition~1]
def compose (e : Iso p p') (f : Iso t t') : Iso (p.comp t) (p'.comp t') where
  relation x y := e.relation x.val.1 y.val.1 ∧ f.relation x.val.2 y.val.2
  forth x x' :=
    let ls := e.forth x.val.1 x'.val.1
    let rs := f.forth x.val.2 x'.val.2
    let y : (q'.comp r').Link := ⟨(ls.val.1,rs.val.1),
      (e.target_eq _ _ ls.property.1).symm.trans
        (x.property.trans (f.source_eq _ _ rs.property.1))⟩
    let y' : (q'.comp r').Link := ⟨(ls.val.2,rs.val.2),
      (e.target_eq _ _ ls.property.2).symm.trans
        (x'.property.trans (f.source_eq _ _ rs.property.2))⟩
    ⟨(y,y'),⟨ls.property.1,rs.property.1⟩,⟨ls.property.2,rs.property.2⟩⟩
  back y y' :=
    let ls := e.back y.val.1 y'.val.1
    let rs := f.back y.val.2 y'.val.2
    let x : (q.comp r).Link := ⟨(ls.val.1,rs.val.1),
      (e.target_eq _ _ ls.property.1).trans
        (y.property.trans (f.source_eq _ _ rs.property.1).symm)⟩
    let x' : (q.comp r).Link := ⟨(ls.val.2,rs.val.2),
      (e.target_eq _ _ ls.property.2).trans
        (y'.property.trans (f.source_eq _ _ rs.property.2).symm)⟩
    ⟨(x,x'),⟨ls.property.1,rs.property.1⟩,⟨ls.property.2,rs.property.2⟩⟩
  source_eq _ _ h := e.source_eq _ _ h.1
  target_eq _ _ h := f.target_eq _ _ h.2
  same_out _ _ _ _ h h' he := Prod.ext
    (e.same_out _ _ _ _ h.1 h'.1 (congrArg Prod.fst he))
    (f.same_out _ _ _ _ h.2 h'.2 (congrArg Prod.snd he))
  same_in _ _ _ _ h h' he := Prod.ext
    (e.same_in _ _ _ _ h.1 h'.1 (congrArg Prod.fst he))
    (f.same_in _ _ _ _ h.2 h'.2 (congrArg Prod.snd he))

-- [proof->req~span-composition~1]
theorem composition_present (p : Presentation q I) (t : Presentation r J)
    (x : (q.comp r).Link) :
    (p.compositionIso t).equiv ((p.comp t).present x) = p.mapPath t x :=
  (p.mapPath_eq_iff t _ _).mpr ((p.comp t).key_representative ((p.comp t).present x))

/-- The lifted action agrees with componentwise action on the ordinary pullback. -/
-- [proof->req~span-composition~1]
theorem composition_action (e : Iso p p') (f : Iso t t')
    (x : (p.comp t).toSpan.Link) :
    (p'.compositionIso t').equiv ((compose e f).toSpanIso.equiv x) =
      (e.toSpanIso.comp f.toSpanIso).equiv ((p.compositionIso t).equiv x) := by
  obtain ⟨x,rfl⟩ := (p.comp t).present_surjective x
  let y := (compose e f).image x
  have hy := (compose e f).image_related x
  calc
    (p'.compositionIso t').equiv ((compose e f).toSpanIso.equiv ((p.comp t).present x)) =
        (p'.compositionIso t').equiv ((p'.comp t').present y) :=
      congrArg (p'.compositionIso t').equiv ((compose e f).action hy)
    _ = p'.mapPath t' y := composition_present p' t' y
    _ = (e.toSpanIso.comp f.toSpanIso).equiv (p.mapPath t x) := by
      apply Subtype.ext
      exact Prod.ext (e.action hy.1).symm (f.action hy.2).symm
    _ = (e.toSpanIso.comp f.toSpanIso).equiv ((p.compositionIso t).equiv ((p.comp t).present x)) :=
      congrArg (e.toSpanIso.comp f.toSpanIso).equiv (composition_present p t x).symm

end Composition

/-- Opposite spans have the same individual links after exchanging their legs. -/
-- [impl->req~predicate-inverse~1]
def Inverse {q : Span.{u,v,w} A B} {r : Span.{v,u,w'} B A}
    {I : Type i} {J : Type j} (p : Presentation q I) (t : Presentation r J) :=
  Iso (inverse p) t

/-- The direct side represents every composable pair, including repeated outputs. -/
-- [impl->req~predicate-commutation~1]
def Commutation {q : Span.{u,v,w} A B} {r : Span.{v,z,w'} B C}
    {s : Span.{u,z,w''} A C} {I : Type i} {J : Type j} {K : Type k}
    (p : Presentation q I) (t : Presentation r J) (z : Presentation s K) :=
  Iso (p.comp t) z

-- [proof->req~predicate-inverse~1]
theorem inverse_exact {q : Span.{u,v,w} A B} {r : Span.{v,u,w'} B A}
    {I : Type i} {J : Type j} (p : Presentation q I) (t : Presentation r J) :
    Nonempty (Inverse p t) ↔ Predicates.Inverse p.toSpan t.toSpan :=
  ⟨fun ⟨e⟩ => ⟨(inverseIso p).symm.trans e.toSpanIso⟩,
    fun ⟨e⟩ => ⟨ofSpanIso ((inverseIso p).trans e)⟩⟩

-- [proof->req~predicate-commutation~1]
theorem commutation_exact {q : Span.{u,v,w} A B} {r : Span.{v,z,w'} B C}
    {s : Span.{u,z,w''} A C} {I : Type i} {J : Type j} {K : Type k}
    (p : Presentation q I) (t : Presentation r J) (z : Presentation s K) :
    Nonempty (Commutation p t z) ↔ Predicates.Commutation p.toSpan t.toSpan z.toSpan :=
  ⟨fun ⟨e⟩ => ⟨(p.compositionIso t).symm.trans e.toSpanIso⟩,
    fun ⟨e⟩ => ⟨ofSpanIso ((p.compositionIso t).trans e)⟩⟩

-- [proof->req~predicate-inverse~1]
theorem inverse_reduction {q : Span.{u,v,w} A B} {r : Span.{v,u,w'} B A}
    {I : Type i} {J : Type j} {p : Presentation q I} {t : Presentation r J}
    (h : Inverse p t) (a : A) (b : B) : p.toSpan.red a b ↔ t.toSpan.red b a := by
  rw [← h.red_eq]
  exact (inverse_red p b a).symm

/-- Commutation implies relational equality; the converse can forget parallel paths. -/
-- [proof->req~predicate-commutation~1]
-- [proof->req~span-relation-composition~1]
theorem commutation_reduction {q : Span.{u,v,w} A B} {r : Span.{v,z,w'} B C}
    {s : Span.{u,z,w''} A C} {I : Type i} {J : Type j} {K : Type k}
    {p : Presentation q I} {t : Presentation r J} {d : Presentation s K}
    (h : Commutation p t d) : relationComp p.toSpan.red t.toSpan.red = d.toSpan.red :=
  (p.comp_red t).symm.trans h.red_eq

-- [proof->req~predicate-inverse~1]
def inverseSymm {q : Span.{u,v,w} A B} {r : Span.{v,u,w'} B A}
    {I : Type i} {J : Type j} {p : Presentation q I} {t : Presentation r J}
    (h : Inverse p t) : Inverse t p := (inverseMap h).symm

-- [proof->req~predicate-inverse~1]
theorem inverse_symmetry {q : Span.{u,v,w} A B} {r : Span.{v,u,w'} B A}
    {I : Type i} {J : Type j} (p : Presentation q I) (t : Presentation r J) :
    Nonempty (Inverse p t) ↔ Nonempty (Inverse t p) :=
  ⟨fun ⟨h⟩ => ⟨inverseSymm h⟩,fun ⟨h⟩ => ⟨inverseSymm h⟩⟩

-- [proof->req~predicate-inverse~1]
def inverseTransport {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {r : Span.{v,u,w'} B A} {r' : Span.{v,u,w₂} B A}
    {I : Type i} {I' : Type i'} {J : Type j} {J' : Type j'}
    {p : Presentation q I} {p' : Presentation q' I'}
    {t : Presentation r J} {t' : Presentation r' J'}
    (e : Iso p p') (f : Iso t t') (h : Inverse p t) : Inverse p' t' :=
  (inverseMap e).symm.trans (h.trans f)

-- [proof->req~predicate-inverse~1]
theorem inverse_iff {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {r : Span.{v,u,w'} B A} {r' : Span.{v,u,w₂} B A}
    {I : Type i} {I' : Type i'} {J : Type j} {J' : Type j'}
    {p : Presentation q I} {p' : Presentation q' I'}
    {t : Presentation r J} {t' : Presentation r' J'}
    (e : Iso p p') (f : Iso t t') : Nonempty (Inverse p t) ↔ Nonempty (Inverse p' t') :=
  ⟨fun ⟨h⟩ => ⟨inverseTransport e f h⟩,
    fun ⟨h⟩ => ⟨inverseTransport e.symm f.symm h⟩⟩

-- [proof->req~predicate-commutation~1]
def commutationTransport {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {r : Span.{v,z,w'} B C} {r' : Span.{v,z,w₂} B C}
    {s : Span.{u,z,w''} A C} {s' : Span.{u,z,w₃} A C}
    {I : Type i} {I' : Type i'} {J : Type j} {J' : Type j'} {K : Type k} {K' : Type k'}
    {p : Presentation q I} {p' : Presentation q' I'}
    {t : Presentation r J} {t' : Presentation r' J'}
    {d : Presentation s K} {d' : Presentation s' K'}
    (e : Iso p p') (f : Iso t t') (g : Iso d d') (h : Commutation p t d) :
    Commutation p' t' d' := (compose e f).symm.trans (h.trans g)

-- [proof->req~predicate-commutation~1]
theorem commutation_iff {q : Span.{u,v,w} A B} {q' : Span.{u,v,w₁} A B}
    {r : Span.{v,z,w'} B C} {r' : Span.{v,z,w₂} B C}
    {s : Span.{u,z,w''} A C} {s' : Span.{u,z,w₃} A C}
    {I : Type i} {I' : Type i'} {J : Type j} {J' : Type j'} {K : Type k} {K' : Type k'}
    {p : Presentation q I} {p' : Presentation q' I'}
    {t : Presentation r J} {t' : Presentation r' J'}
    {d : Presentation s K} {d' : Presentation s' K'}
    (e : Iso p p') (f : Iso t t') (g : Iso d d') :
    Nonempty (Commutation p t d) ↔ Nonempty (Commutation p' t' d') :=
  ⟨fun ⟨h⟩ => ⟨commutationTransport e f g h⟩,
    fun ⟨h⟩ => ⟨commutationTransport e.symm f.symm g.symm h⟩⟩

end DPGraph.BendSpanPredicates
