module

public import DPGraph.BendIsomorphism
public import DPGraph.BendPredicateSignature

/-!
# Bag-sensitive keys on represented source fibers

SoSyM Table 3 key, Figure 21c, and B.1 Definitions 1–5/Theorems 1–2.
Fiber supports carry live source ownership and retain their original semantic
link keys. Target-preserving fiber isomorphisms compare whole bags, including
parallel links with equal target values. No totality, single-valuedness or
set-valuedness is assumed.

The exact mathematical bridges cover arbitrary dependent target, support and
identity carriers. Pairwise evidence supplies the two member isomorphisms needed
by native affine transport without strengthening the semantic premise. This is
mathematical correspondence, not a verified translation of Bend source.
-/

@[expose] public section

universe s u v w w' i j

namespace DPGraph.BendBagKey

open BendSupport BendIsomorphism
open BendPredicateSignature (Index indexEquiv)

variable {A : Type u} {B : Type v}
  {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B} {I : Type i} {J : Type j}

-- [impl->req~span-family-correspondence~1]
def fiberSpan (q : Span.{u,v,w} A B) (a : A) : Span.{0,v,w} Unit B where
  Link := q.toFamily.Index a
  source _ := ()
  target x := q.target x.val

-- [impl->req~span-family-correspondence~1]
def fiber (p : Presentation q I) (a : A) : Presentation (fiberSpan q a) I where
  key x := p.key x.val
  source_respects _ _ _ := rfl
  target_respects x y he := p.target_respects x.val y.val he

/-- The represented fiber head is exactly the restricted image of original keys. -/
-- [proof->req~span-family-correspondence~1]
def restrictedHeadEquiv (p : Presentation q I) (a : A) :
    (fiber p a).toSpan.Link ≃ BendUnary.Fiber p a where
  toFun x := ⟨x.val,by obtain ⟨h,hk⟩ := x.property; exact ⟨h.val,h.property,hk⟩⟩
  invFun x := ⟨x.val,by obtain ⟨h,hs,hk⟩ := x.property; exact ⟨⟨h,hs⟩,hk⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def fiberHeadEquiv (p : Presentation q I) (a : A) :
    (fiber p a).toSpan.Link ≃ p.toSpan.toFamily.Index a :=
  (restrictedHeadEquiv p a).trans (BendUnary.fiberEquiv p a)

def presentFiber (p : Presentation q I) (a : A) (x : q.toFamily.Index a) :
    p.toSpan.toFamily.Index a :=
  ⟨p.present x.val,(p.source_present x.val).trans x.property⟩

-- [proof->req~span-family-correspondence~1]
theorem fiberHead_present (p : Presentation q I) (a : A) (x : q.toFamily.Index a) :
    fiberHeadEquiv p a ((fiber p a).present x) = presentFiber p a x :=
  Subtype.ext (Subtype.ext rfl)

-- [proof->req~span-family-correspondence~1]
noncomputable def fiberIso (p : Presentation q I) (a : A) :
    Span.Iso (fiber p a).toSpan (fiberSpan p.toSpan a) where
  equiv := fiberHeadEquiv p a
  source_eq _ := rfl
  target_eq x := by
    obtain ⟨x,rfl⟩ := (fiber p a).present_surjective x
    exact (congrArg (fun z => p.toSpan.target z.val) (fiberHead_present p a x)).trans
      ((p.target_present x.val).trans ((fiber p a).target_present x).symm)

-- [proof->req~span-family-correspondence~1]
theorem fiberIso_present (p : Presentation q I) (a : A) (x : q.toFamily.Index a) :
    (fiberIso p a).equiv ((fiber p a).present x) = presentFiber p a x :=
  fiberHead_present p a x

/-- This also permits fibers from different span presentations. -/
-- [impl->req~predicate-key~1]
def BagEquiv (p : Presentation q I) (a : A) (t : Presentation r J) (b : A) :=
  Iso (fiber p a) (fiber t b)

-- [proof->req~predicate-key~1]
noncomputable def bagToSpanIso {p : Presentation q I} {t : Presentation r J} {a b : A}
    (e : BagEquiv p a t b) : Span.Iso (fiberSpan p.toSpan a) (fiberSpan t.toSpan b) :=
  (fiberIso p a).symm.trans (e.toSpanIso.trans (fiberIso t b))

noncomputable def bagFromSpanIso {p : Presentation q I} {t : Presentation r J} {a b : A}
    (e : Span.Iso (fiberSpan p.toSpan a) (fiberSpan t.toSpan b)) : BagEquiv p a t b :=
  ofSpanIso ((fiberIso p a).trans (e.trans (fiberIso t b).symm))

-- [proof->req~predicate-key~1]
theorem bag_span_exact (p : Presentation q I) (t : Presentation r J) (a b : A) :
    Nonempty (BagEquiv p a t b) ↔
      Nonempty (Span.Iso (fiberSpan p.toSpan a) (fiberSpan t.toSpan b)) :=
  ⟨fun ⟨e⟩ => ⟨bagToSpanIso e⟩,fun ⟨e⟩ => ⟨bagFromSpanIso e⟩⟩

-- [proof->req~span-family-correspondence~1]
theorem bagSpan_action {p : Presentation q I} {t : Presentation r J} {a b : A}
    (e : BagEquiv p a t b) (x : (fiber p a).toSpan.Link) :
    (bagToSpanIso e).equiv ((fiberIso p a).equiv x) =
      (fiberIso t b).equiv (e.toSpanIso.equiv x) := by
  change (fiberIso t b).equiv (e.toSpanIso.equiv
    ((fiberIso p a).equiv.symm ((fiberIso p a).equiv x))) = _
  rw [(fiberIso p a).equiv.symm_apply_apply]

-- [proof->req~predicate-key~1]
theorem bag_action {p : Presentation q I} {t : Presentation r J} {a b : A}
    (e : BagEquiv p a t b) {x : q.toFamily.Index a} {y : r.toFamily.Index b}
    (h : e.relation x y) :
    (bagToSpanIso e).equiv (presentFiber p a x) = presentFiber t b y := by
  rw [← fiberIso_present p a x,bagSpan_action,e.action h,fiberIso_present]

-- [proof->req~predicate-key~1]
theorem bag_exact (p : Presentation q I) (a b : A) :
    Nonempty (BagEquiv p a p b) ↔ Nonempty (Predicates.BagEquiv p.toSpan a b) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨(bagToSpanIso e).equiv,(bagToSpanIso e).target_eq⟩⟩
  · rintro ⟨e⟩
    exact ⟨bagFromSpanIso ⟨e.equiv,fun _ => rfl,e.target_eq⟩⟩

/-- Source ownership is transported along each actual returned support. -/
-- [proof->req~span-family-correspondence~1]
def fiberMap {p : Presentation q I} {t : Presentation r J} (e : Iso p t) (a : A) :
    BagEquiv p a t a where
  relation x y := e.relation x.val y.val
  forth x x' :=
    let pair := e.forth x.val x'.val
    let y : r.toFamily.Index a :=
      ⟨pair.val.1,(e.source_eq _ _ pair.property.1).symm.trans x.property⟩
    let y' : r.toFamily.Index a :=
      ⟨pair.val.2,(e.source_eq _ _ pair.property.2).symm.trans x'.property⟩
    ⟨(y,y'),pair.property⟩
  back y y' :=
    let pair := e.back y.val y'.val
    let x : q.toFamily.Index a :=
      ⟨pair.val.1,(e.source_eq _ _ pair.property.1).trans y.property⟩
    let x' : q.toFamily.Index a :=
      ⟨pair.val.2,(e.source_eq _ _ pair.property.2).trans y'.property⟩
    ⟨(x,x'),pair.property⟩
  source_eq _ _ _ := rfl
  target_eq _ _ h := e.target_eq _ _ h
  same_out _ _ _ _ h h' he := e.same_out _ _ _ _ h h' he
  same_in _ _ _ _ h h' he := e.same_in _ _ _ _ h h' he

-- [proof->req~span-family-correspondence~1]
theorem ordinaryFiber_action {p : Presentation q I} {t : Presentation r J}
    (e : Iso p t) (a : A) {x : q.toFamily.Index a} {y : r.toFamily.Index a}
    (h : e.relation x.val y.val) :
    e.toSpanIso.fiberEquiv a (presentFiber p a x) = presentFiber t a y :=
  Subtype.ext (e.action h)

/-- The native fiber lift is exactly the ordinary action on every represented fiber link. -/
-- [proof->req~span-family-correspondence~1]
theorem fiberMap_action {p : Presentation q I} {t : Presentation r J}
    (e : Iso p t) (a : A) (x : (fiber p a).toSpan.Link) :
    (fiberIso t a).equiv ((fiberMap e a).toSpanIso.equiv x) =
      e.toSpanIso.fiberEquiv a ((fiberIso p a).equiv x) := by
  obtain ⟨x,rfl⟩ := (fiber p a).present_surjective x
  let y : r.toFamily.Index a :=
    ⟨e.image x.val,(e.source_eq _ _ (e.image_related x.val)).symm.trans x.property⟩
  have hy : (fiberMap e a).relation x y := e.image_related x.val
  change fiberHeadEquiv t a ((fiberMap e a).toSpanIso.equiv ((fiber p a).present x)) =
    e.toSpanIso.fiberEquiv a (fiberHeadEquiv p a ((fiber p a).present x))
  exact (congrArg (fiberHeadEquiv t a) ((fiberMap e a).action hy)).trans
    ((fiberHead_present t a y).trans ((ordinaryFiber_action e a hy).symm.trans
      (congrArg (e.toSpanIso.fiberEquiv a) (fiberHead_present p a x).symm)))

section Family

variable {N : Type s} {B : N → Type v}
  {q : ∀ n, Span.{u,v,w} A (B n)} {r : ∀ n, Span.{u,v,w'} A (B n)}
  {I : N → Type i} {J : N → Type j}

-- [impl->req~predicate-key~1]
def AllBags (p : ∀ n, Presentation (q n) (I n)) (a b : A) :=
  ∀ n : N, BagEquiv (p n) a (p n) b

-- [impl->req~predicate-key~1]
def Key (p : ∀ n, Presentation (q n) (I n)) : Prop :=
  ∀ a b : A, AllBags p a b → a = b

/-- Live bag witnesses and ordinary inhabited bag equivalences have the same
mathematical meaning. Selecting witnesses uses only Lean's existing choice. -/
-- [proof->req~predicate-key~1]
theorem key_characterization (p : ∀ n, Presentation (q n) (I n)) :
    Key p ↔ ∀ a b, (∀ n, Nonempty (Predicates.BagEquiv (p n).toSpan a b)) → a = b := by
  constructor
  · intro h a b bags
    classical
    exact h a b (fun n => Classical.choice ((bag_exact (p n) a b).mpr (bags n)))
  · intro h a b bags
    exact h a b (fun n => (bag_exact (p n) a b).mp ⟨bags n⟩)

/-- Two isomorphisms at a member support the two source-fiber transports. -/
def Isos (p : ∀ n, Presentation (q n) (I n)) (t : ∀ n, Presentation (r n) (J n)) :=
  ∀ n : N, Iso (p n) (t n) × Iso (p n) (t n)

/-- The two witnesses need not choose the same relabeling. Their existence is
exactly the ordinary independent member-isomorphism premise. -/
-- [proof->req~span-representation~1]
theorem isos_exact {p : ∀ n, Presentation (q n) (I n)} {t : ∀ n, Presentation (r n) (J n)} :
    Nonempty (Isos p t) ↔ ∀ n, Nonempty (Span.Iso (p n).toSpan (t n).toSpan) := by
  constructor
  · rintro ⟨e⟩ n
    exact ⟨(e n).1.toSpanIso⟩
  · intro h
    classical
    exact ⟨fun n => (ofSpanIso (Classical.choice (h n)),ofSpanIso (Classical.choice (h n)))⟩

def Isos.symm {p : ∀ n, Presentation (q n) (I n)} {t : ∀ n, Presentation (r n) (J n)}
    (e : Isos p t) : Isos t p := fun n =>
  let pair := e n
  (pair.1.symm,pair.2.symm)

end Family

/-- Compose complete bag bijections through the two independently selected member actions. -/
-- [proof->req~predicate-key~1]
def transportBagBack {p : Presentation q I} {t : Presentation r J} {a b : A}
    (e f : Iso p t) (h : BagEquiv t a t b) : BagEquiv p a p b :=
  (fiberMap e a).trans (h.trans (fiberMap f b).symm)

section FamilyInvariance

variable {N : Type s} {B : N → Type v}
  {q : ∀ n, Span.{u,v,w} A (B n)} {r : ∀ n, Span.{u,v,w'} A (B n)}
  {I : N → Type i} {J : N → Type j}
  {p : ∀ n, Presentation (q n) (I n)} {t : ∀ n, Presentation (r n) (J n)}

-- [proof->req~predicate-key~1]
theorem keyForward (e : Isos p t) (h : Key p) : Key t :=
  fun a b bags => h a b (fun n =>
    let pair := e n
    transportBagBack pair.1 pair.2 (bags n))

-- [proof->req~predicate-key~1]
theorem keyBackward (e : Isos p t) (h : Key t) : Key p := keyForward e.symm h

-- [proof->req~predicate-key~1]
theorem key_iff (e : Isos p t) : Key p ↔ Key t := ⟨keyForward e,keyBackward e⟩

end FamilyInvariance

-- [proof->req~predicate-key~1]
theorem key_exact {n : Nat} {B : Fin n → Type v} {q : ∀ a, Span.{u,v,w} A (B a)}
    {I : Fin n → Type i} (p : ∀ a, Presentation (q a) (I a)) :
    Key p ↔ Predicates.Key (fun a => (p a).toSpan) := key_characterization p

/-- Every dependent structural-index family has exactly the ordinary finite-family meaning. -/
-- [proof->req~predicate-key~1]
theorem index_key_exact {n : Nat} {B : Index n → Type v}
    {q : ∀ a, Span.{u,v,w} A (B a)} {I : Index n → Type i}
    (p : ∀ a, Presentation (q a) (I a)) :
    Key p ↔ Predicates.Key (fun a : Fin n => (p ((indexEquiv n).symm a)).toSpan) := by
  constructor
  · intro h a b bags
    apply (key_characterization p).mp h a b
    intro k
    have hk := bags (indexEquiv n k)
    change Nonempty (Predicates.BagEquiv (p ((indexEquiv n).symm (indexEquiv n k))).toSpan a b) at hk
    rw [(indexEquiv n).symm_apply_apply k] at hk
    exact hk
  · intro h
    apply (key_characterization p).mpr
    intro a b bags
    exact h a b (fun k => bags ((indexEquiv n).symm k))

-- [proof->req~predicate-key~1]
theorem key_zero {B : Index 0 → Type v} {q : ∀ a, Span.{u,v,w} A (B a)}
    {I : Index 0 → Type i} (p : ∀ a, Presentation (q a) (I a)) :
    Key p ↔ Subsingleton A :=
  ⟨fun h => ⟨fun a b => h a b (fun n => nomatch n)⟩,
    fun h a b _ => @Subsingleton.elim A h a b⟩

end DPGraph.BendBagKey
