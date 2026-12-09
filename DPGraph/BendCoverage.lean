module

public import DPGraph.BendIsomorphism
public import DPGraph.BendPredicateSignature

/-!
# Cover and common-target disjointness

SoSyM Table 3, §6.1.2/Figure 21, B.1 Definition 2, and the accepted Q8
correction. Cover returns an actual member index and support link for every
target object. Disjointness compares target values and concludes equality of
member indices. Neither meaning depends on source inequality or set-valuedness.

Support identity keys may identify duplicate certificates but not alter their
endpoints. Passing to the represented heads preserves both meanings exactly.
The family sources, supports and identity carriers may all depend on the index;
only the family arity is finite in the bridge to the existing predicate vocabulary.
This is mathematical correspondence, not a verified source translation.
-/

@[expose] public section

universe s t u v w w' i j

namespace DPGraph.BendCoverage

open BendSupport BendIsomorphism
open BendPredicateSignature (Index indexEquiv)

variable {S : Type s} {A : S → Type u} {B : Type v}
  {q : ∀ a, Span.{u,v,w} (A a) B}

-- [impl->req~predicate-cover~1]
def Witness (q : ∀ a, Span.{u,v,w} (A a) B) (b : B) :=
  Σ a : S, {h : (q a).Link // (q a).target h = b}

-- [impl->req~predicate-cover~1]
def Cover (q : ∀ a, Span.{u,v,w} (A a) B) := ∀ b : B, Witness q b

-- [impl->req~predicate-disjointness~1]
def Disjoint (q : ∀ a, Span.{u,v,w} (A a) B) : Prop :=
  ∀ a a' (h : (q a).Link) (h' : (q a').Link),
    (q a).target h = (q a').target h' → a = a'

-- [proof->req~predicate-cover~1]
theorem cover_witnesses : Nonempty (Cover q) ↔ ∀ b, ∃ a h, (q a).target h = b := by
  constructor
  · rintro ⟨h⟩ b
    exact ⟨(h b).1,(h b).2.val,(h b).2.property⟩
  · intro h
    classical
    exact ⟨fun b => ⟨Classical.choose (h b),
      Classical.choose (Classical.choose_spec (h b)),
      Classical.choose_spec (Classical.choose_spec (h b))⟩⟩

section Presentation

variable {I : S → Type i} (p : ∀ a, Presentation (q a) (I a))

/-- The actual support witness maps to its represented identity, at the same index. -/
-- [proof->req~predicate-cover~1]
def presentWitness {b : B} (x : Witness q b) : Witness (fun a => (p a).toSpan) b :=
  ⟨x.1,(p x.1).present x.2.val,((p x.1).target_present x.2.val).trans x.2.property⟩

-- [proof->req~predicate-cover~1]
theorem presentWitness_index {b : B} (x : Witness q b) : (presentWitness p x).1 = x.1 := rfl

-- [proof->req~span-representation~1]
theorem presentWitness_key {b : B} (x : Witness q b) :
    (presentWitness p x).2.val.val = (p x.1).key x.2.val := rfl

noncomputable def supportWitness {b : B} (x : Witness (fun a => (p a).toSpan) b) : Witness q b :=
  ⟨x.1,(p x.1).representative x.2.val,x.2.property⟩

-- [proof->req~predicate-cover~1]
def coverPresent (h : Cover q) : Cover (fun a => (p a).toSpan) := fun b => presentWitness p (h b)

noncomputable def coverSupport (h : Cover (fun a => (p a).toSpan)) : Cover q :=
  fun b => supportWitness p (h b)

-- [proof->req~predicate-cover~1]
theorem cover_present_iff : Nonempty (Cover q) ↔ Nonempty (Cover (fun a => (p a).toSpan)) :=
  ⟨fun ⟨h⟩ => ⟨coverPresent p h⟩,fun ⟨h⟩ => ⟨coverSupport p h⟩⟩

-- [proof->req~predicate-disjointness~1]
theorem disjoint_present_iff : Disjoint q ↔ Disjoint (fun a => (p a).toSpan) := by
  constructor
  · intro h a a' x y he
    exact h a a' ((p a).representative x) ((p a').representative y) he
  · intro h a a' x y he
    exact h a a' ((p a).present x) ((p a').present y)
      (((p a).target_present x).trans (he.trans ((p a').target_present y).symm))

end Presentation

section Reindex

variable {T : Type t} (e : S ≃ T)

-- [proof->req~predicate-cover~1]
def reindexWitness {b : B} (x : Witness q b) : Witness (fun a => q (e.symm a)) b := by
  rcases x with ⟨a,h,hh⟩
  refine ⟨e a,?_⟩
  change {h : (q (e.symm (e a))).Link // (q (e.symm (e a))).target h = b}
  rw [e.symm_apply_apply a]
  exact ⟨h,hh⟩

def unreindexWitness {b : B} (x : Witness (fun a => q (e.symm a)) b) : Witness q b :=
  ⟨e.symm x.1,x.2⟩

-- [proof->req~predicate-cover~1]
theorem cover_reindex_iff : Nonempty (Cover q) ↔ Nonempty (Cover (fun a => q (e.symm a))) :=
  ⟨fun ⟨h⟩ => ⟨fun b => reindexWitness e (h b)⟩,
    fun ⟨h⟩ => ⟨fun b => unreindexWitness e (h b)⟩⟩

-- [proof->req~predicate-disjointness~1]
theorem disjoint_reindex_iff : Disjoint q ↔ Disjoint (fun a => q (e.symm a)) := by
  constructor
  · intro h a a' x y he
    exact e.symm.injective (h _ _ x y he)
  · intro h a a' x y he
    apply e.injective
    have hh := h (e a) (e a')
    change ∀ (x : (q (e.symm (e a))).Link) (y : (q (e.symm (e a'))).Link),
      (q (e.symm (e a))).target x = (q (e.symm (e a'))).target y → e a = e a' at hh
    rw [e.symm_apply_apply a,e.symm_apply_apply a'] at hh
    exact hh x y he

end Reindex

section Finite

variable {n : Nat} {A : Fin n → Type u} {q : ∀ a, Span.{u,v,w} (A a) B}

-- [proof->req~predicate-cover~1]
theorem cover_meaning : Nonempty (Cover q) ↔ Predicates.Cover q := cover_witnesses

/-- The positive law is constructive: only structural family indices are decided. -/
-- [proof->req~predicate-disjointness~1]
theorem disjoint_meaning : Disjoint q ↔ Predicates.Disjoint q := by
  constructor
  · intro h a a' hne x y he
    exact hne (h a a' x y he)
  · intro h a a' x y he
    by_cases ha : a = a'
    · exact ha
    · exact False.elim (h a a' ha x y he)

-- [proof->req~predicate-cover~1]
theorem cover_exact {I : Fin n → Type i} (p : ∀ a, Presentation (q a) (I a)) :
    Nonempty (Cover q) ↔ Predicates.Cover (fun a => (p a).toSpan) :=
  (cover_present_iff p).trans cover_meaning

-- [proof->req~predicate-disjointness~1]
theorem disjoint_exact {I : Fin n → Type i} (p : ∀ a, Presentation (q a) (I a)) :
    Disjoint q ↔ Predicates.Disjoint (fun a => (p a).toSpan) :=
  (disjoint_present_iff p).trans disjoint_meaning

end Finite

section Structural

variable {n : Nat} {A : Index n → Type u} {q : ∀ a, Span.{u,v,w} (A a) B}
  {I : Index n → Type i} (p : ∀ a, Presentation (q a) (I a))

/-- Every dependent native member family is represented over the ordinary finite index. -/
noncomputable def family (a : Fin n) : Span (A ((indexEquiv n).symm a)) B :=
  (p ((indexEquiv n).symm a)).toSpan

-- [proof->req~predicate-cover~1]
theorem index_cover_exact : Nonempty (Cover q) ↔ Predicates.Cover (family p) :=
  (cover_present_iff p).trans ((cover_reindex_iff (indexEquiv n)).trans cover_meaning)

-- [proof->req~predicate-disjointness~1]
theorem index_disjoint_exact : Disjoint q ↔ Predicates.Disjoint (family p) :=
  (disjoint_present_iff p).trans ((disjoint_reindex_iff (indexEquiv n)).trans disjoint_meaning)

end Structural

-- [proof->req~predicate-cover~1]
theorem cover_zero {A : Index 0 → Type u} (q : ∀ a, Span.{u,v,w} (A a) B) :
    Nonempty (Cover q) ↔ IsEmpty B :=
  ⟨fun ⟨h⟩ => ⟨fun b => nomatch (h b).1⟩,
    fun h => ⟨fun b => False.elim (h.false b)⟩⟩

-- [proof->req~predicate-disjointness~1]
theorem disjoint_zero {A : Index 0 → Type u} (q : ∀ a, Span.{u,v,w} (A a) B) : Disjoint q :=
  fun a => nomatch a

section Invariance

variable {r : ∀ a, Span.{u,v,w'} (A a) B}
  {I : S → Type i} {J : S → Type j}
  {p : ∀ a, Presentation (q a) (I a)} {t : ∀ a, Presentation (r a) (J a)}

/-- Two live member isomorphisms can be retrieved in one affine call. The fixed
families determine their types; retrievals need not select the same relabeling. -/
def Isos (p : ∀ a, Presentation (q a) (I a)) (t : ∀ a, Presentation (r a) (J a)) :=
  ∀ a a' : S, Iso (p a) (t a) × Iso (p a') (t a')

/-- Pairwise retrieval adds no mathematical assumption to independent member
isomorphisms. This does not assert a native duplication of an affine selector. -/
-- [proof->req~span-representation~1]
theorem isos_exact : Nonempty (Isos p t) ↔
    ∀ a, Nonempty (Span.Iso (p a).toSpan (t a).toSpan) := by
  constructor
  · rintro ⟨e⟩ a
    exact ⟨(e a a).1.toSpanIso⟩
  · intro h
    classical
    exact ⟨fun a a' =>
      (ofSpanIso (Classical.choice (h a)),ofSpanIso (Classical.choice (h a')))⟩

def Isos.symm (e : Isos p t) : Isos t p := fun a a' =>
  let pair := e a a'
  (pair.1.symm,pair.2.symm)

/-- The chosen member and its actual returned support are retained. -/
-- [proof->req~predicate-cover~1]
def transportWitness (e : Isos p t) {b : B} (x : Witness q b) : Witness r b :=
  let f := (e x.1 x.1).1
  ⟨x.1,f.image x.2.val,(f.target_eq _ _ (f.image_related x.2.val)).symm.trans x.2.property⟩

-- [proof->req~predicate-cover~1]
theorem transportWitness_index (e : Isos p t) {b : B} (x : Witness q b) :
    (transportWitness e x).1 = x.1 := rfl

-- [proof->req~predicate-cover~1]
theorem transportWitness_related (e : Isos p t) {b : B} (x : Witness q b) :
    (e x.1 x.1).1.relation x.2.val (transportWitness e x).2.val :=
  (e x.1 x.1).1.image_related x.2.val

-- [proof->req~span-representation~1]
theorem transportWitness_action (e : Isos p t) {b : B} (x : Witness q b) :
    (e x.1 x.1).1.toSpanIso.equiv ((p x.1).present x.2.val) =
      (t x.1).present (transportWitness e x).2.val :=
  (e x.1 x.1).1.action (transportWitness_related e x)

-- [proof->req~predicate-cover~1]
def coverForward (e : Isos p t) (h : Cover q) : Cover r := fun b => transportWitness e (h b)

-- [proof->req~predicate-cover~1]
def coverBackward (e : Isos p t) (h : Cover r) : Cover q := coverForward e.symm h

-- [proof->req~predicate-cover~1]
theorem cover_iff (e : Isos p t) : Nonempty (Cover q) ↔ Nonempty (Cover r) :=
  ⟨fun ⟨h⟩ => ⟨coverForward e h⟩,fun ⟨h⟩ => ⟨coverBackward e h⟩⟩

-- [proof->req~predicate-disjointness~1]
theorem disjointForward (e : Isos p t) (h : Disjoint q) : Disjoint r := by
  intro a a' x y he
  let pair := e a a'
  exact h a a' (pair.1.preimage x) (pair.2.preimage y)
    ((pair.1.target_eq _ _ (pair.1.preimage_related x)).trans
      (he.trans (pair.2.target_eq _ _ (pair.2.preimage_related y)).symm))

-- [proof->req~predicate-disjointness~1]
theorem disjointBackward (e : Isos p t) (h : Disjoint r) : Disjoint q := disjointForward e.symm h

-- [proof->req~predicate-disjointness~1]
theorem disjoint_iff (e : Isos p t) : Disjoint q ↔ Disjoint r :=
  ⟨disjointForward e,disjointBackward e⟩

end Invariance

end DPGraph.BendCoverage
