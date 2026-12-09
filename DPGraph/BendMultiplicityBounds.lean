module

public import DPGraph.BendBagKey
public import DPGraph.BendSpanPredicates
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cardinal multiplicity on represented link identities

SoSyM Table 3 multiplicity, B.1 Definitions 1–5, and the accepted cardinal-bound
contract. A coherent batch witnesses one fixed relation on any finite table of
supports. Its global key laws express an injection of represented identities;
the bidirectional version expresses an ordinary span isomorphism. Batch size is
unbounded while the semantic carriers remain arbitrary. Duplicate supports do
not increase cardinality, and infinity is never assigned cardinality zero.

Lean's existing choice constructs mathematical presentations from ordinary maps.
The native proofs use live finite tables and do not evaluate erased function
descriptions. A native batch isomorphism projects to the earlier pair interface;
no native conversion from an affine pair callback to arbitrary batches is claimed.
This is mathematical correspondence, not a verified source translation.
-/

@[expose] public section

universe u v w w' w'' i j k h h' h''

namespace DPGraph.BendMultiplicityBounds

open BendSupport
open BendPredicateSignature (Index indexEquiv)

/-- Finite tables have exactly the native empty/cell observations. -/
abbrev Table (H : Type h) (n : Nat) := Fin n → H

def tableEmpty (H : Type h) : Table H 0 ≃ Unit where
  toFun _ := ()
  invFun _ := Fin.elim0
  left_inv _f := funext fun i => Fin.elim0 i
  right_inv _ := rfl

def tableCell (H : Type h) (n : Nat) : Table H (n+1) ≃ H × Table H n where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _f := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := rfl

/-- One relation governs every size and every selected support. -/
def Batch {H : Type h} {K : Type h'} (R : H → K → Prop) :=
  ∀ n (xs : Table H n), { ys : Table K n // ∀ i, R (xs i) (ys i) }

abbrev Head {H : Type h} {I : Type i} (f : H → I) := { i // ∃ h, f h = i }

def present {H : Type h} {I : Type i} (f : H → I) (x : H) : Head f := ⟨f x,x,rfl⟩

noncomputable def representative {H : Type h} {I : Type i} (f : H → I) (x : Head f) : H :=
  Classical.choose x.property

theorem key_representative {H : Type h} {I : Type i} (f : H → I) (x : Head f) :
    f (representative f x) = x.val := Classical.choose_spec x.property

theorem present_surjective {H : Type h} {I : Type i} (f : H → I) :
    Function.Surjective (present f) :=
  fun x => ⟨representative f x,Subtype.ext (key_representative f x)⟩

-- [impl->req~predicate-multiplicity~1]
structure Embedding {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    (f : H → I) (g : K → J) where
  relation : H → K → Prop
  forth : Batch relation
  same_out : ∀ x x' y y', relation x y → relation x' y' → f x = f x' → g y = g y'
  same_in : ∀ x x' y y', relation x y → relation x' y' → g y = g y' → f x = f x'

namespace Embedding

variable {H : Type h} {K : Type h'} {L : Type h''}
  {I : Type i} {J : Type j} {N : Type k} {f : H → I} {g : K → J} {l : L → N}

def image (e : Embedding f g) (x : H) : K := (e.forth 1 (fun _ => x)).val 0

theorem image_related (e : Embedding f g) (x : H) : e.relation x (e.image x) :=
  (e.forth 1 (fun _ => x)).property 0

-- [proof->req~predicate-multiplicity~1]
noncomputable def toEmbedding (e : Embedding f g) : Head f ↪ Head g where
  toFun x := present g (e.image (representative f x))
  inj' := by
    intro x y he
    apply Subtype.ext
    exact (key_representative f x).symm.trans
      ((e.same_in _ _ _ _ (e.image_related _) (e.image_related _) (congrArg Subtype.val he)).trans
        (key_representative f y))

-- [proof->req~predicate-multiplicity~1]
theorem action (e : Embedding f g) {x : H} {y : K} (h : e.relation x y) :
    e.toEmbedding (present f x) = present g y := by
  apply Subtype.ext
  exact e.same_out _ _ _ _ (e.image_related _) h (key_representative f (present f x))

-- [proof->req~predicate-multiplicity~1]
theorem batch_action (e : Embedding f g) (n : Nat) (xs : Table H n) (i : Fin n) :
    e.toEmbedding (present f (xs i)) = present g ((e.forth n xs).val i) :=
  e.action ((e.forth n xs).property i)

/-- Semantic action is exact, without requiring a saturated raw support relation. -/
def Relates (e : Embedding f g) (x : Head f) (y : Head g) : Prop :=
  ∃ a b, e.relation a b ∧ present f a = x ∧ present g b = y

-- [proof->req~predicate-multiplicity~1]
theorem relates_iff_action (e : Embedding f g) (x : Head f) (y : Head g) :
    e.Relates x y ↔ e.toEmbedding x = y := by
  constructor
  · rintro ⟨a,b,hr,hx,hy⟩
    exact (congrArg e.toEmbedding hx.symm).trans ((e.action hr).trans hy)
  · intro he
    exact ⟨representative f x,e.image (representative f x),e.image_related _,
      Subtype.ext (key_representative f x),he⟩

-- [impl->req~predicate-multiplicity~1]
def refl (f : H → I) : Embedding f f where
  relation x y := f x = f y
  forth _ xs := ⟨xs,fun _ => rfl⟩
  same_out _ _ _ _ h h' he := h.symm.trans (he.trans h')
  same_in _ _ _ _ h h' he := h.trans (he.trans h'.symm)

-- [impl->req~predicate-multiplicity~1]
def trans (e : Embedding f g) (d : Embedding g l) : Embedding f l where
  relation x z := ∃ y, e.relation x y ∧ d.relation y z
  forth n xs :=
    let mid := e.forth n xs
    let out := d.forth n mid.val
    ⟨out.val,fun i => ⟨mid.val i,mid.property i,out.property i⟩⟩
  same_out := by
    rintro x x' z z' ⟨y,he,hd⟩ ⟨y',he',hd'⟩ h
    exact d.same_out _ _ _ _ hd hd' (e.same_out _ _ _ _ he he' h)
  same_in := by
    rintro x x' z z' ⟨y,he,hd⟩ ⟨y',he',hd'⟩ h
    exact e.same_in _ _ _ _ he he' (d.same_in _ _ _ _ hd hd' h)

-- [proof->req~predicate-multiplicity~1]
theorem refl_action (f : H → I) (x : Head f) : (refl f).toEmbedding x = x := by
  obtain ⟨x,rfl⟩ := present_surjective f x
  exact (refl f).action rfl

-- [proof->req~predicate-multiplicity~1]
theorem trans_action (e : Embedding f g) (d : Embedding g l) (x : Head f) :
    (e.trans d).toEmbedding x = d.toEmbedding (e.toEmbedding x) := by
  obtain ⟨x,rfl⟩ := present_surjective f x
  rw [e.action (e.image_related x),d.action (d.image_related (e.image x))]
  exact (e.trans d).action ⟨e.image x,e.image_related x,d.image_related _⟩

end Embedding

/-- Any injection of represented heads supplies all finite batches coherently. -/
-- [proof->req~predicate-multiplicity~1]
noncomputable def ofEmbedding {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} (e : Head f ↪ Head g) : Embedding f g where
  relation x y := e (present f x) = present g y
  forth _n xs :=
    ⟨fun i => representative g (e (present f (xs i))),fun i =>
      (Subtype.ext (key_representative g (e (present f (xs i))))).symm⟩
  same_out _ _ _ _ h h' he :=
    congrArg Subtype.val (h.symm.trans ((congrArg e (Subtype.ext he)).trans h'))
  same_in _ _ _ _ h h' he :=
    congrArg Subtype.val (e.injective (h.trans ((Subtype.ext he).trans h'.symm)))

-- [proof->req~predicate-multiplicity~1]
theorem ofEmbedding_action {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} (e : Head f ↪ Head g) (x : Head f) :
    (ofEmbedding e).toEmbedding x = e x := by
  obtain ⟨x,rfl⟩ := present_surjective f x
  exact ((ofEmbedding e).action (show e (present f x) =
    present g (representative g (e (present f x))) from
      (Subtype.ext (key_representative g (e (present f x)))).symm)).trans
    (Subtype.ext (key_representative g (e (present f x))))

-- [proof->req~predicate-multiplicity~1]
theorem embedding_exact {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    (f : H → I) (g : K → J) : Nonempty (Embedding f g) ↔ Nonempty (Head f ↪ Head g) :=
  ⟨fun ⟨e⟩ => ⟨e.toEmbedding⟩,fun ⟨e⟩ => ⟨ofEmbedding e⟩⟩

variable {A : Type u} {B : Type v}
  {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B} {s : Span.{u,v,w''} A B}
  {I : Type i} {J : Type j} {N : Type k}

-- [impl->req~span-representation~1]
structure BatchIso (p : Presentation q I) (t : Presentation r J)
    extends Embedding p.key t.key where
  back : Batch (fun y x => relation x y)
  source_eq : ∀ x y, relation x y → q.source x = r.source y
  target_eq : ∀ x y, relation x y → q.target x = r.target y

namespace BatchIso
variable {p : Presentation q I} {t : Presentation r J} {z : Presentation s N}

/-- Project exactly the size-two query; raw supports are not claimed bijective. -/
-- [proof->req~span-representation~1]
def toIso (e : BatchIso p t) : BendIsomorphism.Iso p t where
  relation := e.relation
  forth x x' :=
    let out := e.forth 2 (fun i : Fin 2 => Fin.cases (motive := fun _ => q.Link) x (fun _ => x') i)
    ⟨(out.val 0,out.val 1),out.property 0,out.property 1⟩
  back y y' :=
    let out := e.back 2 (fun i : Fin 2 => Fin.cases (motive := fun _ => r.Link) y (fun _ => y') i)
    ⟨(out.val 0,out.val 1),out.property 0,out.property 1⟩
  source_eq := e.source_eq
  target_eq := e.target_eq
  same_out := e.same_out
  same_in := e.same_in

noncomputable def toSpanIso (e : BatchIso p t) : Span.Iso p.toSpan t.toSpan :=
  e.toIso.toSpanIso

-- [proof->req~span-representation~1]
theorem action (e : BatchIso p t) {x : q.Link} {y : r.Link} (hr : e.relation x y) :
    e.toSpanIso.equiv (p.present x) = t.present y := e.toIso.action hr

-- [proof->req~span-representation~1]
theorem forth_action (e : BatchIso p t) (n : Nat) (xs : Table q.Link n) (i : Fin n) :
    e.toSpanIso.equiv (p.present (xs i)) = t.present ((e.forth n xs).val i) :=
  e.action ((e.forth n xs).property i)

-- [proof->req~span-representation~1]
theorem back_action (e : BatchIso p t) (n : Nat) (ys : Table r.Link n) (i : Fin n) :
    e.toSpanIso.equiv (p.present ((e.back n ys).val i)) = t.present (ys i) :=
  e.action ((e.back n ys).property i)

-- [proof->req~span-representation~1]
theorem back_forth (e : BatchIso p t) (n : Nat) (xs : Table q.Link n) (i : Fin n) :
    p.key ((e.back n (e.forth n xs).val).val i) = p.key (xs i) :=
  e.same_in _ _ _ _ ((e.back n (e.forth n xs).val).property i)
    ((e.forth n xs).property i) rfl

-- [proof->req~span-representation~1]
theorem forth_back (e : BatchIso p t) (n : Nat) (ys : Table r.Link n) (i : Fin n) :
    t.key ((e.forth n (e.back n ys).val).val i) = t.key (ys i) :=
  e.same_out _ _ _ _ ((e.forth n (e.back n ys).val).property i)
    ((e.back n ys).property i) rfl

-- [proof->req~predicate-multiplicity~1]
theorem embedding_action (e : BatchIso p t) (x : p.toSpan.Link) :
    e.toEmbedding.toEmbedding x = e.toSpanIso.equiv x := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  exact (e.toEmbedding.action (e.toEmbedding.image_related x)).trans
    (e.action (e.toEmbedding.image_related x)).symm

-- [impl->req~span-representation~1]
def refl (p : Presentation q I) : BatchIso p p where
  toEmbedding := Embedding.refl p.key
  back _ ys := ⟨ys,fun _ => rfl⟩
  source_eq := p.source_respects
  target_eq := p.target_respects

-- [impl->req~span-representation~1]
def symm (e : BatchIso p t) : BatchIso t p where
  relation y x := e.relation x y
  forth := e.back
  back := e.forth
  source_eq _ _ h := (e.source_eq _ _ h).symm
  target_eq _ _ h := (e.target_eq _ _ h).symm
  same_out _ _ _ _ h h' he := e.same_in _ _ _ _ h h' he
  same_in _ _ _ _ h h' he := e.same_out _ _ _ _ h h' he

-- [impl->req~span-representation~1]
def trans (e : BatchIso p t) (d : BatchIso t z) : BatchIso p z where
  toEmbedding := e.toEmbedding.trans d.toEmbedding
  back n xs :=
    let mid := d.back n xs
    let out := e.back n mid.val
    ⟨out.val,fun i => ⟨mid.val i,out.property i,mid.property i⟩⟩
  source_eq := by
    rintro x y ⟨m,he,hd⟩
    exact (e.source_eq _ _ he).trans (d.source_eq _ _ hd)
  target_eq := by
    rintro x y ⟨m,he,hd⟩
    exact (e.target_eq _ _ he).trans (d.target_eq _ _ hd)

-- [proof->req~span-representation~1]
theorem refl_action (p : Presentation q I) (x : p.toSpan.Link) :
    (refl p).toSpanIso.equiv x = x := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  exact (refl p).action rfl

-- [proof->req~span-representation~1]
theorem trans_action (e : BatchIso p t) (d : BatchIso t z) (x : p.toSpan.Link) :
    (e.trans d).toSpanIso.equiv x = d.toSpanIso.equiv (e.toSpanIso.equiv x) := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  rw [e.action (e.toIso.image_related x),d.action (d.toIso.image_related (e.toIso.image x))]
  exact (e.trans d).action ⟨e.toIso.image x,e.toIso.image_related x,d.toIso.image_related _⟩

-- [proof->req~span-representation~1]
theorem symm_action (e : BatchIso p t) (y : t.toSpan.Link) :
    e.symm.toSpanIso.equiv y = e.toSpanIso.equiv.symm y := by
  obtain ⟨y,rfl⟩ := t.present_surjective y
  apply e.toSpanIso.equiv.injective
  rw [e.toSpanIso.equiv.apply_symm_apply]
  exact (congrArg e.toSpanIso.equiv (e.symm.action (e.toIso.preimage_related y))).trans
    (e.action (e.toIso.preimage_related y))

/-- Batch lifts preserve live source ownership and original identity keys. -/
-- [proof->req~span-family-correspondence~1]
def fiber (e : BatchIso p t) (a : A) : BatchIso (BendBagKey.fiber p a) (BendBagKey.fiber t a) where
  relation x y := e.relation x.val y.val
  forth n xs :=
    let out := e.forth n (fun i => (xs i).val)
    ⟨fun i => ⟨out.val i,(e.source_eq _ _ (out.property i)).symm.trans (xs i).property⟩,
      fun i => out.property i⟩
  back n ys :=
    let out := e.back n (fun i => (ys i).val)
    ⟨fun i => ⟨out.val i,(e.source_eq _ _ (out.property i)).trans (ys i).property⟩,
      fun i => out.property i⟩
  source_eq _ _ _ := rfl
  target_eq x y hr := e.target_eq x.val y.val hr
  same_out x x' y y' hr hr' he := e.same_out x.val x'.val y.val y'.val hr hr' he
  same_in x x' y y' hr hr' he := e.same_in x.val x'.val y.val y'.val hr hr' he

-- [proof->req~span-family-correspondence~1]
theorem fiber_action (e : BatchIso p t) (a : A) {x : q.toFamily.Index a} {y : r.toFamily.Index a}
    (hr : (e.fiber a).relation x y) :
    e.toSpanIso.fiberEquiv a (BendBagKey.presentFiber p a x) = BendBagKey.presentFiber t a y :=
  Subtype.ext (e.action hr)
end BatchIso

/-- Existing mathematical choice supplies coherent batches for every semantic iso. -/
-- [proof->req~span-representation~1]
noncomputable def ofSpanIso {p : Presentation q I} {t : Presentation r J}
    (e : Span.Iso p.toSpan t.toSpan) : BatchIso p t where
  relation := (BendIsomorphism.ofSpanIso e).relation
  forth _ xs := ⟨fun i => (BendIsomorphism.ofSpanIso e).image (xs i),
    fun i => (BendIsomorphism.ofSpanIso e).image_related (xs i)⟩
  back _ ys := ⟨fun i => (BendIsomorphism.ofSpanIso e).preimage (ys i),
    fun i => (BendIsomorphism.ofSpanIso e).preimage_related (ys i)⟩
  source_eq := (BendIsomorphism.ofSpanIso e).source_eq
  target_eq := (BendIsomorphism.ofSpanIso e).target_eq
  same_out := (BendIsomorphism.ofSpanIso e).same_out
  same_in := (BendIsomorphism.ofSpanIso e).same_in

-- [proof->req~span-representation~1]
theorem ofSpanIso_action {p : Presentation q I} {t : Presentation r J}
    (e : Span.Iso p.toSpan t.toSpan) (x : p.toSpan.Link) :
    (ofSpanIso e).toSpanIso.equiv x = e.equiv x := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  exact ((ofSpanIso e).action (BendIsomorphism.Iso.image_related (BendIsomorphism.ofSpanIso e) x)).trans
    ((BendIsomorphism.ofSpanIso e).image_related x).symm

-- [proof->req~span-representation~1]
theorem batchIso_exact (p : Presentation q I) (t : Presentation r J) :
    Nonempty (BatchIso p t) ↔ Nonempty (Span.Iso p.toSpan t.toSpan) :=
  ⟨fun ⟨e⟩ => ⟨e.toSpanIso⟩,fun ⟨e⟩ => ⟨ofSpanIso e⟩⟩

/-- Two affine consumers receive independent witnesses of the same semantic fact. -/
def Isos (p : Presentation q I) (t : Presentation r J) := BatchIso p t × BatchIso p t

-- [proof->req~predicate-multiplicity~1]
theorem isos_exact (p : Presentation q I) (t : Presentation r J) :
    Nonempty (Isos p t) ↔ Nonempty (Span.Iso p.toSpan t.toSpan) :=
  ⟨fun ⟨e⟩ => ⟨e.1.toSpanIso⟩,fun ⟨e⟩ => ⟨ofSpanIso e,ofSpanIso e⟩⟩


/-- Identity keys recover every original carrier, including infinite ones. -/
def identityHead (H : Type h) : Head (id : H → H) ≃ H where
  toFun := Subtype.val
  invFun := present id
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

noncomputable def indexHead (n : Nat) : Head (id : Index n → Index n) ≃ Fin n :=
  (identityHead (Index n)).trans (indexEquiv n)

theorem embedding_congr {F : Type h} {G : Type h'} {F' : Type i} {G' : Type j}
    (e : F ≃ F') (d : G ≃ G') : Nonempty (F ↪ G) ↔ Nonempty (F' ↪ G') :=
  ⟨fun ⟨f⟩ => ⟨e.symm.toEmbedding.trans (f.trans d.toEmbedding)⟩,
    fun ⟨f⟩ => ⟨e.toEmbedding.trans (f.trans d.symm.toEmbedding)⟩⟩

-- [impl->req~predicate-multiplicity~1]
def UpperBound {H : Type h} {I : Type i} (f : H → I) : Predicates.Upper → Type h
  | .finite n => Embedding f (id : Index n → Index n)
  | .unbounded => PUnit

-- [impl->req~predicate-multiplicity~1]
structure Bounds {H : Type h} {I : Type i} (range : Predicates.Range) (f : H → I) where
  lower : Embedding (id : Index range.lower → Index range.lower) f
  upper : UpperBound f range.upper

-- [proof->req~predicate-multiplicity~1]
theorem lower_exact {H : Type h} {I : Type i} (n : Nat) (f : H → I) :
    Nonempty (Embedding (id : Index n → Index n) f) ↔ Nonempty (Fin n ↪ Head f) :=
  (embedding_exact _ _).trans (embedding_congr (indexHead n) (Equiv.refl _))

-- [proof->req~predicate-multiplicity~1]
theorem upper_exact {H : Type h} {I : Type i} (upper : Predicates.Upper) (f : H → I) :
    Nonempty (UpperBound f upper) ↔ match upper with
      | .finite n => Nonempty (Head f ↪ Fin n)
      | .unbounded => True := by
  cases upper with
  | unbounded => exact ⟨fun _ => trivial,fun _ => ⟨PUnit.unit⟩⟩
  | finite n => exact (embedding_exact _ _).trans (embedding_congr (Equiv.refl _) (indexHead n))

-- [proof->req~predicate-multiplicity~1]
theorem bounds_exact {H : Type h} {I : Type i} (range : Predicates.Range) (f : H → I) :
    Nonempty (Bounds range f) ↔ Predicates.InRange range (Head f) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(lower_exact _ _).mp ⟨e.lower⟩,(upper_exact _ _).mp ⟨e.upper⟩⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨lo⟩ := (lower_exact _ _).mpr lo
    obtain ⟨hi⟩ := (upper_exact _ _).mpr hi
    exact ⟨⟨lo,hi⟩⟩

-- [proof->req~predicate-multiplicity~1]
theorem bounds_iff {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} (range : Predicates.Range) (e : Head f ≃ Head g) :
    Nonempty (Bounds range f) ↔ Nonempty (Bounds range g) :=
  (bounds_exact _ _).trans ((Predicates.inRange_iff range e).trans (bounds_exact _ _).symm)

/-- Source ownership is live; the key remains the original link identity. -/
-- [impl->req~predicate-multiplicity~1]
def TargetMultiplicity (range : Predicates.Range) (p : Presentation q I) :=
  ∀ a, Bounds range (BendBagKey.fiber p a).key

-- [impl->req~predicate-multiplicity~1]
def SourceMultiplicity (range : Predicates.Range) (p : Presentation q I) :=
  TargetMultiplicity range (BendSpanPredicates.inverse p)

-- [proof->req~predicate-multiplicity~1]
theorem target_exact (range : Predicates.Range) (p : Presentation q I) :
    Nonempty (TargetMultiplicity range p) ↔ Predicates.TargetMultiplicity range p.toSpan := by
  have one (a : A) : Nonempty (Bounds range (BendBagKey.fiber p a).key) ↔
      Predicates.InRange range (p.toSpan.toFamily.Index a) :=
    (bounds_exact _ _).trans (Predicates.inRange_iff range (BendBagKey.fiberHeadEquiv p a))
  constructor
  · rintro ⟨e⟩ a
    exact (one a).mp ⟨e a⟩
  · intro e
    exact ⟨fun a => Classical.choice ((one a).mpr (e a))⟩

-- [proof->req~predicate-multiplicity~1]
theorem source_exact (range : Predicates.Range) (p : Presentation q I) :
    Nonempty (SourceMultiplicity range p) ↔ Predicates.SourceMultiplicity range p.toSpan :=
  (target_exact range (BendSpanPredicates.inverse p)).trans
    (Predicates.targetMultiplicity_iff range (BendSpanPredicates.inverseIso p))

-- [proof->req~predicate-multiplicity~1]
theorem target_invariant (range : Predicates.Range) {p : Presentation q I} {t : Presentation r J}
    (e : BatchIso p t) : Nonempty (TargetMultiplicity range p) ↔ Nonempty (TargetMultiplicity range t) :=
  (target_exact _ _).trans ((Predicates.targetMultiplicity_iff range e.toSpanIso).trans (target_exact _ _).symm)

-- [proof->req~predicate-multiplicity~1]
theorem source_invariant (range : Predicates.Range) {p : Presentation q I} {t : Presentation r J}
    (e : BatchIso p t) : Nonempty (SourceMultiplicity range p) ↔ Nonempty (SourceMultiplicity range t) :=
  (source_exact _ _).trans ((Predicates.sourceMultiplicity_iff range e.toSpanIso).trans (source_exact _ _).symm)

-- [proof->req~predicate-multiplicity~1]
theorem source_target_duality (range : Predicates.Range) (p : Presentation q I) :
    SourceMultiplicity range p = TargetMultiplicity range (BendSpanPredicates.inverse p) := rfl

-- [proof->req~predicate-multiplicity~1]
theorem target_source_duality (range : Predicates.Range) (p : Presentation q I) :
    TargetMultiplicity range p = SourceMultiplicity range (BendSpanPredicates.inverse p) := rfl

/-- Exactly under set-valuedness, cardinal link fibers count distinct target values. -/
-- [proof->req~predicate-multiplicity~1]
theorem target_distinct (range : Predicates.Range) (p : Presentation q I) (h : p.Injective) :
    Nonempty (TargetMultiplicity range p) ↔ ∀ a, Predicates.InRange range {b : B // q.red a b} := by
  rw [target_exact]
  have result := Predicates.targetMultiplicity_distinct range p.toSpan (p.injective_exact.mp h)
  simpa only [p.red_eq] using result

-- [proof->req~predicate-multiplicity~1]
theorem source_distinct (range : Predicates.Range) (p : Presentation q I) (h : p.Injective) :
    Nonempty (SourceMultiplicity range p) ↔ ∀ b, Predicates.InRange range {a : A // q.inverse.red b a} := by
  rw [source_exact]
  have result := Predicates.sourceMultiplicity_distinct range p.toSpan (p.injective_exact.mp h)
  have red : p.toSpan.inverse.red = q.inverse.red := by
    funext b a
    apply propext
    exact (Span.red_inverse p.toSpan b a).trans ((Iff.of_eq (congrFun (congrFun p.red_eq a) b)).trans (Span.red_inverse q b a).symm)
  simpa only [red] using result

/-- A finite output table has a genuine repeated value at distinct positions. -/
-- [proof->req~predicate-multiplicity~1]
theorem finite_collision (n : Nat) (values : Fin (n+1) → Fin n) :
    ∃ i j, i ≠ j ∧ values i = values j := by
  have h : ¬ Function.Injective values := by
    intro hi
    have card := Fintype.card_le_of_injective values hi
    have hn : n + 1 ≤ n := by simpa using card
    omega
  classical
  by_contra hc
  push Not at hc
  apply h
  intro i j he
  by_contra hn
  exact hc i j hn he

-- [proof->req~predicate-multiplicity~1]
theorem nat_no_finite (n : Nat) : ¬ Nonempty (Embedding (id : Nat → Nat) (id : Index n → Index n)) := by
  intro he
  obtain ⟨e⟩ := (embedding_congr (identityHead Nat) (indexHead n)).mp ((embedding_exact _ _).mp he)
  exact not_injective_infinite_finite e e.injective

-- [proof->req~predicate-multiplicity~1]
theorem nat_no_finite_bounds (lo hi : Nat) :
    ¬ Nonempty (Bounds ⟨lo,.finite hi⟩ (id : Nat → Nat)) :=
  fun ⟨b⟩ => nat_no_finite hi ⟨b.upper⟩

-- [proof->req~predicate-multiplicity~1]
theorem nat_unbounded (lo : Nat) : Nonempty (Bounds ⟨lo,.unbounded⟩ (id : Nat → Nat)) := by
  apply (bounds_exact _ _).mpr
  apply (Predicates.inRange_iff _ (identityHead Nat)).mpr
  exact ⟨⟨⟨Fin.val,Fin.val_injective⟩⟩,trivial⟩


namespace UpperBound

def transport {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} (back : Embedding g f) :
    (upper : Predicates.Upper) → UpperBound f upper → UpperBound g upper
  | .finite _, bound => back.trans bound
  | .unbounded, _ => PUnit.unit

end UpperBound

/-- Lower and upper constraints use independent directions; no inverse law is needed. -/
-- [proof->req~predicate-multiplicity~1]
def boundsTransport {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} {range : Predicates.Range}
    (forth : Embedding f g) (back : Embedding g f) (b : Bounds range f) : Bounds range g where
  lower := b.lower.trans forth
  upper := UpperBound.transport back range.upper b.upper

-- [proof->req~predicate-multiplicity~1]
theorem boundsTransport_lower_action {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} {range : Predicates.Range}
    (forth : Embedding f g) (back : Embedding g f) (b : Bounds range f)
    (x : Head (id : Index range.lower → Index range.lower)) :
    (boundsTransport forth back b).lower.toEmbedding x = forth.toEmbedding (b.lower.toEmbedding x) :=
  Embedding.trans_action _ _ x

-- [proof->req~predicate-multiplicity~1]
theorem boundsTransport_upper_action {H : Type h} {K : Type h'} {I : Type i} {J : Type j}
    {f : H → I} {g : K → J} {lo hi : Nat}
    (forth : Embedding f g) (back : Embedding g f) (b : Bounds ⟨lo,.finite hi⟩ f) (x : Head g) :
    (boundsTransport forth back b).upper.toEmbedding x = b.upper.toEmbedding (back.toEmbedding x) :=
  Embedding.trans_action _ _ x

-- [proof->req~predicate-multiplicity~1]
def isoBounds {p : Presentation q I} {t : Presentation r J} {range : Predicates.Range}
    (first second : BatchIso p t) (b : Bounds range p.key) : Bounds range t.key :=
  boundsTransport first.toEmbedding second.symm.toEmbedding b

-- [proof->req~predicate-multiplicity~1]
def targetForward {p : Presentation q I} {t : Presentation r J} {range : Predicates.Range}
    (first second : BatchIso p t) (m : TargetMultiplicity range p) : TargetMultiplicity range t :=
  fun a => isoBounds (first.fiber a) (second.fiber a) (m a)

-- [proof->req~predicate-multiplicity~1]
def targetBackward {p : Presentation q I} {t : Presentation r J} {range : Predicates.Range}
    (first second : BatchIso p t) (m : TargetMultiplicity range t) : TargetMultiplicity range p :=
  targetForward first.symm second.symm m

-- [proof->req~span-inversion~1]
def BatchIso.inverse {p : Presentation q I} {t : Presentation r J} (e : BatchIso p t) :
    BatchIso (BendSpanPredicates.inverse p) (BendSpanPredicates.inverse t) where
  toEmbedding := e.toEmbedding
  back := e.back
  source_eq := e.target_eq
  target_eq := e.source_eq

-- [proof->req~predicate-multiplicity~1]
def sourceForward {p : Presentation q I} {t : Presentation r J} {range : Predicates.Range}
    (first second : BatchIso p t) (m : SourceMultiplicity range p) : SourceMultiplicity range t :=
  targetForward first.inverse second.inverse m

-- [proof->req~predicate-multiplicity~1]
def sourceBackward {p : Presentation q I} {t : Presentation r J} {range : Predicates.Range}
    (first second : BatchIso p t) (m : SourceMultiplicity range t) : SourceMultiplicity range p :=
  sourceForward first.symm second.symm m

/-- Rekeying by target is a distinct-value presentation, without assuming set-valuedness. -/
-- [impl->req~span-set-valuedness~1]
def valueFiber (q : Span.{u,v,w} A B) (a : A) : Presentation (BendBagKey.fiberSpan q a) B where
  key x := q.target x.val
  source_respects _ _ _ := rfl
  target_respects _ _ h := h

-- [proof->req~span-set-valuedness~1]
def valueHeadEquiv (q : Span.{u,v,w} A B) (a : A) :
    Head (valueFiber q a).key ≃ {b : B // q.red a b} where
  toFun x := ⟨x.val,by
    obtain ⟨h,hk⟩ := x.property
    exact ⟨h.val,h.property,hk⟩⟩
  invFun x := ⟨x.val,by
    obtain ⟨h,hs,ht⟩ := x.property
    exact ⟨⟨h,hs⟩,ht⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Set-valuedness is exactly what permits target rekeying to preserve link identity. -/
-- [proof->req~span-set-valuedness~1]
def distinctIso (p : Presentation q I) (h : p.Injective) (a : A) :
    BatchIso (BendBagKey.fiber p a) (valueFiber q a) where
  relation x y := q.target x.val = q.target y.val
  forth _ xs := ⟨xs,fun _ => rfl⟩
  back _ ys := ⟨ys,fun _ => rfl⟩
  source_eq _ _ _ := rfl
  target_eq _ _ hr := hr
  same_out _ _ _ _ hr hr' he := hr.symm.trans ((p.target_respects _ _ he).trans hr')
  same_in x x' _ _ hr hr' he :=
    h x.val x'.val (x.property.trans x'.property.symm) (hr.trans (he.trans hr'.symm))

-- [proof->req~span-set-valuedness~1]
theorem distinct_action (p : Presentation q I) (h : p.Injective) (a : A) (x : q.toFamily.Index a) :
    (distinctIso p h a).toSpanIso.equiv ((BendBagKey.fiber p a).present x) =
      (valueFiber q a).present x := (distinctIso p h a).action rfl

-- [impl->req~predicate-multiplicity~1]
def TargetDistinct (range : Predicates.Range) (q : Span.{u,v,w} A B) :=
  ∀ a, Bounds range (valueFiber q a).key

-- [impl->req~predicate-multiplicity~1]
def SourceDistinct (range : Predicates.Range) (q : Span.{u,v,w} A B) :=
  TargetDistinct range q.inverse

-- [proof->req~predicate-multiplicity~1]
theorem targetDistinct_exact (range : Predicates.Range) (q : Span.{u,v,w} A B) :
    Nonempty (TargetDistinct range q) ↔ ∀ a, Predicates.InRange range {b : B // q.red a b} := by
  have one (a : A) : Nonempty (Bounds range (valueFiber q a).key) ↔
      Predicates.InRange range {b : B // q.red a b} :=
    (bounds_exact _ _).trans (Predicates.inRange_iff range (valueHeadEquiv q a))
  constructor
  · rintro ⟨e⟩ a
    exact (one a).mp ⟨e a⟩
  · intro e
    exact ⟨fun a => Classical.choice ((one a).mpr (e a))⟩

-- [proof->req~predicate-multiplicity~1]
theorem sourceDistinct_exact (range : Predicates.Range) (q : Span.{u,v,w} A B) :
    Nonempty (SourceDistinct range q) ↔ ∀ b, Predicates.InRange range {a : A // q.inverse.red b a} :=
  targetDistinct_exact range q.inverse

-- [proof->req~predicate-multiplicity~1]
def targetDistinctForward {p : Presentation q I} {range : Predicates.Range}
    (h₁ h₂ : p.Injective) (m : TargetMultiplicity range p) : TargetDistinct range q :=
  fun a => isoBounds (distinctIso p h₁ a) (distinctIso p h₂ a) (m a)

-- [proof->req~predicate-multiplicity~1]
def targetDistinctBackward {p : Presentation q I} {range : Predicates.Range}
    (h₁ h₂ : p.Injective) (m : TargetDistinct range q) : TargetMultiplicity range p :=
  fun a => isoBounds (distinctIso p h₁ a).symm (distinctIso p h₂ a).symm (m a)

-- [proof->req~predicate-multiplicity~1]
theorem invalid_bounds {H : Type h} {I : Type i} (f : H → I) {lo hi : Nat} (h : hi < lo) :
    ¬ Nonempty (Bounds ⟨lo,.finite hi⟩ f) := by
  intro b
  obtain ⟨⟨lower⟩,⟨upper⟩⟩ := (bounds_exact _ _).mp b
  have card := Fintype.card_le_of_injective (lower.trans upper) (lower.trans upper).injective
  have hn : lo ≤ hi := by simpa using card
  omega


-- [proof->req~span-set-valuedness~1]
theorem inverse_injective (p : Presentation q I) (h : p.Injective) :
    (BendSpanPredicates.inverse p).Injective :=
  fun x y hs ht => h x y ht hs

-- [proof->req~predicate-multiplicity~1]
def sourceDistinctForward {p : Presentation q I} {range : Predicates.Range}
    (h₁ h₂ : p.Injective) (m : SourceMultiplicity range p) : SourceDistinct range q :=
  targetDistinctForward (inverse_injective p h₁) (inverse_injective p h₂) m

-- [proof->req~predicate-multiplicity~1]
def sourceDistinctBackward {p : Presentation q I} {range : Predicates.Range}
    (h₁ h₂ : p.Injective) (m : SourceDistinct range q) : SourceMultiplicity range p :=
  targetDistinctBackward (inverse_injective p h₁) (inverse_injective p h₂) m

/-- Explicit stored-vector representation of the native empty/cell datatype. -/
inductive Stored (H : Type h) : Nat → Type h where
  | nil : Stored H 0
  | cons {n : Nat} (head : H) (tail : Stored H n) : Stored H (n+1)

namespace Stored

noncomputable def table {H : Type h} : {n : Nat} → Stored H n → Table H n
  | 0, .nil => Fin.elim0
  | _+1, .cons head tail => Fin.cases head tail.table

noncomputable def ofTable {H : Type h} : (n : Nat) → Table H n → Stored H n
  | 0, _ => .nil
  | n+1, f => .cons (f 0) (ofTable n (fun i => f i.succ))

-- [proof->req~predicate-multiplicity~1]
theorem table_ofTable {H : Type h} (n : Nat) (f : Table H n) : (ofTable n f).table = f := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    apply funext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => f k.succ)) j

-- [proof->req~predicate-multiplicity~1]
theorem ofTable_table {H : Type h} {n : Nat} (xs : Stored H n) : ofTable n xs.table = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    change Stored.cons head (ofTable _ tail.table) = _
    rw [ih]

-- [proof->req~predicate-multiplicity~1]
noncomputable def tableEquiv (H : Type h) (n : Nat) : Stored H n ≃ Table H n where
  toFun := table
  invFun := ofTable n
  left_inv := ofTable_table
  right_inv := table_ofTable n

end Stored

/-- Structural storage and all finite function tables express the same batch demand. -/
def StoredBatch {H : Type h} {K : Type h'} (R : H → K → Prop) :=
  ∀ n (xs : Stored H n), { ys : Stored K n // ∀ i, R (xs.table i) (ys.table i) }

-- [proof->req~predicate-multiplicity~1]
noncomputable def batchStored {H : Type h} {K : Type h'} {R : H → K → Prop}
    (b : Batch R) : StoredBatch R := fun n xs =>
  let result := b n xs.table
  ⟨Stored.ofTable n result.val,fun i => by
    rw [Stored.table_ofTable]
    exact result.property i⟩

-- [proof->req~predicate-multiplicity~1]
noncomputable def storedBatch {H : Type h} {K : Type h'} {R : H → K → Prop}
    (b : StoredBatch R) : Batch R := fun n xs =>
  let result := b n (Stored.ofTable n xs)
  ⟨result.val.table,fun i => by
    exact Eq.mp (congrArg (fun value => R value (result.val.table i))
      (congrFun (Stored.table_ofTable n xs) i)) (result.property i)⟩

-- [proof->req~predicate-multiplicity~1]
theorem stored_batch_exact {H : Type h} {K : Type h'} (R : H → K → Prop) :
    Nonempty (StoredBatch R) ↔ Nonempty (Batch R) :=
  ⟨fun ⟨b⟩ => ⟨storedBatch b⟩,fun ⟨b⟩ => ⟨batchStored b⟩⟩

end DPGraph.BendMultiplicityBounds
