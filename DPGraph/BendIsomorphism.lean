module

public import DPGraph.BendUnary

/-!
# Isomorphisms between represented link heads

SoSyM B.1 Definition 2 and A.1/Table 2. A fixed witnessed relation, live pair
lifts, and global preservation/reflection of key equality describe exactly an
ordinary span isomorphism on represented key images. Pair lifts allow native
affine proofs to obtain two images in one call; they impose no restriction on
the mathematical carriers. Duplicate supports need not be bijective.

Every ordinary isomorphism admits an equality-graph relation presentation.
The relation induced on represented heads is its exact graph; the raw support
relation need not be saturated under key equality. This is mathematical
correspondence, not a verified translation of Bend source.
-/

@[expose] public section

universe u v w w' w'' i j k

namespace DPGraph.BendIsomorphism

open BendSupport

variable {A : Type u} {B : Type v}
variable {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A B} {s : Span.{u,v,w''} A B}
variable {I : Type i} {J : Type j} {K : Type k}

-- [impl->req~span-representation~1]
structure Iso (p : Presentation q I) (t : Presentation r J) where
  relation : q.Link → r.Link → Prop
  forth : ∀ x x', { y : r.Link × r.Link // relation x y.1 ∧ relation x' y.2 }
  back : ∀ y y', { x : q.Link × q.Link // relation x.1 y ∧ relation x.2 y' }
  source_eq : ∀ x y, relation x y → q.source x = r.source y
  target_eq : ∀ x y, relation x y → q.target x = r.target y
  same_out : ∀ x x' y y', relation x y → relation x' y' →
    p.key x = p.key x' → t.key y = t.key y'
  same_in : ∀ x x' y y', relation x y → relation x' y' →
    t.key y = t.key y' → p.key x = p.key x'

namespace Iso

variable {p : Presentation q I} {t : Presentation r J} {z : Presentation s K}

def image (e : Iso p t) (x : q.Link) : r.Link := (e.forth x x).val.1
def preimage (e : Iso p t) (y : r.Link) : q.Link := (e.back y y).val.1

theorem image_related (e : Iso p t) (x : q.Link) : e.relation x (e.image x) :=
  (e.forth x x).property.1

theorem preimage_related (e : Iso p t) (y : r.Link) : e.relation (e.preimage y) y :=
  (e.back y y).property.1

theorem image_respects (e : Iso p t) {x x' : q.Link} (h : p.key x = p.key x') :
    t.key (e.image x) = t.key (e.image x') :=
  e.same_out _ _ _ _ (e.image_related x) (e.image_related x') h

theorem preimage_respects (e : Iso p t) {y y' : r.Link} (h : t.key y = t.key y') :
    p.key (e.preimage y) = p.key (e.preimage y') :=
  e.same_in _ _ _ _ (e.preimage_related y) (e.preimage_related y') h

-- [proof->req~span-representation~1]
theorem preimage_image (e : Iso p t) (x : q.Link) : p.key (e.preimage (e.image x)) = p.key x :=
  e.same_in _ _ _ _ (e.preimage_related (e.image x)) (e.image_related x) rfl

-- [proof->req~span-representation~1]
theorem image_preimage (e : Iso p t) (y : r.Link) : t.key (e.image (e.preimage y)) = t.key y :=
  e.same_out _ _ _ _ (e.image_related (e.preimage y)) (e.preimage_related y) rfl

-- [proof->req~span-representation~1]
theorem back_forth (e : Iso p t) (x x' : q.Link) :
    p.key (e.back (e.forth x x').val.1 (e.forth x x').val.2).val.1 = p.key x ∧
      p.key (e.back (e.forth x x').val.1 (e.forth x x').val.2).val.2 = p.key x' :=
  ⟨e.same_in _ _ _ _ (e.back _ _).property.1 (e.forth x x').property.1 rfl,
   e.same_in _ _ _ _ (e.back _ _).property.2 (e.forth x x').property.2 rfl⟩

-- [proof->req~span-representation~1]
theorem forth_back (e : Iso p t) (y y' : r.Link) :
    t.key (e.forth (e.back y y').val.1 (e.back y y').val.2).val.1 = t.key y ∧
      t.key (e.forth (e.back y y').val.1 (e.back y y').val.2).val.2 = t.key y' :=
  ⟨e.same_out _ _ _ _ (e.forth _ _).property.1 (e.back y y').property.1 rfl,
   e.same_out _ _ _ _ (e.forth _ _).property.2 (e.back y y').property.2 rfl⟩

-- [proof->req~span-representation~1]
noncomputable def toSpanIso (e : Iso p t) : Span.Iso p.toSpan t.toSpan where
  equiv :=
    { toFun x := t.present (e.image (p.representative x))
      invFun y := p.present (e.preimage (t.representative y))
      left_inv x := by
        apply Subtype.ext
        exact (e.preimage_respects (t.key_representative (t.present (e.image (p.representative x))))).trans
          ((e.preimage_image (p.representative x)).trans (p.key_representative x))
      right_inv y := by
        apply Subtype.ext
        exact (e.image_respects (p.key_representative (p.present (e.preimage (t.representative y))))).trans
          ((e.image_preimage (t.representative y)).trans (t.key_representative y)) }
  source_eq x := (t.source_present _).trans (e.source_eq _ _ (e.image_related _)).symm
  target_eq x := (t.target_present _).trans (e.target_eq _ _ (e.image_related _)).symm

/-- Every live relation witness denotes the same semantic action. -/
-- [proof->req~span-representation~1]
theorem action (e : Iso p t) {x : q.Link} {y : r.Link} (h : e.relation x y) :
    e.toSpanIso.equiv (p.present x) = t.present y := by
  apply Subtype.ext
  exact e.same_out _ _ _ _ (e.image_related _) h (p.key_representative (p.present x))

-- [proof->req~span-representation~1]
theorem forth_action (e : Iso p t) (x x' : q.Link) :
    e.toSpanIso.equiv (p.present x) = t.present (e.forth x x').val.1 ∧
      e.toSpanIso.equiv (p.present x') = t.present (e.forth x x').val.2 :=
  ⟨e.action (e.forth x x').property.1,e.action (e.forth x x').property.2⟩

-- [proof->req~span-representation~1]
theorem back_action (e : Iso p t) (y y' : r.Link) :
    e.toSpanIso.equiv (p.present (e.back y y').val.1) = t.present y ∧
      e.toSpanIso.equiv (p.present (e.back y y').val.2) = t.present y' :=
  ⟨e.action (e.back y y').property.1,e.action (e.back y y').property.2⟩

/-- Relating represented heads existentially forgets only support choices. -/
def Relates (e : Iso p t) (x : p.toSpan.Link) (y : t.toSpan.Link) : Prop :=
  ∃ h k, e.relation h k ∧ p.present h = x ∧ t.present k = y

-- [proof->req~span-representation~1]
theorem relates_iff_action (e : Iso p t) (x : p.toSpan.Link) (y : t.toSpan.Link) :
    e.Relates x y ↔ e.toSpanIso.equiv x = y := by
  constructor
  · rintro ⟨h,k,hr,hx,hy⟩
    exact (congrArg e.toSpanIso.equiv hx.symm).trans ((e.action hr).trans hy)
  · intro h
    exact ⟨p.representative x,e.image (p.representative x),e.image_related _,
      Subtype.ext (p.key_representative x),h⟩

-- [impl->req~span-representation~1]
def refl (p : Presentation q I) : Iso p p where
  relation x y := p.key x = p.key y
  forth x x' := ⟨(x,x'),rfl,rfl⟩
  back y y' := ⟨(y,y'),rfl,rfl⟩
  source_eq := p.source_respects
  target_eq := p.target_respects
  same_out _ _ _ _ h h' hx := h.symm.trans (hx.trans h')
  same_in _ _ _ _ h h' hy := h.trans (hy.trans h'.symm)

-- [impl->req~span-representation~1]
def symm (e : Iso p t) : Iso t p where
  relation y x := e.relation x y
  forth := e.back
  back := e.forth
  source_eq _ _ h := (e.source_eq _ _ h).symm
  target_eq _ _ h := (e.target_eq _ _ h).symm
  same_out _ _ _ _ h h' hy := e.same_in _ _ _ _ h h' hy
  same_in _ _ _ _ h h' hx := e.same_out _ _ _ _ h h' hx

-- [impl->req~span-representation~1]
def trans (e : Iso p t) (f : Iso t z) : Iso p z where
  relation x w := ∃ y, e.relation x y ∧ f.relation y w
  forth x x' :=
    let mid := e.forth x x'
    let out := f.forth mid.val.1 mid.val.2
    ⟨out.val,⟨mid.val.1,mid.property.1,out.property.1⟩,
      ⟨mid.val.2,mid.property.2,out.property.2⟩⟩
  back w w' :=
    let mid := f.back w w'
    let out := e.back mid.val.1 mid.val.2
    ⟨out.val,⟨mid.val.1,out.property.1,mid.property.1⟩,
      ⟨mid.val.2,out.property.2,mid.property.2⟩⟩
  source_eq := by
    rintro x w ⟨y,he,hf⟩
    exact (e.source_eq _ _ he).trans (f.source_eq _ _ hf)
  target_eq := by
    rintro x w ⟨y,he,hf⟩
    exact (e.target_eq _ _ he).trans (f.target_eq _ _ hf)
  same_out := by
    rintro x x' w w' ⟨y,he,hf⟩ ⟨y',he',hf'⟩ hx
    exact f.same_out _ _ _ _ hf hf' (e.same_out _ _ _ _ he he' hx)
  same_in := by
    rintro x x' w w' ⟨y,he,hf⟩ ⟨y',he',hf'⟩ hw
    exact e.same_in _ _ _ _ he he' (f.same_in _ _ _ _ hf hf' hw)

-- [proof->req~span-representation~1]
theorem refl_action (p : Presentation q I) (x : p.toSpan.Link) :
    (refl p).toSpanIso.equiv x = x := by
  obtain ⟨h,rfl⟩ := p.present_surjective x
  exact (refl p).action rfl

-- [proof->req~span-representation~1]
theorem symm_action (e : Iso p t) (y : t.toSpan.Link) :
    e.symm.toSpanIso.equiv y = e.toSpanIso.equiv.symm y := by
  obtain ⟨y,rfl⟩ := t.present_surjective y
  apply e.toSpanIso.equiv.injective
  rw [e.toSpanIso.equiv.apply_symm_apply]
  exact (congrArg e.toSpanIso.equiv (e.symm.action (e.preimage_related y))).trans
    (e.action (e.preimage_related y))

-- [proof->req~span-representation~1]
theorem trans_action (e : Iso p t) (f : Iso t z) (x : p.toSpan.Link) :
    (e.trans f).toSpanIso.equiv x = f.toSpanIso.equiv (e.toSpanIso.equiv x) := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  calc
    (e.trans f).toSpanIso.equiv (p.present x) = z.present (f.image (e.image x)) :=
      (e.trans f).action ⟨e.image x,e.image_related x,f.image_related _⟩
    _ = f.toSpanIso.equiv (t.present (e.image x)) := (f.action (f.image_related _)).symm
    _ = f.toSpanIso.equiv (e.toSpanIso.equiv (p.present x)) :=
      congrArg f.toSpanIso.equiv (e.action (e.image_related x)).symm

-- [proof->req~span-representation~1]
theorem red_eq (e : Iso p t) : p.toSpan.red = t.toSpan.red := e.toSpanIso.red_eq

theorem support_red_eq (e : Iso p t) : q.red = r.red :=
  p.red_eq.symm.trans (e.red_eq.trans t.red_eq)

-- [proof->req~predicate-unary-maps~1]
theorem total_iff (e : Iso p t) : BendUnary.Total p ↔ BendUnary.Total t :=
  (BendUnary.total_exact p).trans
    ((Predicates.total_iff e.toSpanIso).trans (BendUnary.total_exact t).symm)

-- [proof->req~predicate-unary-maps~1]
theorem singleValued_iff (e : Iso p t) : BendUnary.SingleValued p ↔ BendUnary.SingleValued t :=
  (BendUnary.singleValued_exact p).trans
    ((Predicates.singleValued_iff e.toSpanIso).trans (BendUnary.singleValued_exact t).symm)

-- [proof->req~predicate-unary-maps~1]
theorem setValued_iff (e : Iso p t) : BendUnary.SetValued p ↔ BendUnary.SetValued t :=
  (BendUnary.setValued_exact p).trans
    ((Predicates.setValued_iff e.toSpanIso).trans (BendUnary.setValued_exact t).symm)

-- [proof->req~span-family-correspondence~1]
noncomputable def fiberEquiv (e : Iso p t) (a : A) : BendUnary.Fiber p a ≃ BendUnary.Fiber t a :=
  (BendUnary.fiberEquiv p a).trans
    ((e.toSpanIso.fiberEquiv a).trans (BendUnary.fiberEquiv t a).symm)

-- [proof->req~span-family-correspondence~1]
theorem fiber_eval_eq (e : Iso p t) (a : A) (x : BendUnary.Fiber p a) :
    BendUnary.fiberEval t a (e.fiberEquiv a x) = BendUnary.fiberEval p a x := by
  simp only [fiberEquiv,Equiv.trans_apply,BendUnary.fiberEval,Equiv.apply_symm_apply]
  exact e.toSpanIso.fiberEquiv_target a (BendUnary.fiberEquiv p a x)

-- [proof->req~predicate-unary-maps~1]
theorem fiberNonempty_iff (e : Iso p t) : BendUnary.FiberNonempty p ↔ BendUnary.FiberNonempty t :=
  (BendUnary.total_fibers p).symm.trans (e.total_iff.trans (BendUnary.total_fibers t))

-- [proof->req~predicate-unary-maps~1]
theorem fiberSingle_iff (e : Iso p t) : BendUnary.FiberSingle p ↔ BendUnary.FiberSingle t :=
  (BendUnary.singleValued_fibers p).symm.trans (e.singleValued_iff.trans (BendUnary.singleValued_fibers t))

-- [proof->req~predicate-unary-maps~1]
theorem fiberSet_iff (e : Iso p t) : BendUnary.FiberSet p ↔ BendUnary.FiberSet t :=
  (BendUnary.setValued_fibers p).symm.trans (e.setValued_iff.trans (BendUnary.setValued_fibers t))

end Iso

/-- The equality graph supplies a relation without observing unused ambient keys. -/
-- [proof->req~span-representation~1]
noncomputable def ofSpanIso {p : Presentation q I} {t : Presentation r J}
    (e : Span.Iso p.toSpan t.toSpan) : Iso p t where
  relation x y := e.equiv (p.present x) = t.present y
  forth x x' :=
    ⟨(t.representative (e.equiv (p.present x)),t.representative (e.equiv (p.present x'))),
      (Subtype.ext (t.key_representative _)).symm,(Subtype.ext (t.key_representative _)).symm⟩
  back y y' :=
    ⟨(p.representative (e.equiv.symm (t.present y)),p.representative (e.equiv.symm (t.present y'))),
      (congrArg e.equiv (Subtype.ext (p.key_representative _))).trans (e.equiv.apply_symm_apply _),
      (congrArg e.equiv (Subtype.ext (p.key_representative _))).trans (e.equiv.apply_symm_apply _)⟩
  source_eq x y h := (p.source_present x).symm.trans
    ((e.source_eq _).symm.trans ((congrArg t.toSpan.source h).trans (t.source_present y)))
  target_eq x y h := (p.target_present x).symm.trans
    ((e.target_eq _).symm.trans ((congrArg t.toSpan.target h).trans (t.target_present y)))
  same_out x x' y y' h h' hx := (t.present_eq_iff y y').mp
    (h.symm.trans ((congrArg e.equiv ((p.present_eq_iff x x').mpr hx)).trans h'))
  same_in x x' y y' h h' hy := (p.present_eq_iff x x').mp
    (e.equiv.injective (h.trans (((t.present_eq_iff y y').mpr hy).trans h'.symm)))

-- [proof->req~span-representation~1]
theorem ofSpanIso_action {p : Presentation q I} {t : Presentation r J}
    (e : Span.Iso p.toSpan t.toSpan) (x : p.toSpan.Link) :
    (ofSpanIso e).toSpanIso.equiv x = e.equiv x := by
  obtain ⟨x,rfl⟩ := p.present_surjective x
  have h : t.present (t.representative (e.equiv (p.present x))) = e.equiv (p.present x) :=
    Subtype.ext (t.key_representative _)
  exact ((ofSpanIso e).action h.symm).trans h

-- [proof->req~span-representation~1]
theorem isomorphism_iff (p : Presentation q I) (t : Presentation r J) :
    Nonempty (Iso p t) ↔ Nonempty (Span.Iso p.toSpan t.toSpan) :=
  ⟨fun ⟨e⟩ => ⟨e.toSpanIso⟩,fun ⟨e⟩ => ⟨ofSpanIso e⟩⟩

end DPGraph.BendIsomorphism
