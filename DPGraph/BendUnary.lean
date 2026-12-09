module

public import DPGraph.BendSupport
public import DPGraph.Predicates.Meaning

/-!
# Unary map meanings on support presentations

SoSyM A.1/Table 2, §6.1.1 and B.1 Theorem 2. Totality requires a link at
every source; single-valuedness allows at most one semantic link there;
set-valuedness allows at most one semantic link per endpoint pair. Supports
with the same key and distinct membership certificates add no links.

The restricted image of support keys is equivalent to the ordinary source
fiber of `Presentation.toSpan`. The statements quantify over arbitrary
carriers and use no finite-domain or decidability assumptions. They establish
mathematical correspondence, not a verified Bend source translation.
-/

@[expose] public section

universe u v w i

namespace DPGraph.BendUnary

open BendSupport

variable {A : Type u} {B : Type v} {q : Span.{u,v,w} A B} {I : Type i}

-- [impl->req~predicate-unary-maps~1]
def Total (_p : Presentation q I) : Prop := Function.Surjective q.source

-- [impl->req~predicate-unary-maps~1]
def SingleValued (p : Presentation q I) : Prop :=
  ∀ x y, q.source x = q.source y → p.key x = p.key y

-- [impl->req~predicate-unary-maps~1]
def SetValued (p : Presentation q I) : Prop := p.Injective

-- [proof->req~predicate-unary-maps~1]
theorem total_exact (p : Presentation q I) : Total p ↔ Predicates.Total p.toSpan := by
  constructor
  · intro h a
    obtain ⟨x,hx⟩ := h a
    exact ⟨p.present x,(p.source_present x).trans hx⟩
  · intro h a
    obtain ⟨x,hx⟩ := h a
    exact ⟨p.representative x,hx⟩

-- [proof->req~predicate-unary-maps~1]
theorem singleValued_exact (p : Presentation q I) :
    SingleValued p ↔ Predicates.SingleValued p.toSpan := by
  constructor
  · intro h x y he
    apply Subtype.ext
    exact (p.key_representative x).symm.trans
      ((h _ _ he).trans (p.key_representative y))
  · intro h x y he
    apply (p.present_eq_iff x y).mp
    exact h ((p.source_present x).trans (he.trans (p.source_present y).symm))

-- [proof->req~predicate-unary-maps~1]
theorem setValued_exact (p : Presentation q I) :
    SetValued p ↔ Predicates.SetValued p.toSpan := p.injective_exact

-- [proof->req~predicate-unary-maps~1]
theorem singleValued_setValued (p : Presentation q I) (h : SingleValued p) :
    SetValued p := fun x y hs _ => h x y hs

/-- Native fibers contain supports with live source-membership evidence. -/
def FiberNonempty (_p : Presentation q I) : Prop :=
  ∀ a, Nonempty (q.toFamily.Index a)

def FiberSingle (p : Presentation q I) : Prop :=
  ∀ a (x y : q.toFamily.Index a), p.key x.val = p.key y.val

def FiberSet (p : Presentation q I) : Prop :=
  ∀ a (x y : q.toFamily.Index a), q.target x.val = q.target y.val → p.key x.val = p.key y.val

-- [proof->req~predicate-unary-maps~1]
theorem total_fibers (p : Presentation q I) : Total p ↔ FiberNonempty p :=
  Predicates.total_fibers q

-- [proof->req~predicate-unary-maps~1]
theorem singleValued_fibers (p : Presentation q I) : SingleValued p ↔ FiberSingle p := by
  constructor
  · intro h a x y
    exact h x.val y.val (x.property.trans y.property.symm)
  · intro h x y he
    exact h (q.source x) ⟨x,rfl⟩ ⟨y,he.symm⟩

-- [proof->req~predicate-unary-maps~1]
theorem setValued_fibers (p : Presentation q I) : SetValued p ↔ FiberSet p := by
  constructor
  · intro h a x y ht
    exact h x.val y.val (x.property.trans y.property.symm) ht
  · intro h x y hs ht
    exact h (q.source x) ⟨x,rfl⟩ ⟨y,hs.symm⟩ ht

-- [proof->req~predicate-unary-maps~1]
theorem fiberNonempty_exact (p : Presentation q I) :
    FiberNonempty p ↔ ∀ a, Nonempty (p.toSpan.toFamily.Index a) :=
  (total_fibers p).symm.trans ((total_exact p).trans (Predicates.total_fibers p.toSpan))

-- [proof->req~predicate-unary-maps~1]
theorem fiberSingle_exact (p : Presentation q I) :
    FiberSingle p ↔ ∀ a, Subsingleton (p.toSpan.toFamily.Index a) :=
  (singleValued_fibers p).symm.trans
    ((singleValued_exact p).trans (Predicates.singleValued_fibers p.toSpan))

-- [proof->req~predicate-unary-maps~1]
theorem fiberSet_exact (p : Presentation q I) :
    FiberSet p ↔ ∀ a, Function.Injective (p.toSpan.toFamily.eval a) :=
  (setValued_fibers p).symm.trans
    ((setValued_exact p).trans (Predicates.setValued_fibers p.toSpan))

/-- The semantic fiber contains represented keys, not support occurrences. -/
-- [impl->req~span-family-correspondence~1]
def Fiber (p : Presentation q I) (a : A) :=
  { k : I // ∃ h : q.Link, q.source h = a ∧ p.key h = k }

def fiberTo (p : Presentation q I) (a : A) (x : Fiber p a) :
    p.toSpan.toFamily.Index a := by
  let link : p.toSpan.Link := ⟨x.val,by obtain ⟨h,_,hk⟩ := x.property; exact ⟨h,hk⟩⟩
  refine ⟨link,?_⟩
  obtain ⟨h,hs,hk⟩ := x.property
  exact (p.source_respects _ h ((p.key_representative link).trans hk.symm)).trans hs

def fiberFrom (p : Presentation q I) (a : A) (x : p.toSpan.toFamily.Index a) :
    Fiber p a :=
  ⟨x.val.val,p.representative x.val,x.property,p.key_representative x.val⟩

-- [proof->req~span-family-correspondence~1]
def fiberEquiv (p : Presentation q I) (a : A) : Fiber p a ≃ p.toSpan.toFamily.Index a where
  toFun := fiberTo p a
  invFun := fiberFrom p a
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

def presentFiber (p : Presentation q I) (a : A) (x : q.toFamily.Index a) : Fiber p a :=
  ⟨p.key x.val,x.val,x.property,rfl⟩

-- [proof->req~span-family-correspondence~1]
theorem presentFiber_eq_iff (p : Presentation q I) (a : A) (x y : q.toFamily.Index a) :
    presentFiber p a x = presentFiber p a y ↔ p.key x.val = p.key y.val :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

theorem presentFiber_surjective (p : Presentation q I) (a : A) :
    Function.Surjective (presentFiber p a) := by
  intro x
  obtain ⟨h,hs,hk⟩ := x.property
  exact ⟨⟨h,hs⟩,Subtype.ext hk⟩

noncomputable def fiberEval (p : Presentation q I) (a : A) (x : Fiber p a) : B :=
  p.toSpan.toFamily.eval a (fiberEquiv p a x)

-- [proof->req~span-family-correspondence~1]
theorem fiberEval_present (p : Presentation q I) (a : A) (x : q.toFamily.Index a) :
    fiberEval p a (presentFiber p a x) = q.target x.val := p.target_present x.val

-- [proof->req~predicate-unary-maps~1]
theorem fiber_nonempty_exact (p : Presentation q I) (a : A) :
    Nonempty (q.toFamily.Index a) ↔ Nonempty (Fiber p a) := by
  constructor
  · exact fun h => h.map (presentFiber p a)
  · rintro ⟨x⟩
    obtain ⟨h,hs,_⟩ := x.property
    exact ⟨⟨h,hs⟩⟩

-- [proof->req~predicate-unary-maps~1]
theorem fiber_subsingleton_exact (p : Presentation q I) (a : A) :
    (∀ x y : q.toFamily.Index a, p.key x.val = p.key y.val) ↔ Subsingleton (Fiber p a) := by
  constructor
  · intro h
    refine ⟨?_⟩
    intro x y
    obtain ⟨x,rfl⟩ := presentFiber_surjective p a x
    obtain ⟨y,rfl⟩ := presentFiber_surjective p a y
    exact Subtype.ext (h x y)
  · intro h x y
    exact congrArg Subtype.val (@Subsingleton.elim _ h (presentFiber p a x) (presentFiber p a y))

-- [proof->req~predicate-unary-maps~1]
theorem fiber_injective_exact (p : Presentation q I) (a : A) :
    (∀ x y : q.toFamily.Index a, q.target x.val = q.target y.val → p.key x.val = p.key y.val) ↔
      Function.Injective (fiberEval p a) := by
  constructor
  · intro h x y he
    obtain ⟨x,rfl⟩ := presentFiber_surjective p a x
    obtain ⟨y,rfl⟩ := presentFiber_surjective p a y
    apply Subtype.ext
    exact h x y ((fiberEval_present p a x).symm.trans (he.trans (fiberEval_present p a y)))
  · intro h x y he
    apply (presentFiber_eq_iff p a x y).mp
    exact h ((fiberEval_present p a x).trans (he.trans (fiberEval_present p a y).symm))

-- [proof->req~predicate-unary-maps~1]
theorem total_semantic_fibers (p : Presentation q I) :
    Total p ↔ ∀ a, Nonempty (Fiber p a) :=
  (total_fibers p).trans (forall_congr' (fiber_nonempty_exact p))

-- [proof->req~predicate-unary-maps~1]
theorem singleValued_semantic_fibers (p : Presentation q I) :
    SingleValued p ↔ ∀ a, Subsingleton (Fiber p a) :=
  (singleValued_fibers p).trans (forall_congr' (fiber_subsingleton_exact p))

-- [proof->req~predicate-unary-maps~1]
theorem setValued_semantic_fibers (p : Presentation q I) :
    SetValued p ↔ ∀ a, Function.Injective (fiberEval p a) :=
  (setValued_fibers p).trans (forall_congr' (fiber_injective_exact p))

end DPGraph.BendUnary
