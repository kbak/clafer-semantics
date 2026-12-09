module

public import DPGraph.BendBagKey
public import DPGraph.Predicates.FunctionalKey

/-!
# Functional keys on support presentations

SoSyM B.1 Definitions 1–5/Theorems 1–2 and Table 3/Figure 21c. Function
spans have singleton bags. Pointwise equality of dependent tuples needs no
native function extensionality. Arbitrary presentations use both totality and
semantic single-valuedness; their selected values are uniquely determined.

Native normalization consumes pairwise live endpoint witnesses. Their existence
is exactly totality plus agreement with the selected value function, as proved
below. This is mathematical correspondence, not a source-translation theorem or
an assertion that affine proof closures can be copied. Choices use only Lean's
existing choice; no new axioms or restrictions on the carriers are introduced.
-/

@[expose] public section

universe s u v w i
namespace DPGraph.BendFunctionalKey

open BendSupport BendIsomorphism

variable {A : Type u} {B : Type v} {q : Span.{u,v,w} A B} {I : Type i}

-- [impl->req~predicate-key-functional~1]
def ofFunction (f : A → B) : Presentation (Span.ofFunction f) A := raw _

theorem function_total (f : A → B) : BendUnary.Total (ofFunction f) := fun a => ⟨a,rfl⟩
theorem function_single (f : A → B) : BendUnary.SingleValued (ofFunction f) := fun _ _ h => h

-- [proof->req~predicate-key-functional~1]
theorem bag_function_exact (f : A → B) (a b : A) :
    Nonempty (BendBagKey.BagEquiv (ofFunction f) a (ofFunction f) b) ↔ f a = f b := by
  rw [BendBagKey.bag_exact]
  constructor
  · rintro ⟨e⟩
    exact (Predicates.bagEquiv_ofFunction_iff f a b).mp
      ⟨e.transport (rawIso (Span.ofFunction f))⟩
  · intro h
    obtain ⟨e⟩ := (Predicates.bagEquiv_ofFunction_iff f a b).mpr h
    exact ⟨e.transport (rawIso (Span.ofFunction f)).symm⟩

/-- Native `Selection.At` retains the actual support and target value. -/
structure Selection (q : Span.{u,v,w} A B) (a : A) where
  link : q.Link
  value : B
  source : q.source link = a
  target : q.target link = value

noncomputable def choose (p : Presentation q I) (ht : BendUnary.Total p) (a : A) :
    Selection q a :=
  ⟨Classical.choose (ht a),q.target (Classical.choose (ht a)),Classical.choose_spec (ht a),rfl⟩

-- [proof->req~predicate-key-functional~1]
theorem selections_exact (p : Presentation q I) :
    Nonempty (∀ a, Selection q a) ↔ BendUnary.Total p :=
  ⟨fun ⟨selected⟩ a => ⟨(selected a).link,(selected a).source⟩,
    fun ht => ⟨choose p ht⟩⟩

-- [proof->req~predicate-key-functional~1]
theorem selection_unique (p : Presentation q I) (hs : BendUnary.SingleValued p)
    {a : A} (x y : Selection q a) : x.value = y.value :=
  x.target.symm.trans ((p.target_respects _ _ (hs _ _ (x.source.trans y.source.symm))).trans y.target)

/-- Both actual source values and support choices are supplied in pairs. -/
structure Certificate (q : Span.{u,v,w} A B) (f : A → B) where
  forth : ∀ x y : q.Link,
    { a : A // q.source x = a ∧ q.target x = f a } ×
    { b : A // q.source y = b ∧ q.target y = f b }
  back : ∀ a b : A,
    { x : q.Link // q.source x = a ∧ q.target x = f a } ×
    { y : q.Link // q.source y = b ∧ q.target y = f b }

namespace Certificate
variable {f : A → B}

theorem total (c : Certificate q f) : Function.Surjective q.source :=
  fun a => ⟨(c.back a a).1.val,(c.back a a).1.property.1⟩

theorem compatible (c : Certificate q f) (x : q.Link) : q.target x = f (q.source x) :=
  (c.forth x x).1.property.2.trans (congrArg f (c.forth x x).1.property.1.symm)

noncomputable def ofCompatible (ht : Function.Surjective q.source)
    (hf : ∀ x, q.target x = f (q.source x)) : Certificate q f where
  forth x y := (⟨q.source x,rfl,hf x⟩,⟨q.source y,rfl,hf y⟩)
  back a b :=
    (⟨Classical.choose (ht a),Classical.choose_spec (ht a),
       (hf _).trans (congrArg f (Classical.choose_spec (ht a)))⟩,
     ⟨Classical.choose (ht b),Classical.choose_spec (ht b),
       (hf _).trans (congrArg f (Classical.choose_spec (ht b)))⟩)

-- [proof->req~predicate-key-functional~1]
theorem exact : Nonempty (Certificate q f) ↔
    Function.Surjective q.source ∧ ∀ x, q.target x = f (q.source x) :=
  ⟨fun ⟨c⟩ => ⟨c.total,c.compatible⟩,fun ⟨ht,hf⟩ => ⟨ofCompatible ht hf⟩⟩

-- [proof->req~predicate-key-functional~1]
theorem red_exact (c : Certificate q f) (a : A) (b : B) : q.red a b ↔ f a = b := by
  constructor
  · rintro ⟨x,hs,ht⟩
    exact (congrArg f hs.symm).trans ((c.compatible x).symm.trans ht)
  · intro h
    exact ⟨(c.back a a).1.val,(c.back a a).1.property.1,
      (c.back a a).1.property.2.trans h⟩

end Certificate

noncomputable def values (p : Presentation q I) (ht : BendUnary.Total p)
    (hs : BendUnary.SingleValued p) : A → B :=
  Predicates.targetValue p.toSpan ((BendUnary.total_exact p).mp ht)
    ((BendUnary.singleValued_exact p).mp hs)

-- [proof->req~predicate-key-functional~1]
theorem values_on_support (p : Presentation q I) (ht : BendUnary.Total p)
    (hs : BendUnary.SingleValued p) (x : q.Link) :
    values p ht hs (q.source x) = q.target x :=
  (Predicates.targetValue_eq_of_source p.toSpan _ _ (p.present x) (p.source_present x)).trans
    (p.target_present x)

-- [proof->req~predicate-key-functional~1]
theorem selection_values (p : Presentation q I) (ht : BendUnary.Total p)
    (hs : BendUnary.SingleValued p) (a : A) (selected : Selection q a) :
    selected.value = values p ht hs a :=
  selected.target.symm.trans ((values_on_support p ht hs selected.link).symm.trans
    (congrArg (values p ht hs) selected.source))

noncomputable def certificate (p : Presentation q I) (ht : BendUnary.Total p)
    (hs : BendUnary.SingleValued p) : Certificate q (values p ht hs) :=
  Certificate.ofCompatible ht (fun x => (values_on_support p ht hs x).symm)

-- [proof->req~predicate-key-functional~1]
theorem packaging_exact (p : Presentation q I) :
    (∃ f : A → B, Nonempty (Certificate q f)) ∧ BendUnary.SingleValued p ↔
      BendUnary.Total p ∧ BendUnary.SingleValued p :=
  ⟨fun ⟨⟨_,⟨c⟩⟩,hs⟩ => ⟨c.total,hs⟩,
   fun ⟨ht,hs⟩ => ⟨⟨values p ht hs,⟨certificate p ht hs⟩⟩,hs⟩⟩

-- [proof->req~predicate-key-functional~1]
theorem certificate_values (p : Presentation q I) (ht : BendUnary.Total p)
    (hs : BendUnary.SingleValued p) {f : A → B} (c : Certificate q f) (a : A) :
    f a = values p ht hs a := by
  let x := (c.back a a).1
  exact x.property.2.symm.trans ((values_on_support p ht hs x.val).symm.trans
    (congrArg (values p ht hs) x.property.1))

/-- The certificate's complete endpoint relation preserves original semantic keys. -/
-- [impl->req~predicate-key-functional~1]
def normalize (p : Presentation q I) {f : A → B} (c : Certificate q f)
    (hs : BendUnary.SingleValued p) : Iso p (ofFunction f) where
  relation x a := q.source x = a ∧ q.target x = f a
  forth x y := ⟨((c.forth x y).1.val,(c.forth x y).2.val),
    (c.forth x y).1.property,(c.forth x y).2.property⟩
  back a b := ⟨((c.back a b).1.val,(c.back a b).2.val),
    (c.back a b).1.property,(c.back a b).2.property⟩
  source_eq _ _ h := h.1
  target_eq _ _ h := h.2
  same_out x y _a _b hx hy he := hx.1.symm.trans ((p.source_respects x y he).trans hy.1)
  same_in x y _a _b hx hy he := hs x y (hx.1.trans (he.trans hy.1.symm))

-- [proof->req~predicate-key-functional~1]
theorem normalize_action (p : Presentation q I) {f : A → B} (c : Certificate q f)
    (hs : BendUnary.SingleValued p) (x : q.Link) :
    (normalize p c hs).toSpanIso.equiv (p.present x) =
      (ofFunction f).present (q.source x) :=
  (normalize p c hs).action ⟨rfl,c.compatible x⟩

section Tuples
variable {N : Type s} {D : N → Type v}

-- [impl->req~predicate-key-functional~1]
def PointwiseInjective (f : ∀ n, A → D n) : Prop :=
  ∀ a b, (∀ n, f n a = f n b) → a = b

-- [proof->req~predicate-key-functional~1]
theorem pointwise_exact (f : ∀ n, A → D n) :
    PointwiseInjective f ↔ Function.Injective (fun a n => f n a) :=
  ⟨fun h _ _ he => h _ _ (fun n => congrFun he n),fun h _ _ he => h (funext he)⟩

-- [proof->req~predicate-key-functional~1]
theorem function_key (f : ∀ n, A → D n) :
    BendBagKey.Key (fun n => ofFunction (f n)) ↔ PointwiseInjective f := by
  constructor
  · intro h a b he
    classical
    exact h a b (fun n => Classical.choice ((bag_function_exact (f n) a b).mpr (he n)))
  · intro h a b he
    exact h a b (fun n => (bag_function_exact (f n) a b).mp ⟨he n⟩)

variable {r : ∀ n, Span.{u,v,w} A (D n)} {J : N → Type i}

/-- Mathematical counterpart of the two independently consumed native inputs. -/
def NormalizationInputs (p : ∀ n, Presentation (r n) (J n)) (f : ∀ n, A → D n) :=
  ∀ n, (Certificate (r n) (f n) × PLift (BendUnary.SingleValued (p n))) ×
    (Certificate (r n) (f n) × PLift (BendUnary.SingleValued (p n)))

-- [proof->req~predicate-key-functional~1]
theorem inputs_exact (p : ∀ n, Presentation (r n) (J n)) (f : ∀ n, A → D n) :
    Nonempty (NormalizationInputs p f) ↔
      ∀ n, BendUnary.Total (p n) ∧ BendUnary.SingleValued (p n) ∧
        ∀ x, (r n).target x = f n ((r n).source x) := by
  constructor
  · rintro ⟨input⟩ n
    exact ⟨(input n).1.1.total,(input n).1.2.down,(input n).1.1.compatible⟩
  · intro h
    exact ⟨fun n =>
      ((Certificate.ofCompatible (h n).1 (h n).2.2,⟨(h n).2.1⟩),
       (Certificate.ofCompatible (h n).1 (h n).2.2,⟨(h n).2.1⟩))⟩

noncomputable def normalizations (p : ∀ n, Presentation (r n) (J n))
    (ht : ∀ n, BendUnary.Total (p n)) (hs : ∀ n, BendUnary.SingleValued (p n)) :
    BendBagKey.Isos p (fun n => ofFunction (values (p n) (ht n) (hs n))) :=
  fun n => (normalize (p n) (certificate (p n) (ht n) (hs n)) (hs n),
    normalize (p n) (certificate (p n) (ht n) (hs n)) (hs n))

-- [proof->req~predicate-key-functional~1]
theorem key_total_single (p : ∀ n, Presentation (r n) (J n))
    (ht : ∀ n, BendUnary.Total (p n)) (hs : ∀ n, BendUnary.SingleValued (p n)) :
    BendBagKey.Key p ↔ PointwiseInjective (fun n => values (p n) (ht n) (hs n)) :=
  (BendBagKey.key_iff (normalizations p ht hs)).trans (function_key _)

end Tuples

-- [proof->req~predicate-key-functional~1]
theorem ordinary_key_exact {n : Nat} {D : Fin n → Type v}
    {r : ∀ k, Span.{u,v,w} A (D k)} {J : Fin n → Type i}
    (p : ∀ k, Presentation (r k) (J k))
    (ht : ∀ k, BendUnary.Total (p k)) (hs : ∀ k, BendUnary.SingleValued (p k)) :
    Predicates.Key (fun k => (p k).toSpan) ↔
      Function.Injective (fun a k => values (p k) (ht k) (hs k) a) :=
  (BendBagKey.key_exact p).symm.trans ((key_total_single p ht hs).trans (pointwise_exact _))

-- [proof->req~predicate-key-functional~1]
theorem index_pointwise_exact {n : Nat} {D : BendPredicateSignature.Index n → Type v}
    (f : ∀ k, A → D k) : PointwiseInjective f ↔
      Function.Injective (fun a (k : Fin n) => f ((BendPredicateSignature.indexEquiv n).symm k) a) := by
  constructor
  · intro h a b he
    apply h a b
    intro k
    have hk := congrFun he (BendPredicateSignature.indexEquiv n k)
    change f ((BendPredicateSignature.indexEquiv n).symm ((BendPredicateSignature.indexEquiv n) k)) a =
      f ((BendPredicateSignature.indexEquiv n).symm ((BendPredicateSignature.indexEquiv n) k)) b at hk
    rw [(BendPredicateSignature.indexEquiv n).symm_apply_apply k] at hk
    exact hk
  · intro h a b he
    exact h (funext (fun k => he ((BendPredicateSignature.indexEquiv n).symm k)))

-- [proof->req~predicate-key-functional~1]
theorem index_key_exact {n : Nat} {D : BendPredicateSignature.Index n → Type v}
    {r : ∀ k, Span.{u,v,w} A (D k)} {J : BendPredicateSignature.Index n → Type i}
    (p : ∀ k, Presentation (r k) (J k))
    (ht : ∀ k, BendUnary.Total (p k)) (hs : ∀ k, BendUnary.SingleValued (p k)) :
    BendBagKey.Key p ↔ Function.Injective (fun a (k : Fin n) =>
      values (p ((BendPredicateSignature.indexEquiv n).symm k))
        (ht ((BendPredicateSignature.indexEquiv n).symm k))
        (hs ((BendPredicateSignature.indexEquiv n).symm k)) a) :=
  (key_total_single p ht hs).trans (index_pointwise_exact _)

-- [proof->req~predicate-key-functional~1]
theorem zero_tuple {D : BendPredicateSignature.Index 0 → Type v}
    (f : ∀ n, A → D n) : PointwiseInjective f ↔ Subsingleton A :=
  (function_key f).symm.trans (BendBagKey.key_zero _)

end DPGraph.BendFunctionalKey
