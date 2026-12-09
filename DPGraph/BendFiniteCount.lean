module

public import DPGraph.BendMultiplicityBounds
public import DPGraph.Predicates.Finite

/-!
SoSyM Table 3/Appendix 1: exact finite specialization of cardinal bounds.
A certificate enumerates the represented key image of the counted carrier only.
Supports, ambient objects and all other fibers may remain infinite. Two native
consumers receive independent certificates of the same fact, which changes no
mathematical premise. Native order uses structural Unit/Empty evidence; its
meaning is ordinary natural-number order. This is mathematical correspondence,
not a verified source translation.
-/

@[expose] public section
universe h i u v w
namespace DPGraph.BendFiniteCount

open BendMultiplicityBounds BendPredicateSignature

-- [impl->req~reusable-span-laws~1]
noncomputable def LE : Nat → Nat → Type
  | 0,_ => Unit
  | _+1,0 => Empty
  | m+1,n+1 => LE m n

-- [proof->req~reusable-span-laws~1]
theorem le_exact (m n : Nat) : Nonempty (LE m n) ↔ m ≤ n := by
  induction m generalizing n with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨()⟩⟩
  | succ m ih =>
    cases n with
    | zero => simp [LE]
    | succ n => simpa [LE] using ih n

-- [proof->req~reusable-span-laws~1]
theorem finite_embedding_exact (m n : Nat) :
    Nonempty (Embedding (id : Index m → Index m) (id : Index n → Index n)) ↔ m ≤ n := by
  rw [embedding_exact]
  rw [embedding_congr (indexHead m) (indexHead n)]
  simp [Function.Embedding.nonempty_iff_card_le]

-- [proof->req~reusable-span-laws~1]
theorem finite_embedding_order (m n : Nat) :
    Nonempty (Embedding (id : Index m → Index m) (id : Index n → Index n)) ↔ Nonempty (LE m n) :=
  (finite_embedding_exact m n).trans (le_exact m n).symm

def CountUpper (n : Nat) : Predicates.Upper → Type
  | .finite hi => LE n hi
  | .unbounded => Unit

-- [impl->req~reusable-span-laws~1]
structure Count (r : Predicates.Range) (n : Nat) where
  lower : LE r.lower n
  upper : CountUpper n r.upper

-- [proof->req~reusable-span-laws~1]
theorem count_exact (r : Predicates.Range) (n : Nat) :
    Nonempty (Count r n) ↔ Predicates.CountInRange r n := by
  have lo := le_exact r.lower n
  cases r with
  | mk lower upper =>
    cases upper with
    | finite hi =>
      constructor
      · rintro ⟨⟨l,h⟩⟩
        exact ⟨lo.mp ⟨l⟩,(le_exact n hi).mp ⟨h⟩⟩
      · rintro ⟨l,h⟩
        obtain ⟨l⟩ := lo.mpr l
        obtain ⟨h⟩ := (le_exact n hi).mpr h
        exact ⟨⟨l,h⟩⟩
    | unbounded =>
      constructor
      · rintro ⟨⟨l,_⟩⟩
        exact ⟨lo.mp ⟨l⟩,trivial⟩
      · rintro ⟨l,_⟩
        obtain ⟨l⟩ := lo.mpr l
        exact ⟨⟨l,()⟩⟩

/-- Forgetting endpoints for counting retains the original semantic key map. -/
def point (H : Type h) : Span Unit Unit where
  Link := H
  source _ := ()
  target _ := ()

def pointPresentation {H : Type h} {I : Type i} (key : H → I) : BendSupport.Presentation (point H) I where
  key := key
  source_respects _ _ _ := rfl
  target_respects _ _ _ := rfl

-- [impl->req~reusable-span-laws~1]
abbrev Presentation {H : Type h} {I : Type i} (key : H → I) (n : Nat) :=
  BatchIso (pointPresentation key) (pointPresentation (id : Index n → Index n))

/-- Native enumeration is exact for represented key identities, including duplicate
or infinitely many supports of the same key. -/
-- [proof->req~reusable-span-laws~1]
theorem presentation_exact {H : Type h} {I : Type i} (key : H → I) (n : Nat) :
    Nonempty (Presentation key n) ↔ Nonempty (Head key ≃ Fin n) := by
  rw [batchIso_exact]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.equiv.trans (indexHead n)⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.trans (indexHead n).symm,fun _ => rfl,fun _ => rfl⟩⟩

/-- Any supplied finite enumeration counts the key image, irrespective of support count. -/
-- [proof->req~reusable-span-laws~1]
theorem presentation_card {H : Type h} {I : Type i} (key : H → I) (n : Nat)
    [Fintype (Head key)] : Nonempty (Presentation key n) ↔ Fintype.card (Head key) = n := by
  rw [presentation_exact]
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e
  · intro h
    exact ⟨Fintype.equivFinOfCardEq h⟩

/-- The lower and upper consumers need no stronger mathematical certificate. -/
-- [proof->req~reusable-span-laws~1]
theorem presentations_exact {H : Type h} {I : Type i} (key : H → I) (n : Nat) :
    Nonempty (Presentation key n × Presentation key n) ↔ Nonempty (Head key ≃ Fin n) :=
  ⟨fun ⟨e,_⟩ => (presentation_exact key n).mp ⟨e⟩,fun h =>
    let ⟨e⟩ := (presentation_exact key n).mpr h
    ⟨e,e⟩⟩

-- [proof->req~reusable-span-laws~1]
theorem index_count (r : Predicates.Range) (n : Nat) :
    Nonempty (Bounds r (id : Index n → Index n)) ↔ Predicates.CountInRange r n := by
  rw [bounds_exact]
  rw [Predicates.inRange_iff r (indexHead n)]
  simpa using Predicates.inRange_card r (Fin n)

/-- Exactly the native finite-count bridge, for arbitrary support/key universes. -/
-- [proof->req~reusable-span-laws~1]
theorem finite_count {H : Type h} {I : Type i} (key : H → I) (n : Nat)
    (presentation : Presentation key n) (r : Predicates.Range) :
    Nonempty (Bounds r key) ↔ Predicates.CountInRange r n := by
  obtain ⟨e⟩ := (presentation_exact key n).mp ⟨presentation⟩
  rw [bounds_exact,Predicates.inRange_iff r e]
  simpa using Predicates.inRange_card r (Fin n)

-- [proof->req~reusable-span-laws~1]
theorem finite_count_native {H : Type h} {I : Type i} (key : H → I) (n : Nat)
    (presentation : Presentation key n) (r : Predicates.Range) :
    Nonempty (Bounds r key) ↔ Nonempty (Count r n) :=
  (finite_count key n presentation r).trans (count_exact r n).symm

/-- No finiteness premise is needed on any unrelated object or link carrier. -/
-- [proof->req~reusable-span-laws~1]
theorem finite_fiber_count {A : Type u} {B : Type v} {q : Span.{u,v,w} A B}
    {I : Type i} (p : BendSupport.Presentation q I) (a : A) (n : Nat)
    (presentation : Presentation (BendBagKey.fiber p a).key n) (r : Predicates.Range) :
    Nonempty (Bounds r (BendBagKey.fiber p a).key) ↔ Predicates.CountInRange r n :=
  finite_count _ n presentation r

-- [proof->req~reusable-span-laws~1]
theorem empty_bounds (r : Predicates.Range) :
    Nonempty (Bounds r (id : Index 0 → Index 0)) ↔ Predicates.CountInRange r 0 :=
  index_count r 0

-- [proof->req~reusable-span-laws~1]
theorem unbounded {H : Type h} {I : Type i} (key : H → I) (n lo : Nat)
    (presentation : Presentation key n) :
    Nonempty (Bounds ⟨lo,.unbounded⟩ key) ↔ lo ≤ n := by
  simpa [Predicates.CountInRange] using finite_count key n presentation ⟨lo,.unbounded⟩

end DPGraph.BendFiniteCount
