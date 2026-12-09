module

public import DPGraph.BendSpan
public import DPGraph.Predicates.Meaning

/-!
# Link-sensitive inverse and triangle witnesses

SoSyM Table 3 inverse/equality, B.1 Definition 2, and B.2.1–2 with the
accepted Q1 correction. Equality of reduced endpoint relations does not erase
the multiplicity of composed links. Inverse swaps legs; it is not categorical
invertibility. The executable observations use ordinary spans independently of
the native support implementation.
-/

@[expose] public section

namespace DPGraph.BendSpanPredicateExamples

abbrev parallel (H : Type) : Span Unit Unit where
  Link := H
  source _ := ()
  target _ := ()

def path {H : Type} (h : H) : ((parallel H).comp (parallel Unit)).Link := ⟨(h,()),rfl⟩

-- [proof->req~predicate-commutation~1]
def triangle (H : Type) : Span.Iso ((parallel H).comp (parallel Unit)) (parallel H) where
  equiv :=
    { toFun := fun p => p.val.1
      invFun := path
      left_inv := fun _p => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun _ => rfl }
  source_eq _ := rfl
  target_eq _ := rfl

def swap : Span.Iso (parallel Bool) (parallel Bool) where
  equiv :=
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  source_eq _ := rfl
  target_eq _ := rfl

def relabeled := (triangle Bool).trans swap

-- [proof->req~predicate-examples~1]
theorem relabeled_commutes : Predicates.Commutation (parallel Bool) (parallel Unit) (parallel Bool) :=
  ⟨relabeled⟩

-- [proof->req~predicate-examples~1]
theorem one_direct_fails : ¬ Predicates.Commutation (parallel Bool) (parallel Unit) (parallel Unit) := by
  rintro ⟨e⟩
  have hp := e.equiv.injective (show e.equiv (path false) = e.equiv (path true) from Subsingleton.elim _ _)
  exact Bool.false_ne_true (congrArg (fun p => p.val.1) hp)

-- [proof->req~predicate-examples~1]
theorem reductions_agree : ((parallel Bool).comp (parallel Unit)).red = (parallel Unit).red := by
  funext a b
  apply propext
  cases a
  cases b
  constructor
  · intro _
    exact ⟨(),rfl,rfl⟩
  · intro _
    exact ⟨path false,rfl,rfl⟩

def outgoing : Span Bool Unit where
  Link := Bool
  source := id
  target _ := ()

-- [proof->req~predicate-inverse~1]
theorem inverse_holds : Predicates.Inverse outgoing outgoing.inverse := ⟨Span.Iso.refl _⟩

-- [proof->req~predicate-examples~1]
theorem inverse_not_categorical : ¬ Predicates.Commutation outgoing outgoing.inverse (Span.identity Bool) := by
  rintro ⟨e⟩
  let p : (outgoing.comp outgoing.inverse).Link := ⟨(false,true),rfl⟩
  have hs := e.source_eq p
  have ht := e.target_eq p
  exact Bool.false_ne_true (hs.symm.trans ht)

-- [proof->req~predicate-examples~1]
theorem empty_commutes : Predicates.Commutation (parallel Empty) (parallel Unit) (parallel Empty) :=
  ⟨triangle Empty⟩

-- [proof->req~predicate-examples~1]
theorem infinite_commutes : Predicates.Commutation (parallel Nat) (parallel Unit) (parallel Nat) :=
  ⟨triangle Nat⟩

def infiniteImage (n : Nat) : Nat := (triangle Nat).equiv (path n)

-- [proof->req~predicate-examples~1]
theorem infinite_image (n : Nat) : infiniteImage n = n := rfl

def candidate (b : Bool) : Bool := !b

-- [proof->req~predicate-commutation~1]
theorem candidate_reflects (x y : Bool) (h : candidate x = candidate y) : x = y := by
  cases x <;> cases y <;> simp_all [candidate]

-- [proof->req~predicate-commutation~1]
theorem candidate_action (b : Bool) : candidate b = relabeled.equiv (path b) := rfl

def candidatePath (p : ((parallel Bool).comp (parallel Unit)).Link) :
    ((parallel Bool).comp (parallel Unit)).Link := ⟨(candidate p.val.1,p.val.2),rfl⟩

-- [proof->req~predicate-commutation~1]
theorem candidate_path_reflects (p q : ((parallel Bool).comp (parallel Unit)).Link)
    (h : (candidatePath p).val = (candidatePath q).val) : p.val = q.val :=
  Prod.ext (candidate_reflects _ _ (congrArg Prod.fst h)) (Subsingleton.elim _ _)

-- [proof->req~predicate-commutation~1]
theorem candidate_lift_action (p : ((parallel Bool).comp (parallel Unit)).Link) :
    candidatePath p = (swap.comp (Span.Iso.refl (parallel Unit))).equiv p := rfl

def observations : List Nat :=
  [BendSpan.Fixture.tag (candidatePath (path false)).val.1,BendSpan.Fixture.tag (candidatePath (path true)).val.1,
   BendSpan.Fixture.tag (relabeled.equiv (path false)),
   BendSpan.Fixture.tag ((relabeled.equiv.symm true).val.1),
   BendSpan.Fixture.tag (outgoing.inverse.target true),infiniteImage 5]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [1,0,1,0,1,5] := rfl

end DPGraph.BendSpanPredicateExamples
