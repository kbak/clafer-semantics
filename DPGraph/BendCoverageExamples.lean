module

public import DPGraph.Predicates.Meaning
public import DPGraph.BendSpan
public import Mathlib.Tactic.FinCases

/-!
# Cover and common-target disjointness witnesses

SoSyM Table 3 cover, §6.1.2/Figure 21, and the accepted Q8 correction.
Shared source objects do not excuse overlap. Members may contain distinct
links with identical endpoints. Finite comparison data do not restrict the
infinite target and link examples or the abstract predicate domains.
-/

@[expose] public section

namespace DPGraph.BendCoverageExamples

open Predicates

def partition (i : Fin 2) : Span Unit (Fin 2) where
  Link := Bool
  source _ := ()
  target _ := i

def partitionWitness (i : Fin 2) : Fin 2 × Bool := (i,false)

-- [proof->req~predicate-cover~1]
theorem partition_cover : Cover partition := fun b => ⟨(partitionWitness b).1,(partitionWitness b).2,rfl⟩

-- [proof->req~predicate-disjointness~1]
theorem partition_disjoint : Disjoint partition := fun _ _ different _ _ same => different same

-- [proof->req~predicate-examples~1]
theorem partition_bag (i : Fin 2) : ¬ SetValued (partition i) :=
  fun h => Bool.false_ne_true (h (show ((),i) = ((),i) from rfl))

def bagPartition (i : Fin 2) : Span Unit (Fin 2 × Nat) where
  Link := Nat × Bool
  source _ := ()
  target h := (i,h.1)

def bagWitness (b : Fin 2 × Nat) : Fin 2 × (Nat × Bool) := (b.1,(b.2,false))

-- [proof->req~predicate-cover~1]
theorem bag_cover : Cover bagPartition := fun b => ⟨(bagWitness b).1,(bagWitness b).2,rfl⟩

-- [proof->req~predicate-disjointness~1]
theorem bag_disjoint : Disjoint bagPartition :=
  fun _ _ different _ _ same => different (congrArg Prod.fst same)

theorem transported_cover : Cover bagPartition :=
  (cover_iff (fun i => Span.Iso.refl (bagPartition i))).mp bag_cover

theorem transported_disjoint : Disjoint bagPartition :=
  (disjoint_iff (fun i => Span.Iso.refl (bagPartition i))).mp bag_disjoint

-- [proof->req~predicate-examples~1]
theorem bag_has_distinct_copies (i : Fin 2) (n : Nat) :
    (bagPartition i).target (n,false) = (bagPartition i).target (n,true) ∧
      (n,false) ≠ (n,true) := ⟨rfl,fun h => Bool.false_ne_true (congrArg Prod.snd h)⟩

theorem bag_not_setValued (i : Fin 2) : ¬ SetValued (bagPartition i) := by
  intro h
  have he := h (show ((bagPartition i).source (0,false),(bagPartition i).target (0,false)) =
    ((bagPartition i).source (0,true),(bagPartition i).target (0,true)) from rfl)
  exact Bool.false_ne_true (congrArg Prod.snd he)

def repeated (_i : Fin 2) : Span (Set.univ : Set Unit) (Set.univ : Set Unit) := Span.identity _

-- [proof->req~predicate-examples~1]
theorem repeated_inclusion (i : Fin 2) : Inclusion (repeated i) :=
  ⟨Function.bijective_id,fun _ => rfl⟩

theorem repeated_cover : Cover repeated := fun b => ⟨0,b,rfl⟩

-- [proof->req~predicate-disjointness~1]
theorem repeated_not_disjoint : ¬ Disjoint repeated :=
  fun h => h 0 1 (by decide) ⟨(),trivial⟩ ⟨(),trivial⟩ rfl

def emptyMember : Span Unit Unit where
  Link := Empty
  source := Empty.elim
  target := Empty.elim

def emptyFamily (_i : Fin 2) := emptyMember

-- [proof->req~predicate-examples~1]
theorem empty_disjoint : Disjoint emptyFamily := fun _ _ _ h => Empty.elim h

theorem empty_not_cover : ¬ Cover emptyFamily := by
  intro h
  obtain ⟨_,l,_⟩ := h ()
  exact Empty.elim l

def zeroFamily (_i : Fin 0) : Span Unit Unit := Span.identity Unit

-- [proof->req~predicate-examples~1]
theorem zero_disjoint : Disjoint zeroFamily := fun i => Fin.elim0 i

theorem zero_not_cover : ¬ Cover zeroFamily := by
  intro h
  obtain ⟨i,_,_⟩ := h ()
  exact Fin.elim0 i

def zeroEmpty (i : Fin 0) : Span Unit Empty := Fin.elim0 i

theorem zero_empty_cover : Cover zeroEmpty := fun b => Empty.elim b

def choose (zero one : Bool) (i : Fin 2) : Bool := if i.val = 0 then zero else one

def singletonFamily (s0 s1 t0 t1 : Bool) (i : Fin 2) : Span Bool Bool where
  Link := Unit
  source _ := choose s0 s1 i
  target _ := choose t0 t1 i

-- [proof->req~predicate-disjointness~1]
theorem singleton_disjoint (s0 s1 t0 t1 : Bool) :
    Disjoint (singletonFamily s0 s1 t0 t1) ↔ t0 ≠ t1 := by
  constructor
  · intro h same
    exact h 0 1 (by decide) () () same
  · intro different i j ij h k same
    fin_cases i <;> fin_cases j <;> simp_all [singletonFamily,choose]

def check (_s0 _s1 t0 t1 : Bool) : Bool := decide (t0 ≠ t1)

-- [proof->req~predicate-disjointness~1]
theorem check_spec (s0 s1 t0 t1 : Bool) :
    check s0 s1 t0 t1 = true ↔ Disjoint (singletonFamily s0 s1 t0 t1) := by
  simpa only [check,decide_eq_true_eq] using (singleton_disjoint s0 s1 t0 t1).symm

def observations : List Nat :=
  [BendSpan.Fixture.tag (check false false false false),
   BendSpan.Fixture.tag (check false true false false),
   BendSpan.Fixture.tag (check false false false true),
   BendSpan.Fixture.tag (check false true false true),
   (partitionWitness 0).1.val,(partitionWitness 1).1.val,
   (bagWitness (1,5)).1.val,(bagWitness (1,5)).2.1]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [0,0,1,1,0,1,1,5] := rfl

end DPGraph.BendCoverageExamples
