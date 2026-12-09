module

public import FormalCD.BendInteger
public import DPGraph.BendFiniteCount

/-! Canonical signed integer order for Figure 8 line 9 and the accepted Q7
comparison direction. The native relation uses the existing structural natural
order, reverses it for two negative values, and handles both cross-zero cases.
The executable comparison reflects exactly mathematical Int order. There are
no machine bounds or restrictions on any ambient carrier. This mathematical
correspondence is not a verified translation of the native source. -/

@[expose] public section
namespace FormalCD.BendIntegerOrder
open BendInteger

-- [impl->req~formalcd-vc-semantics~1]
noncomputable def Leq : Integer → Integer → Type
  | .nonnegative m,.nonnegative n => DPGraph.BendFiniteCount.LE m n
  | .negative m,.negative n => DPGraph.BendFiniteCount.LE n m
  | .negative _,.nonnegative _ => Unit
  | .nonnegative _,.negative _ => Empty

-- [proof->req~formalcd-vc-semantics~1]
theorem le_exact (a b : Integer) : Nonempty (Leq a b) ↔ toInt a ≤ toInt b := by
  cases a <;> cases b <;>
    simp [Leq,DPGraph.BendFiniteCount.le_exact,toInt,Int.negSucc_eq] <;> (try omega)
  constructor
  · intro _; omega
  · intro _; exact ⟨()⟩

def compareNat (m n : Nat) : Bool :=
  Nat.rec (fun _ => true) (fun _ previous value =>
    match value with | 0 => false | k+1 => previous k) m n

-- [proof->req~formalcd-vc-semantics~1]
theorem compareNat_exact (m n : Nat) : compareNat m n = true ↔ m ≤ n := by
  induction m generalizing n with
  | zero => simp [compareNat]
  | succ m ih =>
    cases n with
    | zero => simp [compareNat]
    | succ n => simpa [compareNat] using ih n

-- [impl->req~formalcd-vc-semantics~1]
def compare : Integer → Integer → Bool
  | .nonnegative m,.nonnegative n => compareNat m n
  | .negative m,.negative n => compareNat n m
  | .negative _,.nonnegative _ => true
  | .nonnegative _,.negative _ => false

-- [proof->req~formalcd-vc-semantics~1]
theorem compare_exact (a b : Integer) : compare a b = true ↔ toInt a ≤ toInt b := by
  cases a <;> cases b <;> simp [compare,compareNat_exact,toInt,Int.negSucc_eq] <;> omega

-- [proof->req~formalcd-vc-semantics~1]
theorem reflection (a b : Integer) : compare a b = true ↔ Nonempty (Leq a b) :=
  (compare_exact a b).trans (le_exact a b).symm

-- [proof->req~formalcd-vc-semantics~1]
theorem reject (a b : Integer) : compare a b = false ↔ ¬ Nonempty (Leq a b) := by
  rw [← reflection]
  cases compare a b <;> simp

-- [proof->req~formalcd-vc-semantics~1]
theorem reflexive (a : Integer) : Nonempty (Leq a a) := (le_exact a a).mpr le_rfl

-- [proof->req~formalcd-vc-semantics~1]
theorem transitive (a b c : Integer) (h : Leq a b) (k : Leq b c) : Nonempty (Leq a c) :=
  (le_exact a c).mpr (le_trans ((le_exact a b).mp ⟨h⟩) ((le_exact b c).mp ⟨k⟩))

-- [proof->req~formalcd-vc-semantics~1]
theorem antisymmetric (a b : Integer) (h : Leq a b) (k : Leq b a) : a = b :=
  integerEquiv.injective (le_antisymm ((le_exact a b).mp ⟨h⟩) ((le_exact b a).mp ⟨k⟩))

-- [proof->req~formalcd-vc-semantics~1]
theorem total (a b : Integer) : Nonempty (Leq a b) ∨ Nonempty (Leq b a) := by
  rw [le_exact,le_exact]
  exact le_total _ _

-- [proof->req~formalcd-vc-semantics~1]
theorem equality_allowed (a : Integer) : compare a a = true := (compare_exact a a).mpr le_rfl

-- [proof->req~formalcd-vc-semantics~1]
theorem all_integer_comparisons (a b : Int) : compare (fromInt a) (fromInt b) = true ↔ a ≤ b := by
  rw [compare_exact,to_from,to_from]

end FormalCD.BendIntegerOrder
