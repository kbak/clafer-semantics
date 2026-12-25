module

public import Clafer.Behavioral.BitVector
public import Clafer.Behavioral.BitVectorVerification
public import Clafer.Behavioral.IntegerObservationExamples

/-!
# Kernel-checked witnesses for fixed-width bitvectors and finite-state `l2s`

Exercises:
1. Strict D3 scalar extraction vs. S11 empty-to-0 / multi-element integer coercion.
2. Modular wrapping arithmetic, bitwise ops, and total SMT-LIB2 overshifts.
3. Strict D3 division/remainder by zero vs. SMT-LIB2 total `bvudiv`/`bvsdiv`
   and defined wrapping `sdiv INT_MIN (-1) = INT_MIN`.
4. Power-of-2 (`bv4`) vs. non-power-of-2 (`bv6`) negative-count rotate boundary.
5. Unsigned vs. signed comparisons, width-changing ops (`slice`/`concat`/`zext`/`sext`),
   and `literalFits` boundary checks.
6. Wrapping `Fold.evalBV` and unsigned `Extreme.selectBV` (empty strictness).
7. Finite-state `l2s` proof over a `BitVec w` (and concrete `BitVec 4`) wrapping
   counter without `--minint`/`--maxint` bounds, plus `NoInitPath 16` termination
   over `BitVec 4`.
-/

@[expose] public section
namespace Clafer.Behavioral.BitVectorExamples

open Clafer.Behavioral
open Clafer.Behavioral.BitVector
open Clafer.Behavioral.BitVectorVerification
open Clafer.Behavioral.IntegerObservationExamples
open Clafer.Behavioral.TransitionSystem

/-! ## 1. Concrete realizations and D3 strict extraction vs. S11 coercion -/

-- [utest->req~behavioral-reference-atoms~1]
def bv4Realization : Realization 4 (BitVec 4) where
  width_pos := show 1 ≤ 4 by decide
  encode := Function.Embedding.refl _
  decode := id
  decode_encode _ := rfl

def taggedBV4 : Realization 4 (Option (BitVec 4)) where
  width_pos := show 1 ≤ 4 by decide
  encode := ⟨some, Option.some_injective _⟩
  decode := fun o => o.getD 0#4
  decode_encode _ := rfl

theorem strict_extract_witnesses :
    taggedBV4.extract {some 5#4} = some 5#4 ∧
    taggedBV4.extract ∅ = none ∧
    taggedBV4.extract {some 1#4, some 2#4} = none ∧
    taggedBV4.extract {none} = none ∧
    taggedBV4.operand (some ∅) = none := by
  refine ⟨taggedBV4.extract_encoded 5#4, taggedBV4.extract_empty, ?_, ?_, taggedBV4.operand_empty⟩
  · exact taggedBV4.extract_multiple (x := some 1#4) (y := some 2#4) (by simp) (by simp) (by decide)
  · apply taggedBV4.extract_wrong_domain
    rintro ⟨bv, h⟩
    cases h

theorem d3_strict_vs_s11_integer_coercion :
    bv4Realization.extract ∅ = none ∧
    IntegerObservation.coerce integers ∅ = some 0 ∧
    bv4Realization.extract {1#4, 2#4} = none ∧
    IntegerObservation.coerce integers {1, 2} = some 3 := by
  refine ⟨bv4Realization.extract_empty, IntegerObservation.coerce_empty integers, ?_, ?_⟩
  · exact bv4Realization.extract_multiple (x := 1#4) (y := 2#4) (by simp) (by simp) (by decide)
  · classical
    have hfin : ({1, 2} : Set Int).Finite := (Set.finite_singleton (2 : Int)).insert 1
    have htyped : ({1, 2} : Set Int) ⊆ integers.domain := fun x _ => ⟨x, rfl⟩
    rw [IntegerObservation.coerce_finite integers hfin htyped]
    have hto : hfin.toFinset = {1, 2} := by ext x; simp
    rw [hto, Finset.sum_pair (by decide)]
    rfl

/-! ## 2. Wrapping arithmetic, bitwise ops, and total SMT-LIB2 overshifts -/

-- [utest->req~behavioral-reference-atoms~1]
theorem wrapping_arithmetic_and_bitwise :
    Binary.add.apply 15#4 1#4 = some 0#4 ∧
    Binary.sub.apply 0#4 1#4 = some 15#4 ∧
    Binary.mul.apply 5#4 4#4 = some 4#4 ∧
    Unary.neg.apply 0#4 = 0#4 ∧
    Unary.neg.apply 8#4 = 8#4 ∧
    Unary.bitNot.apply 0b1010#4 = 0b0101#4 ∧
    Binary.bitAnd.apply 0b1100#4 0b1010#4 = some 0b1000#4 ∧
    Binary.bitOr.apply 0b1100#4 0b1010#4 = some 0b1110#4 ∧
    Binary.bitXor.apply 0b1100#4 0b1010#4 = some 0b0110#4 := by
  decide

theorem smtlib2_overshift_witnesses :
    Binary.shl.apply 0b1011#4 4#4 = some 0#4 ∧
    Binary.lshr.apply 0b1011#4 4#4 = some 0#4 ∧
    Binary.ashr.apply 0b1011#4 4#4 = some 0b1111#4 ∧
    Binary.ashr.apply 0b0111#4 4#4 = some 0#4 := by
  decide

theorem in_range_shift_witnesses :
    Binary.shl.apply 0b1010#4 1#4 = some 0b0100#4 ∧
    Binary.lshr.apply 0b1010#4 1#4 = some 0b0101#4 ∧
    Binary.ashr.apply 0b1010#4 1#4 = some 0b1101#4 ∧
    Binary.ashr.apply 0b0110#4 1#4 = some 0b0011#4 ∧
    Binary.shl.apply 0b1010#4 2#4 = some 0b1000#4 ∧
    Binary.lshr.apply 0b1010#4 2#4 = some 0b0010#4 ∧
    Binary.ashr.apply 0b1010#4 2#4 = some 0b1110#4 := by
  decide

/-! ## 3. D3 div/rem by zero vs. SMT-LIB2 total semantics and `INT_MIN / -1` -/

-- [utest->req~behavioral-reference-atoms~1]
theorem d3_div_zero_vs_smtlib2_and_intMin :
    Binary.udiv.apply 5#4 0#4 = none ∧
    Binary.urem.apply 5#4 0#4 = none ∧
    Binary.sdiv.apply 5#4 0#4 = none ∧
    Binary.srem.apply 5#4 0#4 = none ∧
    Binary.udiv.apply 0#4 0#4 = none ∧
    Binary.sdiv.apply (-5#4) 0#4 = none ∧
    BitVec.smtUDiv 5#4 0#4 = 15#4 ∧
    BitVec.smtSDiv 5#4 0#4 = 15#4 ∧
    BitVec.smtSDiv (-5#4) 0#4 = 1#4 ∧
    Binary.sdiv.apply (BitVec.intMin 4) (-1#4) = some (BitVec.intMin 4) ∧
    Binary.srem.apply (BitVec.intMin 4) (-1#4) = some 0#4 := by
  decide

theorem signed_truncating_div_rem_bv4 :
    Binary.sdiv.apply (-5#4) 2#4 = some (-2#4) ∧
    Binary.srem.apply (-5#4) 2#4 = some (-1#4) ∧
    Binary.sdiv.apply 5#4 (-2#4) = some (-2#4) ∧
    Binary.srem.apply 5#4 (-2#4) = some 1#4 ∧
    Binary.sdiv.apply (-5#4) (-2#4) = some 2#4 ∧
    Binary.srem.apply (-5#4) (-2#4) = some (-1#4) := by
  decide

theorem undefined_propagation_bv4 :
    Binary.mul.eval (some 0#4) (Binary.udiv.apply 5#4 0#4) = none ∧
    Binary.add.eval (taggedBV4.extract ∅) (some 1#4) = none := by
  rw [taggedBV4.extract_empty]
  exact ⟨rfl, rfl⟩

/-! ## 4. Power-of-2 vs. non-power-of-2 negative-count rotate boundary -/

-- [utest->req~behavioral-reference-atoms~1]
theorem rotl_negOne_bv4_agrees_with_rotr_one (x : BitVec 4) :
    Binary.rotl.apply x (-1#4) = Binary.rotr.apply x 1#4 :=
  rotl_negOne_eq_rotr_one_of_dvd (by decide) ⟨4, by decide⟩ x

theorem rotl_negOne_bv6_diverges :
    (-1#6).toNat = 63 ∧
    (-1#6).toNat % 6 = 3 ∧
    Binary.rotl.apply 0b100001#6 (-1#6) = some 0b001100#6 ∧
    Binary.rotr.apply 0b100001#6 1#6 = some 0b110000#6 ∧
    Binary.rotl.apply 0b100001#6 (-1#6) ≠ Binary.rotr.apply 0b100001#6 1#6 :=
  rotl_negOne_bv6_boundary

/-! ## 5. Comparisons, width-changing ops, and integer conversions -/

-- [utest->req~behavioral-reference-atoms~1]
theorem unsigned_vs_signed_comparison_bv4 :
    Compare.ult.holds 1#4 15#4 ∧
    Compare.slt.holds 15#4 1#4 ∧
    Compare.eval .ult (taggedBV4.extract ∅) (some 1#4) = none := by
  refine ⟨rfl, rfl, ?_⟩
  rw [taggedBV4.extract_empty]
  rfl

theorem width_changing_and_conversions :
    slice 5 2 0b10110100#8 = 0b1101#4 ∧
    concat 0xA#4 0x5#4 = 0xA5#8 ∧
    zext 8 0xF#4 = 0x0F#8 ∧
    sext 8 0xF#4 = 0xFF#8 ∧
    toUInt 0xF#4 = 15 ∧
    toSInt 0xF#4 = -1 ∧
    ofInt 4 20 = 4#4 := by
  decide

theorem width_checked_and_eval_witnesses :
    sliceChecked 5 2 0b10110100#8 = some 0b1101#4 ∧
    sliceChecked 2 5 0b10110100#8 = none ∧
    sliceChecked 8 0 0b10110100#8 = none ∧
    zextChecked 8 0xF#4 = some 0x0F#8 ∧
    zextChecked 2 0xF#4 = none ∧
    sextChecked 8 0xF#4 = some 0xFF#8 ∧
    sextChecked 8 0#0 = none ∧
    sliceEval 5 2 (none : Option (BitVec 8)) = none ∧
    concatEval (some 0xA#4) (some 0x5#4) = some 0xA5#8 ∧
    concatEval (none : Option (BitVec 4)) (some 0x5#4) = none ∧
    zextEval 8 (some 0xF#4) = some 0x0F#8 ∧
    sextEval 8 (none : Option (BitVec 4)) = none ∧
    toUIntEval (some 0xF#4) = some 15 ∧
    toSIntEval (some 0xF#4) = some (-1) ∧
    ofIntEval 4 (some 20) = some 4#4 ∧
    ofIntEval 4 none = none := by
  decide

theorem literalFits_bv4_boundaries :
    literalFits (-8) 4 ∧
    literalFits 15 4 ∧
    ¬ literalFits (-9) 4 ∧
    ¬ literalFits 16 4 := by
  unfold literalFits
  decide

/-! ## 6. Wrapping folds and unsigned extrema -/

-- [utest->req~behavioral-reference-atoms~1]
theorem wrapping_folds_bv4 :
    Fold.evalBV .sum (Set.univ : Set (Fin 2)) (fun _ => some (10#4)) = some 4#4 ∧
    Fold.evalBV .product (Set.univ : Set (Fin 2)) (fun _ => some (10#4)) = some 4#4 ∧
    Fold.evalBV .sum (∅ : Set Nat) (fun _ => (none : Option (BitVec 4))) = some 0#4 ∧
    Fold.evalBV .product (∅ : Set Nat) (fun _ => (none : Option (BitVec 4))) = some 1#4 ∧
    Fold.evalBV .sum ({0, 1} : Set Nat) (fun i => if i = 0 then some 3#4 else none) = none ∧
    Fold.evalBV .product (Set.univ : Set Nat) (fun _ => some 1#4) = none := by
  classical
  refine ⟨?_, ?_, sumBV_empty _, productBV_empty _, ?_, foldBV_infinite _ Set.infinite_univ _⟩
  · rw [foldBV_finite _ Set.finite_univ _ (by simp)]
    rw [finsetSum_eq_ofNat_sum]
    have hto : Set.finite_univ.toFinset = (Finset.univ : Finset (Fin 2)) := by ext x; simp
    rw [hto]
    decide
  · rw [foldBV_finite _ Set.finite_univ _ (by simp)]
    rw [finsetProd_eq_ofNat_prod]
    have hto : Set.finite_univ.toFinset = (Finset.univ : Finset (Fin 2)) := by ext x; simp
    rw [hto]
    decide
  · exact foldBV_missing _ _ (x := 1) (by simp) (by simp)

theorem unsigned_extrema_and_empty_strictness :
    Extreme.selectBV .minimum bv4Realization {15#4, 1#4} = some {1#4} ∧
    Extreme.selectBV .maximum bv4Realization {15#4, 1#4} = some {15#4} ∧
    Extreme.selectBV .minimum bv4Realization ∅ = some ∅ ∧
    bv4Realization.operand (Extreme.selectBV .minimum bv4Realization ∅) = none ∧
    IntegerObservation.operand integers (Aggregate.Extreme.minimum.select integers ∅) = some 0 := by
  have htyped : ({15#4, 1#4} : Set (BitVec 4)) ⊆ bv4Realization.domain := fun x _ => ⟨x, rfl⟩
  refine ⟨?_, ?_, selectBV_empty _ _, empty_extremeBV_operand _ _, Aggregate.empty_extreme_operand _ _⟩
  · rw [selectBV_of_subset _ bv4Realization htyped]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Extreme.beforeBV]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · have hle : (15#4 : BitVec 4).toNat ≤ (1#4 : BitVec 4).toNat := h 1#4 (Or.inr rfl)
        exact absurd hle (by decide)
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl | rfl) <;> decide
  · rw [selectBV_of_subset _ bv4Realization htyped]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Extreme.beforeBV]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · have hle : (15#4 : BitVec 4).toNat ≤ (1#4 : BitVec 4).toNat := h 15#4 (Or.inl rfl)
        exact absurd hle (by decide)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl) <;> decide

/-! ## 7. Finite-state `l2s` proof over `BitVec w` (no `--minint`/`--maxint` bounds!) -/

-- [utest->req~behavioral-k-induction~1]
/-- Wrapping `BitVec w` counter paired with a monotone Boolean latch `seenMax`
(`TotalBitVecObsState Bool (fun _ : Fin 1 => w)`): `x₀ = 0#w`, `x' = x + 1#w`,
`seenMax' = seenMax || (x == allOnes w)`. -/
def bvWrapCounterTS (w : Nat) : System (TotalBitVecObsState Bool (fun _ : Fin 1 => w)) where
  init st := st.1 = false ∧ st.2 0 = 0#w
  trans st st' :=
    st'.2 0 = st.2 0 + 1#w ∧
    st'.1 = (st.1 || decide (st.2 0 = BitVec.allOnes w))

/-- Negated-liveness Büchi fairness `GF (seenMax = false)` expressing that the
counter never hits `allOnes w`. -/
def bvWrapCounterFair (w : Nat) :
    Fin 1 → TotalBitVecObsState Bool (fun _ : Fin 1 => w) → Prop :=
  fun _ st => st.1 = false

/-- 1-inductive invariant proving `¬ l2sBad` on `bvWrapCounterTS.l2sSystem`:
while `seenMax = false`, each transition strictly increases `(cur.2 0).toNat`,
preventing any fair cycle from closing back to `savedObs`. -/
private def bvWrapL2SInv (w : Nat)
    (st : System.L2SState (TotalBitVecObsState Bool (fun _ : Fin 1 => w))
      (TotalBitVecObsState Bool (fun _ : Fin 1 => w)) 1) : Prop :=
  st.saved = true →
    ∃ b0 x0,
      st.savedObs = some (b0, fun _ => x0) ∧
      (b0 = true → st.cur.1 = true) ∧
      (st.seenFair 0 = true → b0 = false) ∧
      (st.cur.1 = false → x0.toNat < (st.cur.2 0).toNat)

private theorem toNat_add_one_gt_of_ne_allOnes {w : Nat} (hw : ValidWidth w)
    {x : BitVec w} (hne : x ≠ BitVec.allOnes w) :
    x.toNat < (x + 1#w).toNat := by
  have hpow : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  have hne_top : x.toNat ≠ 2 ^ w - 1 := by
    intro heq
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [heq, BitVec.toNat_allOnes]
  have hlt : x.toNat + 1 < 2 ^ w := by
    have hx := x.isLt
    omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt hlt]
  omega

/-- Inductive proof that `l2sBad` is unreachable in `(bvWrapCounterTS w).l2sSystem`
for EVERY valid width `w ≥ 1` (requiring no `--minint`/`--maxint` bounds). -/
theorem bvWrapCounter_l2s_never_bad {w : Nat} (hw : ValidWidth w) :
    ((bvWrapCounterTS w).l2sSystem id (bvWrapCounterFair w) (fun _ => True)).ReachInvariant
      (fun st => ¬ System.l2sBad id st) := by
  have hinv : ((bvWrapCounterTS w).l2sSystem id (bvWrapCounterFair w) (fun _ => True)).ReachInvariant
      (bvWrapL2SInv w) := by
    refine ((bvWrapCounterTS w).l2sSystem id (bvWrapCounterFair w) (fun _ => True)).kInduction_sound
      (k := 1) ?_ ?_
    · intro p m hm hp
      have hm0 : m = 0 := by omega
      subst hm0
      intro hsaved
      have h0 : (p 0).saved = false := hp.1.2.1
      rw [h0] at hsaved
      cases hsaved
    · intro p hp hprev
      have h0 := hprev 0 (by omega)
      have htr := hp 0 (by omega)
      rcases htr with ⟨hstep, hmon, _, _, hsnap, hhold⟩
      rcases hstep with ⟨hinc, hflag⟩
      intro hsaved1
      cases hs0 : (p 0).saved with
      | false =>
        obtain ⟨hobs, hfair⟩ := hsnap hs0 hsaved1
        refine ⟨(p 0).cur.1, (p 0).cur.2 0, ?_, ?_, ?_, ?_⟩
        · rw [hobs]
          congr 1
          exact Prod.ext rfl (funext fun i => congrArg (p 0).cur.2 (Subsingleton.elim i 0))
        · intro hb0
          simp [hflag, hb0]
        · intro hsf
          exact (hfair 0).mp hsf
        · intro hf1
          rw [hflag] at hf1
          have hcur0 : (p 0).cur.1 = false := by
            cases h : (p 0).cur.1 <;> simp_all
          have hne : (p 0).cur.2 0 ≠ BitVec.allOnes w := by
            intro heq
            simp [hcur0, heq] at hf1
          rw [hinc]
          exact toNat_add_one_gt_of_ne_allOnes hw hne
      | true =>
        obtain ⟨b0, x0, hobs0, hb0_imp, hsf0_imp, hlt0⟩ := h0 hs0
        obtain ⟨hobs1, hfair1⟩ := hhold hs0
        refine ⟨b0, x0, hobs1.trans hobs0, ?_, ?_, ?_⟩
        · intro hb0
          simp [hflag, hb0_imp hb0]
        · intro hsf1
          rcases (hfair1 0).mp hsf1 with hsf0 | hcur0
          · exact hsf0_imp hsf0
          · cases hb : b0 with
            | false => rfl
            | true =>
              have h1 := hb0_imp hb
              rw [hcur0] at h1
              cases h1
        · intro hf1
          rw [hflag] at hf1
          have hcur0 : (p 0).cur.1 = false := by
            cases h : (p 0).cur.1 <;> simp_all
          have hne : (p 0).cur.2 0 ≠ BitVec.allOnes w := by
            intro heq
            simp [hcur0, heq] at hf1
          rw [hinc]
          exact Nat.lt_trans (hlt0 hcur0) (toNat_add_one_gt_of_ne_allOnes hw hne)
  intro st hreach hbad
  obtain ⟨b0, x0, hobs, _, hsf_imp, hlt⟩ := hinv st hreach hbad.1
  have hb0 : b0 = false := hsf_imp (hbad.2.2.2 0)
  have heq : st.cur = (b0, fun _ => x0) := Option.some.inj (hbad.2.1.symm.trans hobs)
  have hcur1 : st.cur.1 = false := by rw [heq, hb0]
  have hcur2 : st.cur.2 0 = x0 := by rw [heq]
  have hcontr := hlt hcur1
  rw [hcur2] at hcontr
  exact Nat.lt_irrefl _ hcontr

/-- Finite-state `l2s` liveness theorem for ANY valid bitvector width `w ≥ 1`:
using `totalBitVecObs_l2sSystem_proves_fair_safety`, every wrapping counter run
`σ 0 = 0#w, σ (t + 1) = σ t + 1#w` MUST reach `BitVec.allOnes w` — with zero
integer bounds (`--minint`/`--maxint`), contrasting with unbounded `Int` where
`l2s` is unsound (`KInductionExamples.l2s_unsound_on_infinite_state`). -/
theorem bvWrapCounter_reaches_allOnes {w : Nat} (hw : ValidWidth w)
    (σ : Nat → BitVec w) (h0 : σ 0 = 0#w) (hstep : ∀ t, σ (t + 1) = σ t + 1#w) :
    ∃ t, σ t = BitVec.allOnes w := by
  by_contra hnever
  have hne : ∀ t, σ t ≠ BitVec.allOnes w := fun t heq => hnever ⟨t, heq⟩
  let ρ : Nat → TotalBitVecObsState Bool (fun _ : Fin 1 => w) :=
    fun t => (false, fun _ => σ t)
  have hrun : (bvWrapCounterTS w).IsRun ρ := by
    refine ⟨⟨rfl, h0⟩, fun t => ⟨hstep t, ?_⟩⟩
    simp [ρ, hne t]
  have hfair : (bvWrapCounterTS w).IsFairRun (bvWrapCounterFair w) ρ :=
    ⟨hrun, fun _ t => ⟨t, le_rfl, rfl⟩⟩
  have hno := totalBitVecObs_l2sSystem_proves_fair_safety
    (bvWrapCounterTS w) id (bvWrapCounter_l2s_never_bad hw) ρ hfair 0
  exact hno trivial

/-- Concrete `BitVec 4` `l2s` liveness witness: every wrapping `bv4` counter run
reaches `15#4` without explicit integer bounds. -/
theorem bv4Counter_reaches_15_via_l2s
    (σ : Nat → BitVec 4) (h0 : σ 0 = 0#4) (hstep : ∀ t, σ (t + 1) = σ t + 1#4) :
    ∃ t, σ t = 15#4 :=
  bvWrapCounter_reaches_allOnes (w := 4) (show 1 ≤ 4 by decide) σ h0 hstep

/-- Strictly decreasing `BitVec 4` machine with no outgoing edge from `0#4`:
satisfies `NoInitPath 16` (`16 = 2^4 = Fintype.card (BitVec 4)`), instantiating
`totalBitVecState_noRun_iff_noInitPath` without integer bounds. -/
def bv4StrictDecTS : System (TotalBitVecObsState Unit (fun _ : Fin 1 => 4)) where
  init _ := True
  trans st st' := st.2 0 ≠ 0#4 ∧ st'.2 0 = st.2 0 - 1#4

theorem bv4StrictDec_noInitPath16 : bv4StrictDecTS.NoInitPath 16 := by
  intro p hp
  have hdec : ∀ t, t ≤ 16 → ((p t).2 0).toNat + t = ((p 0).2 0).toNat := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro hle
      have hsum := ih (by omega)
      obtain ⟨hne, hsub⟩ := hp.2 t (by omega)
      have hpos : 0 < ((p t).2 0).toNat := by
        by_contra h0
        have hz : ((p t).2 0).toNat = 0 := by omega
        exact hne (BitVec.eq_of_toNat_eq (by simpa using hz))
      have hlt : ((p t).2 0).toNat < 16 := ((p t).2 0).isLt
      have hto : ((p (t + 1)).2 0).toNat = ((p t).2 0).toNat - 1 := by
        rw [hsub, BitVec.toNat_sub]
        have h1 : (1#4).toNat = 1 := rfl
        rw [h1]
        have hcalc : (2 ^ 4 - 1 + ((p t).2 0).toNat) % 2 ^ 4 = ((p t).2 0).toNat - 1 := by
          have : 2 ^ 4 - 1 + ((p t).2 0).toNat = (((p t).2 0).toNat - 1) + 1 * 2 ^ 4 := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact hcalc
      omega
  have h16 := hdec 16 le_rfl
  have hlt0 : ((p 0).2 0).toNat < 16 := ((p 0).2 0).isLt
  omega

theorem bv4StrictDec_noRun : ∀ σ, ¬ bv4StrictDecTS.IsRun σ :=
  (totalBitVecState_noRun_iff_noInitPath bv4StrictDecTS).mpr ⟨16, by decide, bv4StrictDec_noInitPath16⟩

end Clafer.Behavioral.BitVectorExamples
