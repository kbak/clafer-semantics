module

public import Clafer.Behavioral.IntegerObservation
public import Clafer.Behavioral.Aggregate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# Fixed-width bitvectors (`bv<w>`, `w ≥ 1`) with D3 strict partiality

Formalizes fixed-width bitvector values (`BitVec w`), explicit realizations and
D3 strict exact-singleton extraction (contrasting with S11 integer empty-to-0
coercion), modular wrapping arithmetic, bitwise operations, total SMT-LIB2
shifts, modulo-`w` rotates (including the non-power-of-2 negative-count
boundary on `bv6`), D3 strict partial division/remainder at zero divisor
(contrasting with SMT-LIB2 total `bvudiv`/`bvsdiv` and with defined wrapping
`sdiv INT_MIN (-1)`), unsigned/signed comparisons, width-changing operations
(`slice`, `concat`, `zext`, `sext`), integer conversions (`toUInt`, `toSInt`,
`ofInt`, `literalFits`), wrapping occurrence-indexed folds (`Fold.evalBV`),
and unsigned extrema (`Extreme.selectBV`).

Target semantics correspond to `gsdlab/chocosolver#196` (`BitVec.java`,
`NumericEncoding.java`, `ExpressionEncoder.java`, `L2SChecker.java`) and
`gsdlab/clafer-semantics#442`. This module stays pure behavioral source semantics
and imports no transition-system or verification modules.
-/

@[expose] public section
namespace Clafer.Behavioral.BitVector

open scoped BigOperators

universe u v

/-! ## 1. Valid widths and finite bitvector carrier -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Source fixed-width bitvectors require positive width (`w ≥ 1`). -/
def ValidWidth (w : Nat) : Prop := 1 ≤ w

instance instDecidableValidWidth (w : Nat) : Decidable (ValidWidth w) :=
  inferInstanceAs (Decidable (1 ≤ w))

/-- Bijection between `BitVec w` and `Fin (2 ^ w)`. -/
def equivFin (w : Nat) : BitVec w ≃ Fin (2 ^ w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

/-- Every fixed-width bitvector type `BitVec w` is canonically finite. -/
instance instFintypeBitVec (w : Nat) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) (equivFin w).symm

-- [proof->req~behavioral-reference-atoms~1]
theorem card_bitVec (w : Nat) : Fintype.card (BitVec w) = 2 ^ w := by
  rw [Fintype.card_congr (equivFin w), Fintype.card_fin]

/-! ## 2. Explicit bitvector realization and D3 strict scalar extraction -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Explicit realization of fixed-width bitvectors `BitVec w` (`w ≥ 1`) inside
an ambient object universe `U`. -/
structure Realization (w : Nat) (U : Type u) where
  width_pos : ValidWidth w
  encode : BitVec w ↪ U
  decode : U → BitVec w
  decode_encode : ∀ x, decode (encode x) = x

namespace Realization
variable {w : Nat} {U : Type u} (R : Realization w U)

def domain : Set U := Set.range R.encode

/-- Exact-singleton extraction predicate: `S` realizes `bv` iff `S = {R.encode bv}`. -/
def Extracts (S : Set U) (bv : BitVec w) : Prop := S = {R.encode bv}

/-- Runtime well-definedness for D3 strict scalar bitvector extraction:
exact singleton membership inside `R.domain`. -/
def WellDefined (S : Set U) : Prop :=
  ∃ x, S = {x} ∧ x ∈ R.domain

-- [proof->req~behavioral-reference-atoms~1]
theorem encode_decode {x : U} (h : x ∈ R.domain) : R.encode (R.decode x) = x := by
  obtain ⟨bv, rfl⟩ := h
  rw [R.decode_encode]

theorem extracts_unique {S : Set U} {a b : BitVec w}
    (ha : R.Extracts S a) (hb : R.Extracts S b) : a = b :=
  R.encode.injective (Set.singleton_injective (ha.symm.trans hb))

theorem wellDefined_iff (S : Set U) :
    R.WellDefined S ↔ ∃ bv, R.Extracts S bv := by
  constructor
  · rintro ⟨x, hx, hd⟩
    exact ⟨R.decode x, hx.trans (congrArg (fun z : U => ({z} : Set U)) (R.encode_decode hd).symm)⟩
  · rintro ⟨bv, hbv⟩
    exact ⟨R.encode bv, hbv, ⟨bv, rfl⟩⟩

-- [impl->req~behavioral-reference-atoms~1]
/-- D3 strict scalar bitvector extraction: returns `some bv` iff `S = {R.encode bv}`.
Empty `∅`, multi-element collections, and off-domain objects return `none`.
Unlike S11 integer arithmetic (`IntegerObservation.coerce`), there is NO
empty-to-zero coercion for bitvectors. -/
noncomputable def extract (S : Set U) : Option (BitVec w) := by
  classical
  exact if h : ∃ bv, R.Extracts S bv then some (Classical.choose h) else none

/-- Lift strict extraction over an optional collection observation. -/
noncomputable def operand (S : Option (Set U)) : Option (BitVec w) :=
  S.bind R.extract

/-- The realized bitvector domain is in bijection with `BitVec w`. -/
def objectEquiv : R.domain ≃ BitVec w where
  toFun x := R.decode x.val
  invFun bv := ⟨R.encode bv, ⟨bv, rfl⟩⟩
  left_inv x := Subtype.ext (R.encode_decode x.property)
  right_inv := R.decode_encode

-- [proof->req~behavioral-reference-atoms~1]
theorem domain_finite : R.domain.Finite := by
  have : Finite R.domain := Finite.of_equiv (BitVec w) R.objectEquiv.symm
  exact Set.toFinite R.domain

theorem extract_eq_some_iff (S : Set U) (bv : BitVec w) :
    R.extract S = some bv ↔ S = {R.encode bv} := by
  classical
  unfold extract
  split
  · rename_i h
    constructor
    · intro he
      cases Option.some.inj he
      exact Classical.choose_spec h
    · intro hbv
      exact congrArg some (R.extracts_unique (Classical.choose_spec h) hbv)
  · rename_i h
    constructor
    · intro he; cases he
    · intro hbv; exact (h ⟨bv, hbv⟩).elim

theorem extract_none_iff (S : Set U) :
    R.extract S = none ↔ ¬ R.WellDefined S := by
  classical
  rw [R.wellDefined_iff]
  unfold extract
  split <;> simp_all

@[simp] theorem extract_encoded (bv : BitVec w) :
    R.extract {R.encode bv} = some bv :=
  (R.extract_eq_some_iff _ _).mpr rfl

@[simp] theorem extract_empty : R.extract ∅ = none := by
  apply (R.extract_none_iff _).mpr
  rintro ⟨x, hx, _⟩
  have : x ∈ (∅ : Set U) := hx.symm ▸ Set.mem_singleton x
  exact this

theorem extract_multiple {S : Set U} {x y : U}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : R.extract S = none := by
  apply (R.extract_none_iff _).mpr
  rintro ⟨z, rfl, _⟩
  exact hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)

theorem extract_wrong_domain {x : U} (hx : x ∉ R.domain) : R.extract {x} = none := by
  apply (R.extract_none_iff _).mpr
  rintro ⟨y, he, hy⟩
  exact hx ((Set.singleton_injective he).symm ▸ hy)

@[simp] theorem operand_missing : R.operand none = none := rfl

@[simp] theorem operand_empty : R.operand (some ∅) = none := R.extract_empty

/-- Explicit D3 vs S11 contrast on empty collections: bitvector extraction
strictly rejects `∅`, whereas behavioral integer coercion maps `∅` to `0`. -/
theorem extract_empty_contrasts_integer_coerce
    (Ri : Constraints.IntegerRealization U) :
    R.extract ∅ = none ∧ IntegerObservation.coerce Ri ∅ = some 0 :=
  ⟨R.extract_empty, IntegerObservation.coerce_empty Ri⟩

/-- Explicit D3 vs S11 contrast on multi-element collections: bitvector
extraction rejects any two distinct values, whereas integer coercion sums them. -/
theorem extract_pair_contrasts_integer_coerce
    (Ri : Constraints.IntegerRealization U) {a b : BitVec w} (hab : a ≠ b)
    {m n : Int} (hmn : m ≠ n) :
    R.extract {R.encode a, R.encode b} = none ∧
    IntegerObservation.coerce Ri {Ri.encode m, Ri.encode n} = some (m + n) := by
  classical
  constructor
  · exact R.extract_multiple (by simp) (by simp) (fun h => hab (R.encode.injective h))
  · have hfin : ({Ri.encode m, Ri.encode n} : Set U).Finite :=
      (Set.finite_singleton _).insert _
    have htyped : ({Ri.encode m, Ri.encode n} : Set U) ⊆ Ri.domain := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨m, rfl⟩
      · exact ⟨n, rfl⟩
    rw [IntegerObservation.coerce_finite Ri hfin htyped]
    have htoFinset : hfin.toFinset = {Ri.encode m, Ri.encode n} := by
      ext x
      simp
    have hne : Ri.encode m ≠ Ri.encode n := fun h => hmn (Ri.encode.injective h)
    rw [htoFinset, Finset.sum_pair hne, Ri.decode_encode, Ri.decode_encode]

end Realization

/-! ## 3. Same-width wrapping arithmetic, bitwise, shift, rotate, and D3 div/rem -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Same-width binary bitvector operators.
`add`, `sub`, `mul`, bitwise ops, shifts, and rotates are total on defined
operands; `udiv`, `urem`, `sdiv`, and `srem` are strictly undefined (`none`)
at divisor `0#w`. -/
inductive Binary where
  | add | sub | mul
  | bitAnd | bitOr | bitXor
  | shl | lshr | ashr
  | rotl | rotr
  | udiv | urem | sdiv | srem

def Binary.isDivRem : Binary → Prop
  | .udiv | .urem | .sdiv | .srem => True
  | _ => False

def Binary.apply {w : Nat} : Binary → BitVec w → BitVec w → Option (BitVec w)
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .bitAnd, x, y => some (x &&& y)
  | .bitOr, x, y => some (x ||| y)
  | .bitXor, x, y => some (x ^^^ y)
  | .shl, x, y => some (x <<< y.toNat)
  | .lshr, x, y => some (x >>> y.toNat)
  | .ashr, x, y => some (x.sshiftRight y.toNat)
  | .rotl, x, y => some (x.rotateLeft y.toNat)
  | .rotr, x, y => some (x.rotateRight y.toNat)
  | .udiv, x, y => if y = 0#w then none else some (x.udiv y)
  | .urem, x, y => if y = 0#w then none else some (x.umod y)
  | .sdiv, x, y => if y = 0#w then none else some (x.sdiv y)
  | .srem, x, y => if y = 0#w then none else some (x.srem y)

/-- Strict propagation of undefined operands (including extraction failures and
nested zero-divisor errors). -/
def Binary.eval {w : Nat} (op : Binary) (a b : Option (BitVec w)) : Option (BitVec w) :=
  a.bind fun x => b.bind fun y => op.apply x y

/-- Same-width unary bitvector operators (two's-complement negation and bitwise NOT). -/
inductive Unary where
  | neg | bitNot

def Unary.apply {w : Nat} : Unary → BitVec w → BitVec w
  | .neg, x => -x
  | .bitNot, x => ~~~x

def Unary.eval {w : Nat} (op : Unary) (a : Option (BitVec w)) : Option (BitVec w) :=
  a.map op.apply

-- [proof->req~behavioral-reference-atoms~1]
theorem Binary.defined_iff {w : Nat} (op : Binary) (x y : BitVec w) :
    (∃ z, op.apply x y = some z) ↔ (op.isDivRem → y ≠ 0#w) := by
  cases op <;> by_cases h : y = 0#w <;> simp [Binary.apply, Binary.isDivRem, h]

@[simp] theorem Binary.missing_left {w : Nat} (op : Binary) (b : Option (BitVec w)) :
    op.eval none b = none := rfl

@[simp] theorem Binary.missing_right {w : Nat} (op : Binary) (a : Option (BitVec w)) :
    op.eval a none = none := by
  cases a <;> rfl

@[simp] theorem Unary.missing {w : Nat} (op : Unary) :
    op.eval (none : Option (BitVec w)) = none := rfl

@[simp] theorem udiv_zero {w : Nat} (x : BitVec w) : Binary.udiv.apply x 0#w = none := by
  simp [Binary.apply]

@[simp] theorem urem_zero {w : Nat} (x : BitVec w) : Binary.urem.apply x 0#w = none := by
  simp [Binary.apply]

@[simp] theorem sdiv_zero {w : Nat} (x : BitVec w) : Binary.sdiv.apply x 0#w = none := by
  simp [Binary.apply]

@[simp] theorem srem_zero {w : Nat} (x : BitVec w) : Binary.srem.apply x 0#w = none := by
  simp [Binary.apply]

theorem udiv_nonzero {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Binary.udiv.apply x y = some (x.udiv y) := by
  simp [Binary.apply, hy]

theorem urem_nonzero {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Binary.urem.apply x y = some (x.umod y) := by
  simp [Binary.apply, hy]

theorem sdiv_nonzero {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Binary.sdiv.apply x y = some (x.sdiv y) := by
  simp [Binary.apply, hy]

theorem srem_nonzero {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Binary.srem.apply x y = some (x.srem y) := by
  simp [Binary.apply, hy]

/-- On every nonzero divisor, D3 `udiv` agrees with SMT-LIB2 `bvudiv` (`BitVec.smtUDiv`),
whereas at divisor `0#w` SMT-LIB2 returns `allOnes w` while D3 returns `none`. -/
theorem udiv_vs_smtUDiv {w : Nat} (x y : BitVec w) :
    (y ≠ 0#w → Binary.udiv.apply x y = some (x.smtUDiv y)) ∧
    (Binary.udiv.apply x 0#w = none ∧ x.smtUDiv 0#w = BitVec.allOnes w) := by
  refine ⟨fun hy => ?_, ⟨udiv_zero x, by simp [BitVec.smtUDiv]⟩⟩
  simp [Binary.apply, BitVec.smtUDiv, hy]

/-- On every nonzero divisor, D3 `sdiv` agrees with SMT-LIB2 `bvsdiv` (`BitVec.smtSDiv`),
whereas at divisor `0#w` SMT-LIB2 returns `1#w` (for negative `x`) or `allOnes w`
(for nonnegative `x`), while D3 returns `none`. -/
theorem sdiv_vs_smtSDiv {w : Nat} (x y : BitVec w) :
    (y ≠ 0#w → Binary.sdiv.apply x y = some (x.smtSDiv y)) ∧
    (Binary.sdiv.apply x 0#w = none ∧
      x.smtSDiv 0#w = if x.msb then 1#w else BitVec.allOnes w) := by
  constructor
  · intro hy
    simp only [Binary.apply, hy, ↓reduceIte, BitVec.sdiv, BitVec.smtSDiv, BitVec.smtUDiv]
    cases x.msb <;> cases y.msb <;> simp [hy]
  · refine ⟨sdiv_zero x, ?_⟩
    have hmsb0 : (0#w).msb = false := by simp
    have hneg_allOnes : -(BitVec.allOnes w) = 1#w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_neg, BitVec.toNat_allOnes, BitVec.toNat_ofNat]
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
      have hsub : 2 ^ w - (2 ^ w - 1) = 1 := by omega
      rw [hsub]
    simp only [BitVec.smtSDiv, hmsb0, BitVec.smtUDiv]
    cases x.msb
    · simp
    · simpa using hneg_allOnes

/-- On every nonzero divisor, D3 `urem` agrees with SMT-LIB2 `bvurem` (Lean's total
`BitVec.umod`), whereas at divisor `0#w` SMT-LIB2 returns `x` while D3 returns `none`. -/
theorem urem_vs_smtURem {w : Nat} (x y : BitVec w) :
    (y ≠ 0#w → Binary.urem.apply x y = some (x.umod y)) ∧
    (Binary.urem.apply x 0#w = none ∧ x.umod 0#w = x) :=
  ⟨urem_nonzero x y, ⟨urem_zero x, by rw [BitVec.umod_eq]; exact BitVec.umod_zero⟩⟩

/-- On every nonzero divisor, D3 `srem` agrees with SMT-LIB2 `bvsrem` (Lean's total
`BitVec.srem`), whereas at divisor `0#w` SMT-LIB2 returns `x` while D3 returns `none`. -/
theorem srem_vs_smtSRem {w : Nat} (x y : BitVec w) :
    (y ≠ 0#w → Binary.srem.apply x y = some (x.srem y)) ∧
    (Binary.srem.apply x 0#w = none ∧ x.srem 0#w = x) :=
  ⟨srem_nonzero x y, ⟨srem_zero x, BitVec.srem_zero⟩⟩

/-- Unsigned Euclidean division-remainder identity on every defined pair. -/
theorem udiv_urem_identity {w : Nat} {x y q r : BitVec w}
    (hq : Binary.udiv.apply x y = some q)
    (hr : Binary.urem.apply x y = some r) :
    y * q + r = x ∧ r.toNat < y.toNat := by
  by_cases hy : y = 0#w
  · simp [hy] at hq
  · have hq' := Option.some.inj ((udiv_nonzero x y hy).symm.trans hq)
    have hr' := Option.some.inj ((urem_nonzero x y hy).symm.trans hr)
    subst hq'; subst hr'
    have hypos : 0 < y.toNat := by
      by_contra h0
      have hy0 : y.toNat = 0 := by omega
      exact hy (BitVec.eq_of_toNat_eq (by simpa using hy0))
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.udiv_eq, BitVec.umod_eq,
          BitVec.toNat_udiv, BitVec.toNat_umod]
      rw [Nat.mod_add_mod, Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
    · rw [BitVec.umod_eq, BitVec.toNat_umod]
      exact Nat.mod_lt x.toNat hypos

private theorem mul_udiv_add_umod {w : Nat} (x y : BitVec w) :
    y * (x.udiv y) + x.umod y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.udiv_eq, BitVec.umod_eq,
      BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mod_add_mod, Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]

/-- Wrapping two's-complement signed division-remainder identity on every defined
pair (including the wrapping `sdiv INT_MIN (-1) = INT_MIN` boundary). -/
theorem sdiv_srem_identity {w : Nat} {x y q r : BitVec w}
    (hq : Binary.sdiv.apply x y = some q)
    (hr : Binary.srem.apply x y = some r) :
    y * q + r = x := by
  by_cases hy : y = 0#w
  · simp [hy] at hq
  · have hq' := Option.some.inj ((sdiv_nonzero x y hy).symm.trans hq)
    have hr' := Option.some.inj ((srem_nonzero x y hy).symm.trans hr)
    subst hq'; subst hr'
    simp only [BitVec.sdiv, BitVec.srem]
    cases hx : x.msb <;> cases hyb : y.msb
    · exact mul_udiv_add_umod x y
    · change y * -(x.udiv (-y)) + x.umod (-y) = x
      have hneg : y * -(x.udiv (-y)) = (-y) * (x.udiv (-y)) := by
        rw [BitVec.mul_neg, BitVec.neg_mul]
      rw [hneg]
      exact mul_udiv_add_umod x (-y)
    · change y * -((-x).udiv y) + -((-x).umod y) = x
      have h1 : y * -((-x).udiv y) + -((-x).umod y) = -(y * ((-x).udiv y) + (-x).umod y) := by
        rw [BitVec.mul_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      rw [h1, mul_udiv_add_umod (-x) y, BitVec.neg_neg]
    · change y * ((-x).udiv (-y)) + -((-x).umod (-y)) = x
      have h1 : y * ((-x).udiv (-y)) + -((-x).umod (-y)) = -((-y) * ((-x).udiv (-y)) + (-x).umod (-y)) := by
        rw [BitVec.neg_add, BitVec.neg_mul, BitVec.neg_neg, BitVec.sub_eq_add_neg]
      rw [h1, mul_udiv_add_umod (-x) (-y), BitVec.neg_neg]

/-- Signed division `INT_MIN / -1` is DEFINED and wraps to `INT_MIN` with
remainder `0#w` for every valid width `w ≥ 1`, contrasting with divisor `0#w`. -/
theorem sdiv_intMin_negOne {w : Nat} (hw : ValidWidth w) :
    Binary.sdiv.apply (BitVec.intMin w) (-1#w) = some (BitVec.intMin w) ∧
    Binary.srem.apply (BitVec.intMin w) (-1#w) = some 0#w := by
  have hpow : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  have hneg1_toNat : (-1#w).toNat = 2 ^ w - 1 := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hpow
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hneg1_ne : (-1#w) ≠ 0#w := by
    intro h
    have hto := congrArg BitVec.toNat h
    rw [hneg1_toNat, BitVec.toNat_zero] at hto
    have hsub : 2 ^ w - 1 ≥ 1 := Nat.le_sub_of_add_le hpow
    omega
  have hpow_half : 2 ^ (w - 1) < 2 ^ w := by
    have hw1 : 1 ≤ w := hw
    apply Nat.pow_lt_pow_right (by omega)
    omega
  have hintMin_toNat : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    simp [BitVec.intMin, Nat.mod_eq_of_lt hpow_half]
  have hintMin_neg : -(BitVec.intMin w) = BitVec.intMin w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, hintMin_toNat]
    have hpow_eq : 2 * 2 ^ (w - 1) = 2 ^ w := by
      cases w with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hsub : 2 ^ w - 2 ^ (w - 1) = 2 ^ (w - 1) := by omega
    rw [hsub, Nat.mod_eq_of_lt hpow_half]
  have hintMin_msb : (BitVec.intMin w).msb = true := by
    rw [BitVec.msb_eq_decide, hintMin_toNat]
    simp
  have hneg1_msb : (-1#w).msb = true := by
    rw [BitVec.msb_eq_decide, hneg1_toNat]
    have hge : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow_eq : 2 * 2 ^ (w - 1) = 2 ^ w := by
      cases w with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    simp only [decide_eq_true_eq]
    omega
  have hudiv1 : (BitVec.intMin w).udiv 1#w = BitVec.intMin w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.div_one]
  have humod1 : (BitVec.intMin w).umod 1#w = 0#w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.umod_eq, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow, Nat.mod_one, BitVec.toNat_zero]
  constructor
  · rw [sdiv_nonzero _ _ hneg1_ne]
    congr 1
    simp only [BitVec.sdiv, hintMin_msb, hneg1_msb]
    change (-(BitVec.intMin w)).udiv (-(-1#w)) = BitVec.intMin w
    rw [hintMin_neg, BitVec.neg_neg, hudiv1]
  · rw [srem_nonzero _ _ hneg1_ne]
    congr 1
    simp only [BitVec.srem, hintMin_msb, hneg1_msb]
    change -((-(BitVec.intMin w)).umod (-(-1#w))) = 0#w
    rw [hintMin_neg, BitVec.neg_neg, humod1, BitVec.neg_zero]

/-- Signed division always equals wrapping `BitVec.ofInt w` applied to
mathematical truncated division `Int.tdiv` on every nonzero divisor (including
the wrapping `INT_MIN / -1` boundary). -/
theorem sdiv_eq_ofInt_tdiv {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    Binary.sdiv.apply x y = some (BitVec.ofInt w (x.toInt.tdiv y.toInt)) := by
  rw [sdiv_nonzero x y hy]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

/-- Signed division agrees with mathematical truncated division `Int.tdiv` on
every nonzero divisor away from the wrapping `INT_MIN / -1` boundary. -/
theorem sdiv_toInt {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w)
    (hno : ¬ (x = BitVec.intMin w ∧ y = -1#w)) :
    ∃ q, Binary.sdiv.apply x y = some q ∧ q.toInt = x.toInt.tdiv y.toInt :=
  ⟨x.sdiv y, sdiv_nonzero x y hy, BitVec.toInt_sdiv_of_ne_or_ne x y (not_and_or.mp hno)⟩

/-- Signed remainder always agrees with mathematical truncated remainder `Int.tmod`
for every nonzero divisor (even at `INT_MIN / -1`). -/
theorem srem_toInt {w : Nat} (x y : BitVec w) (hy : y ≠ 0#w) :
    ∃ r, Binary.srem.apply x y = some r ∧ r.toInt = x.toInt.tmod y.toInt :=
  ⟨x.srem y, srem_nonzero x y hy, BitVec.toInt_srem x y⟩

/-- Wrapping arithmetic & bitwise algebraic laws. -/
theorem add_comm_apply {w : Nat} (x y : BitVec w) :
    Binary.add.apply x y = Binary.add.apply y x := by
  simp [Binary.apply, BitVec.add_comm]

theorem add_assoc_bv {w : Nat} (x y z : BitVec w) : (x + y) + z = x + (y + z) :=
  BitVec.add_assoc x y z

theorem add_zero_apply {w : Nat} (x : BitVec w) : Binary.add.apply x 0#w = some x := by
  simp [Binary.apply]

theorem sub_self_apply {w : Nat} (x : BitVec w) : Binary.sub.apply x x = some 0#w := by
  simp [Binary.apply]

theorem add_neg_self_apply {w : Nat} (x : BitVec w) : Binary.add.apply x (-x) = some 0#w := by
  simp [Binary.apply, ← BitVec.sub_eq_add_neg]

theorem mul_comm_apply {w : Nat} (x y : BitVec w) :
    Binary.mul.apply x y = Binary.mul.apply y x := by
  simp [Binary.apply, BitVec.mul_comm]

theorem mul_one_apply {w : Nat} (x : BitVec w) : Binary.mul.apply x 1#w = some x := by
  simp [Binary.apply]

theorem mul_zero_apply {w : Nat} (x : BitVec w) : Binary.mul.apply x 0#w = some 0#w := by
  simp [Binary.apply]

theorem neg_neg_apply {w : Nat} (x : BitVec w) :
    Unary.neg.apply (Unary.neg.apply x) = x :=
  BitVec.neg_neg

theorem bitNot_bitNot_apply {w : Nat} (x : BitVec w) :
    Unary.bitNot.apply (Unary.bitNot.apply x) = x :=
  BitVec.not_not

theorem bitAnd_comm_apply {w : Nat} (x y : BitVec w) :
    Binary.bitAnd.apply x y = Binary.bitAnd.apply y x := by
  simp [Binary.apply, BitVec.and_comm]

theorem bitOr_comm_apply {w : Nat} (x y : BitVec w) :
    Binary.bitOr.apply x y = Binary.bitOr.apply y x := by
  simp [Binary.apply, BitVec.or_comm]

theorem bitXor_comm_apply {w : Nat} (x y : BitVec w) :
    Binary.bitXor.apply x y = Binary.bitXor.apply y x := by
  simp [Binary.apply, BitVec.xor_comm]

theorem bitXor_self_apply {w : Nat} (x : BitVec w) :
    Binary.bitXor.apply x x = some 0#w := by
  simp [Binary.apply]

/-! ## 4. Total SMT-LIB2 overshift theorems (`y.toNat ≥ w`) -/

-- [proof->req~behavioral-reference-atoms~1]
theorem shl_ge_width {w : Nat} (x y : BitVec w) (h : w ≤ y.toNat) :
    Binary.shl.apply x y = some 0#w := by
  simp only [Binary.apply]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_zero, Nat.shiftLeft_eq]
  have hdvd : 2 ^ w ∣ x.toNat * 2 ^ y.toNat :=
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 h) _
  exact Nat.mod_eq_zero_of_dvd hdvd

theorem lshr_ge_width {w : Nat} (x y : BitVec w) (h : w ≤ y.toNat) :
    Binary.lshr.apply x y = some 0#w := by
  simp only [Binary.apply]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

theorem ashr_ge_width {w : Nat} (x y : BitVec w) (h : w ≤ y.toNat) :
    Binary.ashr.apply x y = some (if x.msb then ~~~(0#w) else 0#w) := by
  simp only [Binary.apply]
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_sshiftRight]
  have hge : ¬ (y.toNat + i < w) := by omega
  simp only [hge, ↓reduceDIte]
  cases hmsb : x.msb
  · simp
  · simp [BitVec.not_zero]

/-- Arithmetic right shift preserves the sign bit (`msb`) for every valid width
`w ≥ 1` and every shift count (in-range or overshift). -/
theorem ashr_msb {w : Nat} (hw : ValidWidth w) (x y : BitVec w) :
    (x.sshiftRight y.toNat).msb = x.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight]
  have hlt : ¬ (w ≤ w - 1) := by unfold ValidWidth at hw; omega
  simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
  split
  · rename_i h
    have hy0 : y.toNat = 0 := by unfold ValidWidth at hw; omega
    simp [hy0, ← BitVec.msb_eq_getLsbD_last]
  · rfl

/-- `Binary.ashr.apply` corollary of `ashr_msb`. -/
theorem ashr_apply_msb {w : Nat} (hw : ValidWidth w) (x y : BitVec w) :
    ∃ z, Binary.ashr.apply x y = some z ∧ z.msb = x.msb :=
  ⟨x.sshiftRight y.toNat, rfl, ashr_msb hw x y⟩

/-! ## 5. Modulo-`w` rotate laws and non-power-of-2 negative-count boundary -/

-- [impl->req~behavioral-reference-atoms~1]
def rotlNat {w : Nat} (x : BitVec w) (n : Nat) : BitVec w := x.rotateLeft n
def rotrNat {w : Nat} (x : BitVec w) (n : Nat) : BitVec w := x.rotateRight n

-- [proof->req~behavioral-reference-atoms~1]
theorem rotlNat_mod {w : Nat} (x : BitVec w) (n : Nat) :
    rotlNat x (n % w) = rotlNat x n := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [rotlNat, BitVec.getElem_rotateLeft]

theorem rotrNat_mod {w : Nat} (x : BitVec w) (n : Nat) :
    rotrNat x (n % w) = rotrNat x n := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [rotrNat, BitVec.getElem_rotateRight]

theorem rotlNat_add_width {w : Nat} (x : BitVec w) (n : Nat) :
    rotlNat x (n + w) = rotlNat x n := by
  rw [← rotlNat_mod, Nat.add_mod_right, rotlNat_mod]

theorem rotrNat_add_width {w : Nat} (x : BitVec w) (n : Nat) :
    rotrNat x (n + w) = rotrNat x n := by
  rw [← rotrNat_mod, Nat.add_mod_right, rotrNat_mod]

@[simp] theorem rotlNat_zero {w : Nat} (x : BitVec w) : rotlNat x 0 = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [rotlNat, BitVec.getElem_rotateLeft]

@[simp] theorem rotrNat_zero {w : Nat} (x : BitVec w) : rotrNat x 0 = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [rotrNat, BitVec.getElem_rotateRight, hi]

@[simp] theorem rotlNat_width {w : Nat} (x : BitVec w) : rotlNat x w = x := by
  rw [← rotlNat_mod, Nat.mod_self, rotlNat_zero]

@[simp] theorem rotrNat_width {w : Nat} (x : BitVec w) : rotrNat x w = x := by
  rw [← rotrNat_mod, Nat.mod_self, rotrNat_zero]

theorem rotrNat_rotlNat {w : Nat} (x : BitVec w) (n : Nat) :
    rotrNat (rotlNat x n) n = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hpos : 0 < w := by omega
  have hmod : n % w < w := Nat.mod_lt n hpos
  simp only [rotrNat, rotlNat, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split_ifs with h1 h2 h3
  · omega
  · congr 1; omega
  · congr 1; omega
  · omega

theorem rotlNat_rotrNat {w : Nat} (x : BitVec w) (n : Nat) :
    rotlNat (rotrNat x n) n = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hpos : 0 < w := by omega
  have hmod : n % w < w := Nat.mod_lt n hpos
  simp only [rotlNat, rotrNat, BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split_ifs with h1 h2 h3
  · omega
  · congr 1; omega
  · congr 1; omega
  · omega

theorem rotr_rotl {w : Nat} (x y : BitVec w) :
    Binary.rotr.apply (x.rotateLeft y.toNat) y = some x := by
  simp only [Binary.apply]
  exact congrArg some (rotrNat_rotlNat x y.toNat)

theorem rotl_rotr {w : Nat} (x y : BitVec w) :
    Binary.rotl.apply (x.rotateRight y.toNat) y = some x := by
  simp only [Binary.apply]
  exact congrArg some (rotlNat_rotrNat x y.toNat)

theorem rotrNat_eq_rotlNat_sub {w : Nat} (hw : ValidWidth w) (x : BitVec w) (n : Nat) :
    rotrNat x n = rotlNat x (w - n % w) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hmod : n % w < w := Nat.mod_lt n hw
  by_cases hz : n % w = 0
  · simp [rotrNat, rotlNat, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft, hz, hi]
  · have hsub_lt : w - n % w < w := by omega
    have hmod_sub : (w - n % w) % w = w - n % w := Nat.mod_eq_of_lt hsub_lt
    simp only [rotrNat, rotlNat, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft, hmod_sub]
    split_ifs
    · congr 1; omega
    · rfl

/-- When `w ≥ 2` divides `2 ^ w` (precisely the power-of-2 widths `2, 4, 8, 16, 32, 64, ...`),
`(-1#w).toNat % w = (2 ^ w - 1) % w = w - 1`, so `rotl x (-1#w) = rotr x 1#w`. -/
theorem rotl_negOne_eq_rotr_one_of_dvd {w : Nat} (hw : 2 ≤ w) (hdvd : w ∣ 2 ^ w)
    (x : BitVec w) :
    Binary.rotl.apply x (-1#w) = Binary.rotr.apply x 1#w := by
  have hpow : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hneg1 : (-1#w).toNat = 2 ^ w - 1 := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, Nat.mul_zero] at hk
    omega
  have hmod : (2 ^ w - 1) % w = w - 1 := by
    have hmul_split : w * k = w + (k - 1) * w := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.mul_succ, Nat.add_comm, Nat.mul_comm]
    have hsplit : 2 ^ w - 1 = (w - 1) + (k - 1) * w := by
      rw [hk, hmul_split]
      have h1 : 1 ≤ w := by omega
      have h2 : w - 1 + 1 = w := Nat.sub_add_cancel h1
      omega
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h1mod : 1 % w = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [Binary.apply]
  congr 1
  change rotlNat x (-1#w).toNat = rotrNat x (1#w).toNat
  have hw1 : ValidWidth w := by unfold ValidWidth; omega
  rw [hneg1, h1, rotrNat_eq_rotlNat_sub hw1, h1mod, ← rotlNat_mod, hmod]

/-- Non-power-of-2 negative-count rotate boundary (`bv6`):
`-1#6` has unsigned value `2^6 - 1 = 63`, and `63 mod 6 = 3 ≠ 5 = 6 - 1`.
Consequently `rotl x (-1#6) = rotl x 3#6 ≠ rotr x 1#6`, unlike power-of-2 widths! -/
theorem rotl_negOne_bv6_boundary :
    (-1#6).toNat = 63 ∧
    (-1#6).toNat % 6 = 3 ∧
    Binary.rotl.apply 0b100001#6 (-1#6) = some 0b001100#6 ∧
    Binary.rotr.apply 0b100001#6 1#6 = some 0b110000#6 ∧
    Binary.rotl.apply 0b100001#6 (-1#6) ≠ Binary.rotr.apply 0b100001#6 1#6 := by
  decide

/-! ## 6. Unsigned and signed comparisons -/

-- [impl->req~behavioral-reference-atoms~1]
inductive Compare where
  | ult | ule | ugt | uge
  | slt | sle | sgt | sge

def Compare.apply {w : Nat} : Compare → BitVec w → BitVec w → Bool
  | .ult, x, y => x.ult y
  | .ule, x, y => x.ule y
  | .ugt, x, y => y.ult x
  | .uge, x, y => y.ule x
  | .slt, x, y => x.slt y
  | .sle, x, y => x.sle y
  | .sgt, x, y => y.slt x
  | .sge, x, y => y.sle x

def Compare.holds {w : Nat} (op : Compare) (x y : BitVec w) : Prop :=
  op.apply x y = true

def Compare.eval {w : Nat} (op : Compare) (a b : Option (BitVec w)) : Option Prop :=
  a.bind fun x => b.bind fun y => some (op.holds x y)

-- [proof->req~behavioral-reference-atoms~1]
@[simp] theorem Compare.missing_left {w : Nat} (op : Compare) (b : Option (BitVec w)) :
    op.eval none b = none := rfl

@[simp] theorem Compare.missing_right {w : Nat} (op : Compare) (a : Option (BitVec w)) :
    op.eval a none = none := by
  cases a <;> rfl

theorem Compare.defined_iff {w : Nat} (op : Compare) (a b : Option (BitVec w)) :
    (∃ P, op.eval a b = some P) ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [Compare.eval]
  exact ⟨_, Iff.rfl⟩

theorem Compare.ult_iff {w : Nat} (x y : BitVec w) :
    Compare.ult.holds x y ↔ x.toNat < y.toNat := BitVec.ult_iff_toNat_lt

theorem Compare.ule_iff {w : Nat} (x y : BitVec w) :
    Compare.ule.holds x y ↔ x.toNat ≤ y.toNat := BitVec.ule_iff_toNat_le

theorem Compare.ugt_iff {w : Nat} (x y : BitVec w) :
    Compare.ugt.holds x y ↔ y.toNat < x.toNat := BitVec.ult_iff_toNat_lt

theorem Compare.uge_iff {w : Nat} (x y : BitVec w) :
    Compare.uge.holds x y ↔ y.toNat ≤ x.toNat := BitVec.ule_iff_toNat_le

theorem Compare.slt_iff {w : Nat} (x y : BitVec w) :
    Compare.slt.holds x y ↔ x.toInt < y.toInt := BitVec.slt_iff_toInt_lt

theorem Compare.sle_iff {w : Nat} (x y : BitVec w) :
    Compare.sle.holds x y ↔ x.toInt ≤ y.toInt := BitVec.sle_iff_toInt_le

theorem Compare.sgt_iff {w : Nat} (x y : BitVec w) :
    Compare.sgt.holds x y ↔ y.toInt < x.toInt := BitVec.slt_iff_toInt_lt

theorem Compare.sge_iff {w : Nat} (x y : BitVec w) :
    Compare.sge.holds x y ↔ y.toInt ≤ x.toInt := BitVec.sle_iff_toInt_le

/-! ## 7. Width-changing operations and integer conversions -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Valid inclusive slice bounds `lo ≤ hi < w`. -/
def ValidSlice (w hi lo : Nat) : Prop := lo ≤ hi ∧ hi < w

instance instDecidableValidSlice (w hi lo : Nat) : Decidable (ValidSlice w hi lo) :=
  inferInstanceAs (Decidable (lo ≤ hi ∧ hi < w))

/-- Valid width extension `1 ≤ w ≤ w'`. -/
def ValidExtend (w w' : Nat) : Prop := ValidWidth w ∧ w ≤ w'

instance instDecidableValidExtend (w w' : Nat) : Decidable (ValidExtend w w') :=
  inferInstanceAs (Decidable (1 ≤ w ∧ w ≤ w'))

/-- Inclusive bit slice `x[hi : lo]` producing width `hi - lo + 1` (intended for `lo ≤ hi < w`). -/
def slice {w : Nat} (hi lo : Nat) (x : BitVec w) : BitVec (hi - lo + 1) :=
  BitVec.extractLsb hi lo x

/-- Bitvector concatenation: `x` in the high `w₁` bits, `y` in the low `w₂` bits. -/
def concat {w₁ w₂ : Nat} (x : BitVec w₁) (y : BitVec w₂) : BitVec (w₁ + w₂) :=
  BitVec.append x y

/-- Zero-extension to target width `w'` (intended for `w ≤ w'`). -/
def zext (w' : Nat) {w : Nat} (x : BitVec w) : BitVec w' :=
  BitVec.zeroExtend w' x

/-- Sign-extension to target width `w'` (intended for `1 ≤ w ≤ w'`). -/
def sext (w' : Nat) {w : Nat} (x : BitVec w) : BitVec w' :=
  BitVec.signExtend w' x

/-- Width-checked inclusive bit slice returning `none` when `ValidSlice w hi lo` fails. -/
def sliceChecked {w : Nat} (hi lo : Nat) (x : BitVec w) : Option (BitVec (hi - lo + 1)) :=
  if ValidSlice w hi lo then some (slice hi lo x) else none

/-- Width-checked zero-extension returning `none` when `ValidExtend w w'` fails. -/
def zextChecked (w' : Nat) {w : Nat} (x : BitVec w) : Option (BitVec w') :=
  if ValidExtend w w' then some (zext w' x) else none

/-- Width-checked sign-extension returning `none` when `ValidExtend w w'` fails. -/
def sextChecked (w' : Nat) {w : Nat} (x : BitVec w) : Option (BitVec w') :=
  if ValidExtend w w' then some (sext w' x) else none

/-- Unsigned integer conversion (`0 ≤ toUInt x < 2^w`). -/
def toUInt {w : Nat} (x : BitVec w) : Nat := x.toNat

/-- Signed two's-complement integer conversion (`-2^(w-1) ≤ toSInt x < 2^(w-1)` for `w ≥ 1`). -/
def toSInt {w : Nat} (x : BitVec w) : Int := x.toInt

/-- Wrapping integer-to-bitvector conversion modulo `2^w`. -/
def ofInt (w : Nat) (v : Int) : BitVec w := BitVec.ofInt w v

/-- Strict `Option`-lifted bit slice enforcing `ValidSlice w hi lo`. -/
def sliceEval {w : Nat} (hi lo : Nat) (a : Option (BitVec w)) : Option (BitVec (hi - lo + 1)) :=
  a.bind (sliceChecked hi lo)

/-- Strict `Option`-lifted bitvector concatenation. -/
def concatEval {w₁ w₂ : Nat} (a : Option (BitVec w₁)) (b : Option (BitVec w₂)) :
    Option (BitVec (w₁ + w₂)) :=
  a.bind fun x => b.map fun y => concat x y

/-- Strict `Option`-lifted zero-extension enforcing `ValidExtend w w'`. -/
def zextEval (w' : Nat) {w : Nat} (a : Option (BitVec w)) : Option (BitVec w') :=
  a.bind (zextChecked w')

/-- Strict `Option`-lifted sign-extension enforcing `ValidExtend w w'`. -/
def sextEval (w' : Nat) {w : Nat} (a : Option (BitVec w)) : Option (BitVec w') :=
  a.bind (sextChecked w')

/-- Strict `Option`-lifted unsigned integer conversion. -/
def toUIntEval {w : Nat} (a : Option (BitVec w)) : Option Nat :=
  a.map toUInt

/-- Strict `Option`-lifted signed two's-complement integer conversion. -/
def toSIntEval {w : Nat} (a : Option (BitVec w)) : Option Int :=
  a.map toSInt

/-- Strict `Option`-lifted wrapping integer-to-bitvector conversion. -/
def ofIntEval (w : Nat) (a : Option Int) : Option (BitVec w) :=
  a.map (ofInt w)

/-- Exact literal-fit predicate matching chocosolver#196: accepts both signed
values `[-2^(w-1), 2^(w-1) - 1]` and unsigned values `[0, 2^w - 1]`. -/
def literalFits (v : Int) (w : Nat) : Prop :=
  -(2 ^ (w - 1) : Int) ≤ v ∧ v < (2 ^ w : Int)

-- [proof->req~behavioral-reference-atoms~1]
theorem sliceChecked_of_valid {w hi lo : Nat} (h : ValidSlice w hi lo) (x : BitVec w) :
    sliceChecked hi lo x = some (slice hi lo x) := by
  simp [sliceChecked, h]

theorem sliceChecked_of_invalid {w hi lo : Nat} (h : ¬ ValidSlice w hi lo) (x : BitVec w) :
    sliceChecked hi lo x = none := by
  simp [sliceChecked, h]

theorem sliceChecked_defined_iff {w : Nat} (hi lo : Nat) (x : BitVec w) :
    (∃ y, sliceChecked hi lo x = some y) ↔ ValidSlice w hi lo := by
  by_cases h : ValidSlice w hi lo <;> simp [sliceChecked, h]

theorem zextChecked_of_valid {w w' : Nat} (h : ValidExtend w w') (x : BitVec w) :
    zextChecked w' x = some (zext w' x) := by
  simp [zextChecked, h]

theorem zextChecked_of_invalid {w w' : Nat} (h : ¬ ValidExtend w w') (x : BitVec w) :
    zextChecked w' x = none := by
  simp [zextChecked, h]

theorem zextChecked_defined_iff (w' : Nat) {w : Nat} (x : BitVec w) :
    (∃ y, zextChecked w' x = some y) ↔ ValidExtend w w' := by
  by_cases h : ValidExtend w w' <;> simp [zextChecked, h]

theorem sextChecked_of_valid {w w' : Nat} (h : ValidExtend w w') (x : BitVec w) :
    sextChecked w' x = some (sext w' x) := by
  simp [sextChecked, h]

theorem sextChecked_of_invalid {w w' : Nat} (h : ¬ ValidExtend w w') (x : BitVec w) :
    sextChecked w' x = none := by
  simp [sextChecked, h]

theorem sextChecked_defined_iff (w' : Nat) {w : Nat} (x : BitVec w) :
    (∃ y, sextChecked w' x = some y) ↔ ValidExtend w w' := by
  by_cases h : ValidExtend w w' <;> simp [sextChecked, h]

@[simp] theorem sliceEval_missing {w : Nat} (hi lo : Nat) :
    sliceEval hi lo (none : Option (BitVec w)) = none := rfl

@[simp] theorem sliceEval_some {w : Nat} (hi lo : Nat) (x : BitVec w) :
    sliceEval hi lo (some x) = sliceChecked hi lo x := rfl

theorem sliceEval_defined_iff {w : Nat} (hi lo : Nat) (a : Option (BitVec w)) :
    (∃ y, sliceEval hi lo a = some y) ↔ a.isSome ∧ ValidSlice w hi lo := by
  cases a with
  | none => simp
  | some x => simpa using sliceChecked_defined_iff hi lo x

@[simp] theorem concatEval_missing_left {w₁ w₂ : Nat} (b : Option (BitVec w₂)) :
    concatEval (none : Option (BitVec w₁)) b = none := rfl

@[simp] theorem concatEval_missing_right {w₁ w₂ : Nat} (a : Option (BitVec w₁)) :
    concatEval a (none : Option (BitVec w₂)) = none := by
  cases a <;> rfl

@[simp] theorem concatEval_some {w₁ w₂ : Nat} (x : BitVec w₁) (y : BitVec w₂) :
    concatEval (some x) (some y) = some (concat x y) := rfl

theorem concatEval_defined_iff {w₁ w₂ : Nat} (a : Option (BitVec w₁)) (b : Option (BitVec w₂)) :
    (∃ z, concatEval a b = some z) ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp

@[simp] theorem zextEval_missing (w' : Nat) {w : Nat} :
    zextEval w' (none : Option (BitVec w)) = none := rfl

@[simp] theorem zextEval_some (w' : Nat) {w : Nat} (x : BitVec w) :
    zextEval w' (some x) = zextChecked w' x := rfl

theorem zextEval_defined_iff (w' : Nat) {w : Nat} (a : Option (BitVec w)) :
    (∃ y, zextEval w' a = some y) ↔ a.isSome ∧ ValidExtend w w' := by
  cases a with
  | none => simp
  | some x => simpa using zextChecked_defined_iff w' x

@[simp] theorem sextEval_missing (w' : Nat) {w : Nat} :
    sextEval w' (none : Option (BitVec w)) = none := rfl

@[simp] theorem sextEval_some (w' : Nat) {w : Nat} (x : BitVec w) :
    sextEval w' (some x) = sextChecked w' x := rfl

theorem sextEval_defined_iff (w' : Nat) {w : Nat} (a : Option (BitVec w)) :
    (∃ y, sextEval w' a = some y) ↔ a.isSome ∧ ValidExtend w w' := by
  cases a with
  | none => simp
  | some x => simpa using sextChecked_defined_iff w' x

@[simp] theorem toUIntEval_missing {w : Nat} :
    toUIntEval (none : Option (BitVec w)) = none := rfl

@[simp] theorem toUIntEval_some {w : Nat} (x : BitVec w) :
    toUIntEval (some x) = some (toUInt x) := rfl

theorem toUIntEval_defined_iff {w : Nat} (a : Option (BitVec w)) :
    (∃ n, toUIntEval a = some n) ↔ a.isSome := by
  cases a <;> simp

@[simp] theorem toSIntEval_missing {w : Nat} :
    toSIntEval (none : Option (BitVec w)) = none := rfl

@[simp] theorem toSIntEval_some {w : Nat} (x : BitVec w) :
    toSIntEval (some x) = some (toSInt x) := rfl

theorem toSIntEval_defined_iff {w : Nat} (a : Option (BitVec w)) :
    (∃ v, toSIntEval a = some v) ↔ a.isSome := by
  cases a <;> simp

@[simp] theorem ofIntEval_missing (w : Nat) :
    ofIntEval w none = none := rfl

@[simp] theorem ofIntEval_some (w : Nat) (v : Int) :
    ofIntEval w (some v) = some (ofInt w v) := rfl

theorem ofIntEval_defined_iff (w : Nat) (a : Option Int) :
    (∃ x, ofIntEval w a = some x) ↔ a.isSome := by
  cases a <;> simp
theorem slice_getElem {w hi lo : Nat} (x : BitVec w) (hlo : lo ≤ hi) (hhi : hi < w)
    {i : Nat} (hi_lt : i < hi - lo + 1) :
    (slice hi lo x)[i] = x[lo + i]'(by omega) := by
  simp only [slice, BitVec.extractLsb, BitVec.getElem_extractLsb']
  exact BitVec.getLsbD_eq_getElem (by omega)

theorem concat_getElem {w₁ w₂ : Nat} (x : BitVec w₁) (y : BitVec w₂)
    {i : Nat} (hi : i < w₁ + w₂) :
    (concat x y)[i] = if h : i < w₂ then y[i] else x[i - w₂]'(by omega) :=
  BitVec.getElem_append hi

theorem toUInt_concat {w₁ w₂ : Nat} (x : BitVec w₁) (y : BitVec w₂) :
    toUInt (concat x y) = toUInt x * 2 ^ w₂ + toUInt y := by
  change (x ++ y).toNat = x.toNat * 2 ^ w₂ + y.toNat
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem slice_concat_low {w₁ k : Nat} (x : BitVec w₁) (y : BitVec (k + 1)) :
    slice k 0 (concat x y) = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [slice_getElem (concat x y) (Nat.zero_le k) (by omega) hi]
  rw [concat_getElem x y (by omega)]
  have hlt : i < k + 1 := by omega
  simp [hlt]

theorem slice_concat_high {k w₂ : Nat} (x : BitVec (k + 1)) (y : BitVec w₂) :
    (slice (k + w₂) w₂ (concat x y)).cast (by omega) = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_cast]
  rw [slice_getElem (concat x y) (by omega) (by omega) (by omega)]
  rw [concat_getElem x y (by omega)]
  have hnot : ¬ (w₂ + i < w₂) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1
  omega

theorem concat_slice_split {k₁ k₂ : Nat} (z : BitVec ((k₁ + 1) + (k₂ + 1))) :
    concat ((slice (k₁ + k₂ + 1) (k₂ + 1) z).cast (by omega)) (slice k₂ 0 z) = z := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [concat_getElem _ _ hi]
  split_ifs with hlt
  · rw [slice_getElem z (Nat.zero_le k₂) (by omega) hlt]
    congr 1
    omega
  · rw [BitVec.getElem_cast, slice_getElem z (by omega) (by omega) (by omega)]
    congr 1
    omega

theorem zext_toUInt {w w' : Nat} (hle : w ≤ w') (x : BitVec w) :
    toUInt (zext w' x) = toUInt x := by
  unfold toUInt zext
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle))

theorem sext_toSInt {w w' : Nat} (hle : w ≤ w') (x : BitVec w) :
    toSInt (sext w' x) = toSInt x := by
  unfold toSInt sext
  rw [BitVec.toInt_signExtend, Nat.min_eq_right hle]
  rw [← BitVec.toInt_ofInt, BitVec.ofInt_toInt]

@[simp] theorem ofInt_toUInt {w : Nat} (x : BitVec w) :
    ofInt w (toUInt x : Int) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold ofInt toUInt
  rw [BitVec.toNat_ofInt]
  have hlt : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr x.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
  rfl

@[simp] theorem ofInt_toSInt {w : Nat} (x : BitVec w) :
    ofInt w (toSInt x) = x :=
  BitVec.ofInt_toInt

theorem toUInt_ofInt_of_lt {w n : Nat} (h : n < 2 ^ w) :
    toUInt (ofInt w (n : Int)) = n := by
  unfold toUInt ofInt
  rw [BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)]
  rfl

theorem toSInt_ofInt_of_range {w : Nat} (hw : ValidWidth w) {v : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ v) (hhi : v < (2 ^ (w - 1) : Int)) :
    toSInt (ofInt w v) = v :=
  BitVec.toInt_ofInt_eq_self (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hw) hlo hhi

/-- Exact biconditional characterization of `literalFits` for every valid width `w ≥ 1`:
an integer fits in `bv<w>` (`-2^(w-1) ≤ v < 2^w`) iff it round-trips without wrap loss
under `toSInt` (when negative) or `toUInt` (when nonnegative). -/
theorem literalFits_exact {w : Nat} (hw : ValidWidth w) (v : Int) :
    literalFits v w ↔
      (v < 0 ∧ toSInt (ofInt w v) = v) ∨ (0 ≤ v ∧ (toUInt (ofInt w v) : Int) = v) := by
  constructor
  · intro hf
    by_cases hv : v < 0
    · left
      have hpos : (0 : Int) < (2 ^ (w - 1) : Int) := by
        have h1 : (0 : Int) < ((2 ^ (w - 1) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.two_pow_pos (w - 1))
        simpa using h1
      exact ⟨hv, toSInt_ofInt_of_range hw hf.1 (lt_trans hv hpos)⟩
    · right
      have hnonneg : 0 ≤ v := by omega
      refine ⟨hnonneg, ?_⟩
      have hcast : (v.toNat : Int) = v := Int.toNat_of_nonneg hnonneg
      have hlt_int : (v.toNat : Int) < ((2 ^ w : Nat) : Int) := by
        rw [hcast]
        simpa using hf.2
      have hlt : v.toNat < 2 ^ w := Int.ofNat_lt.mp hlt_int
      rw [← hcast, toUInt_ofInt_of_lt hlt]
  · rintro (⟨hneg, hs⟩ | ⟨hnonneg, hu⟩)
    · refine ⟨?_, ?_⟩
      · rw [← hs]
        exact BitVec.le_toInt (ofInt w v)
      · have hpos : (0 : Int) < (2 ^ w : Int) := by
          have h1 : (0 : Int) < ((2 ^ w : Nat) : Int) :=
            Int.natCast_pos.mpr (Nat.two_pow_pos w)
          simpa using h1
        exact lt_trans hneg hpos
    · refine ⟨?_, ?_⟩
      · have hpos : (0 : Int) ≤ (2 ^ (w - 1) : Int) := by
          have h1 : (0 : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := Int.natCast_nonneg _
          simpa using h1
        omega
      · rw [← hu]
        have hlt : ((ofInt w v).toNat : Int) < ((2 ^ w : Nat) : Int) :=
          Int.ofNat_lt.mpr (ofInt w v).isLt
        simpa [toUInt] using hlt

theorem ofInt_wrap (w : Nat) (v : Int) :
    ofInt w (v + (2 ^ w : Int)) = ofInt w v := by
  apply BitVec.eq_of_toNat_eq
  unfold ofInt
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hcast : (2 ^ w : Int) = ((2 ^ w : Nat) : Int) := by simp
  rw [hcast, Int.add_emod_right]

/-! ## 8. Wrapping aggregates (`Fold.evalBV`) and unsigned extrema (`Extreme.selectBV`) -/

-- [impl->req~behavioral-reference-atoms~1]
/-- Wrapping finite-set sum over `BitVec w` (identity `0#w`). -/
def finsetSum {H : Type u} {w : Nat} (s : Finset H) (f : H → BitVec w) : BitVec w :=
  @Finset.fold H (BitVec w) (· + ·) ⟨BitVec.add_comm⟩ ⟨BitVec.add_assoc⟩ 0#w f s

/-- Wrapping finite-set product over `BitVec w` (identity `1#w`). -/
def finsetProd {H : Type u} {w : Nat} (s : Finset H) (f : H → BitVec w) : BitVec w :=
  @Finset.fold H (BitVec w) (· * ·) ⟨BitVec.mul_comm⟩ ⟨BitVec.mul_assoc⟩ 1#w f s

-- [proof->req~behavioral-reference-atoms~1]
@[simp] theorem finsetSum_empty {H : Type u} {w : Nat} (f : H → BitVec w) :
    finsetSum ∅ f = 0#w := rfl

@[simp] theorem finsetProd_empty {H : Type u} {w : Nat} (f : H → BitVec w) :
    finsetProd ∅ f = 1#w := rfl

theorem finsetSum_insert {H : Type u} [DecidableEq H] {w : Nat}
    {x : H} {s : Finset H} (hx : x ∉ s) (f : H → BitVec w) :
    finsetSum (insert x s) f = f x + finsetSum s f :=
  Finset.fold_insert hx

theorem finsetProd_insert {H : Type u} [DecidableEq H] {w : Nat}
    {x : H} {s : Finset H} (hx : x ∉ s) (f : H → BitVec w) :
    finsetProd (insert x s) f = f x * finsetProd s f :=
  Finset.fold_insert hx

theorem finsetSum_eq_ofNat_sum {H : Type u} {w : Nat}
    (s : Finset H) (f : H → BitVec w) :
    finsetSum s f = BitVec.ofNat w (∑ x ∈ s, (f x).toNat) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [finsetSum_insert hx, ih, Finset.sum_insert hx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem finsetProd_eq_ofNat_prod {H : Type u} {w : Nat}
    (s : Finset H) (f : H → BitVec w) :
    finsetProd s f = BitVec.ofNat w (∏ x ∈ s, (f x).toNat) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [finsetProd_insert hx, ih, Finset.prod_insert hx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod_mod]

-- [impl->req~behavioral-reference-atoms~1]
/-- Occurrence-indexed wrapping bitvector fold (`sum` with identity `0#w`,
`product` with identity `1#w`). Every element in the finite index set `S` must
have a defined bitvector value; infinite sets or missing elements return `none`. -/
noncomputable def Fold.evalBV {H : Type u} {w : Nat} (op : Aggregate.Fold)
    (S : Set H) (value : H → Option (BitVec w)) : Option (BitVec w) := by
  classical
  exact if h : S.Finite then
    if ∀ x ∈ S, (value x).isSome then
      some (match op with
        | .sum => finsetSum h.toFinset (fun x => (value x).getD 0#w)
        | .product => finsetProd h.toFinset (fun x => (value x).getD 1#w))
    else none
  else none

-- [proof->req~behavioral-reference-atoms~1]
theorem foldBV_defined_iff {H : Type u} {w : Nat} (op : Aggregate.Fold)
    (S : Set H) (value : H → Option (BitVec w)) :
    (∃ v, Fold.evalBV op S value = some v) ↔ S.Finite ∧ ∀ x ∈ S, (value x).isSome := by
  classical
  unfold Fold.evalBV
  split <;> simp_all

theorem foldBV_finite {H : Type u} {w : Nat} (op : Aggregate.Fold)
    {S : Set H} (h : S.Finite) (value : H → Option (BitVec w))
    (defined : ∀ x ∈ S, (value x).isSome) :
    Fold.evalBV op S value = some (match op with
      | .sum => finsetSum h.toFinset (fun x => (value x).getD 0#w)
      | .product => finsetProd h.toFinset (fun x => (value x).getD 1#w)) := by
  classical
  simp only [Fold.evalBV, dite_eq_left h, ite_eq_left defined]

@[simp] theorem sumBV_empty {H : Type u} {w : Nat} (value : H → Option (BitVec w)) :
    Fold.evalBV .sum (∅ : Set H) value = some 0#w := by
  classical
  simp [Fold.evalBV]

@[simp] theorem productBV_empty {H : Type u} {w : Nat} (value : H → Option (BitVec w)) :
    Fold.evalBV .product (∅ : Set H) value = some 1#w := by
  classical
  simp [Fold.evalBV]

theorem foldBV_missing {H : Type u} {w : Nat} (op : Aggregate.Fold)
    {S : Set H} (value : H → Option (BitVec w))
    {x : H} (hx : x ∈ S) (missing : value x = none) :
    Fold.evalBV op S value = none := by
  classical
  have bad : ¬ ∀ y ∈ S, (value y).isSome := by
    intro h
    simpa [missing] using h x hx
  simp [Fold.evalBV, bad]

theorem foldBV_infinite {H : Type u} {w : Nat} (op : Aggregate.Fold)
    {S : Set H} (h : S.Infinite) (value : H → Option (BitVec w)) :
    Fold.evalBV op S value = none := by
  classical
  simp [Fold.evalBV, h]

-- [impl->req~behavioral-reference-atoms~1]
/-- Unsigned ordering predicate for `min`/`max` over `BitVec w`. -/
def Extreme.beforeBV {w : Nat} : Aggregate.Extreme → BitVec w → BitVec w → Prop
  | .minimum, x, y => x.toNat ≤ y.toNat
  | .maximum, x, y => y.toNat ≤ x.toNat

/-- Unsigned bitvector extremum selector: returns `some ∅` on empty sets and the
unique unsigned extremal singleton on nonempty sets in `R.domain`. -/
noncomputable def Extreme.selectBV {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) (S : Set U) : Option (Set U) := by
  classical
  exact if S.Finite ∧ S ⊆ R.domain then
    some {x | x ∈ S ∧ ∀ y ∈ S, Extreme.beforeBV op (R.decode x) (R.decode y)}
  else none

-- [proof->req~behavioral-reference-atoms~1]
/-- Because `R.domain` is finite, `selectBV` is defined iff `S ⊆ R.domain`
(unlike unbounded integer `Aggregate.Extreme.select`, where `Set.univ` is infinite). -/
theorem selectBV_defined_iff {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) (S : Set U) :
    (∃ T, Extreme.selectBV op R S = some T) ↔ S ⊆ R.domain := by
  classical
  unfold Extreme.selectBV
  constructor
  · split
    · rename_i h
      intro _
      exact h.2
    · intro h
      cases h with
      | intro _ h => cases h
  · intro hsub
    have hfin : S.Finite := R.domain_finite.subset hsub
    simp [hfin, hsub]

theorem selectBV_of_subset {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) {S : Set U} (typed : S ⊆ R.domain) :
    Extreme.selectBV op R S =
      some {x | x ∈ S ∧ ∀ y ∈ S, Extreme.beforeBV op (R.decode x) (R.decode y)} := by
  classical
  have hfin : S.Finite := R.domain_finite.subset typed
  simp [Extreme.selectBV, hfin, typed]

@[simp] theorem selectBV_empty {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) :
    Extreme.selectBV op R ∅ = some ∅ := by
  classical
  simp [Extreme.selectBV]

theorem selectBV_subset {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) {S T : Set U}
    (h : Extreme.selectBV op R S = some T) : T ⊆ S := by
  classical
  unfold Extreme.selectBV at h
  split at h
  · cases Option.some.inj h
    exact fun _ hx => hx.1
  · cases h

/-- Every nonempty bitvector collection in `R.domain` selects a unique unsigned extremum. -/
theorem selectBV_singleton {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) {S : Set U}
    (typed : S ⊆ R.domain) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme.selectBV op R S = some {x} := by
  classical
  have hfin : S.Finite := R.domain_finite.subset typed
  have exists_best : ∃ x ∈ S, ∀ y ∈ S, Extreme.beforeBV op (R.decode x) (R.decode y) := by
    cases op with
    | minimum => exact Set.exists_min_image S (fun z => (R.decode z).toNat) hfin hne
    | maximum => exact Set.exists_max_image S (fun z => (R.decode z).toNat) hfin hne
  obtain ⟨x, hx, best⟩ := exists_best
  refine ⟨x, hx, ?_⟩
  rw [selectBV_of_subset op R typed]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hybest⟩
    have hnat : (R.decode y).toNat = (R.decode x).toNat := by
      cases op with
      | minimum => exact le_antisymm (hybest x hx) (best y hy)
      | maximum => exact le_antisymm (best y hy) (hybest x hx)
    have hbv : R.decode y = R.decode x := BitVec.eq_of_toNat_eq hnat
    exact (R.encode_decode (typed hy)).symm.trans
      ((congrArg R.encode hbv).trans (R.encode_decode (typed hx)))
  · rintro rfl
    exact ⟨hx, best⟩

/-- Empty bitvector `min`/`max` yields `some ∅`, whose strict D3 extraction is `none`
(contrasting with `Aggregate.empty_extreme_operand`, where S11 integer coercion gives `some 0`). -/
@[simp] theorem empty_extremeBV_operand {w : Nat} {U : Type u} (op : Aggregate.Extreme)
    (R : Realization w U) :
    R.operand (Extreme.selectBV op R ∅) = none := by
  rw [selectBV_empty, R.operand_empty]

end Clafer.Behavioral.BitVector
