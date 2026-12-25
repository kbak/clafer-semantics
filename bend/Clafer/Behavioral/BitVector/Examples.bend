import Base
import ../../../Common/Int.bend as IntLib
import ./BitVector.bend as BV

# Concrete fixed-width bitvector witnesses (#442, chocosolver#196).

# [impl->req~behavioral-reference-atoms~1]
def obs_wrapping_and_bitwise() -> Bool:
  Bool.and(
    Bool.and(
      BV.bv4_eq(BV.bv4_add(BV.of_nat(15n), BV.one()), BV.zero()),
      BV.bv4_eq(BV.bv4_sub(BV.zero(), BV.one()), BV.all_ones())),
    Bool.and(
      Bool.and(
        BV.bv4_eq(BV.bv4_mul(BV.of_nat(5n), BV.of_nat(4n)), BV.of_nat(4n)),
        BV.bv4_eq(BV.bv4_neg(BV.int_min()), BV.int_min())),
      Bool.and(
        BV.bv4_eq(BV.bv4_not(BV.of_nat(10n)), BV.of_nat(5n)),
        BV.bv4_eq(BV.bv4_xor(BV.of_nat(12n), BV.of_nat(10n)), BV.of_nat(6n)))))

def obs_smtlib2_overshifts() -> Bool:
  Bool.and(
    Bool.and(
      BV.bv4_eq(BV.bv4_shl(BV.of_nat(11n), 4n), BV.zero()),
      BV.bv4_eq(BV.bv4_lshr(BV.of_nat(11n), 4n), BV.zero())),
    Bool.and(
      BV.bv4_eq(BV.bv4_ashr(BV.of_nat(11n), 4n), BV.all_ones()),
      BV.bv4_eq(BV.bv4_ashr(BV.of_nat(7n), 4n), BV.zero())))

def obs_in_range_shifts() -> Bool:
  Bool.and(
    Bool.and(
      BV.bv4_eq(BV.bv4_shl(BV.of_nat(10n), 1n), BV.of_nat(4n)),
      BV.bv4_eq(BV.bv4_lshr(BV.of_nat(10n), 1n), BV.of_nat(5n))),
    Bool.and(
      Bool.and(
        BV.bv4_eq(BV.bv4_ashr(BV.of_nat(10n), 1n), BV.of_nat(13n)),
        BV.bv4_eq(BV.bv4_ashr(BV.of_nat(6n), 1n), BV.of_nat(3n))),
      Bool.and(
        BV.bv4_eq(BV.bv4_shl(BV.of_nat(10n), 2n), BV.of_nat(8n)),
        Bool.and(
          BV.bv4_eq(BV.bv4_lshr(BV.of_nat(10n), 2n), BV.of_nat(2n)),
          BV.bv4_eq(BV.bv4_ashr(BV.of_nat(10n), 2n), BV.of_nat(14n))))))

def obs_other_div_rem_zero_none() -> Bool:
  Bool.and(
    Bool.and(
      BV.maybe_bv4_eq(BV.bv4_urem(BV.of_nat(5n), BV.zero()), None{}),
      BV.maybe_bv4_eq(BV.bv4_sdiv(BV.of_nat(5n), BV.zero()), None{})),
    Bool.and(
      BV.maybe_bv4_eq(BV.bv4_srem(BV.of_nat(5n), BV.zero()), None{}),
      BV.maybe_bv4_eq(BV.bv4_udiv(BV.zero(), BV.zero()), None{})))

def obs_signed_div_rem_and_int_min() -> Bool:
  Bool.and(
    Bool.and(
      BV.maybe_bv4_eq(BV.bv4_sdiv(BV.of_nat(11n), BV.of_nat(2n)), Some{BV.of_nat(14n)}),
      BV.maybe_bv4_eq(BV.bv4_srem(BV.of_nat(11n), BV.of_nat(2n)), Some{BV.of_nat(15n)})),
    Bool.and(
      BV.maybe_bv4_eq(BV.bv4_sdiv(BV.int_min(), BV.all_ones()), Some{BV.int_min()}),
      BV.maybe_bv4_eq(BV.bv4_srem(BV.int_min(), BV.all_ones()), Some{BV.zero()})))

def obs_bv4_neg_rotate_agrees() -> Bool:
  BV.bv4_eq(
    BV.bv4_rotl(BV.of_nat(9n), 15n),
    BV.bv4_rotr(BV.of_nat(9n), 1n))

# Non-power-of-2 negative-count rotate boundary on bv6:
# 0b100001 rotated left by 63 (= -1 mod 64, 63 mod 6 = 3) is 0b001100,
# whereas rotated right by 1 (5 mod 6) is 0b110000 -> False!
def bv6_sample() -> BV.BV6:
  BV.BV6{True{}, False{}, False{}, False{}, False{}, True{}}

def obs_bv6_neg_rotate_eq_rotr1() -> Bool:
  BV.bv6_eq(
    BV.bv6_rotl(bv6_sample(), 63n),
    BV.bv6_rotr(bv6_sample(), 1n))

def obs_unsigned_vs_signed_and_literal_fits() -> Bool:
  Bool.and(
    Bool.and(
      BV.bv4_ult(BV.one(), BV.all_ones()),
      BV.bv4_slt(BV.all_ones(), BV.one())),
    Bool.and(
      Bool.and(
        BV.literal_fits_bv4(IntLib.neg_succ(7n)),
        BV.literal_fits_bv4(IntLib.of_nat(15n))),
      Bool.and(
        Bool.not(BV.literal_fits_bv4(IntLib.neg_succ(8n))),
        Bool.not(BV.literal_fits_bv4(IntLib.of_nat(16n))))))

def obs_wrapping_folds() -> Bool:
  Bool.and(
    Bool.and(
      BV.maybe_bv4_eq(BV.bv4_fold_sum([Some{BV.of_nat(10n)}, Some{BV.of_nat(10n)}]), Some{BV.of_nat(4n)}),
      BV.maybe_bv4_eq(BV.bv4_fold_prod([Some{BV.of_nat(10n)}, Some{BV.of_nat(10n)}]), Some{BV.of_nat(4n)})),
    BV.maybe_bv4_eq(BV.bv4_fold_sum([Some{BV.of_nat(3n)}, None{}]), None{}))

def obs_unsigned_extrema_and_empty_strict() -> Bool:
  Bool.and(
    Bool.and(
      BV.list_bv4_eq(BV.bv4_extreme_min([BV.all_ones(), BV.one()]), [BV.one()]),
      BV.list_bv4_eq(BV.bv4_extreme_max([BV.all_ones(), BV.one()]), [BV.all_ones()])),
    BV.maybe_bv4_eq(BV.bv4_extract(BV.bv4_extreme_min(Nil{})), None{}))
