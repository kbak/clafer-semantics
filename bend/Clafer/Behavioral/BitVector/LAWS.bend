import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./BitVector.bend as BV
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/BitVector semantic laws (#442).

# [proof->req~behavioral-reference-atoms~1]
law of_nat_to_nat:
  for +x: BV.BV4
  {BV.of_nat(BV.to_nat(x)) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law of_int_to_int:
  for +x: BV.BV4
  {BV.of_int(BV.to_int(x)) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law extract_empty_none:
  {BV.bv4_extract(Nil{}) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law extract_singleton:
  for +x: BV.BV4
  {BV.bv4_extract(x <> Nil{}) == Some{x} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law extract_pair_none:
  for +x: BV.BV4
  for +y: BV.BV4
  for +rest: List<&2, BV.BV4>
  {BV.bv4_extract(x <> y <> rest) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law extract_empty_contrasts_int_coerce:
  Logic.And(
    {BV.bv4_extract(Nil{}) == None{} : Maybe<&2, BV.BV4>},
    {BV.int_coerce(Nil{}) == IntLib.zero() : IntLib.Integer})

# [proof->req~behavioral-reference-atoms~1]
law bv4_not_not:
  for +x: BV.BV4
  {BV.bv4_not(BV.bv4_not(x)) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_and_comm:
  for +a: BV.BV4
  for +b: BV.BV4
  {BV.bv4_and(a, b) == BV.bv4_and(b, a) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_or_comm:
  for +a: BV.BV4
  for +b: BV.BV4
  {BV.bv4_or(a, b) == BV.bv4_or(b, a) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_xor_comm:
  for +a: BV.BV4
  for +b: BV.BV4
  {BV.bv4_xor(a, b) == BV.bv4_xor(b, a) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_xor_self:
  for +x: BV.BV4
  {BV.bv4_xor(x, x) == BV.zero() : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_add_comm:
  for +a: BV.BV4
  for +b: BV.BV4
  {BV.bv4_add(a, b) == BV.bv4_add(b, a) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_add_zero_r:
  for +x: BV.BV4
  {BV.bv4_add(x, BV.zero()) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_sub_self:
  for +x: BV.BV4
  {BV.bv4_sub(x, x) == BV.zero() : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_mul_comm:
  for +a: BV.BV4
  for +b: BV.BV4
  {BV.bv4_mul(a, b) == BV.bv4_mul(b, a) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_mul_one_r:
  for +x: BV.BV4
  {BV.bv4_mul(x, BV.one()) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_shl_ge4:
  for +x: BV.BV4
  for +k: Nat
  {BV.bv4_shl(x, Nat.add(4n, k)) == BV.zero() : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_lshr_ge4:
  for +x: BV.BV4
  for +k: Nat
  {BV.bv4_lshr(x, Nat.add(4n, k)) == BV.zero() : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_ashr_ge4:
  for +x: BV.BV4
  for +k: Nat
  {BV.bv4_ashr(x, Nat.add(4n, k)) == BV.ashr_fill(x) : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_rotr_rotl:
  for +x: BV.BV4
  for +n: Nat
  {BV.bv4_rotr(BV.bv4_rotl(x, n), n) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_rotl_rotr:
  for +x: BV.BV4
  for +n: Nat
  {BV.bv4_rotl(BV.bv4_rotr(x, n), n) == x : BV.BV4}

# [proof->req~behavioral-reference-atoms~1]
law bv4_udiv_zero_none:
  for +x: BV.BV4
  {BV.bv4_udiv(x, BV.zero()) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law bv4_urem_zero_none:
  for +x: BV.BV4
  {BV.bv4_urem(x, BV.zero()) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law bv4_sdiv_zero_none:
  for +x: BV.BV4
  {BV.bv4_sdiv(x, BV.zero()) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law bv4_srem_zero_none:
  for +x: BV.BV4
  {BV.bv4_srem(x, BV.zero()) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law bv4_sdiv_int_min_neg_one:
  {BV.bv4_sdiv(BV.int_min(), BV.all_ones()) == Some{BV.int_min()} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law bv4_srem_int_min_neg_one:
  {BV.bv4_srem(BV.int_min(), BV.all_ones()) == Some{BV.zero()} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law fold_sum_empty:
  {BV.bv4_fold_sum(Nil{}) == Some{BV.zero()} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law fold_prod_empty:
  {BV.bv4_fold_prod(Nil{}) == Some{BV.one()} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law extreme_min_empty_extract_none:
  {BV.bv4_extract(BV.bv4_extreme_min(Nil{})) == None{} : Maybe<&2, BV.BV4>}

# Mutation-sensitive universal D3 strict partiality law on Candidate.udiv:
# mutating Candidate.udiv to SMT-LIB2 total `all_ones()` on divisor 0 fails here.
# [proof->req~behavioral-reference-atoms~1]
law candidate_udiv_zero_none:
  for +x: BV.BV4
  {Candidate.udiv(x, BV.zero()) == None{} : Maybe<&2, BV.BV4>}

# [proof->req~behavioral-reference-atoms~1]
law candidate_extract_empty_none:
  {Candidate.extract(Nil{}) == None{} : Maybe<&2, BV.BV4>}

# [utest->req~behavioral-reference-atoms~1]
law observations:
  {Comparison.main() == [1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 1n] : List<&2, Nat>}
