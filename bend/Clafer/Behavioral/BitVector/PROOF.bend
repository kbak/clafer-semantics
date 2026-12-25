import Base
import ./BitVector.bend as BV
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.of_nat_to_nat(x):
  BV.of_nat_to_nat(x)

def Laws.of_int_to_int(x):
  BV.of_int_to_int(x)

def Laws.extract_empty_none():
  BV.extract_empty_none()

def Laws.extract_singleton(x):
  BV.extract_singleton(x)

def Laws.extract_pair_none(x, y, rest):
  BV.extract_pair_none(x, y, rest)

def Laws.extract_empty_contrasts_int_coerce():
  BV.extract_empty_contrasts_int_coerce()

def Laws.bv4_not_not(x):
  BV.bv4_not_not(x)

def Laws.bv4_and_comm(a, b):
  BV.bv4_and_comm(a, b)

def Laws.bv4_or_comm(a, b):
  BV.bv4_or_comm(a, b)

def Laws.bv4_xor_comm(a, b):
  BV.bv4_xor_comm(a, b)

def Laws.bv4_xor_self(x):
  BV.bv4_xor_self(x)

def Laws.bv4_add_comm(a, b):
  BV.bv4_add_comm(a, b)

def Laws.bv4_add_zero_r(x):
  BV.bv4_add_zero_r(x)

def Laws.bv4_sub_self(x):
  BV.bv4_sub_self(x)

def Laws.bv4_mul_comm(a, b):
  BV.bv4_mul_comm(a, b)

def Laws.bv4_mul_one_r(x):
  BV.bv4_mul_one_r(x)

def Laws.bv4_shl_ge4(x, k):
  BV.bv4_shl_ge4(x, k)

def Laws.bv4_lshr_ge4(x, k):
  BV.bv4_lshr_ge4(x, k)

def Laws.bv4_ashr_ge4(x, k):
  BV.bv4_ashr_ge4(x, k)

def Laws.bv4_rotr_rotl(x, n):
  BV.bv4_rotr_rotl(x, n)

def Laws.bv4_rotl_rotr(x, n):
  BV.bv4_rotl_rotr(x, n)

def Laws.bv4_udiv_zero_none(x):
  BV.bv4_udiv_zero_none(x)

def Laws.bv4_urem_zero_none(x):
  BV.bv4_urem_zero_none(x)

def Laws.bv4_sdiv_zero_none(x):
  BV.bv4_sdiv_zero_none(x)

def Laws.bv4_srem_zero_none(x):
  BV.bv4_srem_zero_none(x)

def Laws.bv4_sdiv_int_min_neg_one():
  BV.bv4_sdiv_int_min_neg_one()

def Laws.bv4_srem_int_min_neg_one():
  BV.bv4_srem_int_min_neg_one()

def Laws.fold_sum_empty():
  BV.fold_sum_empty()

def Laws.fold_prod_empty():
  BV.fold_prod_empty()

def Laws.extreme_min_empty_extract_none():
  BV.extreme_min_empty_extract_none()

def Laws.candidate_udiv_zero_none(x):
  {==}

def Laws.candidate_extract_empty_none():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
