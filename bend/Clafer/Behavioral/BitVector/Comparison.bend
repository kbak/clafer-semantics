import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_bitvector_comparison.lean` (#442).
# [utest->req~behavioral-reference-atoms~1]
def main() -> List<&2, Nat>:
  [ bit(Candidate.obs_candidate_extract_empty_vs_int_coerce()),
    bit(Candidate.obs_candidate_extract_singleton_and_pair()),
    bit(Ex.obs_wrapping_and_bitwise()),
    bit(Bool.and(Ex.obs_smtlib2_overshifts(), Ex.obs_in_range_shifts())),
    bit(Candidate.obs_candidate_udiv_zero_vs_smt()),
    bit(Ex.obs_other_div_rem_zero_none()),
    bit(Ex.obs_signed_div_rem_and_int_min()),
    bit(Ex.obs_bv4_neg_rotate_agrees()),
    bit(Ex.obs_bv6_neg_rotate_eq_rotr1()),
    bit(Ex.obs_unsigned_vs_signed_and_literal_fits()),
    bit(Ex.obs_wrapping_folds()),
    bit(Ex.obs_unsigned_extrema_and_empty_strict()) ]
