import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_filtered_aggregate_comparison.lean` (#441).
# [utest->req~behavioral-integer-aggregates~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_filtered_partial_s0_sum()),
    bit(Ex.obs_filtered_partial_s0_prod()),
    bit(Ex.obs_strict_ite_partial_s0_sum()),
    bit(Ex.obs_strict_ite_total_s0_agrees()),
    bit(Ex.obs_filtered_partial_s1_defined()),
    bit(Ex.obs_filtered_empty_s2_identities()),
    bit(Ex.obs_filter_missing_zero_defined()),
    bit(Ex.obs_inverse_setref_agrees()),
    bit(Ex.obs_bag_ref_matches_filtered()),
    bit(Candidate.obs_candidate_partial_s0_sum()),
    bit(Candidate.obs_candidate_partial_s0_prod()),
    bit(Candidate.obs_candidate_total_s0_sum()),
    bit(Candidate.obs_candidate_empty_s2_sum()) ]
