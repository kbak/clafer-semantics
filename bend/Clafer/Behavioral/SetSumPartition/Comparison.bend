import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_set_sum_partition_comparison.lean` (#446).
# [utest->req~behavioral-integer-aggregates~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_set_ref_indicator_agrees()),
    bit(Ex.obs_unselected_none_preserves_sum()),
    bit(Candidate.obs_bag_ref_candidate_sum()),
    bit(Ex.obs_bag_unweighted_indicator_agrees()),
    bit(Ex.obs_bag_mult_weighted_agrees()),
    bit(Ex.obs_one_partition_conservation()),
    bit(Ex.obs_lone_partition_conservation()),
    bit(Ex.obs_shared_item_is_lone()),
    bit(Candidate.obs_opt_absent_guarded_sat()),
    bit(Ex.obs_opt_absent_unguarded_sat()) ]
