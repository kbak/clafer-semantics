import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_capacity_bounds_comparison.lean` (#432).
# [utest->req~behavioral-k-induction~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_static_final_lane_ads5()),
    bit(Ex.obs_pigeonhole_saturated_ads5()),
    bit(Ex.obs_pigeonhole_slack_ads5()),
    bit(Ex.obs_two_wait_trace_witness()),
    bit(Candidate.obs_collapse_single_slot_and_counts()),
    bit(Candidate.check_collapse_within_k_le_s()),
    bit(Candidate.check_over_scope_k_gt_s()),
    bit(Candidate.obs_collapsed_births_two_waits()) ]
