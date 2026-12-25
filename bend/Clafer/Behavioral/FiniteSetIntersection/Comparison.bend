import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_finite_set_intersection_comparison.lean` (#447).
# [utest->req~behavioral-reference-atoms~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_pb_all_thresholds()),
    bit(Ex.obs_no_two_sat()),
    bit(Ex.obs_quantifiers_012()),
    bit(Ex.obs_missing_domain_coverage()),
    bit(Ex.obs_undefined_operand_defined()),
    bit(Ex.obs_clique_slack()),
    bit(Ex.obs_clique_exact()),
    bit(Ex.obs_clique_over_capacity_feasible()),
    bit(Ex.obs_clique_non_disjoint()),
    bit(Ex.obs_strict_inc_table()),
    bit(Ex.obs_strict_dec_table()),
    bit(Candidate.check_plateau_lt_0_1()),
    bit(Ex.obs_plateau_breaks_all_six()) ]
