import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_k_induction_comparison.lean` (PR #431).
# [utest->req~behavioral-k-induction~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_counter_nonneg_and_no_lasso()),
    bit(Ex.obs_counter_bmc_refutes_lt5()),
    bit(Ex.obs_loop_plain_step1_holds()),
    bit(Ex.obs_loop_simple_step2_holds()),
    bit(Ex.obs_slot_ref_obs_congruence()),
    bit(Ex.obs_replacement_within_scope1()),
    bit(Ex.obs_reappearance_within_scope1()),
    bit(Ex.obs_one_eventually_syntactic_relax()),
    bit(Ex.obs_buchi_trap_l2s_safe()),
    bit(Ex.obs_buchi_return_l2s_bad()),
    bit(Ex.obs_prev_history_distinguishes()),
    bit(Candidate.check_bogus_nested_loop_accepted()),
    bit(Ex.obs_t2_parent_death_cancels()),
    bit(Ex.obs_positive_monotone_relax()) ]
