import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_l2s_strengthening_comparison.lean` (#440).
# [utest->req~behavioral-k-induction~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_strengthen_l2s_proves()),
    bit(Ex.obs_plain_l2s_step1_holds()),
    bit(Ex.obs_saved_ok_k1_proves()),
    bit(Ex.obs_inf_branch_certifies_cex()),
    bit(Candidate.check_hidden_inv_admitted()),
    bit(Candidate.check_non_inv_admitted()),
    bit(Ex.obs_vacuous_fair_no_run()),
    bit(Ex.obs_vacuity_transfer_and_false_equiv()),
    bit(Ex.obs_feasible_inf_has_run()),
    bit(Ex.obs_counter_no_run_holds()) ]
