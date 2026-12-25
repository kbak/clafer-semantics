import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_symmetry_breaking_comparison.lean` (#444).
# [utest->req~behavioral-identities~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_mech1_slices()),
    bit(Ex.obs_reappearing_1p()),
    bit(Ex.obs_out_of_order_1p()),
    bit(Ex.obs_unsorted_mp()),
    bit(Candidate.obs_sorted_mp_and_counts()),
    bit(Ex.obs_uncond_delayed_smaller_par()),
    bit(Ex.obs_never_alive_mp()),
    bit(Ex.obs_boundary1_non_equiv_under_releases()),
    bit(Ex.obs_boundary2_single_breakers_sat()),
    bit(Ex.obs_boundary2_cyclic_double_break()),
    bit(Ex.obs_boundary3_card_high2_strict_lt()) ]
