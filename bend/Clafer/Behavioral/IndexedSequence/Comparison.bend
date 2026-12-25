import Base
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# Direct canonical Lean comparison vector against
# `tests/bend_behavioral_indexed_sequence_comparison.lean` (#443).
# [utest->req~behavioral-structural-compatibility~1]
def main() -> List<&2, Nat>:
  [ bit(Ex.obs_grid2x3_and_zero_dim()),
    bit(Ex.obs_balanced_union_and_rel_join()),
    bit(Ex.obs_disjoint_card_and_sum()),
    bit(Ex.obs_aliasing_agrees()),
    bit(Ex.obs_naive_super_scope_hygienic()),
    bit(Ex.obs_full_super_scope_hygienic()),
    bit(Ex.obs_monomorph_mult_boundary()),
    bit(Ex.obs_temporal_slice_ever_live_and_final()),
    bit(Candidate.obs_candidate_for_range_and_slice()),
    bit(Ex.obs_zero_dim_gated_and_eager_unsat()),
    bit(Ex.obs_reverse_order_naive_bidirectional()),
    bit(Ex.obs_reverse_order_full_bidirectional()),
    bit(Ex.obs_scoped_and_canonical_arg_keys()),
    bit(Ex.obs_empty_slice_neutral_and_dref()) ]
