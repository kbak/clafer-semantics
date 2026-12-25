import Base
import ../../../Common/Int.bend as IntLib
import ./SetSumPartition.bend as SSP
import ./Examples.bend as Ex

# Candidate compiler pass for set/bag reference sum lowering and optional-parent
# constraint guarding (#446).
# Single-site mutation target: replacing `SSP.fold_sum_heads(heads, targets)` with
# `SSP.indicator_sum_targets(targets, heads)` in the `SSP.BagRef{}` branch applies
# the unweighted set-indicator sum to a bag reference, breaking the universal law
# `Laws.candidate_compile_ref_sum_sound` and flipping obs 2 from 1 to 0.

# [impl->req~behavioral-integer-aggregates~1]
def compile_ref_sum(+kind: SSP.RefKind, +targets: List<&2, SSP.TargetEntry>,
    +heads: List<&2, SSP.RefHead>) -> Maybe<&2, IntLib.Integer>:
  match kind:
    case SSP.SetRef{}: SSP.indicator_sum_targets(targets, heads)
    case SSP.BagRef{}: SSP.fold_sum_heads(heads, targets)

# [impl->req~behavioral-properties~1]
def compile_opt_guard(+st: SSP.OptState) -> Bool:
  SSP.guarded_not_member(st)

def obs_bag_ref_candidate_sum() -> Bool:
  IntLib.maybe_int_eq(
    compile_ref_sum(SSP.BagRef{}, Ex.bin_targets(), Ex.bag_dup_heads_bin0()),
    Some{IntLib.of_nat(10n)})

def obs_opt_absent_guarded_sat() -> Bool:
  compile_opt_guard(Ex.opt_absent_state())
