import Base
import ../../../Common/Int.bend as IntLib
import ./FilteredAggregate.bend as FA
import ./Examples.bend as Ex

# Candidate filtered-comprehension lowering pass (#441).
# Single-site mutation target: replacing `FA.guarded_term(op, p, v)` with naive
# D3-strict `FA.strict_ite_term(op, p, v)` preserves total-body witnesses
# (`obs_candidate_total_s0_sum`), breaks `Laws.candidate_lower_term_sound` and
# `Laws.candidate_lower_eq_filtered`, and flips the unhosted-VM-missing-RAM
# observations (`obs 9, 10, 12`).

# [impl->req~behavioral-integer-aggregates~1]
def lower_term(+op: FA.FoldOp, +p: Maybe<&2, Bool>, +v: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, IntLib.Integer>:
  FA.guarded_term(op, p, v)

def map_lower(+op: FA.FoldOp, +xs: List<&2, FA.Entry>) ->
    List<&2, Maybe<&2, IntLib.Integer>>:
  match xs:
    case Nil{}: Nil{}
    case FA.Entry{p, v} <> tl: lower_term(op, p, v) <> map_lower(op, tl)

# [impl->req~behavioral-integer-aggregates~1]
def lower_filtered(+op: FA.FoldOp, +xs: List<&2, FA.Entry>) -> Maybe<&2, IntLib.Integer>:
  FA.eval_fold(op, map_lower(op, xs))

def obs_candidate_partial_s0_sum() -> Bool:
  IntLib.maybe_int_eq(
    lower_filtered(FA.FSum{}, FA.entries_for_server(Ex.vm_packing_partial(), 0n)),
    Some{IntLib.of_nat(12n)})

def obs_candidate_partial_s0_prod() -> Bool:
  IntLib.maybe_int_eq(
    lower_filtered(FA.FProd{}, FA.entries_for_server(Ex.vm_packing_partial(), 0n)),
    Some{IntLib.of_nat(32n)})

def obs_candidate_total_s0_sum() -> Bool:
  IntLib.maybe_int_eq(
    lower_filtered(FA.FSum{}, FA.entries_for_server(Ex.vm_packing_total(), 0n)),
    Some{IntLib.of_nat(12n)})

def obs_candidate_empty_s2_sum() -> Bool:
  IntLib.maybe_int_eq(
    lower_filtered(FA.FSum{}, FA.entries_for_server(Ex.vm_packing_partial(), 2n)),
    Some{IntLib.of_nat(0n)})
