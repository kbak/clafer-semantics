import Base
import ../../../Common/Int.bend as IntLib
import ./FilteredAggregate.bend as FA
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/FilteredAggregate semantic laws (#441).

# [proof->req~behavioral-integer-aggregates~1]
law eval_filtered_empty:
  for +op: FA.FoldOp
  {FA.eval_filtered(op, Nil{}) == Some{FA.fold_identity(op)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law eval_filtered_eq_guarded:
  for +op: FA.FoldOp
  for +xs: List<&2, FA.Entry>
  {FA.eval_filtered(op, xs) == FA.eval_guarded_fold(op, xs) : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law strict_ite_agrees_when_total:
  for +op: FA.FoldOp
  for +xs: List<&2, FA.Entry>
  for h: {FA.all_values_defined(xs) == True{} : Bool}
  {FA.eval_strict_ite_fold(op, xs) == FA.eval_filtered(op, xs) : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law strict_ite_fails_on_unselected_none:
  for +op: FA.FoldOp
  for +pre: List<&2, FA.Entry>
  for +post: List<&2, FA.Entry>
  {FA.eval_strict_ite_fold(op, FA.append_entries(pre, FA.Entry{Some{False{}}, None{}} <> post)) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law strict_ite_fails_on_vm_packing_witness:
  {FA.eval_strict_ite_fold(FA.FSum{}, FA.entries_for_server(Ex.vm_packing_partial(), 0n)) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law filter_none_fails:
  for +op: FA.FoldOp
  for +pre: List<&2, FA.Entry>
  for +v: Maybe<&2, IntLib.Integer>
  for +post: List<&2, FA.Entry>
  {FA.eval_filtered(op, FA.append_entries(pre, FA.Entry{None{}, v} <> post)) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law vm_packing_inverse_agrees:
  for +op: FA.FoldOp
  for +vms: List<&2, FA.VMRecord>
  for +s: Nat
  {FA.eval_filtered(op, FA.entries_for_server(vms, s)) ==
   FA.eval_fold(op, FA.inverse_hosted_rams(vms, s)) : Maybe<&2, IntLib.Integer>}

# Mutation-sensitive universal law: candidate lowering term must match non-strict
# `guarded_term` (replacing it with `strict_ite_term` fails on unselected `None{}`).
# [proof->req~behavioral-integer-aggregates~1]
law candidate_lower_term_sound:
  for +op: FA.FoldOp
  for +p: Maybe<&2, Bool>
  for +v: Maybe<&2, IntLib.Integer>
  {Candidate.lower_term(op, p, v) == FA.guarded_term(op, p, v) : Maybe<&2, IntLib.Integer>}

# Universal corollary: candidate `lower_filtered` agrees identically with
# `eval_filtered` on every operator and finite entry list.
# [proof->req~behavioral-integer-aggregates~1]
law candidate_lower_eq_filtered:
  for +op: FA.FoldOp
  for +xs: List<&2, FA.Entry>
  {Candidate.lower_filtered(op, xs) == FA.eval_filtered(op, xs) : Maybe<&2, IntLib.Integer>}

# [utest->req~behavioral-integer-aggregates~1]
law observations:
  {Comparison.main() == [1n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 1n, 1n, 1n] : List<&2, Nat>}
