import Base
import ../Common/Fin.bend as FinLib
import ./Span.bend as Span
import ./Predicates.bend as Predicates
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-02 DPGraph gate.
# Single-site mutation toggle: when False{}, key evaluation drops link
# multiplicities and compares existential supports instead of fiber bags.
# [impl->req~predicate-key~1]
def bag_sensitive_keys() -> Bool:
  True{}

def eval_key_dispatch(mode: Bool, +nu: Nat, +k: Nat,
    +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  match mode:
    case True{}: Predicates.bag_key_bool(nu, k, src_ext, legs)
    case False{}: Predicates.support_key_bool(nu, k, src_ext, legs)

# [impl->req~predicate-key~1]
def eval_key_selected(+nu: Nat, +k: Nat,
    +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  eval_key_dispatch(bag_sensitive_keys(), nu, k, src_ext, legs)

# Evaluates the canonical bagKey witness: True{} under bag-sensitive keys,
# False{} under existential-support keys (even though bag_key_span is non-set-valued
# and both source objects share the same existential support {0}).
# [impl->req~predicate-key~1]
def check_bag_key_witness() -> Bool:
  Bool.and(
    eval_key_selected(2n, 1n, Examples.bool_ext(), Examples.bag_key_legs()),
    Bool.and(
      Bool.not(Predicates.set_valued_bool(2n, Examples.bag_key_span())),
      Predicates.same_support_over(2n, Examples.bag_key_span(),
        Examples.f2_0(), Examples.f2_1(), 2n, FinLib.indices(2n))))
