import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers
import ./Rewrite.bend as Rewrite
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the #434 let-rewrite gate.
# Single-site mutation toggle: when True{}, rewriting `all v : integer | x = v => body(v)`
# to `let v = x in body(v)` checks universal strict definedness of `body(v)` across the
# domain (rejecting `body(v) = (10 / v > 0)` at `x = {5}` because `v = 0` divides by zero).
# When mutated to False{}, the candidate blindly rewrites to `let`, flipping the strict
# satisfaction verdict from False{} to True{}.
# [impl->req~behavioral-reference-atoms~1]
def check_universal_definedness() -> Bool:
  True{}

def dispatch_div_zero_eval(+strict_mode: Bool) -> Bool:
  match strict_mode:
    case True{}:
      Rewrite.res_satisfies(True{},
        Rewrite.eval_quant_list(Rewrite.EqRel{}, 7n, Examples.int_tags(),
          Examples.mask_5(), Examples.body_div_ten(), Examples.int_domain()))
    case False{}:
      Rewrite.res_satisfies(True{},
        Rewrite.eval_let_bare(7n, Examples.int_tags(),
          Examples.mask_5(), Examples.body_div_ten()))

# Evaluates `all v : integer | (x = v => 10 / v > 0)` at `x = {5}`:
# returns False{} under strict D3 semantics, and flips to True{} under the
# unsound blind-let-rewrite mutant.
# [impl->req~behavioral-reference-atoms~1]
def check_div_zero_quant() -> Bool:
  dispatch_div_zero_eval(check_universal_definedness())
