import Base
import ../../../Common/Fin.bend as FinLib
import ./Lifetime.bend as Lifetime
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-06 behavioral traces gate.
# Single-site mutation toggle: when False{}, parent-bounded `always` evaluation
# switches from stopping at the parent's end/gap (`Lifetime.life_always`) to
# naive global implication across reappearance (`Lifetime.global_imp_always`).
# [impl->req~behavioral-formula-denotation~1]
def stop_at_parent_gap() -> Bool:
  True{}

def dispatch_always(mode: Bool, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  match mode:
    case True{}: Lifetime.life_always(last, loop, P, a, t)
    case False{}: Lifetime.global_imp_always(last, loop, P, a, t)

# [impl->req~behavioral-formula-denotation~1]
def eval_always(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +t: Nat) -> Bool:
  dispatch_always(stop_at_parent_gap(), last, loop, P, a, t)

# Evaluates the canonical parent-gap witness:
#   P = [True, True, False, True], a = [True, True, True, False], t = 0.
# Returns True{} when stopping at parent gap t=2; returns False{} under the
# global-implication mutant because P(3) = True{} and a(3) = False{}.
# [impl->req~behavioral-formula-denotation~1]
def eval_always_across_gap() -> Bool:
  eval_always(3n, FinLib.ZeroIndex{}, Examples.gap_parent_sig(), Examples.gap_prop_sig(), 0n)
