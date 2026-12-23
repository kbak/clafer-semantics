import Base
import ./GuardedSafety.bend as GS
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the #433 guarded-safety gate.
# Single-site mutation toggle: when True{}, `! (X p)` uses signed T2 parent-lifetime
# cancellation (`GS.eval_os_sat`). When mutated to False{}, it falls back to buggy
# classical negation `¬ (X p)` (`GS.eval_neg_next_classical`), flipping the verdict on
# parent death from True{} to False{}.
# [impl->req~behavioral-k-induction~1]
def preserve_t2_signed_next() -> Bool:
  True{}

def dispatch_neg_next_parent_dead(+t2_signed: Bool) -> Bool:
  match t2_signed:
    case True{}:
      GS.eval_os_sat(Examples.form_neg_next_p(), True{}, Nil{},
        Examples.st_parent_alive(), Examples.st_parent_dead())
    case False{}:
      GS.eval_neg_next_classical(GS.SLPAtom{}, Nil{},
        Examples.st_parent_alive(), Examples.st_parent_dead())

# Evaluates `!(X p)` across parent death: returns True{} under signed T2 semantics,
# and flips to False{} under the classical-negation mutant.
# [impl->req~behavioral-k-induction~1]
def check_neg_next_parent_dead() -> Bool:
  dispatch_neg_next_parent_dead(preserve_t2_signed_next())
