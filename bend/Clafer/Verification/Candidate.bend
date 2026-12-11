import Base
import ../Core/MCS.bend as MCS
import ./Semantics.bend as Semantics
import ./Finite.bend as Finite
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-05 Clafer/Verification gate.
# Single-site mutation toggle: when False{}, finite structural checking switches
# from counting distinct reference-head occurrences (Finite.check_candidate_bool)
# to collapsing duplicate dereferenced targets (Finite.collapse_mutant_bool).
# [impl->req~clafer-finite-checker~1]
def count_reference_heads() -> Bool:
  True{}

def dispatch_check(mode: Bool, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  match mode:
    case True{}: Finite.check_candidate_bool(n, nu, core, cand)
    case False{}: Finite.collapse_mutant_bool(n, nu, core, cand)

# [impl->req~clafer-finite-checker~1]
def check_candidate(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  dispatch_check(count_reference_heads(), n, nu, core, cand)

# Evaluates the canonical optional_rejects_two / collapse_mutant_killed witness:
# False{} when counting reference heads (2 heads not in 0..1),
# True{} under the target-collapsing mutant (1 distinct target in 0..1).
# [impl->req~clafer-checker-witnesses~1]
def check_bag_optional() -> Bool:
  check_candidate(3n, 4n, Examples.refs_bag_optional(), Examples.cand_bag())
