import Base
import ../../Common/Fin.bend as FinLib
import ./MCS.bend as MCS
import ./Groups.bend as Groups
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-04 Clafer/Core gate.
# Single-site mutation toggle: when False{}, effective group checking switches
# from D6 set-union deduplication across own and inherited child heads
# (Groups.group_holds_bool) to naive per-declaration summation
# (Groups.group_holds_sum_bool), double-counting overlapping child objects.
# [impl->req~clafer-compile-groups~1]
def union_group_children() -> Bool:
  True{}

def dispatch_group(mode: Bool, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: Groups.RelConfig<n, nu>, +p: FinLib.At(n)) -> Bool:
  match mode:
    case True{}: Groups.group_holds_bool(n, nu, core, cfg, p)
    case False{}: Groups.group_holds_sum_bool(n, nu, core, cfg, p)

# [impl->req~clafer-compile-groups~1]
def check_group(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: Groups.RelConfig<n, nu>, +p: FinLib.At(n)) -> Bool:
  dispatch_group(union_group_children(), n, nu, core, cfg, p)

# Evaluates the canonical GroupOverlapExamples.overlap witness:
# True{} under D6 set-union counting (u3 counted once -> 1 in 1..1),
# False{} under naive per-declaration summation (u3 double-counted -> 2 not in 1..1).
# [impl->req~clafer-compile-groups~1]
def check_overlap_group() -> Bool:
  check_group(7n, 4n, Examples.group_core(), Examples.group_overlap_cfg(), Examples.f7_1())
