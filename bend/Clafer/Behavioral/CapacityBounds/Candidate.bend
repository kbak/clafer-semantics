import Base
import ../../../Common/Nat.bend as NatLib
import ./CapacityBounds.bend as CB
import ./Examples.bend as Ex

# Candidate single-leaf collapse pass and canonical scope-check pass (#432).
# Single-site mutation target: breaking `collapse_slot` so `Wait1{}` is left
# uncollapsed (`Wait1{}` instead of canonical `Wait0{}`) breaks the universal
# `candidate_collapse_slot_sound` law and flips both single-slot (obs 4) and
# identity-observability (obs 7) observations.

# [impl->req~behavioral-k-induction~1]
def collapse_slot(c: CB.ChildSlot) -> CB.ChildSlot:
  match c:
    case CB.Wait0{}: CB.Wait0{}
    case CB.Wait1{}: CB.Wait0{}
    case CB.Act{}: CB.Act{}

def collapse_step(st: CB.Step2) -> CB.Step2:
  match st:
    case CB.Step2{c0, c1}: CB.Step2{collapse_slot(c0), collapse_slot(c1)}

# [impl->req~behavioral-k-induction~1]
def collapse_trace(tr: List<&2, CB.Step2>) -> List<&2, CB.Step2>:
  match tr:
    case Nil{}: Nil{}
    case st <> rest: collapse_step(st) <> collapse_trace(rest)

def within_canonical_branch(k_le_s: Bool, +tr: List<&2, CB.Step2>, +s_scope: Nat) -> Bool:
  match k_le_s:
    case True{}: True{}
    case False{}: NatLib.is_le(CB.ever_live_total(tr), s_scope)

# Global T1 scope check for canonical 1-slot traces: redundant when `K <= S`,
# enforced via `ever_live_total(tr) <= s_scope` whenever `K > S`.
# [impl->req~behavioral-k-induction~1]
def within_canonical_scope(+tr: List<&2, CB.Step2>, +k_parents: Nat, +s_scope: Nat) -> Bool:
  within_canonical_branch(NatLib.is_le(k_parents, s_scope), tr, s_scope)

def obs_collapse_single_slot_and_counts() -> Bool:
  Bool.and(
    Bool.and(
      NatLib.is_le(CB.ever_live_p0(collapse_trace(Ex.two_wait_trace())), 1n),
      NatLib.is_le(CB.ever_live_p1(collapse_trace(Ex.two_wait_trace())), 1n)),
    CB.trace_wait_counts_eq(collapse_trace(Ex.two_wait_trace()), Ex.two_wait_trace()))

def check_collapse_within_k_le_s() -> Bool:
  Bool.and(
    within_canonical_scope(collapse_trace(Ex.two_wait_trace()), 2n, 2n),
    NatLib.is_le(CB.ever_live_total(collapse_trace(Ex.two_wait_trace())), 2n))

def check_over_scope_k_gt_s() -> Bool:
  within_canonical_scope(Ex.over_scope_trace(), 2n, 1n)

def obs_collapsed_births_two_waits() -> Bool:
  CB.births_two_waits_p0(collapse_trace(Ex.two_wait_trace()))
