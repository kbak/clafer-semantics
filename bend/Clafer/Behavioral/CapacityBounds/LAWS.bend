import Base
import ../../../Common/Nat.bend as NatLib
import ./CapacityBounds.bend as CB
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/CapacityBounds semantic laws (#432).

# [proof->req~behavioral-k-induction~1]
law static_cap_sound:
  for +x: Nat
  for +scope: Nat
  for +hi: Nat
  for hs: NatLib.Le(x, scope)
  for hh: NatLib.Le(x, hi)
  NatLib.Le(x, CB.static_cap(scope, hi))

# [proof->req~behavioral-k-induction~1]
law final_lane_ever_live_le_one:
  for +tr: List<&2, CB.LaneChoice>
  for h: {CB.is_final_lane_trace(tr) == True{} : Bool}
  NatLib.Le(CB.ever_live_lanes(tr), 1n)

# [proof->req~behavioral-k-induction~1]
law pigeonhole_add_sub_sound:
  for +others: Nat
  for +scope: Nat
  for +p_used: Nat
  for h: NatLib.Le(Nat.add(others, p_used), scope)
  NatLib.Le(p_used, CB.nat_sub(scope, others))

# [proof->req~behavioral-k-induction~1]
law pigeonhole_list_sound:
  for +others: List<&2, Nat>
  for +p_used: Nat
  for +scope: Nat
  for +low: Nat
  for +hge: {CB.all_ge(others, low) == True{} : Bool}
  for htot: NatLib.Le(Nat.add(CB.sum_nats(others), p_used), scope)
  NatLib.Le(p_used, CB.nat_sub(scope, Nat.mul(CB.list_len(others), low)))

# [proof->req~behavioral-k-induction~1]
law pigeonhole_saturated_one:
  for +k: Nat
  {CB.pigeonhole_cap(1n+k, 1n+k, 1n) == 1n : Nat}

# [proof->req~behavioral-k-induction~1]
law pigeonhole_saturated_outside_zero:
  for +k: Nat
  {CB.pigeonhole_outside_cap(1n+k, 1n+k, 1n) == 0n : Nat}

# [proof->req~behavioral-k-induction~1]
law collapse_preserves_has_wait:
  for +c: CB.ChildSlot
  {CB.has_wait(CB.collapse_slot(c)) == CB.has_wait(c) : Bool}

# [proof->req~behavioral-k-induction~1]
law collapse_preserves_step_count:
  for +st: CB.Step2
  {CB.step_wait_count(CB.collapse_step(st)) == CB.step_wait_count(st) : Nat}

# [proof->req~behavioral-k-induction~1]
law collapse_single_slot_p0:
  for +tr: List<&2, CB.Step2>
  NatLib.Le(CB.ever_live_p0(CB.collapse_trace(tr)), 1n)

# [proof->req~behavioral-k-induction~1]
law collapse_single_slot_p1:
  for +tr: List<&2, CB.Step2>
  NatLib.Le(CB.ever_live_p1(CB.collapse_trace(tr)), 1n)

# [proof->req~behavioral-k-induction~1]
law collapse_ever_live_le_two:
  for +tr: List<&2, CB.Step2>
  NatLib.Le(CB.ever_live_total(CB.collapse_trace(tr)), 2n)

# [proof->req~behavioral-k-induction~1]
law collapse_ever_live_shrinks:
  for +tr: List<&2, CB.Step2>
  NatLib.Le(CB.ever_live_total(CB.collapse_trace(tr)), CB.ever_live_total(tr))

# Universal Boundary A law: no single-slot trace can satisfy `births_two_waits_p0`.
# [proof->req~behavioral-k-induction~1]
law single_slot_blocks_two_waits:
  for +tr: List<&2, CB.Step2>
  for h: NatLib.Le(CB.ever_live_p0(tr), 1n)
  {CB.births_two_waits_p0(tr) == False{} : Bool}

# Mutation-sensitive universal law: candidate `collapse_slot` agrees with the
# canonical leaf collapse on every `ChildSlot`.
# [proof->req~behavioral-k-induction~1]
law candidate_collapse_slot_sound:
  for +c: CB.ChildSlot
  {Candidate.collapse_slot(c) == CB.collapse_slot(c) : CB.ChildSlot}

# Universal corollary: candidate `collapse_trace` enforces `ever_live_p0 <= 1`
# on every trace.
# [proof->req~behavioral-k-induction~1]
law candidate_collapse_single_slot:
  for +tr: List<&2, CB.Step2>
  NatLib.Le(CB.ever_live_p0(Candidate.collapse_trace(tr)), 1n)

# Boundary B law: when K = 2 > 1 = S, canonical traces must still pass the
# global scope check, rejecting `over_scope_trace`.
# [proof->req~behavioral-k-induction~1]
law drop_scope_when_k_gt_s_rejected:
  {Candidate.check_over_scope_k_gt_s() == False{} : Bool}

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 1n, 1n, 1n, 1n, 1n, 0n, 0n] : List<&2, Nat>}
