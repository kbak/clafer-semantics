import Base
import ../../../Common/Nat.bend as NatLib
import ./CapacityBounds.bend as CB

# Concrete ADS-5 multi-vehicle and 2-parent soundness-boundary trace examples (#432).

# Theorem 1 trace witnesses: a `final` lane trace stays constant across steps
# (`ever_live_lanes <= 1 = static_cap(5, 1)`), whereas a non-final trace can
# switch from `Lane0` to `Lane1` (`ever_live_lanes = 2`).
# [impl->req~behavioral-k-induction~1]
def ads5_final_lane_trace() -> List<&2, CB.LaneChoice>:
  [ CB.Lane0{}, CB.Lane0{}, CB.Lane0{} ]

def ads5_non_final_lane_trace() -> List<&2, CB.LaneChoice>:
  [ CB.Lane0{}, CB.Lane1{} ]

# Theorem 2 saturated 5-vehicle trace (`scope = 5`, `M = 5`, `l = 1`):
# every vehicle starts with 1 phase at `t = 0` and stays within global scope 5.
# [impl->req~behavioral-k-induction~1]
def ads5_saturated_phase_trace() -> List<&2, CB.Step5>:
  [ CB.Step5{CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}},
    CB.Step5{CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}},
    CB.Step5{CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}} ]

# Theorem 2 slack 5-vehicle trace (`scope = 7`, `M = 5`, `l = 1`):
# vehicles 1..4 each hold 1 phase while vehicle 0 cycles across 3 distinct phases,
# hitting the tight pigeonhole capacity `7 - 4 * 1 = 3`.
# [impl->req~behavioral-k-induction~1]
def ads5_slack_phase_trace() -> List<&2, CB.Step5>:
  [ CB.Step5{CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}},
    CB.Step5{CB.Ph1{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}},
    CB.Step5{CB.Ph2{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}, CB.Ph0{}} ]

# Soundness Boundary A trace (identity observability): parent 0 births `Wait0` at
# t=0, moves to `Act` at t=1, and births fresh `Wait1` at t=2, consuming both global
# slots while parent 1 stays in `Act`. Distinguishable from the 1-slot quotient
# ONLY by an identity-observing formula (`births_two_waits_p0`).
# [impl->req~behavioral-k-induction~1]
def two_wait_trace() -> List<&2, CB.Step2>:
  [ CB.Step2{CB.Wait0{}, CB.Act{}},
    CB.Step2{CB.Act{}, CB.Act{}},
    CB.Step2{CB.Wait1{}, CB.Act{}} ]

# Soundness Boundary B trace (`K = 2 > 1 = S`):
# parent 0 activates canonical `Wait0` at t=0 and parent 1 activates canonical
# `Wait0` at t=1. Satisfies `SingleSlotCap` (`<= 1` per parent) yet consumes
# `ever_live_total = 2 > 1 = scope(waiting)`.
# [impl->req~behavioral-k-induction~1]
def over_scope_trace() -> List<&2, CB.Step2>:
  [ CB.Step2{CB.Wait0{}, CB.Act{}},
    CB.Step2{CB.Act{}, CB.Wait0{}} ]

def obs_static_final_lane_ads5() -> Bool:
  Bool.and(
    Bool.and(
      CB.is_final_lane_trace(ads5_final_lane_trace()),
      NatLib.is_le(CB.ever_live_lanes(ads5_final_lane_trace()), CB.static_cap(5n, 1n))),
    Bool.and(
      Bool.not(CB.is_final_lane_trace(ads5_non_final_lane_trace())),
      NatLib.nat_eq(CB.ever_live_lanes(ads5_non_final_lane_trace()), 2n)))

def obs_pigeonhole_saturated_ads5() -> Bool:
  Bool.and(
    Bool.and(
      CB.all_ge(CB.phase_counts5(ads5_saturated_phase_trace()), 1n),
      NatLib.is_le(CB.sum_nats(CB.phase_counts5(ads5_saturated_phase_trace())), 5n)),
    Bool.and(
      CB.all_le(CB.phase_counts5(ads5_saturated_phase_trace()), CB.pigeonhole_cap(5n, 5n, 1n)),
      NatLib.nat_eq(CB.pigeonhole_outside_cap(5n, 5n, 1n), 0n)))

def obs_pigeonhole_slack_ads5() -> Bool:
  Bool.and(
    Bool.and(
      CB.all_ge(CB.phase_counts5(ads5_slack_phase_trace()), 1n),
      NatLib.is_le(CB.sum_nats(CB.phase_counts5(ads5_slack_phase_trace())), 7n)),
    Bool.and(
      CB.all_le(CB.phase_counts5(ads5_slack_phase_trace()), CB.pigeonhole_cap(7n, 5n, 1n)),
      NatLib.nat_eq(CB.ever_live_phase(CB.proj_v0(ads5_slack_phase_trace())), 3n)))

def obs_two_wait_trace_witness() -> Bool:
  Bool.and(
    NatLib.is_le(CB.ever_live_total(two_wait_trace()), 2n),
    Bool.and(
      CB.births_two_waits_p0(two_wait_trace()),
      NatLib.nat_eq(CB.ever_live_p1(two_wait_trace()), 0n)))
