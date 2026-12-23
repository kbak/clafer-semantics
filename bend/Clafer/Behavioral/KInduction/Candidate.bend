import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./TransitionSystem.bend as TS
import ./Examples.bend as Ex

# Single-site mutation target for captured-`next` registered 1-step edge latches
# (`capturedNext_registered_prevents_bogus_lasso` vs `capturedNext_unregistered_admits_bogus_loop`).
# Flipping `register_inner_edge_latch` to `False{}` drops the inner edge latch
# from loop-closure equality, admitting the bogus 1-state loop
# `((0, True), False) -> ((0, False), False)`.

# [impl->req~behavioral-k-induction~1]
def register_inner_edge_latch() -> Bool:
  True{}

def latch_close_eq(+reg: Bool, +s0: TS.NestedLatchState, +s1: TS.NestedLatchState) -> Bool:
  match reg:
    case True{}:
      TS.nested_latch_obs_eq(s0, s1)
    case False{}:
      match s0 s1:
        case TS.NestedLatchState{x0, _, o0} TS.NestedLatchState{x1, _, o1}:
          Bool.and(IntLib.int_eq(x0, x1), Logic.bool_eq(o0, o1))

def check_bogus_nested_loop_accepted() -> Bool:
  +s0: TS.NestedLatchState = Ex.bogus_nested_s0()
  +s1: TS.NestedLatchState = Ex.bogus_nested_s1()
  Bool.and(
    TS.nested_latch_step(s0, s1),
    latch_close_eq(register_inner_edge_latch(), s0, s1))
