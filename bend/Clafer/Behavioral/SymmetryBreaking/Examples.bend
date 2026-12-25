import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ./SymmetryBreaking.bend as SB

# Concrete witnesses for Mechanism 1, Mechanism 2, and Soundness Boundaries 1–3 (#444).

# Mechanism 1: weighted blocks `[4, 2]` fitting `pool = 6`, plus canonical `H = 1` `[1, 1]`.
# [impl->req~behavioral-identities~1]
def weighted_lens() -> List<&2, Nat>:
  [ 4n, 2n ]

def singleton_lens() -> List<&2, Nat>:
  [ 1n, 1n ]

def obs_mech1_slices() -> Bool:
  Bool.and(
    Bool.and(
      NatLib.is_le(SB.sum_nats(weighted_lens()), 6n),
      NatLib.is_le(SB.slice_end(weighted_lens(), 0n), SB.slice_offset(weighted_lens(), 1n))),
    Bool.and(
      NatLib.nat_eq(SB.slice_len(singleton_lens(), 0n), 1n),
      NatLib.nat_eq(SB.slice_len(singleton_lens(), 1n), 1n)))

# Mechanism 2 (1-parent): reappearance witness (`prev` at t=0,3; `curr` at t=2,3) vs out-of-order.
def reappearing_1p_ok() -> List<&2, SB.PairBool>:
  [ SB.PairBool{True{}, False{}},
    SB.PairBool{False{}, False{}},
    SB.PairBool{False{}, True{}},
    SB.PairBool{True{}, True{}} ]

def out_of_order_1p_bad() -> List<&2, SB.PairBool>:
  [ SB.PairBool{False{}, True{}},
    SB.PairBool{False{}, False{}},
    SB.PairBool{True{}, True{}} ]

# Mechanism 2 (multi-parent): 2-parent (`Par0 < Par1`), 3-sibling trace with:
# - simultaneous birth at t=0 (`child 0` under `Par1`, `child 1` under `Par0` — unsorted!),
# - death at t=1/t=2, delayed birth of `child 2` under `Par0` at t=2,
# - reappearance of `child 0` at t=3.
# [impl->req~behavioral-identities~1]
def sib_unsorted_trace() -> SB.Trace3:
  SB.Trace3{
    SB.TriplePar{SB.Par1{}, SB.Par0{}, SB.Par0{}},
    [ SB.Step3{True{}, True{}, False{}},
      SB.Step3{True{}, False{}, False{}},
      SB.Step3{False{}, False{}, True{}},
      SB.Step3{True{}, False{}, True{}} ]}

def sib_sorted_trace() -> SB.Trace3:
  SB.sort3_trace(sib_unsorted_trace())

# Pair `(1, 2)` of `sib_sorted_trace`: `prev` born at t=0 (under `Par1`), reappears at t=3;
# `curr` born at t=2 (under `Par0`, so `par_lt(Par1, Par0) = False`!).
def delayed_smaller_par_pair() -> List<&2, SB.PairBool>:
  SB.proj12(SB.trace3_steps(sib_sorted_trace()))

# Never-alive shared-parent trace: `child 1` and `child 2` both never alive under `Par0`.
def sib_never_alive_trace() -> SB.Trace3:
  SB.Trace3{
    SB.TriplePar{SB.Par0{}, SB.Par0{}, SB.Par0{}},
    [ SB.Step3{True{}, False{}, False{}},
      SB.Step3{True{}, False{}, False{}} ]}

# Boundary 1 (non-equivariant): `slot 1` alive at t=0 while `slot 0` absent.
def non_equiv_pair() -> List<&2, SB.PairBool>:
  [ SB.PairBool{False{}, True{}} ]

# Boundary 3 (`card.high = 2` strict `<`): two children born simultaneously at t=0 under `Par0`.
def simultaneous_same_par_pair() -> List<&2, SB.PairBool>:
  [ SB.PairBool{True{}, True{}} ]

def obs_reappearing_1p() -> Bool:
  SB.releases_1p(reappearing_1p_ok())

def obs_out_of_order_1p() -> Bool:
  SB.releases_1p(out_of_order_1p_bad())

def obs_unsorted_mp() -> Bool:
  SB.multi_parent_ordered3(sib_unsorted_trace())

def obs_uncond_delayed_smaller_par() -> Bool:
  SB.releases_mp_uncond(delayed_smaller_par_pair(), SB.par_lt(SB.Par1{}, SB.Par0{}))

def obs_never_alive_mp() -> Bool:
  SB.multi_parent_ordered3(sib_never_alive_trace())

def obs_boundary1_non_equiv_under_releases() -> Bool:
  Bool.and(SB.slot1_only_at_0(non_equiv_pair()), SB.releases_1p(non_equiv_pair()))

def obs_boundary2_single_breakers_sat() -> Bool:
  Bool.and(
    Bool.and(
      SB.cyc_model_sat(False{}, True{}, True{}, False{}),
      SB.break_id2(False{}, True{})),
    Bool.and(
      SB.cyc_model_sat(True{}, False{}, False{}, True{}),
      SB.break_id2(False{}, True{})))

def obs_boundary2_cyclic_double_break() -> Bool:
  Bool.and(
    SB.cyc_model_sat(False{}, True{}, False{}, True{}),
    Bool.and(SB.break_id2(False{}, True{}), SB.break_id2(False{}, True{})))

def obs_boundary3_card_high2_strict_lt() -> Bool:
  SB.releases_mp(simultaneous_same_par_pair(), SB.par_lt(SB.Par0{}, SB.Par0{}))
