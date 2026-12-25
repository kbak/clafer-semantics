import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/List.bend as ListLib
import ./IndexedSequence.bend as IS
import ./Examples.bend as Ex

# Candidate inclusive slice and `for`-loop range expander (#443).
# Single-site mutation target: changing `1n+IS.nat_sub(hi, lo)` to
# `IS.nat_sub(hi, lo)` turns inclusive `lo..hi` into exclusive `[lo, hi)`,
# dropping the upper endpoint `hi`, breaking `Laws.candidate_for_range_inclusive`
# and flipping the candidate slice/for-range observation (obs 8).

# [impl->req~behavioral-structural-compatibility~1]
def for_range_len(+lo: Nat, +hi: Nat) -> Nat:
  1n+IS.nat_sub(hi, lo)

def candidate_for_range_len_branch(+ok: Bool, +lo: Nat, +len: Nat) -> List<&2, Nat>:
  match ok:
    case False{}: Nil{}
    case True{}: IS.for_range_go(len, lo)

# [impl->req~behavioral-structural-compatibility~1]
def candidate_for_range(+lo: Nat, +hi: Nat) -> List<&2, Nat>:
  candidate_for_range_len_branch(NatLib.is_le(lo, hi), lo, for_range_len(lo, hi))

def candidate_slice_masks(+slots: List<&2, IS.Mask6>, +lo: Nat, +hi: Nat) -> List<&2, IS.Mask6>:
  IS.gather_masks(slots, candidate_for_range(lo, hi))

def list_nat_eq(+a: List<&2, Nat>, +b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Nil{} _ <> _: False{}
    case _ <> _ Nil{}: False{}
    case ha <> ta hb <> tb: Bool.and(NatLib.nat_eq(ha, hb), list_nat_eq(ta, tb))

def obs_candidate_for_range_and_slice() -> Bool:
  +sl: List<&2, IS.Mask6> = candidate_slice_masks(Ex.slots4(), 0n, 2n)
  Bool.and(
    Bool.and(
      list_nat_eq(candidate_for_range(1n, 3n), [1n, 2n, 3n]),
      list_nat_eq(candidate_for_range(3n, 1n), Nil{})),
    Bool.and(
      NatLib.nat_eq(IS.mask_card(IS.balanced_union(sl)), 3n),
      NatLib.nat_eq(IS.mask_sum(IS.balanced_union(sl), Ex.vals6()), 15n)))
