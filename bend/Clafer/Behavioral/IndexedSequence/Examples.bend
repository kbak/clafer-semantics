import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/List.bend as ListLib
import ./IndexedSequence.bend as IS

# Concrete witnesses and counterexamples for compile-time indexed sequences,
# balanced union, aliasing discrepancy, superScope hygiene, monomorphization
# abstract multiplicity, and temporal slice preservation (#443).

# [impl->req~behavioral-structural-compatibility~1]
def slots4() -> List<&2, IS.Mask6>:
  [ IS.mask_singleton(0n),
    IS.mask_singleton(1n),
    IS.mask_singleton(2n),
    IS.mask_singleton(3n) ]

def vals6() -> IS.Vals6:
  IS.Vals6{3n, 5n, 7n, 11n, 13n, 17n}

def shift_rel() -> IS.Rel6:
  IS.Rel6{
    IS.mask_singleton(1n),
    IS.mask_singleton(2n),
    IS.mask_singleton(3n),
    IS.mask_singleton(4n),
    IS.mask_singleton(5n),
    IS.mask_empty()}

def aliased_slots() -> List<&2, IS.Mask6>:
  [ IS.mask_singleton(0n), IS.mask_singleton(0n) ]

# 0. 2x3 shape size, row-major round-trip, and 0-sized dim collapse.
def obs_grid2x3_and_zero_dim() -> Bool:
  Bool.and(
    Bool.and(
      NatLib.nat_eq(IS.shape2_size(2n, 3n), 6n),
      NatLib.nat_eq(IS.row_major(3n, IS.Idx2{1n, 2n}), 5n)),
    Bool.and(
      IS.idx2_eq(IS.of_row_major(3n, 5n), IS.Idx2{1n, 2n}),
      Bool.and(
        NatLib.nat_eq(IS.shape2_size(2n, 0n), 0n),
        NatLib.nat_eq(IS.shape2_size(0n, 3n), 0n))))

# 1. Balanced union matches fold union, empty reversed slice collapses to empty,
#    and relational join distributes over balanced union.
def obs_balanced_union_and_rel_join() -> Bool:
  +s13: List<&2, IS.Mask6> = IS.gather_masks(slots4(), IS.for_range(1n, 3n))
  +s31: List<&2, IS.Mask6> = IS.gather_masks(slots4(), IS.for_range(3n, 1n))
  Bool.and(
    Bool.and(
      IS.mask_eq(IS.balanced_union(s13), IS.fold_union(s13)),
      IS.mask_eq(IS.balanced_union(s31), IS.mask_empty())),
    IS.mask_eq(
      IS.rel_image(shift_rel(), IS.balanced_union(s13)),
      IS.balanced_union(IS.map_rel(shift_rel(), s13))))

# 2. Pairwise-disjoint slice [0..2]: card = 3 and sum = 15 agree between
#    `balanced_union` and per-slot sums.
def obs_disjoint_card_and_sum() -> Bool:
  +s02: List<&2, IS.Mask6> = IS.gather_masks(slots4(), IS.for_range(0n, 2n))
  Bool.and(
    IS.pairwise_disjoint(s02),
    Bool.and(
      Bool.and(
        NatLib.nat_eq(IS.mask_card(IS.balanced_union(s02)), 3n),
        NatLib.nat_eq(IS.sum_cards(s02), 3n)),
      Bool.and(
        NatLib.nat_eq(IS.mask_sum(IS.balanced_union(s02), vals6()), 15n),
        NatLib.nat_eq(IS.sum_slot_sums(s02, vals6()), 15n))))

# 3. Aliasing counterexample: `[slot0, slot0]` has card 1 != 2 and sum 3 != 6.
#    Returns `False{}` because deduplicated union disagrees with per-slot sum.
def obs_aliasing_agrees() -> Bool:
  Bool.and(
    NatLib.nat_eq(IS.mask_card(IS.balanced_union(aliased_slots())), IS.sum_cards(aliased_slots())),
    NatLib.nat_eq(
      IS.mask_sum(IS.balanced_union(aliased_slots()), vals6()),
      IS.sum_slot_sums(aliased_slots(), vals6())))

# 4 & 5. Name hygiene with immediate `own_names` vs. inherited `super_names`.
# Name IDs: 0 = "x_0" (in super_names), 1 = "y" (in own_names), 2 = "x_1",
# 10 = "x__slot_0", 11 = "x__slot_1".
def disjoint_from_names(+emitted: List<&2, Nat>, +scope: List<&2, Nat>) -> Bool:
  match emitted:
    case Nil{}: True{}
    case nm <> rest:
      Bool.and(Bool.not(ListLib.mem_nat(nm, scope)), disjoint_from_names(rest, scope))

def is_hygienic(+emitted: List<&2, Nat>, +own: List<&2, Nat>, +sup: List<&2, Nat>) -> Bool:
  Bool.and(
    ListLib.nodup_nat(emitted),
    Bool.and(disjoint_from_names(emitted, own), disjoint_from_names(emitted, sup)))

# Naive `[0n, 2n]` avoids `own = [1n]` but collides with `sup = [0n]` -> False{}.
def obs_naive_super_scope_hygienic() -> Bool:
  is_hygienic([0n, 2n], [1n], [0n])

# Fresh `[10n, 11n]` avoids both `own = [1n]` and `sup = [0n]` -> True{}.
def obs_full_super_scope_hygienic() -> Bool:
  is_hygienic([10n, 11n], [1n], [0n])

# 6. Abstract-multiplicity boundary on monomorphization (`Word<8>`, `Word<16>` with `1..2`):
#    - `(2, 2)` accepted per-monomorph, rejected shared;
#    - `(2, 0)` rejected per-monomorph, accepted shared.
def in_1_2(+n: Nat) -> Bool:
  Bool.and(NatLib.is_le(1n, n), NatLib.is_le(n, 2n))

def mono_mult_valid(+c8: Nat, +c16: Nat) -> Bool:
  Bool.and(in_1_2(c8), in_1_2(c16))

def shared_mult_valid(+c8: Nat, +c16: Nat) -> Bool:
  in_1_2(Nat.add(c8, c16))

def obs_monomorph_mult_boundary() -> Bool:
  Bool.and(
    Bool.and(mono_mult_valid(2n, 2n), Bool.not(shared_mult_valid(2n, 2n))),
    Bool.and(shared_mult_valid(2n, 0n), Bool.not(mono_mult_valid(2n, 0n))))

# 7. Temporal 2-slot final slice: disjoint EverLive decomposition (`1 + 1 = 2 <= 2 * 1`)
#    and constant slice heads across steps.
def obs_temporal_slice_ever_live_and_final() -> Bool:
  +s01: List<&2, IS.Mask6> = [IS.mask_singleton(0n), IS.mask_singleton(1n)]
  +step0: IS.Mask6 = IS.balanced_union(s01)
  +step1: IS.Mask6 = IS.balanced_union(s01)
  Bool.and(
    Bool.and(IS.pairwise_disjoint(s01), NatLib.nat_eq(IS.mask_card(step0), 2n)),
    Bool.and(NatLib.is_le(IS.mask_card(step0), Nat.mul(2n, 1n)), IS.mask_eq(step0, step1)))
