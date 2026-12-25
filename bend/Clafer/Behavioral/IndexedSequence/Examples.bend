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

# Naive `[0n, 2n]` avoids `own = [1n]` but collides with `sup = [0n]` -> False{}.
def obs_naive_super_scope_hygienic() -> Bool:
  IS.is_hygienic([0n, 2n], [1n], [0n])

# Fresh `[10n, 11n]` avoids both `own = [1n]` and `sup = [0n]` -> True{}.
def obs_full_super_scope_hygienic() -> Bool:
  IS.is_hygienic([10n, 11n], [1n], [0n])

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

# 9. Zero-dim gated monomorphization request (`[0n]` and `[2n, 0n]` emit no monomorph)
#    vs. eager unreferenced `Word_0 1..2` with 0 subtypes rejecting 0 count.
def obs_zero_dim_gated_and_eager_unsat() -> Bool:
  +t_zero1: List<&2, Nat> = IS.mono_request_if_nonempty([0n], Nil{}, 42n)
  +t_zero2: List<&2, Nat> = IS.mono_request_if_nonempty([2n, 0n], Nil{}, 42n)
  +t_pos: List<&2, Nat> = IS.mono_request_if_nonempty([2n, 3n], Nil{}, 42n)
  Bool.and(
    Bool.and(
      NatLib.nat_eq(List.length(&2, Nat, t_zero1), 0n),
      NatLib.nat_eq(List.length(&2, Nat, t_zero2), 0n)),
    Bool.and(
      NatLib.nat_eq(List.length(&2, Nat, t_pos), 1n),
      Bool.not(in_1_2(0n))))

# 10 & 11. Bidirectional inheritance hygiene under reverse-order monomorphization:
# `Base` has `own = [1n]` ("b"), `sup = [0n]` ("r"), `sub = [20n]` ("Inner_2" already in Sub).
# Naive `[20n]` passes one-way `is_hygienic` on Base yet fails bidirectional hygiene -> False{}.
def obs_reverse_order_naive_bidirectional() -> Bool:
  IS.is_bidirectional_hygienic([20n], [1n], [0n], [20n])

# Bidirectional-hygienic `[21n]` avoids `own`, `sup`, AND `sub` and preserves `Sub.Inner_2` -> True{}.
def obs_reverse_order_full_bidirectional() -> Bool:
  Bool.and(
    Bool.and(
      IS.is_hygienic([20n], [1n], [0n]),
      Bool.not(IS.is_bidirectional_hygienic([20n], [1n], [0n], [20n]))),
    Bool.and(
      IS.is_bidirectional_hygienic([21n], [1n], [0n], [20n]),
      NatLib.nat_eq(IS.resolve_extended([21n], 20n, 100n, 200n), 100n)))

# 12. Scoped type keys (`C1.Local` != `C2.Local`) and canonicalized constant-index
#     keys (`n[1+1]` == `n[2]`, deduplicating in `mono_request`).
def obs_scoped_and_canonical_arg_keys() -> Bool:
  +k_c1: IS.CanonicalArgKey = IS.CType{1n, 100n}
  +k_c2: IS.CanonicalArgKey = IS.CType{2n, 100n}
  +idx_add: Nat = IS.eval_idx_expr(IS.EAdd{IS.ELit{1n}, IS.ELit{1n}})
  +idx_lit: Nat = IS.eval_idx_expr(IS.ELit{2n})
  +k_add: IS.CanonicalArgKey = IS.CIndexed{7n, idx_add}
  +k_lit: IS.CanonicalArgKey = IS.CIndexed{7n, idx_lit}
  +t1: List<&2, Nat> = IS.mono_request(Nil{}, idx_add)
  +t2: List<&2, Nat> = IS.mono_request(t1, idx_lit)
  Bool.and(
    Bool.and(
      Bool.not(IS.canonical_arg_eq(k_c1, k_c2)),
      IS.canonical_arg_eq(k_add, k_lit)),
    NatLib.nat_eq(List.length(&2, Nat, t2), 1n))

# 13. Empty-slice neutral aggregate (`sum = 0`, `prod = 1`) and empty `.dref`
#     for both reversed range `3..1` (`hi < lo`) and zero-length array `Nil{}`.
def obs_empty_slice_neutral_and_dref() -> Bool:
  +m_gt: IS.Mask6 = IS.balanced_union(IS.gather_masks(slots4(), IS.for_range(3n, 1n)))
  +m_nil: IS.Mask6 = IS.balanced_union(IS.gather_masks(Nil{}, IS.for_range(0n, 2n)))
  Bool.and(
    Bool.and(
      Bool.and(
        NatLib.nat_eq(IS.mask_sum(m_gt, vals6()), 0n),
        NatLib.nat_eq(IS.mask_prod(m_gt, vals6()), 1n)),
      IS.mask_eq(IS.rel_image(shift_rel(), m_gt), IS.mask_empty())),
    Bool.and(
      Bool.and(
        NatLib.nat_eq(IS.mask_sum(m_nil, vals6()), 0n),
        NatLib.nat_eq(IS.mask_prod(m_nil, vals6()), 1n)),
      IS.mask_eq(IS.rel_image(shift_rel(), m_nil), IS.mask_empty())))
