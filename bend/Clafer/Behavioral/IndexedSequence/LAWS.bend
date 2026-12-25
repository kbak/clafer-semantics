import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/List.bend as ListLib
import ./IndexedSequence.bend as IS
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/IndexedSequence semantic laws (#443).

# [proof->req~behavioral-structural-compatibility~1]
law row_major_roundtrip:
  for +w: Nat
  for +r: Nat
  for +c: Nat
  for hlt: NatLib.Lt(c, w)
  {IS.of_row_major(w, IS.row_major(w, IS.Idx2{r, c})) == IS.Idx2{r, c} : IS.Idx2}

# [proof->req~behavioral-structural-compatibility~1]
law of_row_major_roundtrip:
  for +wp: Nat
  for +k: Nat
  {IS.row_major(1n+wp, IS.of_row_major(1n+wp, k)) == k : Nat}

# [proof->req~behavioral-structural-compatibility~1]
law zero_dim_size_l:
  for +w: Nat
  {IS.shape2_size(0n, w) == 0n : Nat}

# [proof->req~behavioral-structural-compatibility~1]
law zero_dim_size_r:
  for +h: Nat
  {IS.shape2_size(h, 0n) == 0n : Nat}

# [proof->req~behavioral-structural-compatibility~1]
law balanced_union_nil:
  {IS.balanced_union(Nil{}) == IS.mask_empty() : IS.Mask6}

# [proof->req~behavioral-structural-compatibility~1]
law balanced_union_eq_fold_union:
  for +xs: List<&2, IS.Mask6>
  {IS.balanced_union(xs) == IS.fold_union(xs) : IS.Mask6}

# [proof->req~behavioral-structural-compatibility~1]
law rel_image_balanced_union:
  for +r: IS.Rel6
  for +xs: List<&2, IS.Mask6>
  {IS.rel_image(r, IS.balanced_union(xs)) == IS.balanced_union(IS.map_rel(r, xs)) : IS.Mask6}

# [proof->req~behavioral-structural-compatibility~1]
law for_range_empty_of_gt:
  for +lo: Nat
  for +hi: Nat
  for h: NatLib.Lt(hi, lo)
  {IS.for_range(lo, hi) == Nil{} : List<&2, Nat>}

# [proof->req~behavioral-structural-compatibility~1]
law for_range_mem_sound:
  for +lo: Nat
  for +hi: Nat
  for +i: Nat
  for h: {ListLib.mem_nat(i, IS.for_range(lo, hi)) == True{} : Bool}
  Logic.And(NatLib.Le(lo, i), NatLib.Le(i, hi))

# [proof->req~behavioral-structural-compatibility~1]
law for_range_mem_complete:
  for +lo: Nat
  for +hi: Nat
  for +i: Nat
  for +hlo: NatLib.Le(lo, i)
  for +hhi: NatLib.Le(i, hi)
  {ListLib.mem_nat(i, IS.for_range(lo, hi)) == True{} : Bool}

# [proof->req~behavioral-structural-compatibility~1]
law for_range_hi_in_range:
  for +lo: Nat
  for +hi: Nat
  for +hle: NatLib.Le(lo, hi)
  {ListLib.mem_nat(hi, IS.for_range(lo, hi)) == True{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law mask_card_union_disjoint:
  for +a: IS.Mask6
  for +b: IS.Mask6
  for +h: {IS.mask_disjoint(a, b) == True{} : Bool}
  {IS.mask_card(IS.mask_union(a, b)) == Nat.add(IS.mask_card(a), IS.mask_card(b)) : Nat}

# [proof->req~behavioral-integer-aggregates~1]
law mask_sum_union_disjoint:
  for +a: IS.Mask6
  for +b: IS.Mask6
  for +vs: IS.Vals6
  for +h: {IS.mask_disjoint(a, b) == True{} : Bool}
  {IS.mask_sum(IS.mask_union(a, b), vs) == Nat.add(IS.mask_sum(a, vs), IS.mask_sum(b, vs)) : Nat}

# [proof->req~behavioral-integer-aggregates~1]
law balanced_union_card_disjoint:
  for +xs: List<&2, IS.Mask6>
  for +h: {IS.pairwise_disjoint(xs) == True{} : Bool}
  {IS.mask_card(IS.balanced_union(xs)) == IS.sum_cards(xs) : Nat}

# [proof->req~behavioral-integer-aggregates~1]
law balanced_union_sum_disjoint:
  for +xs: List<&2, IS.Mask6>
  for +vs: IS.Vals6
  for +h: {IS.pairwise_disjoint(xs) == True{} : Bool}
  {IS.mask_sum(IS.balanced_union(xs), vs) == IS.sum_slot_sums(xs, vs) : Nat}

# Overlapping-slot collision counterexample: deduplicated union disagrees with per-slot sum.
# [proof->req~behavioral-integer-aggregates~1]
law aliasing_slot_discrepancy:
  {Ex.obs_aliasing_agrees() == False{} : Bool}

# Mutation-sensitive universal law: candidate inclusive range agrees with canonical `IS.for_range`.
# [proof->req~behavioral-structural-compatibility~1]
law candidate_for_range_inclusive:
  for +lo: Nat
  for +hi: Nat
  {Candidate.candidate_for_range(lo, hi) == IS.for_range(lo, hi) : List<&2, Nat>}

# Universal corollary: candidate inclusive range always includes its upper endpoint `hi` when `lo <= hi`.
# [proof->req~behavioral-structural-compatibility~1]
law candidate_for_range_contains_hi:
  for +lo: Nat
  for +hi: Nat
  for +hle: NatLib.Le(lo, hi)
  {ListLib.mem_nat(hi, Candidate.candidate_for_range(lo, hi)) == True{} : Bool}

# Zero-length array non-instantiation: any 0-sized dimension leaves `MonoTable` unchanged.
# [proof->req~behavioral-structural-compatibility~1]
law zero_dim_no_request:
  for +dims: List<&2, Nat>
  for +tbl: List<&2, Nat>
  for +key: Nat
  for h0: {IS.shape_has_zero(dims) == True{} : Bool}
  {IS.mono_request_if_nonempty(dims, tbl, key) == tbl : List<&2, Nat>}

# Bidirectional inheritance hygiene: avoiding `own ∪ sup ∪ sub` preserves every `sub` name.
# [proof->req~behavioral-structural-compatibility~1]
law bidirectional_hygiene_preserves_sub:
  for +emitted: List<&2, Nat>
  for +own: List<&2, Nat>
  for +sup: List<&2, Nat>
  for +sub: List<&2, Nat>
  for +nm: Nat
  for +existing_decl: Nat
  for +emitted_decl: Nat
  for +hhyg: {IS.is_bidirectional_hygienic(emitted, own, sup, sub) == True{} : Bool}
  for +hsub: {ListLib.mem_nat(nm, sub) == True{} : Bool}
  {IS.resolve_extended(emitted, nm, existing_decl, emitted_decl) == existing_decl : Nat}

# Empty-slice neutral folds: reversed range (`hi < lo`) and empty array (`Nil{}`)
# yield neutral sum `0` and product `1`.
# [proof->req~behavioral-integer-aggregates~1]
law empty_slice_gt_fold_neutral:
  for +slots: List<&2, IS.Mask6>
  for +lo: Nat
  for +hi: Nat
  for +vs: IS.Vals6
  for h: NatLib.Lt(hi, lo)
  Logic.And(
    {IS.mask_sum(IS.balanced_union(IS.gather_masks(slots, IS.for_range(lo, hi))), vs) == 0n : Nat},
    {IS.mask_prod(IS.balanced_union(IS.gather_masks(slots, IS.for_range(lo, hi))), vs) == 1n : Nat})

# [proof->req~behavioral-integer-aggregates~1]
law empty_slice_nil_fold_neutral:
  for +lo: Nat
  for +hi: Nat
  for +vs: IS.Vals6
  Logic.And(
    {IS.mask_sum(IS.balanced_union(IS.gather_masks(Nil{}, IS.for_range(lo, hi))), vs) == 0n : Nat},
    {IS.mask_prod(IS.balanced_union(IS.gather_masks(Nil{}, IS.for_range(lo, hi))), vs) == 1n : Nat})

# [utest->req~behavioral-structural-compatibility~1]
law observations:
  {Comparison.main() == [1n, 1n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 1n] : List<&2, Nat>}
