import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/List.bend as ListLib
import ./IndexedSequence.bend as IS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.row_major_roundtrip(w, r, c, hlt):
  IS.row_major_roundtrip(w, r, c, hlt)

def Laws.of_row_major_roundtrip(wp, k):
  IS.of_row_major_roundtrip(wp, k)

def Laws.zero_dim_size_l(w):
  IS.zero_dim_size_l(w)

def Laws.zero_dim_size_r(h):
  IS.zero_dim_size_r(h)

def Laws.balanced_union_nil():
  IS.balanced_union_nil()

def Laws.balanced_union_eq_fold_union(xs):
  IS.balanced_union_eq_fold_union(xs)

def Laws.rel_image_balanced_union(r, xs):
  IS.rel_image_balanced_union(r, xs)

def Laws.for_range_empty_of_gt(lo, hi, h):
  IS.for_range_empty_of_gt(lo, hi, h)

def Laws.for_range_mem_sound(lo, hi, i, h):
  IS.for_range_mem_sound(lo, hi, i, h)

def Laws.for_range_mem_complete(lo, hi, i, hlo, hhi):
  IS.for_range_mem_complete(lo, hi, i, hlo, hhi)

def Laws.for_range_hi_in_range(lo, hi, hle):
  IS.for_range_hi_in_range(lo, hi, hle)

def Laws.mask_card_union_disjoint(a, b, h):
  IS.mask_card_union_disjoint(a, b, h)

def Laws.mask_sum_union_disjoint(a, b, vs, h):
  IS.mask_sum_union_disjoint(a, b, vs, h)

def Laws.balanced_union_card_disjoint(xs, h):
  IS.balanced_union_card_disjoint(xs, h)

def Laws.balanced_union_sum_disjoint(xs, vs, h):
  IS.balanced_union_sum_disjoint(xs, vs, h)

def Laws.aliasing_slot_discrepancy():
  {==}

def candidate_branch_of_len(+ok: Bool, +lo: Nat, +hi: Nat, +len: Nat,
    h: {len == 1n+IS.nat_sub(hi, lo) : Nat}) ->
    {Candidate.candidate_for_range_len_branch(ok, lo, len) == IS.for_range_branch(ok, lo, hi) : List<&2, Nat>}:
  match ok:
    case False{}: {==}
    case True{}:
      Equal.cong(Nat, List<&2, Nat>, n => IS.for_range_go(n, lo),
        len, 1n+IS.nat_sub(hi, lo), h)

def Laws.candidate_for_range_inclusive(lo, hi):
  candidate_branch_of_len(NatLib.is_le(lo, hi), lo, hi, Candidate.for_range_len(lo, hi), {==})

def Laws.candidate_for_range_contains_hi(lo, hi, hle):
  %Equal.sym(List<&2, Nat>, Candidate.candidate_for_range(lo, hi), IS.for_range(lo, hi),
    Laws.candidate_for_range_inclusive(lo, hi)) :
    {ListLib.mem_nat(hi, _) == True{} : Bool}
  IS.for_range_hi_in_range(lo, hi, hle)

def Laws.zero_dim_no_request(dims, tbl, key, h0):
  IS.zero_dim_no_request(dims, tbl, key, h0)

def Laws.bidirectional_hygiene_preserves_sub(emitted, own, sup, sub, nm, existing_decl, emitted_decl, hhyg, hsub):
  IS.bidirectional_hygiene_preserves_sub(emitted, own, sup, sub, nm, existing_decl, emitted_decl, hhyg, hsub)

def Laws.empty_slice_gt_fold_neutral(slots, lo, hi, vs, h):
  IS.empty_slice_gt_fold_neutral(slots, lo, hi, vs, h)

def Laws.empty_slice_nil_fold_neutral(lo, hi, vs):
  IS.empty_slice_nil_fold_neutral(lo, hi, vs)

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
