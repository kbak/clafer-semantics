import Base
import ../../../Common/Int.bend as IntLib
import ./SetSumPartition.bend as SSP
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.int_add_comm(a, b):
  SSP.int_add_comm(a, b)

def Laws.int_add_assoc(a, b, c):
  SSP.int_add_assoc(a, b, c)

def Laws.count_head_target_eq_bool_of_distinct(tid, heads, hdist):
  SSP.count_head_target_eq_bool_of_distinct(tid, heads, hdist)

def Laws.set_ref_fold_sum_eq_indicator_sum(heads, targets, hdist, hnd, hall):
  SSP.set_ref_fold_sum_eq_indicator_sum(heads, targets, hdist, hnd, hall)

def Laws.unselected_head_entry_irrelevant(tid, v1, v2, rest, heads, hnm):
  SSP.unselected_head_entry_irrelevant(tid, v1, v2, rest, heads, hnm)

def Laws.bag_dup_occ_ne_indicator():
  {==}

def Laws.bag_dup_occ_is_ten():
  {==}

def Laws.bag_dup_indicator_is_five():
  {==}

def Laws.owner_rel_roundtrip(nP, nT, owners):
  SSP.owner_rel_roundtrip(nP, nT, owners)

def Laws.rel_owner_roundtrip(nP, nT, rel, hlone):
  SSP.rel_owner_roundtrip(nP, nT, rel, hlone)

def Laws.rel_of_owner_is_lone(nP, nT, owners):
  SSP.rel_of_owner_is_lone(nP, nT, owners)

def Laws.rel_of_total_owner_is_one(nP, nT, owners, hall):
  SSP.rel_of_total_owner_is_one(nP, nT, owners, hall)

def Laws.owner_of_one_is_total(nP, nT, rel, hone):
  SSP.owner_of_one_is_total(nP, nT, rel, hone)

def Laws.is_one_implies_is_lone(nP, nT, rel, hone):
  SSP.is_one_implies_is_lone(nP, nT, rel, hone)

def Laws.bin_packing_partial_conservation(bins, items, hnd, hin):
  SSP.bin_packing_partial_conservation(bins, items, hnd, hin)

def Laws.bin_packing_unused_conservation(bins, items, hnd, hin):
  SSP.bin_packing_unused_conservation(bins, items, hnd, hin)

def Laws.bin_packing_total_conservation(bins, items, hnd, hin, hall):
  SSP.bin_packing_total_conservation(bins, items, hnd, hin, hall)

def Laws.bin_load_absent_parent_zero(bins, items, b, hin, habs):
  SSP.bin_load_absent_parent_zero(bins, items, b, hin, habs)

def Laws.guarded_vacuous_when_opt_absent(item_member):
  SSP.guarded_vacuous_when_opt_absent(item_member)

def Laws.unguarded_false_unsat_when_item_mandatory(opt_live):
  SSP.unguarded_false_unsat_when_item_mandatory(opt_live)

def Laws.candidate_compile_ref_sum_sound(kind, targets, heads, hnd, hall, hvalid):
  match kind:
    case SSP.SetRef{}:
      Equal.sym(Maybe<&2, IntLib.Integer>,
        SSP.fold_sum_heads(heads, targets),
        SSP.indicator_sum_targets(targets, heads),
        SSP.set_ref_fold_sum_eq_indicator_sum(heads, targets, hvalid, hnd, hall))
    case SSP.BagRef{}: {==}

def Laws.candidate_opt_guard_sound(st):
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
