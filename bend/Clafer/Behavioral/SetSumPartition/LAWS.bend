import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../../Common/List.bend as ListLib
import ./SetSumPartition.bend as SSP
import ./Examples.bend as Ex
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/SetSumPartition semantic laws (#446).

# [proof->req~behavioral-integer-aggregates~1]
law int_add_comm:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  {IntLib.int_add(a, b) == IntLib.int_add(b, a) : IntLib.Integer}

# [proof->req~behavioral-integer-aggregates~1]
law int_add_assoc:
  for +a: IntLib.Integer
  for +b: IntLib.Integer
  for +c: IntLib.Integer
  {IntLib.int_add(IntLib.int_add(a, b), c) ==
   IntLib.int_add(a, IntLib.int_add(b, c)) : IntLib.Integer}

# [proof->req~behavioral-integer-aggregates~1]
law count_head_target_eq_bool_of_distinct:
  for +tid: Nat
  for +heads: List<&2, SSP.RefHead>
  for +hdist: {SSP.distinct_targets(heads) == True{} : Bool}
  {SSP.count_head_target(tid, heads) ==
   Logic.bool_to_nat(SSP.mem_head_target(tid, heads)) : Nat}

# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-reference-atoms~1]
law set_ref_fold_sum_eq_indicator_sum:
  for +heads: List<&2, SSP.RefHead>
  for +targets: List<&2, SSP.TargetEntry>
  for +hdist: {SSP.distinct_targets(heads) == True{} : Bool}
  for +hnd: {SSP.nodup_target_ids(targets) == True{} : Bool}
  for +hall: {SSP.all_heads_in_targets(heads, targets) == True{} : Bool}
  {SSP.fold_sum_heads(heads, targets) ==
   SSP.indicator_sum_targets(targets, heads) : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law unselected_head_entry_irrelevant:
  for +tid: Nat
  for +v1: Maybe<&2, IntLib.Integer>
  for +v2: Maybe<&2, IntLib.Integer>
  for +rest: List<&2, SSP.TargetEntry>
  for +heads: List<&2, SSP.RefHead>
  for hnm: {SSP.mem_head_target(tid, heads) == False{} : Bool}
  {SSP.indicator_sum_targets(SSP.TargetEntry{tid, v1} <> rest, heads) ==
   SSP.indicator_sum_targets(SSP.TargetEntry{tid, v2} <> rest, heads) :
   Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law bag_dup_occ_ne_indicator:
  {IntLib.maybe_int_eq(
     SSP.fold_sum_heads(Ex.bag_dup_heads_bin0(), Ex.bin_targets()),
     SSP.indicator_sum_targets(Ex.bin_targets(), Ex.bag_dup_heads_bin0())) == False{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law bag_dup_occ_is_ten:
  {SSP.fold_sum_heads(Ex.bag_dup_heads_bin0(), Ex.bin_targets()) ==
   Some{IntLib.of_nat(10n)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law bag_dup_indicator_is_five:
  {SSP.indicator_sum_targets(Ex.bin_targets(), Ex.bag_dup_heads_bin0()) ==
   Some{IntLib.of_nat(5n)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
law owner_rel_roundtrip:
  for +nP: Nat
  for +nT: Nat
  for +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)
  {SSP.owner_of_rel(nP, nT, SSP.rel_of_owner(nP, nT, owners)) == owners :
   FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)}

# [proof->req~behavioral-integer-aggregates~1]
law rel_owner_roundtrip:
  for +nP: Nat
  for +nT: Nat
  for +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)
  for +hlone: {SSP.is_lone_partition(nP, nT, rel) == True{} : Bool}
  {SSP.rel_of_owner(nP, nT, SSP.owner_of_rel(nP, nT, rel)) == rel :
   FinLib.Vec(FinLib.Vec(Bool, nP), nT)}

# [proof->req~behavioral-integer-aggregates~1]
law rel_of_owner_is_lone:
  for +nP: Nat
  for +nT: Nat
  for +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)
  {SSP.is_lone_partition(nP, nT, SSP.rel_of_owner(nP, nT, owners)) == True{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law rel_of_total_owner_is_one:
  for +nP: Nat
  for +nT: Nat
  for +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)
  for hall: {SSP.all_owners_some(nP, nT, owners) == True{} : Bool}
  {SSP.is_one_partition(nP, nT, SSP.rel_of_owner(nP, nT, owners)) == True{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law owner_of_one_is_total:
  for +nP: Nat
  for +nT: Nat
  for +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)
  for +hone: {SSP.is_one_partition(nP, nT, rel) == True{} : Bool}
  {SSP.all_owners_some(nP, nT, SSP.owner_of_rel(nP, nT, rel)) == True{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law is_one_implies_is_lone:
  for +nP: Nat
  for +nT: Nat
  for +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)
  for +hone: {SSP.is_one_partition(nP, nT, rel) == True{} : Bool}
  {SSP.is_lone_partition(nP, nT, rel) == True{} : Bool}

# [proof->req~behavioral-integer-aggregates~1]
law bin_packing_partial_conservation:
  for +bins: List<&2, Nat>
  for +items: List<&2, SSP.ItemAssign>
  for +hnd: {ListLib.nodup_nat(bins) == True{} : Bool}
  for +hin: {SSP.all_owners_in(bins, items) == True{} : Bool}
  {SSP.sum_bin_loads(bins, items) == SSP.assigned_weight(items) : IntLib.Integer}

# [proof->req~behavioral-integer-aggregates~1]
law bin_packing_unused_conservation:
  for +bins: List<&2, Nat>
  for +items: List<&2, SSP.ItemAssign>
  for +hnd: {ListLib.nodup_nat(bins) == True{} : Bool}
  for +hin: {SSP.all_owners_in(bins, items) == True{} : Bool}
  {IntLib.int_add(SSP.sum_bin_loads(bins, items), SSP.unused_weight(items)) ==
   SSP.total_weight(items) : IntLib.Integer}

# [proof->req~behavioral-integer-aggregates~1]
law bin_packing_total_conservation:
  for +bins: List<&2, Nat>
  for +items: List<&2, SSP.ItemAssign>
  for +hnd: {ListLib.nodup_nat(bins) == True{} : Bool}
  for +hin: {SSP.all_owners_in(bins, items) == True{} : Bool}
  for +hall: {SSP.all_assigned(items) == True{} : Bool}
  {SSP.sum_bin_loads(bins, items) == SSP.total_weight(items) : IntLib.Integer}

# [proof->req~behavioral-integer-aggregates~1]
law bin_load_absent_parent_zero:
  for +bins: List<&2, Nat>
  for +items: List<&2, SSP.ItemAssign>
  for +b: Nat
  for +hin: {SSP.all_owners_in(bins, items) == True{} : Bool}
  for +habs: {ListLib.mem_nat(b, bins) == False{} : Bool}
  {SSP.bin_load(b, items) == IntLib.zero() : IntLib.Integer}

# [proof->req~behavioral-properties~1]
law guarded_vacuous_when_opt_absent:
  for +item_member: Bool
  {SSP.guarded_not_member(SSP.OptState{False{}, item_member}) == True{} : Bool}

# [proof->req~behavioral-properties~1]
law unguarded_false_unsat_when_item_mandatory:
  for +opt_live: Bool
  {SSP.unguarded_not_member(SSP.OptState{opt_live, True{}}) == False{} : Bool}

# Mutation-sensitive universal law: candidate `compile_ref_sum` agrees with
# occurrence-indexed `fold_sum_heads` for both `SetRef{}` and `BagRef{}`.
# [proof->req~behavioral-integer-aggregates~1]
law candidate_compile_ref_sum_sound:
  for +kind: SSP.RefKind
  for +targets: List<&2, SSP.TargetEntry>
  for +heads: List<&2, SSP.RefHead>
  for +hnd: {SSP.nodup_target_ids(targets) == True{} : Bool}
  for +hall: {SSP.all_heads_in_targets(heads, targets) == True{} : Bool}
  for +hvalid: {SSP.heads_valid_for_kind(kind, heads) == True{} : Bool}
  {Candidate.compile_ref_sum(kind, targets, heads) ==
   SSP.fold_sum_heads(heads, targets) : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-properties~1]
law candidate_opt_guard_sound:
  for +st: SSP.OptState
  {Candidate.compile_opt_guard(st) == SSP.guarded_not_member(st) : Bool}

# [utest->req~behavioral-integer-aggregates~1]
law observations:
  {Comparison.main() == [1n, 1n, 1n, 0n, 1n, 1n, 1n, 0n, 1n, 0n] : List<&2, Nat>}
