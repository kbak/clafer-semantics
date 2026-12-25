import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../../Common/List.bend as ListLib
import ./SetSumPartition.bend as SSP

# Concrete witnesses mirroring `Clafer/Behavioral/SetSumPartitionExamples.lean` (#446).

# Targets: item0 = 3, item1 = 5, item2 = 7.
# [impl->req~behavioral-integer-aggregates~1]
def bin_targets() -> List<&2, SSP.TargetEntry>:
  [ SSP.TargetEntry{0n, Some{IntLib.of_nat(3n)}},
    SSP.TargetEntry{1n, Some{IntLib.of_nat(5n)}},
    SSP.TargetEntry{2n, Some{IntLib.of_nat(7n)}} ]

# Partial attribute table where unselected item2 is `None{}`.
def bin_targets_unselected_none() -> List<&2, SSP.TargetEntry>:
  [ SSP.TargetEntry{0n, Some{IntLib.of_nat(3n)}},
    SSP.TargetEntry{1n, Some{IntLib.of_nat(5n)}},
    SSP.TargetEntry{2n, None{}} ]

# Set-reference heads for bin0: h0 -> item0 (3), h1 -> item1 (5).
def set_ref_heads_bin0() -> List<&2, SSP.RefHead>:
  [ SSP.RefHead{0n, 0n}, SSP.RefHead{1n, 1n} ]

# Bag-reference duplicate heads for bin0: h0 -> item1 (5), h1 -> item1 (5).
def bag_dup_heads_bin0() -> List<&2, SSP.RefHead>:
  [ SSP.RefHead{0n, 1n}, SSP.RefHead{1n, 1n} ]

# Total (`one`) functional partition: item0 -> bin0 (3), item1 -> bin0 (5), item2 -> bin1 (7).
def total_owners_vec() -> FinLib.Vec(Maybe<&2, FinLib.At(2n)>, 3n):
  FinLib.Cell{Some{FinLib.ZeroIndex{}},
  FinLib.Cell{Some{FinLib.ZeroIndex{}},
  FinLib.Cell{Some{FinLib.NextIndex{FinLib.ZeroIndex{}}}, FinLib.VNil{}}}}

def total_items_assign() -> List<&2, SSP.ItemAssign>:
  [ SSP.ItemAssign{Some{0n}, IntLib.of_nat(3n)},
    SSP.ItemAssign{Some{0n}, IntLib.of_nat(5n)},
    SSP.ItemAssign{Some{1n}, IntLib.of_nat(7n)} ]

# Partial (`lone`) functional partition: item0 -> bin0 (3), item1 -> bin1 (5), item2 -> Unused (7).
def partial_owners_vec() -> FinLib.Vec(Maybe<&2, FinLib.At(2n)>, 3n):
  FinLib.Cell{Some{FinLib.ZeroIndex{}},
  FinLib.Cell{Some{FinLib.NextIndex{FinLib.ZeroIndex{}}},
  FinLib.Cell{None{}, FinLib.VNil{}}}}

def partial_items_assign() -> List<&2, SSP.ItemAssign>:
  [ SSP.ItemAssign{Some{0n}, IntLib.of_nat(3n)},
    SSP.ItemAssign{Some{1n}, IntLib.of_nat(5n)},
    SSP.ItemAssign{None{}, IntLib.of_nat(7n)} ]

# Shared-item non-partition: item1 belongs to BOTH bin0 and bin1.
def shared_item_rel() -> FinLib.Vec(FinLib.Vec(Bool, 2n), 3n):
  FinLib.Cell{FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.VNil{}}},
  FinLib.Cell{FinLib.Cell{True{}, FinLib.Cell{True{}, FinLib.VNil{}}},
  FinLib.Cell{FinLib.Cell{False{}, FinLib.Cell{True{}, FinLib.VNil{}}}, FinLib.VNil{}}}}

def bin_ids() -> List<&2, Nat>:
  [ 0n, 1n ]

# Optional-parent absent state with mandatory Item present.
def opt_absent_state() -> SSP.OptState:
  SSP.OptState{False{}, True{}}

# --- Observation predicates ---

def obs_set_ref_indicator_agrees() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(SSP.fold_sum_heads(set_ref_heads_bin0(), bin_targets()),
      Some{IntLib.of_nat(8n)}),
    IntLib.maybe_int_eq(SSP.indicator_sum_targets(bin_targets(), set_ref_heads_bin0()),
      Some{IntLib.of_nat(8n)}))

def obs_unselected_none_preserves_sum() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(SSP.fold_sum_heads(set_ref_heads_bin0(), bin_targets_unselected_none()),
      Some{IntLib.of_nat(8n)}),
    IntLib.maybe_int_eq(SSP.indicator_sum_targets(bin_targets_unselected_none(), set_ref_heads_bin0()),
      Some{IntLib.of_nat(8n)}))

def obs_bag_unweighted_indicator_agrees() -> Bool:
  IntLib.maybe_int_eq(
    SSP.indicator_sum_targets(bin_targets(), bag_dup_heads_bin0()),
    SSP.fold_sum_heads(bag_dup_heads_bin0(), bin_targets()))

def obs_bag_mult_weighted_agrees() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(SSP.mult_sum_targets(bin_targets(), bag_dup_heads_bin0()),
      Some{IntLib.of_nat(10n)}),
    IntLib.maybe_int_eq(SSP.fold_sum_heads(bag_dup_heads_bin0(), bin_targets()),
      Some{IntLib.of_nat(10n)}))

def obs_one_partition_conservation() -> Bool:
  Bool.and(
    Bool.and(
      SSP.is_one_partition(2n, 3n, SSP.rel_of_owner(2n, 3n, total_owners_vec())),
      IntLib.int_eq(SSP.unused_weight(total_items_assign()), IntLib.zero())),
    Bool.and(
      IntLib.int_eq(SSP.sum_bin_loads(bin_ids(), total_items_assign()), IntLib.of_nat(15n)),
      IntLib.int_eq(SSP.sum_bin_loads(bin_ids(), total_items_assign()),
        SSP.total_weight(total_items_assign()))))

def obs_lone_partition_conservation() -> Bool:
  Bool.and(
    Bool.and(
      SSP.is_lone_partition(2n, 3n, SSP.rel_of_owner(2n, 3n, partial_owners_vec())),
      Bool.not(SSP.is_one_partition(2n, 3n, SSP.rel_of_owner(2n, 3n, partial_owners_vec())))),
    Bool.and(
      IntLib.int_eq(SSP.sum_bin_loads(bin_ids(), partial_items_assign()), IntLib.of_nat(8n)),
      IntLib.int_eq(
        IntLib.int_add(SSP.sum_bin_loads(bin_ids(), partial_items_assign()),
          SSP.unused_weight(partial_items_assign())),
        SSP.total_weight(partial_items_assign()))))

def obs_shared_item_is_lone() -> Bool:
  SSP.is_lone_partition(2n, 3n, shared_item_rel())

def obs_opt_absent_unguarded_sat() -> Bool:
  SSP.unguarded_not_member(opt_absent_state())
