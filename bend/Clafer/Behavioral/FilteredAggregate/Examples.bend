import Base
import ../../../Common/Int.bend as IntLib
import ./FilteredAggregate.bend as FA

# Concrete VM-packing and D3 boundary witnesses matching
# `Clafer/Behavioral/FilteredAggregateExamples.lean` (#441).

# Three VMs: vm0 (host 0, ram 4), vm1 (host 0, ram 8), vm2 (host 1, ram absent).
# [impl->req~behavioral-integer-aggregates~1]
def vm_packing_partial() -> List<&2, FA.VMRecord>:
  [ FA.VMRecord{0n, Some{IntLib.of_nat(4n)}},
    FA.VMRecord{0n, Some{IntLib.of_nat(8n)}},
    FA.VMRecord{1n, None{}} ]

# Same three VMs with total RAM allocations (4, 8, 16).
# [impl->req~behavioral-integer-aggregates~1]
def vm_packing_total() -> List<&2, FA.VMRecord>:
  [ FA.VMRecord{0n, Some{IntLib.of_nat(4n)}},
    FA.VMRecord{0n, Some{IntLib.of_nat(8n)}},
    FA.VMRecord{1n, Some{IntLib.of_nat(16n)}} ]

# Filter-undefined witness: all values are defined `0`, yet entry 2 has `pred = None{}`.
# [impl->req~behavioral-integer-aggregates~1]
def entries_filter_missing() -> List<&2, FA.Entry>:
  [ FA.Entry{Some{True{}}, Some{IntLib.of_nat(0n)}},
    FA.Entry{Some{True{}}, Some{IntLib.of_nat(0n)}},
    FA.Entry{None{}, Some{IntLib.of_nat(0n)}} ]

# Bag-reference head fiber under server 0 where two heads point to vm0 (ram 4)
# and one head points to vm1 (ram 8), double-counting vm0 (sum 16 != 12).
# [impl->req~behavioral-integer-aggregates~1]
def bag_hosted_s0_rams() -> List<&2, Maybe<&2, IntLib.Integer>>:
  [ Some{IntLib.of_nat(4n)},
    Some{IntLib.of_nat(4n)},
    Some{IntLib.of_nat(8n)} ]

def obs_filtered_partial_s0_sum() -> Bool:
  IntLib.maybe_int_eq(
    FA.eval_filtered(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 0n)),
    Some{IntLib.of_nat(12n)})

def obs_filtered_partial_s0_prod() -> Bool:
  IntLib.maybe_int_eq(
    FA.eval_filtered(FA.FProd{}, FA.entries_for_server(vm_packing_partial(), 0n)),
    Some{IntLib.of_nat(32n)})

def obs_strict_ite_partial_s0_sum() -> Bool:
  IntLib.maybe_int_eq(
    FA.eval_strict_ite_fold(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 0n)),
    Some{IntLib.of_nat(12n)})

def obs_strict_ite_total_s0_agrees() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(
      FA.eval_strict_ite_fold(FA.FSum{}, FA.entries_for_server(vm_packing_total(), 0n)),
      Some{IntLib.of_nat(12n)}),
    IntLib.maybe_int_eq(
      FA.eval_strict_ite_fold(FA.FProd{}, FA.entries_for_server(vm_packing_total(), 0n)),
      Some{IntLib.of_nat(32n)}))

def obs_filtered_partial_s1_defined() -> Bool:
  FA.is_some_int(
    FA.eval_filtered(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 1n)))

def obs_filtered_empty_s2_identities() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(
      FA.eval_filtered(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 2n)),
      Some{IntLib.of_nat(0n)}),
    IntLib.maybe_int_eq(
      FA.eval_filtered(FA.FProd{}, FA.entries_for_server(vm_packing_partial(), 2n)),
      Some{IntLib.of_nat(1n)}))

def obs_filter_missing_zero_defined() -> Bool:
  FA.is_some_int(FA.eval_filtered(FA.FSum{}, entries_filter_missing()))

def obs_inverse_setref_agrees() -> Bool:
  Bool.and(
    IntLib.maybe_int_eq(
      FA.eval_filtered(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 0n)),
      FA.eval_fold(FA.FSum{}, FA.inverse_hosted_rams(vm_packing_partial(), 0n))),
    IntLib.maybe_int_eq(
      FA.eval_fold(FA.FSum{}, FA.inverse_hosted_rams(vm_packing_partial(), 0n)),
      Some{IntLib.of_nat(12n)}))

def obs_bag_ref_matches_filtered() -> Bool:
  IntLib.maybe_int_eq(
    FA.eval_fold(FA.FSum{}, bag_hosted_s0_rams()),
    FA.eval_filtered(FA.FSum{}, FA.entries_for_server(vm_packing_partial(), 0n)))
