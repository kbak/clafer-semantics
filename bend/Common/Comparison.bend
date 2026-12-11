import Base
import ./Logic.bend as Logic
import ./Nat.bend as NatLib
import ./Int.bend as IntLib
import ./Fin.bend as FinLib
import ./List.bend as ListLib
import ./Candidate.bend as Candidate

# Executable 14-element observation vector matching tests/bend_common_comparison.lean.
# Expected: [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0]
# Mutated:  [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~behavioral-integer-arithmetic~1]
def main() -> List<&2, Nat>:
  [Logic.bool_to_nat(NatLib.in_range_bool(NatLib.Range{1n, NatLib.Finite{2n}}, 2n)),
   Logic.bool_to_nat(NatLib.in_range_bool(NatLib.Range{0n, NatLib.Unbounded{}}, 5n)),
   Logic.bool_to_nat(NatLib.in_range_bool(NatLib.Range{2n, NatLib.Finite{3n}}, 1n)),
   Logic.bool_to_nat(IntLib.int_eq(IntLib.int_add(IntLib.from_neg(3n), IntLib.of_nat(5n)), IntLib.of_nat(2n))),
   Logic.bool_to_nat(IntLib.int_le_bool(IntLib.of_nat(2n), IntLib.from_neg(1n))),
   Logic.bool_to_nat(IntLib.int_eq(IntLib.int_mul(IntLib.from_neg(3n), IntLib.of_nat(4n)), IntLib.from_neg(12n))),
   Logic.bool_to_nat(IntLib.maybe_int_eq(IntLib.int_tdiv(IntLib.from_neg(7n), IntLib.of_nat(2n)), Some{IntLib.from_neg(3n)})),
   Logic.bool_to_nat(IntLib.maybe_int_eq(IntLib.int_tdiv(IntLib.of_nat(6n), IntLib.zero()), Some{IntLib.zero()})),
   Logic.bool_to_nat(IntLib.maybe_int_eq(IntLib.int_tmod(IntLib.from_neg(7n), IntLib.of_nat(2n)), Some{IntLib.from_neg(1n)})),
   Logic.bool_to_nat(IntLib.int_eq(IntLib.int_add(IntLib.int_mul(IntLib.of_nat(2n), IntLib.from_neg(3n)), IntLib.from_neg(1n)), IntLib.from_neg(7n))),
   Logic.bool_to_nat(NatLib.nat_eq(FinLib.count_true(4n, FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.Cell{True{}, FinLib.Cell{True{}, FinLib.VNil{}}}}}), 3n)),
   Logic.bool_to_nat(ListLib.nodup_nat([10n, 20n, 30n])),
   Logic.bool_to_nat(Bool.and(ListLib.str_eq("root", "root"), Bool.not(ListLib.str_eq("root", "clafer")))),
   Logic.bool_to_nat(Candidate.selected_in_range(NatLib.Range{0n, NatLib.Finite{1n}}, 2n))]
