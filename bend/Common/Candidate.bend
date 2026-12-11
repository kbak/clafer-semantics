import Base
import ./Nat.bend as NatLib

# Pure executable candidate module (zero proofs) for the V2-01 foundation gate.
# Single-site mutation toggle: when False{}, upper bounds are ignored so
# selected_in_range accepts counts above Finite{hi}.
# [impl->req~clafer-finite-checker~1]
def check_upper_bounds() -> Bool:
  True{}

# [impl->req~clafer-finite-checker~1]
def selected_in_range(+r: NatLib.Range, +k: Nat) -> Bool:
  Bool.pick(Bool, check_upper_bounds(),
    NatLib.in_range_bool(r, k),
    NatLib.is_le(NatLib.range_lo(r), k))
