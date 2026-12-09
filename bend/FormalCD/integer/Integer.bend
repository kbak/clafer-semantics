import Base

# Canonical signed naturals: Negative(n) denotes -(n+1), so zero is unique.
# SoSyM §6.1/Figure 21 and the adopted Appendix 4 integer bridge.
# [impl->req~formalcd-integer-realization~1]
type Integer is Data:
  Nonnegative{value: Nat}
  Negative{predecessor: Nat}

def sign(n: Integer) -> Bool:
  match n:
    case Nonnegative{value}: False{}
    case Negative{predecessor}: True{}

def magnitude(n: Integer) -> Nat:
  match n:
    case Nonnegative{value}: value
    case Negative{predecessor}: Nat.add(predecessor,1n)
