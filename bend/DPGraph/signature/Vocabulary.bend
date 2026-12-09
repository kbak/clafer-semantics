import Base

# SoSyM Table 3/A.1: range payloads are syntax, including empty intervals.
# [impl->req~predicate-arities~1]
type Upper is Data:
  Finite{+bound: Nat}
  Unbounded{}

type Range is Data:
  Range{+lower: Nat, +upper: Upper}

# Symbols carry no implicit set-valuedness or positivity condition.
# [impl->req~predicate-arities~1]
type Symbol is Data:
  Inverse{}
  Commutation{}
  KeyFamily{+arity: Nat}
  Cover{+arity: Nat}
  Disjoint{+arity: Nat}
  SetValued{}
  Total{}
  SingleValued{}
  Inclusion{}
  TargetMultiplicity{+range: Range}
  SourceMultiplicity{+range: Range}
