import Base

# A finite canonical forest: each list position is a parent identity and its
# natural number denotes that parent's children, identified by positions < n.
# Ownership and distinct identities are built in; multiplicity is not.
# SoSyM sections 5.3-5.4 and 6.2.3/Figure 23, restricted to basic containment.
type Mode is Data:
  Optional{}
  Mandatory{}

# [impl->req~clafer-structural-satisfaction~1]
# Independent cardinality meaning, without an executable Boolean test.
def Allowed(n: Nat, mode: Mode) -> Type:
  match mode:
    case Optional{}:
      {n == 0n : Nat} | {n == 1n : Nat}
    case Mandatory{}:
      {n == 1n : Nat}

# A proof for every parent, including those with no children.
def Every(xs: List<&2, Nat>, +mode: Mode) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{n, rest}:
      Allowed(n, mode) & Every(rest, mode)
