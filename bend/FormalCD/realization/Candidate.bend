import Base
import ../binding/Fixture.bend as Old
import ../vocabulary/Formula.bend as Formula

# The full formula decoder retains each isolated vertex assignment.
def center(value: Nat) -> Nat:
  value

def decode(n: Nat) -> Formula.Code<Unit,Old.Centers,Old.NoEdges,Nat,Empty>:
  Old.isolated(center(n))

# Admission is independent of formula-identity injectivity and arrow support.
# [impl->req~formalcd-metamodel-realization~1]
def candidate(+n: Nat) -> Formula.Certified<Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges()>:
  Formula.Certified{decode(n),Old.isolated_valid(center(n))}

def observe(+n: Nat) -> Nat:
  Old.center_value(candidate(n))
