import Base
import ./Graph.bend as Graph

def complete(-x: Nat, -y: Nat) -> Type:
  Nat

def vertex_shift(collapse: Bool, shift: Nat, n: Nat) -> Nat:
  match collapse:
    case False{}: Nat.add(n,shift)
    case True{}: 0n

# [impl->req~bend-graph-foundation~1]
# Named concrete map operation: preserve each parallel occurrence's label.
def edge_shift(shift: Nat, label: Nat) -> Nat:
  Nat.add(label,shift)

def mapping(collapse: Bool, vshift: Nat, eshift: Nat) -> Graph.GraphMap<Nat,complete,Nat,complete>:
  Graph.MkMap{n => vertex_shift(collapse,vshift,n), x => y => e => edge_shift(eshift,e)}

def model() -> Graph.GraphMap<Nat,complete,Nat,complete>:
  Graph.MkMap{n => Nat.mul(n,2n), x => y => e => Nat.add(e,5n)}
