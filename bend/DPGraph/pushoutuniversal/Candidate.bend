import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph

# A concrete mediator on an infinite graph. Zero is incident with the loop;
# positive vertices are isolated, but still belong to every factorization law.
def vertex(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+n:
      3n+n

# [impl->req~dpgraph-pushout-universal~1]
def code() -> Graph.Code<Nat,Unit,Nat,Unit>:
  Graph.Code{Fn.Code{vertex},Fn.identity(Unit)}

def shape() -> Graph.Shape<Nat,Unit>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 0n}}

def valid() -> Graph.Valid(Nat,Unit,Nat,Unit,shape(),shape(),code()):
  (x => (vertex(x),{==}),e => (e,({==},({==},{==}))))
