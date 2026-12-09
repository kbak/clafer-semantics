import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Figure 21a-b and accepted Q7: all four roles and all four VC arrows.
# The reverse display arrow belongs to Figure 21b, not to this predicate arity.
# [impl->req~formalcd-vc-semantics~1]
type Node is Data:
  Comp{}
  ECU{}
  Display{}
  Int{}

type Edge is Data:
  Server{}
  I1{}
  I2{}
  Version{}

def source(e: Edge) -> Node:
  match e:
    case Server{}: Display{}
    case I1{}: ECU{}
    case I2{}: Display{}
    case Version{}: Comp{}

def target(e: Edge) -> Node:
  match e:
    case Server{}: ECU{}
    case I1{}: Comp{}
    case I2{}: Comp{}
    case Version{}: Int{}

def shape() -> Graph.Shape<Node,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

# [proof->req~formalcd-vc-semantics~1]
def valid() -> Graph.ShapeValid(Node,Edge,shape()):
  (e => (source(e),{==}),e => (target(e),{==}))
