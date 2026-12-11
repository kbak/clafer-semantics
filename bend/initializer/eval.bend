import Base
import ./model.bend as Model

def divide_values(a: Nat, b: Nat) -> Model.Observation:
  match b:
    case 0n:
      Model.Undefined{}
    case 1n+p:
      Model.Scalar{Nat.div(a, 1n+p)}

# Defined empty collections coerce to zero; undefined operands propagate.
# [impl->req~behavioral-integer-coercion~1]
def divide(a: Model.Observation, b: Model.Observation) -> Model.Observation:
  match a b:
    case Model.Undefined{} _:
      Model.Undefined{}
    case Model.EmptyValue{} Model.Undefined{}:
      Model.Undefined{}
    case Model.EmptyValue{} Model.EmptyValue{}:
      Model.Undefined{}
    case Model.EmptyValue{} Model.Scalar{n}:
      divide_values(0n, n)
    case Model.Scalar{x} Model.Undefined{}:
      Model.Undefined{}
    case Model.Scalar{x} Model.EmptyValue{}:
      Model.Undefined{}
    case Model.Scalar{x} Model.Scalar{y}:
      divide_values(x, y)

# [impl->req~behavioral-integer-arithmetic~1]
# Pure expression denotation, shared by the proposition and decision procedure.
def eval(expr: Model.Expr) -> Model.Observation:
  match expr:
    case Model.EmptyExpr{}:
      Model.EmptyValue{}
    case Model.Literal{n}:
      Model.Scalar{n}
    case Model.Divide{left, right}:
      a b = eval(left) eval(right)
      divide(a, b)
