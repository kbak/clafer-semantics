import Base
import ./model.bend as Model
import ./eval.bend as Eval

def matches(target: Nat, rhs: Model.Observation) -> Bool:
  match rhs:
    case Model.Undefined{}:
      False{}
    case Model.EmptyValue{}:
      False{}
    case Model.Scalar{value}:
      Nat.is_eq(value, target)

# [impl->req~behavioral-structural-compatibility~1]
def guarded(present: Bool, target: Nat, rhs: Model.Observation) -> Bool:
  match present:
    case False{}:
      True{}
    case True{}:
      matches(target, rhs)

def check(expr: Model.Expr, present: Bool, target: Nat) -> Bool:
  guarded(present, target, Eval.eval(expr))
