import Base
import ./model.bend as Model
import ./eval.bend as Eval
import ./checker.bend as Checker

law sound:
  for +expr: Model.Expr
  for +present: Bool
  for +target: Nat
  for accepted: {Checker.check(expr, present, target) == True{} : Bool}
  Model.Guarded(present, target, Eval.eval(expr))

law complete:
  for +expr: Model.Expr
  for +present: Bool
  for +target: Nat
  for valid: Model.Guarded(present, target, Eval.eval(expr))
  {Checker.check(expr, present, target) == True{} : Bool}
