import Base
import ../PROOF.bend as Logic
import ./model.bend as Model
import ./eval.bend as Eval
import ./checker.bend as Checker
import ./LAWS.bend as Laws

def equal_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      equal_refl(p)

def equal_sound(+a: Nat, +b: Nat, accepted: {Nat.is_eq(a, b) == True{} : Bool}) ->
    {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Logic.absurd({a == b : Nat}, Logic.false_true(accepted))
    case 1n+p 0n:
      Logic.absurd({a == b : Nat}, Logic.false_true(accepted))
    case 1n+p 1n+q:
      %Equal.sym(Nat, p, q, equal_sound(p, q, accepted)) : {1n+_ == 1n+q : Nat}
      {==}

def equal_complete(+a: Nat, +b: Nat, same: {a == b : Nat}) ->
    {Nat.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(Nat, a, b, same) : {Nat.is_eq(_, b) == True{} : Bool}
  equal_refl(b)

def matches_sound(+target: Nat, +rhs: Model.Observation,
    accepted: {Checker.matches(target, rhs) == True{} : Bool}) -> Model.Matches(target, rhs):
  match rhs:
    case Model.Undefined{}:
      Logic.false_true(accepted)
    case Model.EmptyValue{}:
      Logic.false_true(accepted)
    case Model.Scalar{n}:
      equal_sound(n, target, accepted)

def matches_complete(+target: Nat, +rhs: Model.Observation, valid: Model.Matches(target, rhs)) ->
    {Checker.matches(target, rhs) == True{} : Bool}:
  match rhs:
    case Model.Undefined{}:
      Logic.absurd({False{} == True{} : Bool}, valid)
    case Model.EmptyValue{}:
      Logic.absurd({False{} == True{} : Bool}, valid)
    case Model.Scalar{n}:
      equal_complete(n, target, valid)

def guarded_sound(+present: Bool, +target: Nat, +rhs: Model.Observation,
    accepted: {Checker.guarded(present, target, rhs) == True{} : Bool}) ->
    Model.Guarded(present, target, rhs):
  match present:
    case False{}:
      Unit{}
    case True{}:
      matches_sound(target, rhs, accepted)

def guarded_complete(+present: Bool, +target: Nat, +rhs: Model.Observation,
    valid: Model.Guarded(present, target, rhs)) ->
    {Checker.guarded(present, target, rhs) == True{} : Bool}:
  match present:
    case False{}:
      {==}
    case True{}:
      matches_complete(target, rhs, valid)

# [proof->req~behavioral-structural-compatibility~1]
def Laws.sound(expr, present, target, accepted):
  guarded_sound(present, target, Eval.eval(expr), accepted)

# [proof->req~behavioral-structural-compatibility~1]
def Laws.complete(expr, present, target, valid):
  guarded_complete(present, target, Eval.eval(expr), valid)
