import Base
import ./model.bend as Model
import ./checker.bend as Checker
import ./LAWS.bend as Laws

def NotTrue(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : NotTrue(_)
  Unit{}

def absurd(-A: Type, e: Empty) -> A:
  match e:

def and_left(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) ->
    {a == True{} : Bool}:
  match a:
    case False{}:
      absurd({False{} == True{} : Bool}, false_true(e))
    case True{}:
      {==}

def and_right(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) ->
    {b == True{} : Bool}:
  match a:
    case False{}:
      absurd({b == True{} : Bool}, false_true(e))
    case True{}:
      e

def and_join(+a: Bool, +b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, eb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def local_sound(+n: Nat, +mode: Model.Mode,
    accepted: {Checker.local(n, mode) == True{} : Bool}) -> Model.Allowed(n, mode):
  match n:
    case 0n:
      match mode:
        case Model.Optional{}:
          Inl{{==}}
        case Model.Mandatory{}:
          absurd(Model.Allowed(n, mode), false_true(accepted))
    case 1n+p:
      match p:
        case 0n:
          match mode:
            case Model.Optional{}:
              Inr{{==}}
            case Model.Mandatory{}:
              {==}
        case 1n+q:
          absurd(Model.Allowed(n, mode), false_true(accepted))

def local_complete(+n: Nat, +mode: Model.Mode, valid: Model.Allowed(n, mode)) ->
    {Checker.local(n, mode) == True{} : Bool}:
  match mode:
    case Model.Optional{}:
      match valid:
        case Inl{zero}:
          %Equal.sym(Nat, n, 0n, zero) : {Checker.local(_, Model.Optional{}) == True{} : Bool}
          {==}
        case Inr{one}:
          %Equal.sym(Nat, n, 1n, one) : {Checker.local(_, Model.Optional{}) == True{} : Bool}
          {==}
    case Model.Mandatory{}:
      %Equal.sym(Nat, n, 1n, valid) : {Checker.local(_, Model.Mandatory{}) == True{} : Bool}
      {==}

# [proof->req~bend-local-multiplicity~1]
def Laws.sound(xs, mode, accepted):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+n, +rest}:
      (local_sound(n, mode, and_left(Checker.local(n, mode), Checker.check(rest, mode), accepted)),
       Laws.sound(rest, mode, and_right(Checker.local(n, mode), Checker.check(rest, mode), accepted)))

# [proof->req~bend-local-multiplicity~1]
def Laws.complete(xs, mode, valid):
  match xs:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      (here, later) = valid
      and_join(Checker.local(n, mode), Checker.check(rest, mode),
        local_complete(n, mode, here), Laws.complete(rest, mode, later))
