import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw

# A finite observation adapter, not a restriction on the abstract predicates.
def pick(+zero: Bool, +one: Bool, index: Bool) -> Bool:
  match index:
    case False{}:
      zero
    case True{}:
      one

def endpoints(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool) -> Raw.Code<Bool,Bool,Bool>:
  Raw.Code{Fn.Code{pick(s0,s1)},Fn.Code{pick(t0,t1)}}

def keys(+k0: Bool, +k1: Bool) -> Fn.Code<Bool,Bool>:
  Fn.Code{pick(k0,k1)}

def equal(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}:
      True{}
    case False{} True{}:
      False{}
    case True{} False{}:
      False{}
    case True{} True{}:
      True{}

def equal_sound(+a: Bool, +b: Bool, accepted: {equal(a,b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      Logic.absurd({a == b : Bool},Logic.false_true(accepted))
    case True{} False{}:
      Logic.absurd({a == b : Bool},Logic.false_true(accepted))
    case True{} True{}:
      {==}

def equal_refl(+a: Bool) -> {equal(a,a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def equal_complete(+a: Bool, +b: Bool, eq: {a == b : Bool}) -> {equal(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,b,eq) : {equal(_,b) == True{} : Bool}
  equal_refl(b)

def PairLaw(-s0: Bool, -s1: Bool, -k0: Bool, -k1: Bool) -> Type:
  {s0 == s1 : Bool} -> {k0 == k1 : Bool}

def condition(s0: Bool, s1: Bool, k0: Bool, k1: Bool) -> Bool:
  match s0 s1:
    case False{} False{}:
      equal(k0,k1)
    case False{} True{}:
      True{}
    case True{} False{}:
      True{}
    case True{} True{}:
      equal(k0,k1)

def sound(+s0: Bool, +s1: Bool, +k0: Bool, +k1: Bool,
          accepted: {condition(s0,s1,k0,k1) == True{} : Bool}) -> PairLaw(s0,s1,k0,k1):
  match s0 s1:
    case False{} False{}:
      eq => equal_sound(k0,k1,accepted)
    case False{} True{}:
      eq => Logic.absurd({k0 == k1 : Bool},Logic.false_true(eq))
    case True{} False{}:
      eq => Logic.absurd({k0 == k1 : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},eq)))
    case True{} True{}:
      eq => equal_sound(k0,k1,accepted)

def complete(+s0: Bool, +s1: Bool, +k0: Bool, +k1: Bool,
             rule: PairLaw(s0,s1,k0,k1)) -> {condition(s0,s1,k0,k1) == True{} : Bool}:
  match s0 s1:
    case False{} False{}:
      equal_complete(k0,k1,rule({==}))
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      equal_complete(k0,k1,rule({==}))

# The implementation must compare link identities even when target values agree.
# [impl->req~predicate-unary-maps~1]
def check(s0: Bool, s1: Bool, t0: Bool, t1: Bool, k0: Bool, k1: Bool) -> Bool:
  condition(s0,s1,k0,k1)
