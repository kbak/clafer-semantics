import Base

# Bounded family indices are constructed structurally for every natural arity.
# [impl->req~predicate-arities~1]
type Step<-A: Data> is Data:
  ZeroIndex{}
  NextIndex{+value: A}

def At(n: Nat) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Step<At(p)>

def zero(-n: Nat) -> At(1n+n):
  ZeroIndex{}

def next(-n: Nat, i: At(n)) -> At(1n+n):
  NextIndex{i}

def empty(i: At(0n)) -> Empty:
  i

def absurd(-A: Type, impossible: Empty) -> A:
  match impossible:

def value(n: Nat, i: At(n)) -> Nat:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match i:
        case ZeroIndex{}:
          0n
        case NextIndex{j}:
          1n+value(p,j)

# [proof->req~predicate-arities~1]
def value_zero(+n: Nat) -> {value(1n+n,zero(n)) == 0n : Nat}:
  {==}

# [proof->req~predicate-arities~1]
def value_next(+n: Nat, +i: At(n)) -> {value(1n+n,next(n,i)) == 1n+value(n,i) : Nat}:
  {==}
