import Base
import ../../DPGraph/navigation/FiniteOrder.bend as Natural
import ../../DPGraph/semantic/Fixture.bend as Logic

# Structural comparison reuses the already checked natural-order relation.
# [impl->req~formalcd-vc-semantics~1]
def compare(m: Nat, n: Nat) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match n:
        case 0n: False{}
        case 1n+q: compare(p,q)

# [proof->req~formalcd-vc-semantics~1]
def sound(+m: Nat, +n: Nat, yes: {compare(m,n) == True{} : Bool}) -> Natural.LE(m,n):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match n:
        case 0n: Logic.false_true(yes)
        case 1n+q: sound(p,q,yes)

# [proof->req~formalcd-vc-semantics~1]
def complete(+m: Nat, +n: Nat, le: Natural.LE(m,n)) -> {compare(m,n) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match n:
        case 0n: Logic.absurd({False{} == True{} : Bool},le)
        case 1n+q: complete(p,q,le)

# [proof->req~formalcd-vc-semantics~1]
def trans(+m: Nat, +n: Nat, +k: Nat, first: Natural.LE(m,n), second: Natural.LE(n,k)) -> Natural.LE(m,k):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match n:
        case 0n: Logic.absurd(Natural.LE(1n+p,k),first)
        case 1n+q:
          match k:
            case 0n: second
            case 1n+r: trans(p,q,r,first,second)

# [proof->req~formalcd-vc-semantics~1]
def antisymm(+m: Nat, +n: Nat, first: Natural.LE(m,n), second: Natural.LE(n,m)) -> {m == n : Nat}:
  match m:
    case 0n:
      match n:
        case 0n: {==}
        case 1n+q: Logic.absurd({0n == 1n+q : Nat},second)
    case 1n+p:
      match n:
        case 0n: Logic.absurd({1n+p == 0n : Nat},first)
        case 1n+q: Equal.cong(Nat,Nat,x => 1n+x,p,q,antisymm(p,q,first,second))

type Total<-m: Nat, -n: Nat> is Data:
  Ascending{+proof: Natural.LE(m,n)}
  Descending{+proof: Natural.LE(n,m)}

def lift(-m: Nat, -n: Nat, order: Total<m,n>) -> Total<1n+m,1n+n>:
  match order:
    case Ascending{proof}: Ascending{proof}
    case Descending{proof}: Descending{proof}

# [proof->req~formalcd-vc-semantics~1]
def total(+m: Nat, +n: Nat) -> Total<m,n>:
  match m:
    case 0n: Ascending{Unit{}}
    case 1n+p:
      match n:
        case 0n: Descending{Unit{}}
        case 1n+q: lift(p,q,total(p,q))
