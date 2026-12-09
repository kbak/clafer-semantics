import Base
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# Structural natural-order facts for the local containment measure.
def step(+m: Nat,+n: Nat,proof: Order.LE(m,n)) -> Order.LE(m,1n+n):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match n:
        case 0n: Index.absurd(Order.LE(1n+p,1n),proof)
        case 1n+q: step(p,q,proof)

def trans(+m: Nat,+n: Nat,+k: Nat,first: Order.LE(m,n),second: Order.LE(n,k)) -> Order.LE(m,k):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match n:
        case 0n: Index.absurd(Order.LE(1n+p,k),first)
        case 1n+q:
          match k:
            case 0n: second
            case 1n+r: trans(p,q,r,first,second)

def add_left(+m: Nat,+n: Nat) -> Order.LE(m,Nat.add(m,n)):
  match m:
    case 0n: Unit{}
    case 1n+p: add_left(p,n)

def add_right(+m: Nat,+n: Nat) -> Order.LE(n,Nat.add(m,n)):
  match m:
    case 0n: Order.refl(n)
    case 1n+p: step(n,Nat.add(p,n),add_right(p,n))

def left_transport(-m: Nat,-n: Nat,-k: Nat,same: {m == n : Nat}) -> Order.LE(n,k) -> Order.LE(m,k):
  %same : Order.LE(_,k) -> Order.LE(m,k)
  proof => proof

def add_congr(-m: Nat,-n: Nat,-p: Nat,-q: Nat,first: {m == n : Nat},second: {p == q : Nat}) -> {Nat.add(m,p) == Nat.add(n,q) : Nat}:
  Equal.trans(Nat,Nat.add(m,p),Nat.add(n,p),Nat.add(n,q),
    Equal.cong(Nat,Nat,x => Nat.add(x,p),m,n,first),
    Equal.cong(Nat,Nat,x => Nat.add(n,x),p,q,second))
