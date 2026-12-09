import Base
import ../signature/Index.bend as Index

# Structural evidence for ordinary natural-number order.
# [impl->req~reusable-span-laws~1]
def LE(m: Nat, n: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+p:
      match n:
        case 0n:
          Empty
        case 1n+q:
          LE(p,q)

type Order<-m: Nat, -n: Nat> is Data:
  Fits{+proof: LE(m,n)}
  Over{+proof: LE(1n+n,m)}

def lift(-m: Nat, -n: Nat, order: Order<m,n>) -> Order<1n+m,1n+n>:
  match order:
    case Fits{proof}:
      Fits{proof}
    case Over{proof}:
      Over{proof}

# Exactly one side of this constructive comparison suffices for the bridge.
# [proof->req~reusable-span-laws~1]
def compare(+m: Nat, +n: Nat) -> Order<m,n>:
  match m:
    case 0n:
      Fits{Unit{}}
    case 1n+p:
      match n:
        case 0n:
          Over{Unit{}}
        case 1n+q:
          lift(p,q,compare(p,q))

def refl(+n: Nat) -> LE(n,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      refl(p)

# Retain the same ordinal position in any larger finite carrier.
def widen(+m: Nat, +n: Nat, +proof: LE(m,n), i: Index.At(m)) -> Index.At(n):
  match m:
    case 0n:
      Index.absurd(Index.At(n),i)
    case 1n+p:
      match n:
        case 0n:
          Index.absurd(Index.At(0n),proof)
        case 1n+q:
          match i:
            case Index.ZeroIndex{}:
              Index.zero(q)
            case Index.NextIndex{j}:
              Index.next(q,widen(p,q,proof,j))

# [proof->req~reusable-span-laws~1]
def widen_value(+m: Nat, +n: Nat, +proof: LE(m,n), +i: Index.At(m)) ->
    {Index.value(n,widen(m,n,proof,i)) == Index.value(m,i) : Nat}:
  match m:
    case 0n:
      Index.absurd({Index.value(n,widen(m,n,proof,i)) == Index.value(m,i) : Nat},i)
    case 1n+p:
      match n:
        case 0n:
          Index.absurd({Index.value(0n,widen(1n+p,0n,proof,i)) == Index.value(1n+p,i) : Nat},proof)
        case 1n+q:
          match i:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{j}:
              Equal.cong(Nat,Nat,k => 1n+k,Index.value(q,widen(p,q,proof,j)),Index.value(p,j),widen_value(p,q,proof,j))
