import Base
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../syntax/Natural.bend as Natural
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

def Before(+n: Nat,+ranks: Finite.Vec(Nat,n),+y: Index.At(n),+x: Index.At(n)) -> Data:
  Order.LE(1n+Finite.get(Nat,n,ranks,y),Finite.get(Nat,n,ranks,x))

# [impl->req~clafer-finite-traversal~1]
type Acc<-n: Nat,-ranks: Finite.Vec(Nat,n),-x: Index.At(n)> is Type:
  Acc{next: @+y: Index.At(n) -> Before(n,ranks,y,x) -> Acc<n,ranks,y>}

def bounded(+n: Nat,+ranks: Finite.Vec(Nat,n),+bound: Nat,+x: Index.At(n),+fits: Order.LE(Finite.get(Nat,n,ranks,x),bound)) -> Acc<n,ranks,x>:
  match bound:
    case 0n:
      Acc{y => lower => Index.absurd(Acc<n,ranks,y>,Natural.trans(1n+Finite.get(Nat,n,ranks,y),Finite.get(Nat,n,ranks,x),0n,lower,fits))}
    case 1n+rest:
      Acc{y => lower => bounded(n,ranks,rest,y,Natural.trans(1n+Finite.get(Nat,n,ranks,y),Finite.get(Nat,n,ranks,x),1n+rest,lower,fits))}

# [proof->req~clafer-finite-traversal~1]
def accessible(+n: Nat,+ranks: Finite.Vec(Nat,n),+x: Index.At(n)) -> Acc<n,ranks,x>:
  bounded(n,ranks,Finite.get(Nat,n,ranks,x),x,Order.refl(Finite.get(Nat,n,ranks,x)))
