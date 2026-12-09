import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/navigation/FiniteOrder.bend as Order

# An arbitrary total Nat rank, not a finite lookup or bounded search.
# The live observer realizes the same fixed rank description.
type Strict<-smaller: Nat,-larger: Nat> is Data:
  Strict{+proof: Order.LE(1n+smaller,larger)}

def Decreasing(-C: Data,next: Fn.Code<C,Maybe<&2,C>>,rank: Fn.Code<C,Nat>) -> Type:
  match next rank:
    case Fn.Code{next} Fn.Code{rank}:
      @+c: C -> @+p: C -> {next(c) == Some{p} : Maybe<&2,C>} -> Strict<rank(p),rank(c)>

# [impl->req~clafer-mcs-disciplines~1]
type Ranked<-C: Data,-next: Fn.Code<C,Maybe<&2,C>>> is Type:
  Ranked{+rank: Fn.Code<C,Nat>,live: Fn.Realizes(C,Nat,rank),decreasing: Decreasing(C,next,rank)}

def strict_irrefl(+n: Nat,proof: Order.LE(1n+n,n)) -> Empty:
  match n:
    case 0n: proof
    case 1n+p: strict_irrefl(p,proof)

def transport(-value: Nat,+actual: Nat,+equal: {actual == value : Nat},lower: Order.LE(1n+value,value)) -> Order.LE(1n+actual,actual):
  %Equal.sym(Nat,actual,value,equal) : Order.LE(1n+_,_)
  lower

def reject(-value: Nat,+actual: Nat,+equal: {actual == value : Nat},strict: Strict<value,value>) -> Empty:
  match strict:
    case Strict{lower}:
      strict_irrefl(actual,transport(value,actual,equal,lower))

def observe_reject(-C: Data,-rank: C -> Nat,-c: C,result: &n: Nat -> {n == rank(c) : Nat},strict: Strict<rank(c),rank(c)>) -> Empty:
  match result:
    case (actual,equal): reject(rank(c),actual,equal,strict)

# [proof->req~clafer-mcs-disciplines~1]
def no_self(-C: Data,+next: Fn.Code<C,Maybe<&2,C>>,ranked: Ranked<C,next>,+c: C,
    self: Fn.At(C,Maybe<&2,C>,next,c,Some{c})) -> Empty:
  match next:
    case Fn.Code{next}:
      match ranked:
        case Ranked{Fn.Code{rank},live,decreasing}:
          observe_reject(C,rank,c,live(c),decreasing(c,c,Equal.sym(Maybe<&2,C>,Some{c},next(c),self)))
