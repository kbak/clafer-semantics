import Base
import ../semantic/Function.bend as Fn
import ../signature/Index.bend as Index
import ../admitted/Span.bend as Ends
import ../isomorphism/Iso.bend as Iso
import ../multiplicity/Finite.bend as Finite
import ../multiplicity/Batch.bend as Batch
import ../multiplicity/Embedding.bend as Embedding
import ./FiniteOrder.bend as Order

def relation(+m: Nat, +n: Nat) -> Iso.Code<Index.At(m),Index.At(n)>:
  Iso.Code{x => y => {Index.value(m,x) == Index.value(n,y) : Nat}}

def values(+m: Nat, +n: Nat, +proof: Order.LE(m,n), +k: Nat, xs: Finite.Vec(Index.At(m),k)) -> Finite.Vec(Index.At(n),k):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Order.widen(m,n,proof,x),values(m,n,proof,p,xt)}

def related(+m: Nat, +n: Nat, +proof: Order.LE(m,n), +k: Nat, +xs: Finite.Vec(Index.At(m),k)) ->
    Batch.Related(Unit,Unit,Index.At(m),Index.At(n),Embedding.point(Index.At(m)),Embedding.point(Index.At(n)),relation(m,n),k,xs,values(m,n,proof,k,xs)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{Equal.sym(Nat,Index.value(n,Order.widen(m,n,proof,x)),Index.value(m,x),Order.widen_value(m,n,proof,x))},Ends.Ends{{==},{==}}},related(m,n,proof,p,xt)}

def out(+m: Nat, +n: Nat, -x: Index.At(m), -x2: Index.At(m), +y: Index.At(n), +y2: Index.At(n), same: {x == x2 : Index.At(m)},
          first: Iso.Rel<Unit,Unit,Index.At(m),Index.At(n),Embedding.point(Index.At(m)),Embedding.point(Index.At(n)),relation(m,n),x,y>,
          second: Iso.Rel<Unit,Unit,Index.At(m),Index.At(n),Embedding.point(Index.At(m)),Embedding.point(Index.At(n)),relation(m,n),x2,y2>) -> {y == y2 : Index.At(n)}:
  match first second:
    case Iso.Rel{Iso.Witness{one},ends} Iso.Rel{Iso.Witness{two},ends2}:
      Finite.index_value_injective(n,y,y2,
        Equal.trans(Nat,Index.value(n,y),Index.value(m,x),Index.value(n,y2),Equal.sym(Nat,Index.value(m,x),Index.value(n,y),one),
          Equal.trans(Nat,Index.value(m,x),Index.value(m,x2),Index.value(n,y2),Equal.cong(Index.At(m),Nat,i => Index.value(m,i),x,x2,same),two)))

def into(+m: Nat, +n: Nat, +x: Index.At(m), +x2: Index.At(m), -y: Index.At(n), -y2: Index.At(n), same: {y == y2 : Index.At(n)},
           first: Iso.Rel<Unit,Unit,Index.At(m),Index.At(n),Embedding.point(Index.At(m)),Embedding.point(Index.At(n)),relation(m,n),x,y>,
           second: Iso.Rel<Unit,Unit,Index.At(m),Index.At(n),Embedding.point(Index.At(m)),Embedding.point(Index.At(n)),relation(m,n),x2,y2>) -> {x == x2 : Index.At(m)}:
  match first second:
    case Iso.Rel{Iso.Witness{one},ends} Iso.Rel{Iso.Witness{two},ends2}:
      Finite.index_value_injective(m,x,x2,
        Equal.trans(Nat,Index.value(m,x),Index.value(n,y),Index.value(m,x2),one,
          Equal.trans(Nat,Index.value(n,y),Index.value(n,y2),Index.value(m,x2),Equal.cong(Index.At(n),Nat,i => Index.value(n,i),y,y2,same),Equal.sym(Nat,Index.value(m,x2),Index.value(n,y2),two))))

# [proof->req~reusable-span-laws~1]
def of_le(+m: Nat, +n: Nat, +proof: Order.LE(m,n)) ->
    Embedding.Embedding<Index.At(m),Index.At(n),Index.At(m),Index.At(n),Fn.identity(Index.At(m)),Fn.identity(Index.At(n))>:
  Embedding.Embedding{relation(m,n),k => xs => (values(m,n,proof,k,xs),related(m,n,proof,k,xs)),
    x => x2 => y => y2 => same => first => second => out(m,n,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => into(m,n,x,x2,y,y2,same,first,second)}

# An actual table of every source index, retaining identity even at empty size.
def next_all(+n: Nat, +k: Nat, xs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Index.At(1n+n),k):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Index.next(n,x),next_all(n,p,xt)}

def indices(+n: Nat) -> Finite.Vec(Index.At(n),n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Finite.Cell{Index.zero(p),next_all(p,p,indices(p))}

def get_next_all(+n: Nat, +k: Nat, +xs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Index.At(1n+n),k,next_all(n,k,xs),i) == Index.next(n,Finite.get(Index.At(n),k,xs,i)) : Index.At(1n+n)}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Index.At(1n+n),k,next_all(n,k,xs),i) == Index.next(n,Finite.get(Index.At(n),k,xs,i)) : Index.At(1n+n)},i)
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match i:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{j}:
              get_next_all(n,p,xt,j)

def get_indices(+n: Nat, +i: Index.At(n)) -> {Finite.get(Index.At(n),n,indices(n),i) == i : Index.At(n)}:
  match n:
    case 0n:
      Index.absurd({Finite.get(Index.At(n),n,indices(n),i) == i : Index.At(n)},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}:
          {==}
        case Index.NextIndex{j}:
          Equal.trans(Index.At(1n+p),Finite.get(Index.At(1n+p),p,next_all(p,p,indices(p)),j),Index.next(p,Finite.get(Index.At(p),p,indices(p),j)),Index.next(p,j),
            get_next_all(p,p,indices(p),j),Equal.cong(Index.At(p),Index.At(1n+p),Index.next(p),Finite.get(Index.At(p),p,indices(p),j),j,get_indices(p,j)))

def indices_injective(+n: Nat, +i: Index.At(n), +j: Index.At(n),
                        same: {Finite.get(Index.At(n),n,indices(n),i) == Finite.get(Index.At(n),n,indices(n),j) : Index.At(n)}) -> {i == j : Index.At(n)}:
  Equal.trans(Index.At(n),i,Finite.get(Index.At(n),n,indices(n),i),j,
    Equal.sym(Index.At(n),Finite.get(Index.At(n),n,indices(n),i),i,get_indices(n,i)),
    Equal.trans(Index.At(n),Finite.get(Index.At(n),n,indices(n),i),Finite.get(Index.At(n),n,indices(n),j),j,same,get_indices(n,j)))

def reflect(+n: Nat, -code: Iso.Code<Index.At(1n+n),Index.At(n)>, +values: Finite.Vec(Index.At(n),1n+n),
              +relations: Batch.Related(Unit,Unit,Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),code,1n+n,indices(1n+n),values),
              into: Iso.Into(Unit,Unit,Index.At(1n+n),Index.At(n),Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),Fn.identity(Index.At(1n+n)),Fn.identity(Index.At(n)),code),
              +i: Index.At(1n+n), +j: Index.At(1n+n), same: {Finite.get(Index.At(n),1n+n,values,i) == Finite.get(Index.At(n),1n+n,values,j) : Index.At(n)}) -> {i == j : Index.At(1n+n)}:
  indices_injective(1n+n,i,j,
    into(Finite.get(Index.At(1n+n),1n+n,indices(1n+n),i),Finite.get(Index.At(1n+n),1n+n,indices(1n+n),j),
      Finite.get(Index.At(n),1n+n,values,i),Finite.get(Index.At(n),1n+n,values,j),same,
      Batch.get(Unit,Unit,Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),code,1n+n,indices(1n+n),values,relations,i),
      Batch.get(Unit,Unit,Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),code,1n+n,indices(1n+n),values,relations,j)))

def reject_batch(+n: Nat, -code: Iso.Code<Index.At(1n+n),Index.At(n)>,
                   into: Iso.Into(Unit,Unit,Index.At(1n+n),Index.At(n),Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),Fn.identity(Index.At(1n+n)),Fn.identity(Index.At(n)),code),
                   result: Batch.ForwardAt(Unit,Unit,Index.At(1n+n),Index.At(n),Embedding.point(Index.At(1n+n)),Embedding.point(Index.At(n)),code,1n+n,indices(1n+n))) -> Empty:
  match result:
    case (+values,relations):
      Finite.no_injection(n,values,i => j => same => reflect(n,code,values,relations,into,i,j,same))

# [proof->req~reusable-span-laws~1]
def no_successor(+n: Nat, e: Embedding.Embedding<Index.At(1n+n),Index.At(n),Index.At(1n+n),Index.At(n),Fn.identity(Index.At(1n+n)),Fn.identity(Index.At(n))>) -> Empty:
  match e:
    case Embedding.Embedding{code,forth,out,into}:
      reject_batch(n,code,into,forth(1n+n,indices(1n+n)))

def finish(+m: Nat, +n: Nat,
             e: Embedding.Embedding<Index.At(m),Index.At(n),Index.At(m),Index.At(n),Fn.identity(Index.At(m)),Fn.identity(Index.At(n))>, order: Order.Order<m,n>) -> Order.LE(m,n):
  match order:
    case Order.Fits{proof}:
      proof
    case Order.Over{proof}:
      Index.absurd(Order.LE(m,n),no_successor(n,
        Embedding.trans(Index.At(1n+n),Index.At(m),Index.At(n),Index.At(1n+n),Index.At(m),Index.At(n),Fn.identity(Index.At(1n+n)),Fn.identity(Index.At(m)),Fn.identity(Index.At(n)),of_le(1n+n,m,proof),e)))

# The converse is for all two natural sizes, not only successive sizes.
# [proof->req~reusable-span-laws~1]
def to_le(+m: Nat, +n: Nat,
            e: Embedding.Embedding<Index.At(m),Index.At(n),Index.At(m),Index.At(n),Fn.identity(Index.At(m)),Fn.identity(Index.At(n))>) -> Order.LE(m,n):
  finish(m,n,e,Order.compare(m,n))
