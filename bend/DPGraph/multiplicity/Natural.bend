import Base
import ../semantic/Function.bend as Fn
import ../admitted/Span.bend as Ends
import ../isomorphism/Iso.bend as Iso
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./Embedding.bend as Embedding
import ./Range.bend as Range
import ./Obstruction.bend as Obstruction

def relation(+n: Nat) -> Iso.Code<Index.At(n),Nat>:
  Iso.Code{x => y => {Index.value(n,x) == y : Nat}}

def values(+n: Nat, +m: Nat, xs: Finite.Vec(Index.At(n),m)) -> Finite.Vec(Nat,m):
  match m:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Index.value(n,x),values(n,p,xt)}

def related(+n: Nat, +m: Nat, +xs: Finite.Vec(Index.At(n),m)) ->
    Batch.Related(Unit,Unit,Index.At(n),Nat,Embedding.point(Index.At(n)),Embedding.point(Nat),relation(n),m,xs,values(n,m,xs)):
  match m:
    case 0n:
      Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          Finite.Cell{Iso.Rel{Iso.Witness{{==}},Ends.Ends{{==},{==}}},related(n,p,xt)}

def out(+n: Nat, -x: Index.At(n), -x2: Index.At(n), -y: Nat, -y2: Nat, same: {x == x2 : Index.At(n)},
          first: Iso.Rel<Unit,Unit,Index.At(n),Nat,Embedding.point(Index.At(n)),Embedding.point(Nat),relation(n),x,y>,
          second: Iso.Rel<Unit,Unit,Index.At(n),Nat,Embedding.point(Index.At(n)),Embedding.point(Nat),relation(n),x2,y2>) -> {y == y2 : Nat}:
  match first second:
    case Iso.Rel{Iso.Witness{one},ends} Iso.Rel{Iso.Witness{two},ends2}:
      Equal.trans(Nat,y,Index.value(n,x),y2,Equal.sym(Nat,Index.value(n,x),y,one),
        Equal.trans(Nat,Index.value(n,x),Index.value(n,x2),y2,Equal.cong(Index.At(n),Nat,i => Index.value(n,i),x,x2,same),two))

def into(+n: Nat, +x: Index.At(n), +x2: Index.At(n), -y: Nat, -y2: Nat, same: {y == y2 : Nat},
           first: Iso.Rel<Unit,Unit,Index.At(n),Nat,Embedding.point(Index.At(n)),Embedding.point(Nat),relation(n),x,y>,
           second: Iso.Rel<Unit,Unit,Index.At(n),Nat,Embedding.point(Index.At(n)),Embedding.point(Nat),relation(n),x2,y2>) -> {x == x2 : Index.At(n)}:
  match first second:
    case Iso.Rel{Iso.Witness{one},ends} Iso.Rel{Iso.Witness{two},ends2}:
      Finite.index_value_injective(n,x,x2,Equal.trans(Nat,Index.value(n,x),y,Index.value(n,x2),one,
        Equal.trans(Nat,y,y2,Index.value(n,x2),same,Equal.sym(Nat,Index.value(n,x2),y2,two))))

# Every finite lower bound is admitted by the infinite identity carrier.
# [proof->req~predicate-multiplicity~1]
def lower(+n: Nat) -> Embedding.Embedding<Index.At(n),Nat,Index.At(n),Nat,Fn.identity(Index.At(n)),Fn.identity(Nat)>:
  Embedding.Embedding{relation(n),m => xs => (values(n,m,xs),related(n,m,xs)),
    x => x2 => y => y2 => same => first => second => out(n,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => into(n,x,x2,y,y2,same,first,second)}

# [proof->req~predicate-multiplicity~1]
def unbounded(+n: Nat) -> Range.InRange(Nat,Nat,Fn.identity(Nat),Vocabulary.Range{n,Vocabulary.Unbounded{}}):
  (lower(n),Unit{})

# [proof->req~predicate-multiplicity~1]
def no_finite(+lo: Nat, +hi: Nat, bounds: Range.InRange(Nat,Nat,Fn.identity(Nat),Vocabulary.Range{lo,Vocabulary.Finite{hi}})) -> Empty:
  match bounds:
    case (lower,upper):
      Obstruction.nat_no_finite(hi,upper)
