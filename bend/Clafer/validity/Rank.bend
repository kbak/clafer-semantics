import Base
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../syntax/Data.bend as Syntax
import ./Occurrence.bend as Occurrence
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# A finite association table denotes a total rank on all resolved IDs. A
# missing identifier has rank zero. Only actual super edges constrain ranks.
# Every ordinary rank can be sampled on the finite declaration/super inventory.
# This is witness data, not another syntax edge or a finite semantic domain.
type Entry is Data:
  Entry{+id: Context.DeclId,+rank: Nat}

def choose(equal: Bool,+rank: Nat,rest: Nat) -> Nat:
  match equal:
    case False{}: rest
    case True{}: rank

def value(table: List<&2,Entry>,+id: Context.DeclId) -> Nat:
  match table:
    case []: 0n
    case Entry{key,rank} <> rest:
      choose(Nat.is_eq(Context.decl_value(id),Context.decl_value(key)),rank,value(rest,id))

# [impl->req~clafer-input-wellformedness~1]
def Decreasing(+ast: Traversal.AST,+table: List<&2,Entry>) -> Type:
  @+i: Occurrence.At(ast) -> @+s: Context.DeclId ->
    {Syntax.super(Occurrence.declaration(ast,i)) == Some{s} : Maybe<&2,Context.DeclId>} ->
    Order.LE(1n+value(table,s),value(table,Occurrence.id(ast,i)))

def strict_irrefl(+n: Nat,proof: Order.LE(1n+n,n)) -> Empty:
  match n:
    case 0n: proof
    case 1n+p: strict_irrefl(p,proof)

# [proof->req~clafer-input-wellformedness~1]
def no_self(+ast: Traversal.AST,+table: List<&2,Entry>,decreasing: Decreasing(ast,table),+i: Occurrence.At(ast)) ->
    Occurrence.Super(ast,i,i) -> Empty:
  self => strict_irrefl(value(table,Occurrence.id(ast,i)),decreasing(i,Occurrence.id(ast,i),self))
