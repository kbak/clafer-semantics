import Base
import ./Scope.bend as Scope
import ./Expr.bend as Expr
import ../constraint_support/Support.bend as Support
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.3.2: multi-step resolved map paths and unary-binary join
# navigation preserving endpoint typing at every step.
# [impl->req~clafer-core-typing~1]
type Path<+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s)> is Data:
  NilPath{+same: {x == y : Support.Vertex(s)}}
  ConsPath{
    +edge: Support.Edge(s),
    +source_eq: {Support.map_source(s,edge) == x : Support.Vertex(s)},
    +rest: Path<s,Support.map_target(s,edge),y>
  }

def path_nil(+s: Support.Support, -x: Support.Vertex(s)) -> Path<s,x,x>:
  NilPath{{==}}

def path_cons(+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s),
    +edge: Support.Edge(s),
    +source_eq: {Support.map_source(s,edge) == x : Support.Vertex(s)},
    rest: Path<s,Support.map_target(s,edge),y>) -> Path<s,x,y>:
  ConsPath{edge,source_eq,rest}

def path_len(+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s), p: Path<s,x,y>) -> Nat:
  match p:
    case NilPath{same}: 0n
    case ConsPath{edge,source_eq,rest}: 1n+path_len(s,Support.map_target(s,edge),y,rest)

def step_map(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +x: Support.Vertex(s),
    +edge: Support.Edge(s),
    +source_eq: {Support.map_source(s,edge) == x : Support.Vertex(s)}) ->
    Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,Support.map_target(s,edge)}}>:
  %source_eq : Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Relation{_,Support.map_target(s,edge)}}>
  Expr.map_expr(s,ctx,edge)

def navigate_bounded(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +bound: Nat,
    +x: Support.Vertex(s), -y: Support.Vertex(s),
    +p: Path<s,x,y>,
    +fits: Order.LE(path_len(s,x,y,p),bound),
    start: Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>) ->
    Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{y}}>:
  match bound:
    case 0n:
      match p:
        case NilPath{same}:
          %same : Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{_}}>
          start
        case ConsPath{edge,source_eq,rest}:
          Index.absurd(Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{y}}>,fits)
    case 1n+n:
      match p:
        case NilPath{same}:
          %same : Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{_}}>
          start
        case ConsPath{edge,source_eq,rest}:
          navigate_bounded(s,ctx,n,Support.map_target(s,edge),y,rest,fits,
            Expr.image_expr(s,ctx,x,Support.map_target(s,edge),start,step_map(s,ctx,x,edge,source_eq)))

# [impl->req~clafer-core-typing~1]
def navigate(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +x: Support.Vertex(s), -y: Support.Vertex(s),
    +p: Path<s,x,y>,
    start: Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>) ->
    Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{y}}>:
  +len: Nat = path_len(s,x,y,p)
  navigate_bounded(s,ctx,len,x,y,p,Order.refl(len),start)

# [proof->req~clafer-core-typing~1]
def navigate_nil(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +x: Support.Vertex(s),
    +start: Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>) ->
    {navigate(s,ctx,x,x,path_nil(s,x),start) == start : Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>}:
  {==}
