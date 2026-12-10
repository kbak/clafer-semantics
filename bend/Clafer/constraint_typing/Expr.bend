import Base
import ./Scope.bend as Scope
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../../FormalCD/integer/Integer.bend as Z

# SoSyM Appendix 4 D.1/Figure 28, D.2, D.3.1–D.3.2, with the Q3 disposition and
# adopted empty-collection extension (#134).
type SetOp is Data:
  UnionOp{}
  DifferenceOp{}
  IntersectionOp{}

type Arithmetic is Data:
  AddOp{}
  SubtractOp{}

# [impl->req~clafer-core-typing~1]
type Expr<+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, -ty: Scope.Ty<s>> is Data:
  BooleanExpr{
    +value: Bool,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  IntegerExpr{
    +value: Z.Integer,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>}
  }
  EmptyExpr{
    +shape: Scope.Collection<s>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>}
  }
  ThisExpr{
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{Support.context(s)}} : Scope.Ty<s>}
  }
  ExtentExpr{
    +vertex: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>}
  }
  VarExpr{
    +vertex: Support.Vertex(s),
    +var: Scope.Var<s,ctx,vertex>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>}
  }
  MapExpr{
    +edge: Support.Edge(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{Support.map_source(s,edge),Support.map_target(s,edge)}} : Scope.Ty<s>}
  }
  AndExpr{
    +left: Expr<s,ctx,Scope.BooleanTy{}>,
    +right: Expr<s,ctx,Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  NotExpr{
    +arg: Expr<s,ctx,Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  EqualExpr{
    +arg_ty: Scope.Ty<s>,
    +left: Expr<s,ctx,arg_ty>,
    +right: Expr<s,ctx,arg_ty>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  LessExpr{
    +left: Expr<s,ctx,Scope.IntegerTy{}>,
    +right: Expr<s,ctx,Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  ArithmeticExpr{
    +op: Arithmetic,
    +left: Expr<s,ctx,Scope.IntegerTy{}>,
    +right: Expr<s,ctx,Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>}
  }
  # [impl->req~clafer-integer-extraction~1]
  IntegerOfExpr{
    +vertex: Support.Vertex(s),
    +primitive: {Support.is_integer(s,vertex) == True{} : Bool},
    +arg: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{vertex}}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>}
  }
  CardinalityExpr{
    +shape: Scope.Collection<s>,
    +arg: Expr<s,ctx,Scope.CollectionTy{shape}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>}
  }
  SetOpExpr{
    +op: SetOp,
    +shape: Scope.Collection<s>,
    +left: Expr<s,ctx,Scope.CollectionTy{shape}>,
    +right: Expr<s,ctx,Scope.CollectionTy{shape}>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>}
  }
  SubsetExpr{
    +shape: Scope.Collection<s>,
    +left: Expr<s,ctx,Scope.CollectionTy{shape}>,
    +right: Expr<s,ctx,Scope.CollectionTy{shape}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }
  ImageExpr{
    +src: Support.Vertex(s),
    +dst: Support.Vertex(s),
    +base: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{src,dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>}
  }
  JoinExpr{
    +x: Support.Vertex(s),
    +y: Support.Vertex(s),
    +z: Support.Vertex(s),
    +left: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,y}}>,
    +right: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{y,z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x,z}} : Scope.Ty<s>}
  }
  WidenObjectsExpr{
    +src: Support.Vertex(s),
    +dst: Support.Vertex(s),
    +widen: Widen.Widen<s,src,dst>,
    +arg: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{src}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>}
  }
  WidenRelationExpr{
    +x: Support.Vertex(s),
    +y: Support.Vertex(s),
    +x2: Support.Vertex(s),
    +y2: Support.Vertex(s),
    +widen_src: Widen.Widen<s,x,x2>,
    +widen_dst: Widen.Widen<s,y,y2>,
    +arg: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,y}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x2,y2}} : Scope.Ty<s>}
  }
  AllExpr{
    +binder: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s,Scope.local_id(s,binder),ctx) == True{} : Bool},
    +domain: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{Scope.local_element(s,binder)}}>,
    +body: Expr<s,binder <> ctx,Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}
  }

def boolean_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +v: Bool) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  BooleanExpr{v,{==}}

def integer_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +v: Z.Integer) ->
    Expr<s,ctx,Scope.IntegerTy{}>:
  IntegerExpr{v,{==}}

def empty_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>) ->
    Expr<s,ctx,Scope.CollectionTy{shape}>:
  EmptyExpr{shape,{==}}

def this_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Objects{Support.context(s)}}>:
  ThisExpr{{==}}

def extent_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +v: Support.Vertex(s)) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Objects{v}}>:
  ExtentExpr{v,{==}}

def var_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +v: Support.Vertex(s),
    occ: Scope.Var<s,ctx,v>) -> Expr<s,ctx,Scope.CollectionTy{Scope.Objects{v}}>:
  VarExpr{v,occ,{==}}

def map_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +e: Support.Edge(s)) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Relation{Support.map_source(s,e),Support.map_target(s,e)}}>:
  MapExpr{e,{==}}

def and_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    l: Expr<s,ctx,Scope.BooleanTy{}>, r: Expr<s,ctx,Scope.BooleanTy{}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  AndExpr{l,r,{==}}

def not_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    arg: Expr<s,ctx,Scope.BooleanTy{}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  NotExpr{arg,{==}}

def equal_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +arg_ty: Scope.Ty<s>,
    l: Expr<s,ctx,arg_ty>, r: Expr<s,ctx,arg_ty>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  EqualExpr{arg_ty,l,r,{==}}

def less_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    l: Expr<s,ctx,Scope.IntegerTy{}>, r: Expr<s,ctx,Scope.IntegerTy{}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  LessExpr{l,r,{==}}

def arithmetic_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +op: Arithmetic,
    l: Expr<s,ctx,Scope.IntegerTy{}>, r: Expr<s,ctx,Scope.IntegerTy{}>) ->
    Expr<s,ctx,Scope.IntegerTy{}>:
  ArithmeticExpr{op,l,r,{==}}

def integer_of_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +v: Support.Vertex(s),
    +prim: {Support.is_integer(s,v) == True{} : Bool},
    arg: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{v}}>) -> Expr<s,ctx,Scope.IntegerTy{}>:
  IntegerOfExpr{v,prim,arg,{==}}

def cardinality_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    arg: Expr<s,ctx,Scope.CollectionTy{shape}>) -> Expr<s,ctx,Scope.IntegerTy{}>:
  CardinalityExpr{shape,arg,{==}}

def set_op_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +op: SetOp, +shape: Scope.Collection<s>,
    l: Expr<s,ctx,Scope.CollectionTy{shape}>, r: Expr<s,ctx,Scope.CollectionTy{shape}>) ->
    Expr<s,ctx,Scope.CollectionTy{shape}>:
  SetOpExpr{op,shape,l,r,{==}}

def subset_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    l: Expr<s,ctx,Scope.CollectionTy{shape}>, r: Expr<s,ctx,Scope.CollectionTy{shape}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  SubsetExpr{shape,l,r,{==}}

def image_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    base: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{src}}>,
    rel: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{src,dst}}>) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Objects{dst}}>:
  ImageExpr{src,dst,base,rel,{==}}

def join_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    l: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,y}}>,
    r: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{y,z}}>) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,z}}>:
  JoinExpr{x,y,z,l,r,{==}}

def widen_objects_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +src: Support.Vertex(s), +dst: Support.Vertex(s),
    w: Widen.Widen<s,src,dst>,
    arg: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{src}}>) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Objects{dst}}>:
  WidenObjectsExpr{src,dst,w,arg,{==}}

def widen_relation_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    ws: Widen.Widen<s,x,x2>, wd: Widen.Widen<s,y,y2>,
    arg: Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x,y}}>) ->
    Expr<s,ctx,Scope.CollectionTy{Scope.Relation{x2,y2}}>:
  WidenRelationExpr{x,y,x2,y2,ws,wd,arg,{==}}

def all_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s,Scope.local_id(s,b),ctx) == True{} : Bool},
    domain: Expr<s,ctx,Scope.CollectionTy{Scope.Objects{Scope.local_element(s,b)}}>,
    body: Expr<s,b <> ctx,Scope.BooleanTy{}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  AllExpr{b,fresh,domain,body,{==}}

# Syntactic quantifier and logical elaborations.
def some_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    e: Expr<s,ctx,Scope.CollectionTy{shape}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  less_expr(s,ctx,integer_expr(s,ctx,Z.Nonnegative{0n}),cardinality_expr(s,ctx,shape,e))

def no_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    e: Expr<s,ctx,Scope.CollectionTy{shape}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  equal_expr(s,ctx,Scope.IntegerTy{},cardinality_expr(s,ctx,shape,e),integer_expr(s,ctx,Z.Nonnegative{0n}))

def one_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    e: Expr<s,ctx,Scope.CollectionTy{shape}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  equal_expr(s,ctx,Scope.IntegerTy{},cardinality_expr(s,ctx,shape,e),integer_expr(s,ctx,Z.Nonnegative{1n}))

def lone_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>, +shape: Scope.Collection<s>,
    e: Expr<s,ctx,Scope.CollectionTy{shape}>) -> Expr<s,ctx,Scope.BooleanTy{}>:
  less_expr(s,ctx,cardinality_expr(s,ctx,shape,e),integer_expr(s,ctx,Z.Nonnegative{2n}))

def implies_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    p: Expr<s,ctx,Scope.BooleanTy{}>, q: Expr<s,ctx,Scope.BooleanTy{}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  not_expr(s,ctx,and_expr(s,ctx,p,not_expr(s,ctx,q)))

def iff_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    +p: Expr<s,ctx,Scope.BooleanTy{}>, +q: Expr<s,ctx,Scope.BooleanTy{}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  and_expr(s,ctx,implies_expr(s,ctx,p,q),implies_expr(s,ctx,q,p))

def ge_expr(+s: Support.Support, +ctx: List<&2,Scope.Local<s>>,
    p: Expr<s,ctx,Scope.IntegerTy{}>, q: Expr<s,ctx,Scope.IntegerTy{}>) ->
    Expr<s,ctx,Scope.BooleanTy{}>:
  not_expr(s,ctx,less_expr(s,ctx,p,q))
