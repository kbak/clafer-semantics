import Base
import ./Scope.bend as Scope
import ./Expr.bend as Expr
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as Resolution
import ../constraint_support/Boundary.bend as Boundary
import ../syntax/Context.bend as Context
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph

# Full-support typed constraints, external lexical domain chains, compiler input
# assumptions, and syntax-only DP-formula bindings (SoSyM §6.2.2 and D.1–D.3.2).
# [impl->req~clafer-core-typing~1]
type Constraint is Data:
  Constraint{
    +support: Support.Support,
    +locals: List<&2,Scope.Local<support>>,
    +body: Expr.Expr<support,locals,Scope.BooleanTy{}>
  }

def constraint_support(q: Constraint) -> Support.Support:
  match q:
    case Constraint{s,ls,body}: s

def constraint_locals(+q: Constraint) -> List<&2,Scope.Local<constraint_support(q)>>:
  match q:
    case Constraint{s,ls,body}: ls

def constraint_body(+q: Constraint) -> Expr.Expr<constraint_support(q),constraint_locals(q),Scope.BooleanTy{}>:
  match q:
    case Constraint{s,ls,body}: body

# Outer binders enter scope first; each domain is typed before its binder enters scope.
# [impl->req~clafer-core-typing~1]
type Domains<+s: Support.Support, -ctx: List<&2,Scope.Local<s>>> is Data:
  NilDomains{+ctx_eq: {ctx == [] : List<&2,Scope.Local<s>>}}
  ConsDomains{
    +binder: Scope.Local<s>,
    +outer_ctx: List<&2,Scope.Local<s>>,
    +ctx_eq: {ctx == (binder <> outer_ctx) : List<&2,Scope.Local<s>>},
    +outer: Domains<s,outer_ctx>,
    +fresh: {Scope.fresh_in(s,Scope.local_id(s,binder),outer_ctx) == True{} : Bool},
    +domain: Expr.Expr<s,outer_ctx,Scope.CollectionTy{Scope.Objects{Scope.local_element(s,binder)}}>
  }

def domains_nil(+s: Support.Support) -> Domains<s,[]>:
  NilDomains{{==}}

def domains_cons(+s: Support.Support, +b: Scope.Local<s>, +outer_ctx: List<&2,Scope.Local<s>>,
    outer: Domains<s,outer_ctx>,
    +fresh: {Scope.fresh_in(s,Scope.local_id(s,b),outer_ctx) == True{} : Bool},
    domain: Expr.Expr<s,outer_ctx,Scope.CollectionTy{Scope.Objects{Scope.local_element(s,b)}}>) ->
    Domains<s,b <> outer_ctx>:
  ConsDomains{b,outer_ctx,{==},outer,fresh,domain}

def reverse_locals_into(+s: Support.Support, xs: List<&2,Scope.Local<s>>, acc: List<&2,Scope.Local<s>>) -> List<&2,Scope.Local<s>>:
  match xs:
    case []: acc
    case b <> rest: reverse_locals_into(s,rest,b <> acc)

def reverse_locals(+s: Support.Support, xs: List<&2,Scope.Local<s>>) -> List<&2,Scope.Local<s>>:
  reverse_locals_into(s,xs,[])

def local_keys(+s: Support.Support, xs: List<&2,Scope.Local<s>>) -> List<&2,Support.PairD<Context.BinderId,String>>:
  match xs:
    case []: []
    case Scope.Local{id,name,elem} <> rest:
      Support.PairD{id,Name.text(name)} <> local_keys(s,rest)

def binder_keys(xs: List<&2,Context.Binder>) -> List<&2,Support.PairD<Context.BinderId,String>>:
  match xs:
    case []: []
    case Context.Binder{id,name,dom} <> rest:
      Support.PairD{id,Name.text(name)} <> binder_keys(rest)

# [impl->req~clafer-core-support~1]
type Input<-ast: Traversal.AST, +q: Constraint, +c: Context.Constraint> is Type:
  Input{
    ast_valid: WellFormed.WellFormed<ast>,
    +resolved: Resolution.Resolved<ast,constraint_support(q)>,
    boundary_resolved: SyntaxResolution.Resolved(value => Occurrence.Known(ast,value),c),
    +boundary: Boundary.Boundary<constraint_support(q),c>,
    +locals_match: {local_keys(constraint_support(q),reverse_locals(constraint_support(q),constraint_locals(q))) ==
      binder_keys(Context.constraint_binders(c)) : List<&2,Support.PairD<Context.BinderId,String>>},
    +domains: Domains<constraint_support(q),constraint_locals(q)>
  }

type ResolvedConstraint<-ast: Traversal.AST> is Type:
  ResolvedConstraint{
    +boundary: Context.Constraint,
    +expression: Constraint,
    valid: Input<ast,expression,boundary>
  }

# §6.2.2: syntax-only predicate signature and full-graph formula bindings.
def SigVertices(-I: Data, constraints: I -> Constraint, i: I) -> Data:
  Support.Vertex(constraint_support(constraints(i)))

def SigEdges(-I: Data, constraints: I -> Constraint, i: I) -> Data:
  Support.Edge(constraint_support(constraints(i)))

def sig_arity(-I: Data, constraints: I -> Constraint, +i: I) ->
    Graph.Shape<SigVertices(I,constraints,i),SigEdges(I,constraints,i)>:
  Support.shape(constraint_support(constraints(i)))

# [proof->req~clafer-core-binding~1]
def sig_arity_valid(-I: Data, constraints: I -> Constraint, +i: I) ->
    Graph.ShapeValid(SigVertices(I,constraints,i),SigEdges(I,constraints,i),sig_arity(I,constraints,i)):
  Support.shape_valid(constraint_support(constraints(i)))

# [impl->req~clafer-core-binding~1]
def formula(-I: Data, -constraints: I -> Constraint, -V: Data, -E: Data, +i: I,
    +binding: Graph.Code<SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E>) ->
    Formula.Code<I,k => SigVertices(I,constraints,k),k => SigEdges(I,constraints,k),V,E>:
  Formula.Formula{i,binding}

# [proof->req~clafer-core-binding~1]
def formula_symbol(-I: Data, -constraints: I -> Constraint, -V: Data, -E: Data, +i: I,
    +binding: Graph.Code<SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E>) ->
    {Formula.symbol(I,k => SigVertices(I,constraints,k),k => SigEdges(I,constraints,k),V,E,
      formula(I,constraints,V,E,i,binding)) == i : I}:
  {==}

# [proof->req~clafer-core-binding~1]
def formula_binding(-I: Data, -constraints: I -> Constraint, -V: Data, -E: Data, +i: I,
    +binding: Graph.Code<SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E>) ->
    {Formula.binding(I,k => SigVertices(I,constraints,k),k => SigEdges(I,constraints,k),V,E,
      formula(I,constraints,V,E,i,binding)) == binding :
      Graph.Code<SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E>}:
  {==}

# [proof->req~clafer-core-binding~1]
def formula_valid(-I: Data, -constraints: I -> Constraint, -V: Data, -E: Data,
    +target: Graph.Shape<V,E>, +i: I,
    +binding: Graph.Code<SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E>,
    valid: Graph.Valid(SigVertices(I,constraints,i),SigEdges(I,constraints,i),V,E,sig_arity(I,constraints,i),target,binding)) ->
    Formula.Valid(I,k => SigVertices(I,constraints,k),k => SigEdges(I,constraints,k),
      k => sig_arity(I,constraints,k),V,E,target,formula(I,constraints,V,E,i,binding)):
  valid
