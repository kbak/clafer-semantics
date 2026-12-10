import Base
import ./Invariance.bend as Invariance
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Constraint.bend as Constraint
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.2.2, Appendix D.4 and B.5: derived DPGraph predicate meanings for
# resolved typed source constraints, explicit lexical-order closure of supplied
# external-binder domains, independent constraint satisfaction, closed-body
# specialization, model/realization congruence, and extensional DPGraph
# interpretation over complete support diagrams.
# Mirrors Clafer/Constraints/Predicate.lean.

# ============================================================================
# 1. External domain closure (`domains_close`)
# ============================================================================

def transport_expr_ctx(+s: Support.Support,
    -ctx1: List<&2, Scope.Local<s>>, -ctx2: List<&2, Scope.Local<s>>,
    -ty: Scope.Ty<s>, eq: {ctx1 == ctx2 : List<&2, Scope.Local<s>>},
    e: Expr.Expr<s, ctx1, ty>) -> Expr.Expr<s, ctx2, ty>:
  %eq : Expr.Expr<s, _, ty>
  e

def domains_close_step(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    doms: Constraint.Domains<s, ctx>,
    body: Expr.Expr<s, ctx, Scope.BooleanTy{}>) -> Expr.Expr<s, [], Scope.BooleanTy{}>:
  match doms:
    case Constraint.NilDomains{ctx_eq}:
      transport_expr_ctx(s, ctx, [], Scope.BooleanTy{}, ctx_eq, body)
    case Constraint.ConsDomains{b, outer_ctx, ctx_eq, outer, fresh, domain}:
      domains_close_step(s, outer_ctx, outer,
        Expr.all_expr(s, outer_ctx, b, fresh, domain,
          transport_expr_ctx(s, ctx, b <> outer_ctx, Scope.BooleanTy{}, ctx_eq, body)))

# Close external binders in their lexical order. An outer domain is evaluated
# before its binder is introduced, exactly as for an authored `all` expression.
# Domains are semantic input data; their mere existence does not select a domain.
# Mirrors Clafer.Constraints.Domains.close (SoSyM §6.2.2, Appendix D.4).
# [impl->req~clafer-constraint-predicates~1]
def domains_close(+s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    doms: Constraint.Domains<s, ctx>,
    body: Expr.Expr<s, ctx, Scope.BooleanTy{}>) -> Expr.Expr<s, [], Scope.BooleanTy{}>:
  domains_close_step(s, ctx, doms, body)

# [proof->req~clafer-constraint-predicates~1]
def domains_close_nil(+s: Support.Support,
    +body: Expr.Expr<s, [], Scope.BooleanTy{}>) ->
    {domains_close(s, [], Constraint.domains_nil(s), body) == body :
      Expr.Expr<s, [], Scope.BooleanTy{}>}:
  {==}

# [proof->req~clafer-constraint-predicates~1]
def domains_close_cons(+s: Support.Support, +b: Scope.Local<s>,
    +outer_ctx: List<&2, Scope.Local<s>>,
    +outer: Constraint.Domains<s, outer_ctx>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), outer_ctx) == True{} : Bool},
    +domain: Expr.Expr<s, outer_ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> outer_ctx, Scope.BooleanTy{}>) ->
    {domains_close(s, b <> outer_ctx,
       Constraint.domains_cons(s, b, outer_ctx, outer, fresh, domain), body) ==
     domains_close(s, outer_ctx, outer,
       Expr.all_expr(s, outer_ctx, b, fresh, domain, body)) :
     Expr.Expr<s, [], Scope.BooleanTy{}>}:
  {==}

# ============================================================================
# 2. Independent source-constraint truth (`ConstraintHolds`) and congruence
# ============================================================================

# An attached constraint is evaluated at every object of its enclosing class.
# Empty context classes impose no body obligation. External domains are closed
# explicitly; undefined domains are not silently treated as empty collections.
# Mirrors Clafer.Constraints.Constraint.Holds (SoSyM §6.2.2, Appendix D.4).
# [impl->req~clafer-constraint-predicates~1]
def ConstraintHolds(-U: Data, +q: Constraint.Constraint,
    +doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    +r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>) -> Type:
  @+x: U ->
    Vertex.Contains(U,
      Binding.obj_at(Constraint.constraint_support(q), U, m,
        Support.context(Constraint.constraint_support(q))), x) ->
    Denotation.Holds(U, Constraint.constraint_support(q), r, m, [],
      Env.closed(U, Constraint.constraint_support(q), x),
      domains_close(Constraint.constraint_support(q), Constraint.constraint_locals(q),
        doms, Constraint.constraint_body(q)))

# Closed-body specialization (mirrors Clafer.Constraints.closed_constraint_iff).
# [proof->req~clafer-constraint-predicates~1]
def closed_constraint_to(-U: Data, +s: Support.Support,
    +body: Expr.Expr<s, [], Scope.BooleanTy{}>,
    +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    h: ConstraintHolds(U, Constraint.Constraint{s, [], body}, Constraint.domains_nil(s), r, m)) ->
    @+x: U -> Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), x) ->
      Denotation.Holds(U, s, r, m, [], Env.closed(U, s, x), body):
  h

# [proof->req~clafer-constraint-predicates~1]
def closed_constraint_of(-U: Data, +s: Support.Support,
    +body: Expr.Expr<s, [], Scope.BooleanTy{}>,
    +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    h: @+x: U -> Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), x) ->
      Denotation.Holds(U, s, r, m, [], Env.closed(U, s, x), body)) ->
    ConstraintHolds(U, Constraint.Constraint{s, [], body}, Constraint.domains_nil(s), r, m):
  h

def obj_eq_of_pointwise(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: Invariance.ModelPointwiseEq(s, U, m1, m2),
    +v: Support.Vertex(s)) ->
    {Binding.obj_at(s, U, m1, v) == Binding.obj_at(s, U, m2, v) : Vertex.Code<U>}:
  match pw:
    case Support.PairD{veqs, eeqs}:
      Invariance.vec_eq_get(Vertex.Code<U>, Support.class_count(s),
        Binding.objects(s, U, m1), Binding.objects(s, U, m2), veqs, v)

def same_extent_of_pointwise(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: Invariance.ModelPointwiseEq(s, U, m1, m2),
    +v: Support.Vertex(s)) ->
    Vertex.SameExtent(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v)):
  Invariance.same_extent_of_vertex_eq(U,
    Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v),
    obj_eq_of_pointwise(s, U, m1, m2, pw, v))

def contains_of_same_extent_to(-U: Data, +v1: Vertex.Code<U>, +v2: Vertex.Code<U>,
    se: Vertex.SameExtent(U, v1, v2), +x: U, hx: Vertex.Contains(U, v1, x)) ->
    Vertex.Contains(U, v2, x):
  match se:
    case (fwd, bwd): Vertex.contains_forward(U, v1, v2, x, fwd, hx)

def contains_of_same_extent_of(-U: Data, +v1: Vertex.Code<U>, +v2: Vertex.Code<U>,
    se: Vertex.SameExtent(U, v1, v2), +x: U, hx: Vertex.Contains(U, v2, x)) ->
    Vertex.Contains(U, v1, x):
  match se:
    case (fwd, bwd): Vertex.contains_forward(U, v2, v1, x, bwd, hx)

def contains_of_pointwise_to(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: Invariance.ModelPointwiseEq(s, U, m1, m2),
    +v: Support.Vertex(s), +x: U, hx: Vertex.Contains(U, Binding.obj_at(s, U, m1, v), x)) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m2, v), x):
  contains_of_same_extent_to(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v),
    same_extent_of_pointwise(s, U, m1, m2, pw, v), x, hx)

def contains_of_pointwise_of(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: Invariance.ModelPointwiseEq(s, U, m1, m2),
    +v: Support.Vertex(s), +x: U, hx: Vertex.Contains(U, Binding.obj_at(s, U, m2, v), x)) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m1, v), x):
  contains_of_same_extent_of(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v),
    same_extent_of_pointwise(s, U, m1, m2, pw, v), x, hx)

# [proof->req~clafer-constraint-predicates~1]
def constraint_holds_congr_to(-U: Data, +q: Constraint.Constraint,
    +doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<Constraint.constraint_support(q), U>,
    +m2: Binding.ModelCode<Constraint.constraint_support(q), U>,
    +pw: Invariance.ModelPointwiseEq(Constraint.constraint_support(q), U, m1, m2),
    h: ConstraintHolds(U, q, doms, r1, m1)) ->
    ConstraintHolds(U, q, doms, r2, m2):
  +s: Support.Support = Constraint.constraint_support(q)
  +closed: Expr.Expr<s, [], Scope.BooleanTy{}> =
    domains_close(s, Constraint.constraint_locals(q), doms, Constraint.constraint_body(q))
  x => hx2 =>
    Invariance.holds_congr_to(U, s, r1, r2, hr, m1, m2, [], Env.closed(U, s, x), closed,
      Invariance.models_agree_supply_of_pointwise_eq(s, U, m1, m2,
        Invariance.denote_agree_oracles(s, [], Scope.BooleanTy{}, closed), pw),
      h(x, contains_of_pointwise_of(s, U, m1, m2, pw, Support.context(s), x, hx2)))

# [proof->req~clafer-constraint-predicates~1]
def constraint_holds_congr_of(-U: Data, +q: Constraint.Constraint,
    +doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<Constraint.constraint_support(q), U>,
    +m2: Binding.ModelCode<Constraint.constraint_support(q), U>,
    +pw: Invariance.ModelPointwiseEq(Constraint.constraint_support(q), U, m1, m2),
    h: ConstraintHolds(U, q, doms, r2, m2)) ->
    ConstraintHolds(U, q, doms, r1, m1):
  +s: Support.Support = Constraint.constraint_support(q)
  +closed: Expr.Expr<s, [], Scope.BooleanTy{}> =
    domains_close(s, Constraint.constraint_locals(q), doms, Constraint.constraint_body(q))
  x => hx1 =>
    Invariance.holds_congr_of(U, s, r1, r2, hr, m1, m2, [], Env.closed(U, s, x), closed,
      Invariance.models_agree_supply_of_pointwise_eq(s, U, m1, m2,
        Invariance.denote_agree_oracles(s, [], Scope.BooleanTy{}, closed), pw),
      h(x, contains_of_pointwise_to(s, U, m1, m2, pw, Support.context(s), x, hx1)))

# ============================================================================
# 3. Pure copyable finite pointwise equality on support diagrams
# ============================================================================

def FnEqAt(-A: Data, -B: Data, f: Fn.Code<A, B>, g: Fn.Code<A, B>, -x: A) -> Data:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      {ff(x) == gg(x) : B}

def fn_eq_at_refl(-A: Data, -B: Data, +f: Fn.Code<A, B>, -x: A) -> FnEqAt(A, B, f, f, x):
  match f:
    case Fn.Code{ff}: {==}

def fn_eq_at_sym(-A: Data, -B: Data, +f: Fn.Code<A, B>, +g: Fn.Code<A, B>, -x: A,
    eq: FnEqAt(A, B, f, g, x)) -> FnEqAt(A, B, g, f, x):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      Equal.sym(B, ff(x), gg(x), eq)

def fn_eq_at_trans(-A: Data, -B: Data,
    +f: Fn.Code<A, B>, +g: Fn.Code<A, B>, +h: Fn.Code<A, B>, -x: A,
    e1: FnEqAt(A, B, f, g, x), e2: FnEqAt(A, B, g, h, x)) -> FnEqAt(A, B, f, h, x):
  match f g h:
    case Fn.Code{ff} Fn.Code{gg} Fn.Code{hh}:
      Equal.trans(B, ff(x), gg(x), hh(x), e1, e2)

def shift_fn_code(-p: Nat, -B: Data, f: Fn.Code<Index.At(1n+p), B>) -> Fn.Code<Index.At(p), B>:
  match f:
    case Fn.Code{ff}: Fn.Code{j => ff(Index.NextIndex{j})}

def fn_eq_at_unfold_shift(-p: Nat, -B: Data,
    +f: Fn.Code<Index.At(1n+p), B>, +g: Fn.Code<Index.At(1n+p), B>, -j: Index.At(p),
    eq: FnEqAt(Index.At(p), B, shift_fn_code(p, B, f), shift_fn_code(p, B, g), j)) ->
    FnEqAt(Index.At(1n+p), B, f, g, Index.NextIndex{j}):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}: eq

def fn_same_at(-A: Data, -B: Data, +f: Fn.Code<A, B>, +g: Fn.Code<A, B>,
    s: Fn.Same(A, B, f, g), +x: A) -> FnEqAt(A, B, f, g, x):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}: s(x)

def shift_fn_same(-p: Nat, -B: Data,
    +f: Fn.Code<Index.At(1n+p), B>, +g: Fn.Code<Index.At(1n+p), B>,
    s: Fn.Same(Index.At(1n+p), B, f, g)) ->
    Fn.Same(Index.At(p), B, shift_fn_code(p, B, f), shift_fn_code(p, B, g)):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      j => s(Index.NextIndex{j})

def shift_fn_same_copies(+k: Nat, +p: Nat, -B: Data,
    +f: Fn.Code<Index.At(1n+p), B>, +g: Fn.Code<Index.At(1n+p), B>,
    cs: Invariance.Copies(Fn.Same(Index.At(1n+p), B, f, g), k)) ->
    Invariance.Copies(Fn.Same(Index.At(p), B, shift_fn_code(p, B, f), shift_fn_code(p, B, g)), k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match cs:
        case (hd, tl):
          (shift_fn_same(p, B, f, g, hd), shift_fn_same_copies(r, p, B, f, g, tl))

def FnPointwiseEq(n: Nat, -B: Data,
    f: Fn.Code<Index.At(n), B>, g: Fn.Code<Index.At(n), B>) -> Data:
  match n:
    case 0n: Unit
    case 1n+p:
      Support.PairD<
        FnEqAt(Index.At(1n+p), B, f, g, Index.ZeroIndex{}),
        FnPointwiseEq(p, B, shift_fn_code(p, B, f), shift_fn_code(p, B, g))>

def fn_pointwise_eq_refl(+n: Nat, -B: Data, +f: Fn.Code<Index.At(n), B>) ->
    FnPointwiseEq(n, B, f, f):
  match n:
    case 0n: Unit{}
    case 1n+p:
      Support.PairD{
        fn_eq_at_refl(Index.At(1n+p), B, f, Index.ZeroIndex{}),
        fn_pointwise_eq_refl(p, B, shift_fn_code(p, B, f))}

def fn_pointwise_eq_sym(+n: Nat, -B: Data,
    +f: Fn.Code<Index.At(n), B>, +g: Fn.Code<Index.At(n), B>,
    pw: FnPointwiseEq(n, B, f, g)) -> FnPointwiseEq(n, B, g, f):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match pw:
        case Support.PairD{hd, tl}:
          Support.PairD{
            fn_eq_at_sym(Index.At(1n+p), B, f, g, Index.ZeroIndex{}, hd),
            fn_pointwise_eq_sym(p, B, shift_fn_code(p, B, f), shift_fn_code(p, B, g), tl)}

def fn_pointwise_eq_trans(+n: Nat, -B: Data,
    +f: Fn.Code<Index.At(n), B>, +g: Fn.Code<Index.At(n), B>, +h: Fn.Code<Index.At(n), B>,
    p1: FnPointwiseEq(n, B, f, g), p2: FnPointwiseEq(n, B, g, h)) ->
    FnPointwiseEq(n, B, f, h):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match p1 p2:
        case Support.PairD{h1, t1} Support.PairD{h2, t2}:
          Support.PairD{
            fn_eq_at_trans(Index.At(1n+p), B, f, g, h, Index.ZeroIndex{}, h1, h2),
            fn_pointwise_eq_trans(p, B,
              shift_fn_code(p, B, f), shift_fn_code(p, B, g), shift_fn_code(p, B, h),
              t1, t2)}

def fn_pointwise_eq_get(+n: Nat, -B: Data,
    +f: Fn.Code<Index.At(n), B>, +g: Fn.Code<Index.At(n), B>,
    pw: FnPointwiseEq(n, B, f, g), +i: Index.At(n)) -> FnEqAt(Index.At(n), B, f, g, i):
  match n:
    case 0n: Index.absurd(FnEqAt(Index.At(0n), B, f, g, i), i)
    case 1n+p:
      match pw:
        case Support.PairD{hd, tl}:
          match i:
            case Index.ZeroIndex{}: hd
            case Index.NextIndex{j}:
              fn_eq_at_unfold_shift(p, B, f, g, j,
                fn_pointwise_eq_get(p, B, shift_fn_code(p, B, f), shift_fn_code(p, B, g), tl, j))

def fn_same_of_pointwise(+n: Nat, -B: Data,
    +f: Fn.Code<Index.At(n), B>, +g: Fn.Code<Index.At(n), B>,
    +pw: FnPointwiseEq(n, B, f, g)) -> Fn.Same(Index.At(n), B, f, g):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      i => fn_pointwise_eq_get(n, B, Fn.Code{ff}, Fn.Code{gg}, pw, i)

def fn_pointwise_eq_of_copies(+n: Nat, -B: Data,
    +f: Fn.Code<Index.At(n), B>, +g: Fn.Code<Index.At(n), B>,
    cs: Invariance.Copies(Fn.Same(Index.At(n), B, f, g), n)) ->
    FnPointwiseEq(n, B, f, g):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          Support.PairD{
            fn_same_at(Index.At(1n+p), B, f, g, hd, Index.ZeroIndex{}),
            fn_pointwise_eq_of_copies(p, B, shift_fn_code(p, B, f), shift_fn_code(p, B, g),
              shift_fn_same_copies(p, p, B, f, g, tl))}

# Pure copyable pointwise equality between two support diagrams.
# [impl->req~clafer-constraint-predicates~1]
def GraphPointwiseEq(+s: Support.Support, -U: Data,
    d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>) -> Data:
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      Support.PairD<
        FnPointwiseEq(Support.class_count(s), Vertex.Code<U>, v1, v2),
        FnPointwiseEq(Support.map_count(s), Arrow.Code<U>, e1, e2)>

def graph_pointwise_eq_refl(+s: Support.Support, -U: Data,
    +d: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>) ->
    GraphPointwiseEq(s, U, d, d):
  match d:
    case Graph.Code{v, e}:
      Support.PairD{
        fn_pointwise_eq_refl(Support.class_count(s), Vertex.Code<U>, v),
        fn_pointwise_eq_refl(Support.map_count(s), Arrow.Code<U>, e)}

def graph_pointwise_eq_of_eq(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    eq: {d1 == d2 : Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>}) ->
    GraphPointwiseEq(s, U, d1, d2):
  %eq : GraphPointwiseEq(s, U, d1, _)
  graph_pointwise_eq_refl(s, U, d1)

def graph_pointwise_eq_sym(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    pw: GraphPointwiseEq(s, U, d1, d2)) -> GraphPointwiseEq(s, U, d2, d1):
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      match pw:
        case Support.PairD{vp, ep}:
          Support.PairD{
            fn_pointwise_eq_sym(Support.class_count(s), Vertex.Code<U>, v1, v2, vp),
            fn_pointwise_eq_sym(Support.map_count(s), Arrow.Code<U>, e1, e2, ep)}

def graph_pointwise_eq_trans(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d3: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    p12: GraphPointwiseEq(s, U, d1, d2),
    p23: GraphPointwiseEq(s, U, d2, d3)) -> GraphPointwiseEq(s, U, d1, d3):
  match d1 d2 d3:
    case Graph.Code{v1, e1} Graph.Code{v2, e2} Graph.Code{v3, e3}:
      match p12 p23:
        case Support.PairD{vp1, ep1} Support.PairD{vp2, ep2}:
          Support.PairD{
            fn_pointwise_eq_trans(Support.class_count(s), Vertex.Code<U>, v1, v2, v3, vp1, vp2),
            fn_pointwise_eq_trans(Support.map_count(s), Arrow.Code<U>, e1, e2, e3, ep1, ep2)}

def graph_same_of_graph_pointwise_eq(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +pw: GraphPointwiseEq(s, U, d1, d2)) ->
    Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2):
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      match pw:
        case Support.PairD{vp, ep}:
          (fn_same_of_pointwise(Support.class_count(s), Vertex.Code<U>, v1, v2, vp),
           fn_same_of_pointwise(Support.map_count(s), Arrow.Code<U>, e1, e2, ep))

def copies_graph_same_of_graph_pointwise_eq(+k: Nat, +s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +pw: GraphPointwiseEq(s, U, d1, d2)) ->
    Invariance.Copies(
      Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      (graph_same_of_graph_pointwise_eq(s, U, d1, d2, pw),
       copies_graph_same_of_graph_pointwise_eq(p, s, U, d1, d2, pw))

def graph_same_v_proj(-V: Data, -E: Data, -W: Data, -F: Data,
    +d1: Graph.Code<V, E, W, F>, +d2: Graph.Code<V, E, W, F>,
    gs: Graph.Same(V, E, W, F, d1, d2)) ->
    Fn.Same(V, W, Graph.vertex_code(V, E, W, F, d1), Graph.vertex_code(V, E, W, F, d2)):
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      match gs:
        case (fv, fe): fv

def graph_same_e_proj(-V: Data, -E: Data, -W: Data, -F: Data,
    +d1: Graph.Code<V, E, W, F>, +d2: Graph.Code<V, E, W, F>,
    gs: Graph.Same(V, E, W, F, d1, d2)) ->
    Fn.Same(E, F, Graph.edge_code(V, E, W, F, d1), Graph.edge_code(V, E, W, F, d2)):
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      match gs:
        case (fv, fe): fe

def copies_graph_same_v_proj(+k: Nat, -V: Data, -E: Data, -W: Data, -F: Data,
    +d1: Graph.Code<V, E, W, F>, +d2: Graph.Code<V, E, W, F>,
    cs: Invariance.Copies(Graph.Same(V, E, W, F, d1, d2), k)) ->
    Invariance.Copies(
      Fn.Same(V, W, Graph.vertex_code(V, E, W, F, d1), Graph.vertex_code(V, E, W, F, d2)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (graph_same_v_proj(V, E, W, F, d1, d2, hd),
           copies_graph_same_v_proj(p, V, E, W, F, d1, d2, tl))

def copies_graph_same_e_proj(+k: Nat, -V: Data, -E: Data, -W: Data, -F: Data,
    +d1: Graph.Code<V, E, W, F>, +d2: Graph.Code<V, E, W, F>,
    cs: Invariance.Copies(Graph.Same(V, E, W, F, d1, d2), k)) ->
    Invariance.Copies(
      Fn.Same(E, F, Graph.edge_code(V, E, W, F, d1), Graph.edge_code(V, E, W, F, d2)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (graph_same_e_proj(V, E, W, F, d1, d2, hd),
           copies_graph_same_e_proj(p, V, E, W, F, d1, d2, tl))

def graph_pointwise_eq_of_split(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    pair: Invariance.Copies(
            Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2),
            Support.class_count(s)) &
          Invariance.Copies(
            Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2),
            Support.map_count(s))) ->
    GraphPointwiseEq(s, U, d1, d2):
  match d1 d2:
    case Graph.Code{v1, e1} Graph.Code{v2, e2}:
      match pair:
        case (gv, ge):
          Support.PairD{
            fn_pointwise_eq_of_copies(Support.class_count(s), Vertex.Code<U>, v1, v2,
              copies_graph_same_v_proj(Support.class_count(s),
                Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
                Graph.Code{v1, e1}, Graph.Code{v2, e2}, gv)),
            fn_pointwise_eq_of_copies(Support.map_count(s), Arrow.Code<U>, e1, e2,
              copies_graph_same_e_proj(Support.map_count(s),
                Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
                Graph.Code{v1, e1}, Graph.Code{v2, e2}, ge))}

def graph_pointwise_eq_of_copies(+s: Support.Support, -U: Data,
    +d1: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    +d2: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>,
    cs: Invariance.Copies(
          Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2),
          Nat.add(Support.class_count(s), Support.map_count(s)))) ->
    GraphPointwiseEq(s, U, d1, d2):
  graph_pointwise_eq_of_split(s, U, d1, d2,
    Invariance.split_copies(
      Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>, d1, d2),
      Support.class_count(s), Support.map_count(s), cs))

def model_pointwise_eq_of_graph_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +gpw: GraphPointwiseEq(s, U, Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2))) ->
    Invariance.ModelPointwiseEq(s, U, m1, m2):
  Invariance.model_pointwise_eq_of_graph_same(s, U, m1, m2,
    copies_graph_same_of_graph_pointwise_eq(
      Nat.add(Support.class_count(s), Support.map_count(s)),
      s, U, Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2), gpw))

def model_pointwise_eq_of_graph_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +eq: {Binding.to_graph_code(s, U, m1) == Binding.to_graph_code(s, U, m2) :
      Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>}) ->
    Invariance.ModelPointwiseEq(s, U, m1, m2):
  model_pointwise_eq_of_graph_pointwise_eq(s, U, m1, m2,
    graph_pointwise_eq_of_eq(s, U,
      Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2), eq))

# ============================================================================
# 4. Primitive predicate meaning, Witness interpretation, and PredicateCert
# ============================================================================

# Each occurrence's primitive meaning packages admissibility, coherence, and
# independent source truth for a literal support model code matching `diagram`.
# The integer realization `r` is fixed independently of truth.
# [impl->req~clafer-constraint-predicates~1]
type PrimitiveMeaning<-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    -diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>> is Type:
  PrimitiveMeaning{
    +model: Binding.ModelCode<Constraint.constraint_support(q), U>,
    +same: {Binding.to_graph_code(Constraint.constraint_support(q), U, model) == diagram :
      Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                 Support.Edge(Constraint.constraint_support(q)),
                 Vertex.Code<U>, Arrow.Code<U>>},
    binding: Binding.IntegerBinding<Constraint.constraint_support(q), U, r, model>,
    coherent: Invariance.Coherent(Constraint.constraint_support(q), U, model),
    holds: ConstraintHolds(U, q, doms, r, model)
  }

# [proof->req~clafer-constraint-predicates~1]
def primitive_meaning_of(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(q), U, r, m>,
    coherent: Invariance.Coherent(Constraint.constraint_support(q), U, m),
    holds: ConstraintHolds(U, q, doms, r, m)) ->
    PrimitiveMeaning<U, q, doms, r,
      Binding.to_graph_code(Constraint.constraint_support(q), U, m)>:
  PrimitiveMeaning{m, {==}, binding, coherent, holds}

# Exact extraction on PrimitiveMeaning: literal Data equality supplies
# ModelPointwiseEq with zero extra copies.
# [proof->req~clafer-constraint-predicates~1]
def primitive_meaning_to(-U: Data, +q: Constraint.Constraint,
    +doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    +r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>,
    pm: PrimitiveMeaning<U, q, doms, r,
          Binding.to_graph_code(Constraint.constraint_support(q), U, m)>) ->
    ConstraintHolds(U, q, doms, r, m):
  match pm:
    case PrimitiveMeaning{m0, same, binding0, coherent0, holds0}:
      +s: Support.Support = Constraint.constraint_support(q)
      +pw: Invariance.ModelPointwiseEq(s, U, m0, m) =
        model_pointwise_eq_of_graph_eq(s, U, m0, m, same)
      constraint_holds_congr_to(U, q, doms, r, r, {==}, m0, m, pw, holds0)

# Indexed family of primitive predicate meanings over Constraint.SigVertices/SigEdges.
# Matches Compile.extra_vertices / Compile.extra_edges definitionally.
# [impl->req~clafer-constraint-predicates~1]
def primitive_family(-I: Data,
    -qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>,
    i: I,
    diagram: Graph.Code<Constraint.SigVertices(I, qs, i), Constraint.SigEdges(I, qs, i),
      Vertex.Code<U>, Arrow.Code<U>>) -> Type:
  PrimitiveMeaning<U, qs(i), doms(i), r, diagram>

# Extensional DPGraph predicate meaning for a family of resolved constraints.
# Mirrors Clafer.Constraints.predicateInterpretation.meaning (SoSyM §6.2.2, D.4, B.5).
# [impl->req~clafer-constraint-predicates~1]
def predicate_meaning(-I: Data,
    -qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>,
    i: I,
    diagram: Graph.Code<Constraint.SigVertices(I, qs, i), Constraint.SigEdges(I, qs, i),
      Vertex.Code<U>, Arrow.Code<U>>) -> Type:
  Witness.Evidence<I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
    Vertex.Code<U>, Arrow.Code<U>, primitive_family(I, qs, doms, U, r), i, diagram>

# Single-constraint extensional predicate meaning.
# [impl->req~clafer-constraint-predicates~1]
def ConstraintMeaning(-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                        Support.Edge(Constraint.constraint_support(q)),
                        Vertex.Code<U>, Arrow.Code<U>>) -> Type:
  predicate_meaning(Unit, u => q, u => doms, U, r, Unit{}, diagram)

# [proof->req~clafer-constraint-predicates~1]
def predicate_respects(-I: Data,
    -qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>) ->
    Diagram.Extensional(I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
      Vertex.Code<U>, Arrow.Code<U>, predicate_meaning(I, qs, doms, U, r)):
  Witness.respects(I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
    Vertex.Code<U>, Arrow.Code<U>, primitive_family(I, qs, doms, U, r))

# Derived DPGraph interpretation over the ambient presentation graph.
# Mirrors Clafer.Constraints.predicateInterpretation (SoSyM §6.2.2, D.4, B.5).
# [impl->req~clafer-constraint-predicates~1]
def predicate_interpretation(-I: Data,
    -qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>) ->
    Semantics.Interpretation<I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
      Vertex.Code<U>, Arrow.Code<U>>:
  Witness.interpretation(I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
    Vertex.Code<U>, Arrow.Code<U>,
    AmbientBinding.shape(U), AmbientBinding.shape_valid(U),
    primitive_family(I, qs, doms, U, r))

# Backward direction of predicate_meaning_iff: admissible coherent source truth
# introduces the extensional DPGraph predicate meaning at `to_graph_code(m)`.
# [proof->req~clafer-constraint-predicates~1]
def predicate_meaning_of(-I: Data,
    qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>, +i: I,
    +m: Binding.ModelCode<Constraint.constraint_support(qs(i)), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(qs(i)), U, r, m>,
    coherent: Invariance.Coherent(Constraint.constraint_support(qs(i)), U, m),
    holds: ConstraintHolds(U, qs(i), doms(i), r, m)) ->
    predicate_meaning(I, qs, doms, U, r, i,
      Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m)):
  Witness.introduce(I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
    Vertex.Code<U>, Arrow.Code<U>, primitive_family(I, qs, doms, U, r), i,
    Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m),
    PrimitiveMeaning{m, {==}, binding, coherent, holds})

def constraint_meaning_of(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(q), U, r, m>,
    coherent: Invariance.Coherent(Constraint.constraint_support(q), U, m),
    holds: ConstraintHolds(U, q, doms, r, m)) ->
    ConstraintMeaning(U, q, doms, r,
      Binding.to_graph_code(Constraint.constraint_support(q), U, m)):
  predicate_meaning_of(Unit, u => q, u => doms, U, r, Unit{}, m, binding, coherent, holds)

# Retained unpacked witness for direct elimination from raw Witness.Evidence
# (mirrors FormalCD/vc/Meaning.bend Retained / retain).
type RetainedMeaning<-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    -target: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                        Support.Edge(Constraint.constraint_support(q)),
                        Vertex.Code<U>, Arrow.Code<U>>> is Type:
  RetainedMeaning{
    +model: Binding.ModelCode<Constraint.constraint_support(q), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(q), U, r, model>,
    coherent: Invariance.Coherent(Constraint.constraint_support(q), U, model),
    holds: ConstraintHolds(U, q, doms, r, model),
    equal: Graph.Same(Support.Vertex(Constraint.constraint_support(q)),
                      Support.Edge(Constraint.constraint_support(q)),
                      Vertex.Code<U>, Arrow.Code<U>,
                      Binding.to_graph_code(Constraint.constraint_support(q), U, model),
                      target)
  }

def compose_graph_eq_same(-V: Data, -E: Data, -W: Data, -F: Data,
    -d0: Graph.Code<V, E, W, F>, -diagram: Graph.Code<V, E, W, F>, -binding: Graph.Code<V, E, W, F>,
    same_eq: {d0 == diagram : Graph.Code<V, E, W, F>}) ->
    Graph.Same(V, E, W, F, diagram, binding) -> Graph.Same(V, E, W, F, d0, binding):
  %same_eq : Graph.Same(V, E, W, F, _, binding) -> Graph.Same(V, E, W, F, d0, binding)
  equal => equal

def retain_primitive(-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    -binding: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    -diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    pm: PrimitiveMeaning<U, q, doms, r, diagram>,
    equal: Graph.Same(Support.Vertex(Constraint.constraint_support(q)),
                      Support.Edge(Constraint.constraint_support(q)),
                      Vertex.Code<U>, Arrow.Code<U>, diagram, binding)) ->
    RetainedMeaning<U, q, doms, r, binding>:
  match pm:
    case PrimitiveMeaning{m0, same_eq, b0, c0, h0}:
      RetainedMeaning{
        m0, b0, c0, h0,
        compose_graph_eq_same(
          Support.Vertex(Constraint.constraint_support(q)),
          Support.Edge(Constraint.constraint_support(q)),
          Vertex.Code<U>, Arrow.Code<U>,
          Binding.to_graph_code(Constraint.constraint_support(q), U, m0),
          diagram, binding, same_eq, equal)}

# [proof->req~clafer-constraint-predicates~1]
def retain_predicate_meaning(-I: Data,
    -qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>, -i: I,
    -binding: Graph.Code<Constraint.SigVertices(I, qs, i), Constraint.SigEdges(I, qs, i),
      Vertex.Code<U>, Arrow.Code<U>>,
    ev: predicate_meaning(I, qs, doms, U, r, i, binding)) ->
    RetainedMeaning<U, qs(i), doms(i), r, binding>:
  match ev:
    case Witness.Evidence{diagram, pm, equal}:
      retain_primitive(U, qs(i), doms(i), r, binding, diagram, pm, equal)

def retain_constraint_meaning(-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    -binding: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    ev: ConstraintMeaning(U, q, doms, r, binding)) ->
    RetainedMeaning<U, q, doms, r, binding>:
  retain_predicate_meaning(Unit, u => q, u => doms, U, r, Unit{}, binding, ev)

# Extensional certificate retaining copyable finite pointwise diagram equality
# so `predicate_meaning_to` can transport across every support vertex and map
# (analogue of VC.Certificate, GroupSemantics.Certificate, and Realization.FieldCert).
# [impl->req~clafer-constraint-predicates~1]
type PredicateCert<-U: Data, -q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    -binding: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>> is Type:
  PredicateCert{
    +diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    primitive: PrimitiveMeaning<U, q, doms, r, diagram>,
    +graph_eq: GraphPointwiseEq(Constraint.constraint_support(q), U, diagram, binding)
  }

def cert_of_primitive(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    pm: PrimitiveMeaning<U, q, doms, r, diagram>) ->
    PredicateCert<U, q, doms, r, diagram>:
  PredicateCert{
    diagram, pm,
    graph_pointwise_eq_refl(Constraint.constraint_support(q), U, diagram)}

def cert_of_copies(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +diagram: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    +binding: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    pm: PrimitiveMeaning<U, q, doms, r, diagram>,
    cs: Invariance.Copies(
          Graph.Same(Support.Vertex(Constraint.constraint_support(q)),
                     Support.Edge(Constraint.constraint_support(q)),
                     Vertex.Code<U>, Arrow.Code<U>, diagram, binding),
          Nat.add(Support.class_count(Constraint.constraint_support(q)),
                  Support.map_count(Constraint.constraint_support(q))))) ->
    PredicateCert<U, q, doms, r, binding>:
  PredicateCert{
    diagram, pm,
    graph_pointwise_eq_of_copies(Constraint.constraint_support(q), U, diagram, binding, cs)}

# [proof->req~clafer-constraint-predicates~1]
def predicate_cert_of(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(q), U, r, m>,
    coherent: Invariance.Coherent(Constraint.constraint_support(q), U, m),
    holds: ConstraintHolds(U, q, doms, r, m)) ->
    PredicateCert<U, q, doms, r,
      Binding.to_graph_code(Constraint.constraint_support(q), U, m)>:
  cert_of_primitive(U, q, doms, r,
    Binding.to_graph_code(Constraint.constraint_support(q), U, m),
    PrimitiveMeaning{m, {==}, binding, coherent, holds})

def predicate_cert_of_indexed(-I: Data,
    qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>, +i: I,
    +m: Binding.ModelCode<Constraint.constraint_support(qs(i)), U>,
    binding: Binding.IntegerBinding<Constraint.constraint_support(qs(i)), U, r, m>,
    coherent: Invariance.Coherent(Constraint.constraint_support(qs(i)), U, m),
    holds: ConstraintHolds(U, qs(i), doms(i), r, m)) ->
    PredicateCert<U, qs(i), doms(i), r,
      Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m)>:
  predicate_cert_of(U, qs(i), doms(i), r, m, binding, coherent, holds)

def cert_transport(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +b1: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                    Support.Edge(Constraint.constraint_support(q)),
                    Vertex.Code<U>, Arrow.Code<U>>,
    +b2: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                    Support.Edge(Constraint.constraint_support(q)),
                    Vertex.Code<U>, Arrow.Code<U>>,
    +gpw: GraphPointwiseEq(Constraint.constraint_support(q), U, b1, b2),
    cert: PredicateCert<U, q, doms, r, b1>) ->
    PredicateCert<U, q, doms, r, b2>:
  match cert:
    case PredicateCert{diagram, pm, eq0}:
      PredicateCert{
        diagram, pm,
        graph_pointwise_eq_trans(Constraint.constraint_support(q), U, diagram, b1, b2, eq0, gpw)}

def cert_transport_copies(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +b1: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                    Support.Edge(Constraint.constraint_support(q)),
                    Vertex.Code<U>, Arrow.Code<U>>,
    +b2: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                    Support.Edge(Constraint.constraint_support(q)),
                    Vertex.Code<U>, Arrow.Code<U>>,
    cs: Invariance.Copies(
          Graph.Same(Support.Vertex(Constraint.constraint_support(q)),
                     Support.Edge(Constraint.constraint_support(q)),
                     Vertex.Code<U>, Arrow.Code<U>, b1, b2),
          Nat.add(Support.class_count(Constraint.constraint_support(q)),
                  Support.map_count(Constraint.constraint_support(q)))),
    cert: PredicateCert<U, q, doms, r, b1>) ->
    PredicateCert<U, q, doms, r, b2>:
  cert_transport(U, q, doms, r, b1, b2,
    graph_pointwise_eq_of_copies(Constraint.constraint_support(q), U, b1, b2, cs), cert)

# [proof->req~clafer-constraint-predicates~1]
def cert_to_meaning(-I: Data,
    qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>, +i: I,
    +binding: Graph.Code<Constraint.SigVertices(I, qs, i), Constraint.SigEdges(I, qs, i),
      Vertex.Code<U>, Arrow.Code<U>>,
    cert: PredicateCert<U, qs(i), doms(i), r, binding>) ->
    predicate_meaning(I, qs, doms, U, r, i, binding):
  match cert:
    case PredicateCert{diagram, pm, gpw}:
      Witness.Evidence{
        diagram, pm,
        graph_same_of_graph_pointwise_eq(Constraint.constraint_support(qs(i)), U, diagram, binding, gpw)}

# [proof->req~clafer-constraint-predicates~1]
def predicate_meaning_of_cert(-I: Data,
    qs: @i: I -> Constraint.Constraint,
    -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, -r: R.Code<U>, +i: I,
    +binding: Graph.Code<Constraint.SigVertices(I, qs, i), Constraint.SigEdges(I, qs, i),
      Vertex.Code<U>, Arrow.Code<U>>,
    cert: PredicateCert<U, qs(i), doms(i), r, binding>) ->
    predicate_meaning(I, qs, doms, U, r, i, binding):
  cert_to_meaning(I, qs, doms, U, r, i, binding, cert)

def constraint_meaning_of_cert(-U: Data, +q: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    -r: R.Code<U>,
    +binding: Graph.Code<Support.Vertex(Constraint.constraint_support(q)),
                         Support.Edge(Constraint.constraint_support(q)),
                         Vertex.Code<U>, Arrow.Code<U>>,
    cert: PredicateCert<U, q, doms, r, binding>) ->
    ConstraintMeaning(U, q, doms, r, binding):
  cert_to_meaning(Unit, u => q, u => doms, U, r, Unit{}, binding, cert)

# Forward direction of predicate_meaning_iff: any extensional certificate at
# `to_graph_code(m)` implies independent `ConstraintHolds` on `m`.
# [proof->req~clafer-constraint-predicates~1]
def predicate_cert_to(-U: Data, +q: Constraint.Constraint,
    +doms: Constraint.Domains<Constraint.constraint_support(q), Constraint.constraint_locals(q)>,
    +r: R.Code<U>,
    +m: Binding.ModelCode<Constraint.constraint_support(q), U>,
    cert: PredicateCert<U, q, doms, r,
            Binding.to_graph_code(Constraint.constraint_support(q), U, m)>) ->
    ConstraintHolds(U, q, doms, r, m):
  match cert:
    case PredicateCert{diagram, pm, gpw}:
      match pm:
        case PrimitiveMeaning{m0, same_eq, binding0, coherent0, holds0}:
          +s: Support.Support = Constraint.constraint_support(q)
          +gpw0: GraphPointwiseEq(s, U, Binding.to_graph_code(s, U, m0), diagram) =
            graph_pointwise_eq_of_eq(s, U, Binding.to_graph_code(s, U, m0), diagram, same_eq)
          +gpw_full: GraphPointwiseEq(s, U, Binding.to_graph_code(s, U, m0), Binding.to_graph_code(s, U, m)) =
            graph_pointwise_eq_trans(s, U,
              Binding.to_graph_code(s, U, m0), diagram, Binding.to_graph_code(s, U, m), gpw0, gpw)
          +mpw: Invariance.ModelPointwiseEq(s, U, m0, m) =
            model_pointwise_eq_of_graph_pointwise_eq(s, U, m0, m, gpw_full)
          constraint_holds_congr_to(U, q, doms, r, r, {==}, m0, m, mpw, holds0)

# [proof->req~clafer-constraint-predicates~1]
def predicate_meaning_to(-I: Data,
    qs: @i: I -> Constraint.Constraint,
    doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>,
    -U: Data, +r: R.Code<U>, +i: I,
    +m: Binding.ModelCode<Constraint.constraint_support(qs(i)), U>,
    cert: PredicateCert<U, qs(i), doms(i), r,
            Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m)>) ->
    ConstraintHolds(U, qs(i), doms(i), r, m):
  predicate_cert_to(U, qs(i), doms(i), r, m, cert)
