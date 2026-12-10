import Base
import ./Arith.bend as Arith
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.2–D.4 and adopted empty-collection extension (#134):
# pure Data footprint observers for extents and maps read by a resolved
# expression, plus positive tree size for affine resource splitting.

# Decidable equality on finite support indices `Index.At(n)`.
def idx_eq(+n: Nat, a: Index.At(n), b: Index.At(n)) -> Bool:
  match n:
    case 0n: Empty.absurd(Bool, a)
    case 1n+p:
      match a b:
        case Index.ZeroIndex{} Index.ZeroIndex{}: True{}
        case Index.ZeroIndex{} Index.NextIndex{j}: False{}
        case Index.NextIndex{i} Index.ZeroIndex{}: False{}
        case Index.NextIndex{i} Index.NextIndex{j}: idx_eq(p, i, j)

def idx_eq_refl(+n: Nat, +a: Index.At(n)) -> {idx_eq(n, a, a) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({idx_eq(0n, a, a) == True{} : Bool}, a)
    case 1n+p:
      match a:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{i}: idx_eq_refl(p, i)

def idx_eq_sound(+n: Nat, +a: Index.At(n), +b: Index.At(n),
    eq: {idx_eq(n, a, b) == True{} : Bool}) -> {a == b : Index.At(n)}:
  match n:
    case 0n: Empty.absurd({a == b : Index.At(0n)}, a)
    case 1n+p:
      match a b:
        case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
        case Index.ZeroIndex{} Index.NextIndex{j}:
          Empty.absurd({Index.ZeroIndex{} == Index.NextIndex{j} : Index.At(1n+p)}, Logic.false_true(eq))
        case Index.NextIndex{i} Index.ZeroIndex{}:
          Empty.absurd({Index.NextIndex{i} == Index.ZeroIndex{} : Index.At(1n+p)}, Logic.false_true(eq))
        case Index.NextIndex{i} Index.NextIndex{j}:
          Equal.cong(Index.At(p), Index.At(1n+p), x => Index.NextIndex{x}, i, j, idx_eq_sound(p, i, j, eq))

def idx_eq_complete(+n: Nat, +a: Index.At(n), -b: Index.At(n),
    same: {a == b : Index.At(n)}) -> {idx_eq(n, a, b) == True{} : Bool}:
  %same : {idx_eq(n, a, _) == True{} : Bool}
  idx_eq_refl(n, a)

# Object extents read by a resolved expression body (Clafer.Constraints.Expr.extents).
# [impl->req~clafer-constraint-denotation~1]
def observes_extent(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>, +v: Support.Vertex(s)) -> Bool:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: False{}
    case Expr.IntegerExpr{value, ty_eq}: False{}
    case Expr.EmptyExpr{shape, ty_eq}: False{}
    case Expr.ThisExpr{ty_eq}: False{}
    case Expr.ExtentExpr{w, ty_eq}: idx_eq(Support.class_count(s), w, v)
    case Expr.VarExpr{vertex, var, ty_eq}: False{}
    case Expr.MapExpr{edge, ty_eq}: False{}
    case Expr.AndExpr{left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.BooleanTy{}, left, v),
        observes_extent(s, ctx, Scope.BooleanTy{}, right, v))
    case Expr.NotExpr{arg, ty_eq}:
      observes_extent(s, ctx, Scope.BooleanTy{}, arg, v)
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, arg_ty, left, v),
        observes_extent(s, ctx, arg_ty, right, v))
    case Expr.LessExpr{left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.IntegerTy{}, left, v),
        observes_extent(s, ctx, Scope.IntegerTy{}, right, v))
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.IntegerTy{}, left, v),
        observes_extent(s, ctx, Scope.IntegerTy{}, right, v))
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
      observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg, v)
    case Expr.CardinalityExpr{shape, arg, ty_eq}:
      observes_extent(s, ctx, Scope.CollectionTy{shape}, arg, v)
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.CollectionTy{shape}, left, v),
        observes_extent(s, ctx, Scope.CollectionTy{shape}, right, v))
    case Expr.SubsetExpr{shape, left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.CollectionTy{shape}, left, v),
        observes_extent(s, ctx, Scope.CollectionTy{shape}, right, v))
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base, v),
        observes_extent(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, v))
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left, v),
        observes_extent(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right, v))
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg, v)
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      observes_extent(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg, v)
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      Arith.bor(
        observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
        observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v))

# Map occurrences read by a resolved expression body (Clafer.Constraints.Expr.maps).
# [impl->req~clafer-constraint-denotation~1]
def observes_map(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>, +edge: Support.Edge(s)) -> Bool:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: False{}
    case Expr.IntegerExpr{value, ty_eq}: False{}
    case Expr.EmptyExpr{shape, ty_eq}: False{}
    case Expr.ThisExpr{ty_eq}: False{}
    case Expr.ExtentExpr{vertex, ty_eq}: False{}
    case Expr.VarExpr{vertex, var, ty_eq}: False{}
    case Expr.MapExpr{f, ty_eq}: idx_eq(Support.map_count(s), f, edge)
    case Expr.AndExpr{left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.BooleanTy{}, left, edge),
        observes_map(s, ctx, Scope.BooleanTy{}, right, edge))
    case Expr.NotExpr{arg, ty_eq}:
      observes_map(s, ctx, Scope.BooleanTy{}, arg, edge)
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, arg_ty, left, edge),
        observes_map(s, ctx, arg_ty, right, edge))
    case Expr.LessExpr{left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.IntegerTy{}, left, edge),
        observes_map(s, ctx, Scope.IntegerTy{}, right, edge))
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.IntegerTy{}, left, edge),
        observes_map(s, ctx, Scope.IntegerTy{}, right, edge))
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
      observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg, edge)
    case Expr.CardinalityExpr{shape, arg, ty_eq}:
      observes_map(s, ctx, Scope.CollectionTy{shape}, arg, edge)
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.CollectionTy{shape}, left, edge),
        observes_map(s, ctx, Scope.CollectionTy{shape}, right, edge))
    case Expr.SubsetExpr{shape, left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.CollectionTy{shape}, left, edge),
        observes_map(s, ctx, Scope.CollectionTy{shape}, right, edge))
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base, edge),
        observes_map(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, edge))
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left, edge),
        observes_map(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right, edge))
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg, edge)
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      observes_map(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg, edge)
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      Arith.bor(
        observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
        observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge))

# Positive syntactic tree size for affine resource budgeting over expressions.
# [impl->req~clafer-constraint-denotation~1]
def expr_size(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>) -> Nat:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: 1n
    case Expr.IntegerExpr{value, ty_eq}: 1n
    case Expr.EmptyExpr{shape, ty_eq}: 1n
    case Expr.ThisExpr{ty_eq}: 1n
    case Expr.ExtentExpr{w, ty_eq}: 1n
    case Expr.VarExpr{vertex, var, ty_eq}: 1n
    case Expr.MapExpr{f, ty_eq}: 1n
    case Expr.AndExpr{left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, Scope.BooleanTy{}, left), expr_size(s, ctx, Scope.BooleanTy{}, right))
    case Expr.NotExpr{arg, ty_eq}:
      1n+expr_size(s, ctx, Scope.BooleanTy{}, arg)
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, arg_ty, left), expr_size(s, ctx, arg_ty, right))
    case Expr.LessExpr{left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, Scope.IntegerTy{}, left), expr_size(s, ctx, Scope.IntegerTy{}, right))
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, Scope.IntegerTy{}, left), expr_size(s, ctx, Scope.IntegerTy{}, right))
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
      1n+expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg)
    case Expr.CardinalityExpr{shape, arg, ty_eq}:
      1n+expr_size(s, ctx, Scope.CollectionTy{shape}, arg)
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, Scope.CollectionTy{shape}, left), expr_size(s, ctx, Scope.CollectionTy{shape}, right))
    case Expr.SubsetExpr{shape, left, right, ty_eq}:
      1n+Nat.add(expr_size(s, ctx, Scope.CollectionTy{shape}, left), expr_size(s, ctx, Scope.CollectionTy{shape}, right))
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      1n+Nat.add(
        expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
        expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel))
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      1n+Nat.add(
        expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
        expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right))
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      1n+expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg)
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      1n+expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      1n+Nat.add(
        expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
        expr_size(s, binder <> ctx, Scope.BooleanTy{}, body))

# Empty collection observes no class extents and no maps (Clafer.Constraints.empty_extents / empty_maps).
# [proof->req~clafer-constraint-semantic-laws~1]
def empty_extents(-s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    -k: Scope.Collection<s>, -v: Support.Vertex(s)) ->
    {observes_extent(s, ctx, Scope.CollectionTy{k}, Expr.EmptyExpr{k, {==}}, v) == False{} : Bool}:
  {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_maps(-s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    -k: Scope.Collection<s>, -edge: Support.Edge(s)) ->
    {observes_map(s, ctx, Scope.CollectionTy{k}, Expr.EmptyExpr{k, {==}}, edge) == False{} : Bool}:
  {==}

# Direct observation witnesses for ExtentExpr and MapExpr.
# [proof->req~clafer-constraint-semantic-laws~1]
def observes_extent_self(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    +v: Support.Vertex(s)) ->
    {observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, Expr.ExtentExpr{v, {==}}, v) == True{} : Bool}:
  idx_eq_refl(Support.class_count(s), v)

# [proof->req~clafer-constraint-semantic-laws~1]
def observes_map_self(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    +edge: Support.Edge(s)) ->
    {observes_map(s, ctx, Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}},
      Expr.MapExpr{edge, {==}}, edge) == True{} : Bool}:
  idx_eq_refl(Support.map_count(s), edge)

# Every resolved expression has positive size (>= 1).
def expr_size_pos(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +e: Expr.Expr<s, ctx, ty>) -> Order.LE(1n, expr_size(s, ctx, ty, e)):
  match e:
    case Expr.BooleanExpr{value, ty_eq}: Unit{}
    case Expr.IntegerExpr{value, ty_eq}: Unit{}
    case Expr.EmptyExpr{shape, ty_eq}: Unit{}
    case Expr.ThisExpr{ty_eq}: Unit{}
    case Expr.ExtentExpr{w, ty_eq}: Unit{}
    case Expr.VarExpr{vertex, var, ty_eq}: Unit{}
    case Expr.MapExpr{f, ty_eq}: Unit{}
    case Expr.AndExpr{left, right, ty_eq}: Unit{}
    case Expr.NotExpr{arg, ty_eq}: Unit{}
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}: Unit{}
    case Expr.LessExpr{left, right, ty_eq}: Unit{}
    case Expr.ArithmeticExpr{op, left, right, ty_eq}: Unit{}
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: Unit{}
    case Expr.CardinalityExpr{shape, arg, ty_eq}: Unit{}
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}: Unit{}
    case Expr.SubsetExpr{shape, left, right, ty_eq}: Unit{}
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}: Unit{}
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}: Unit{}
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: Unit{}
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: Unit{}
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}: Unit{}
