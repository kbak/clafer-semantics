import Base
import ../constraint_denotation/Arith.bend as Arith
import ../constraint_denotation/Collection.bend as Collection
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_denotation/Footprint.bend as Footprint
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Context.bend as Context
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.2-D.4: lexical alpha-renaming of display names.
# Binder names are metadata; positional indices, fresh binder IDs, and
# singleton object bindings preserve meaning under arbitrary display-name
# transformations. Mirrors Clafer/Constraints/DenotationRenaming.lean.

# ============================================================================
# 1. Pure Data display-name transformations on Name.Name
# ============================================================================

def string_eq(a: String, b: String) -> Bool:
  match a b:
    case SNil{} SNil{}: True{}
    case SCon{Chr{x}, at} SCon{Chr{y}, bt}:
      Bool.and(U32.is_eq(x, y), string_eq(at, bt))
    case SNil{} SCon{c, bt}: False{}
    case SCon{c, at} SNil{}: False{}

def name_eq(a: Name.Name, b: Name.Name) -> Bool:
  string_eq(Name.text(a), Name.text(b))

def string_append(a: String, b: String) -> String:
  match a:
    case SNil{}: b
    case SCon{c, tail}: SCon{c, string_append(tail, b)}

def valid_append(+a: String, +b: String,
    +ha: {Name.valid(a) == True{} : Bool},
    +hb: {Name.valid(b) == True{} : Bool}) ->
    {Name.valid(string_append(a, b)) == True{} : Bool}:
  match a:
    case SNil{}: hb
    case SCon{c, tail}:
      match c:
        case Chr{n}:
          +hs: {Name.scalar(n) == True{} : Bool} =
            Scope.and_left_true(Name.scalar(n), Name.valid(tail), ha)
          +ht: {Name.valid(tail) == True{} : Bool} =
            Scope.and_right_true(Name.scalar(n), Name.valid(tail), ha)
          +hrec: {Name.valid(string_append(tail, b)) == True{} : Bool} =
            valid_append(tail, b, ht, hb)
          %Equal.sym(Bool, Name.scalar(n), True{}, hs) :
            {Bool.and(_, Name.valid(string_append(tail, b))) == True{} : Bool}
          hrec

def name_append(a: Name.Name, b: Name.Name) -> Name.Name:
  match a b:
    case Name.Name{ta, ha} Name.Name{tb, hb}:
      Name.Name{string_append(ta, tb), valid_append(ta, tb, ha, hb)}

# Pure Data display-name renaming rule (copyable across contexts and subterms).
# [impl->req~clafer-constraint-environments~1]
type RenameEntry is Data:
  RenameEntry{+from: Name.Name, +to: Name.Name}

# [impl->req~clafer-constraint-environments~1]
type Renamer is Data:
  RenameKeep{}
  RenameConst{+target: Name.Name}
  RenameTable{+entries: List<&2, RenameEntry>, +fallback: Renamer}
  RenamePrefix{+prefix: Name.Name, +inner: Renamer}
  RenameSuffix{+suffix: Name.Name, +inner: Renamer}
  RenameCompose{+outer: Renamer, +inner: Renamer}

def choose_entry(hit: Bool, to: Name.Name, rest_res: Maybe<&2, Name.Name>) -> Maybe<&2, Name.Name>:
  match hit:
    case True{}: Some{to}
    case False{}: rest_res

def lookup_entry(entries: List<&2, RenameEntry>, +n: Name.Name) -> Maybe<&2, Name.Name>:
  match entries:
    case []: None{}
    case RenameEntry{from, to} <> rest:
      choose_entry(name_eq(from, n), to, lookup_entry(rest, n))

def apply_table_hit(found: Maybe<&2, Name.Name>, fallback_res: Name.Name) -> Name.Name:
  match found:
    case Some{hit}: hit
    case None{}: fallback_res

# [impl->req~clafer-constraint-environments~1]
def apply_rename(f: Renamer, +n: Name.Name) -> Name.Name:
  match f:
    case RenameKeep{}: n
    case RenameConst{target}: target
    case RenameTable{entries, fallback}:
      apply_table_hit(lookup_entry(entries, n), apply_rename(fallback, n))
    case RenamePrefix{prefix, inner}:
      name_append(prefix, apply_rename(inner, n))
    case RenameSuffix{suffix, inner}:
      name_append(apply_rename(inner, n), suffix)
    case RenameCompose{outer, inner}:
      apply_rename(outer, apply_rename(inner, n))

# ============================================================================
# 2. Binder, context, freshness, variable, environment, and expression renaming
# ============================================================================

# [impl->req~clafer-constraint-environments~1]
def local_rename(+s: Support.Support, +f: Renamer, b: Scope.Local<s>) -> Scope.Local<s>:
  match b:
    case Scope.Local{id, name, element}:
      Scope.Local{id, apply_rename(f, name), element}

def local_rename_id(+s: Support.Support, +f: Renamer, +b: Scope.Local<s>) ->
    {Scope.local_id(s, local_rename(s, f, b)) == Scope.local_id(s, b) : Context.BinderId}:
  match b:
    case Scope.Local{id, name, element}: {==}

def local_rename_element(+s: Support.Support, +f: Renamer, +b: Scope.Local<s>) ->
    {Scope.local_element(s, local_rename(s, f, b)) == Scope.local_element(s, b) : Support.Vertex(s)}:
  match b:
    case Scope.Local{id, name, element}: {==}

# [impl->req~clafer-constraint-environments~1]
def ctx_rename(+s: Support.Support, +f: Renamer, ctx: List<&2, Scope.Local<s>>) ->
    List<&2, Scope.Local<s>>:
  match ctx:
    case []: []
    case b <> rest: local_rename(s, f, b) <> ctx_rename(s, f, rest)

# [proof->req~clafer-constraint-environments~1]
def fresh_in_rename(+s: Support.Support, +f: Renamer, +id: Context.BinderId,
    +ctx: List<&2, Scope.Local<s>>) ->
    {Scope.fresh_in(s, id, ctx_rename(s, f, ctx)) == Scope.fresh_in(s, id, ctx) : Bool}:
  match ctx:
    case []: {==}
    case old <> rest:
      match old:
        case Scope.Local{oid, name, element}:
          Equal.cong(Bool, Bool,
            b => Bool.and(Bool.not(Nat.is_eq(Context.binder_value(oid), Context.binder_value(id))), b),
            Scope.fresh_in(s, id, ctx_rename(s, f, rest)),
            Scope.fresh_in(s, id, rest),
            fresh_in_rename(s, f, id, rest))

# [impl->req~clafer-constraint-environments~1]
def var_rename(+s: Support.Support, +f: Renamer, +ctx: List<&2, Scope.Local<s>>,
    -x: Support.Vertex(s), v: Scope.Var<s, ctx, x>) ->
    Scope.Var<s, ctx_rename(s, f, ctx), x>:
  match ctx:
    case []:
      Empty.absurd(Scope.Var<s, [], x>, Env.var_closed_affine(s, x, v))
    case b <> rest:
      match v:
        case Scope.HereVar{b2, rest2, ctx_eq, elem_eq}:
          +b_eq: {b == b2 : Scope.Local<s>} =
            Equal.cong(List<&2, Scope.Local<s>>, Scope.Local<s>,
              xs => Env.list_head(Scope.Local<s>, b, xs), b <> rest, b2 <> rest2, ctx_eq)
          +elem_eq2: {Scope.local_element(s, local_rename(s, f, b)) == x : Support.Vertex(s)} =
            Equal.trans(Support.Vertex(s),
              Scope.local_element(s, local_rename(s, f, b)),
              Scope.local_element(s, b),
              x,
              local_rename_element(s, f, b),
              Equal.trans(Support.Vertex(s),
                Scope.local_element(s, b), Scope.local_element(s, b2), x,
                Equal.cong(Scope.Local<s>, Support.Vertex(s),
                  loc => Scope.local_element(s, loc), b, b2, b_eq),
                elem_eq))
          Scope.HereVar{local_rename(s, f, b), ctx_rename(s, f, rest), {==}, elem_eq2}
        case Scope.ThereVar{b2, rest2, ctx_eq, outer}:
          +rest_eq: {rest == rest2 : List<&2, Scope.Local<s>>} =
            Equal.cong(List<&2, Scope.Local<s>>, List<&2, Scope.Local<s>>,
              xs => Env.list_tail(Scope.Local<s>, xs), b <> rest, b2 <> rest2, ctx_eq)
          Scope.ThereVar{
            local_rename(s, f, b),
            ctx_rename(s, f, rest),
            {==},
            var_rename(s, f, rest, x, Env.transport_var(s, rest, rest2, x, rest_eq, outer))}

def env_vals_rename(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, vals: Env.EnvVals(U, s, ctx)) ->
    Env.EnvVals(U, s, ctx_rename(s, f, ctx)):
  match ctx:
    case []: vals
    case b <> rest:
      match vals:
        case Env.EnvCons{val, tail}:
          Env.EnvCons{val, env_vals_rename(U, s, f, rest, tail)}

# [impl->req~clafer-constraint-environments~1]
def env_rename(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, env: Env.Environment<U, s, ctx>) ->
    Env.Environment<U, s, ctx_rename(s, f, ctx)>:
  match env:
    case Env.Environment{this_obj, vals}:
      Env.Environment{this_obj, env_vals_rename(U, s, f, ctx, vals)}

def all_expr_rename_binder(+s: Support.Support, +f: Renamer, +ctx: List<&2, Scope.Local<s>>,
    -ty: Scope.Ty<s>,
    +bid: Context.BinderId, +bname: Name.Name, +bel: Support.Vertex(s),
    +fresh: {Scope.fresh_in(s, bid, ctx) == True{} : Bool},
    domain_ren: Expr.Expr<s, ctx_rename(s, f, ctx), Scope.CollectionTy{Scope.Objects{bel}}>,
    body_ren: Expr.Expr<s, Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx), Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>}) ->
    Expr.Expr<s, ctx_rename(s, f, ctx), ty>:
  +b2: Scope.Local<s> = Scope.Local{bid, apply_rename(f, bname), bel}
  +fresh2: {Scope.fresh_in(s, bid, ctx_rename(s, f, ctx)) == True{} : Bool} =
    Equal.trans(Bool,
      Scope.fresh_in(s, bid, ctx_rename(s, f, ctx)),
      Scope.fresh_in(s, bid, ctx),
      True{},
      fresh_in_rename(s, f, bid, ctx),
      fresh)
  Expr.AllExpr{b2, fresh2, domain_ren, body_ren, ty_eq}

def fits_left(+a: Nat, +b: Nat, +n: Nat, +fits: Order.LE(Nat.add(a, b), n)) -> Order.LE(a, n):
  Natural.trans(a, Nat.add(a, b), n, Widen.le_add_left(a, b), fits)

def fits_right(+a: Nat, +b: Nat, +n: Nat, +fits: Order.LE(Nat.add(a, b), n)) -> Order.LE(b, n):
  Natural.trans(b, Nat.add(a, b), n, Widen.le_add_right(a, b), fits)

def expr_rename_bounded(+s: Support.Support, +f: Renamer, +bound: Nat,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound)) ->
    Expr.Expr<s, ctx_rename(s, f, ctx), ty>:
  match bound:
    case 0n:
      Index.absurd(
        Expr.Expr<s, ctx_rename(s, f, ctx), ty>,
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          Expr.BooleanExpr{value, ty_eq}
        case Expr.IntegerExpr{value, ty_eq}:
          Expr.IntegerExpr{value, ty_eq}
        case Expr.EmptyExpr{shape, ty_eq}:
          Expr.EmptyExpr{shape, ty_eq}
        case Expr.ThisExpr{ty_eq}:
          Expr.ThisExpr{ty_eq}
        case Expr.ExtentExpr{vertex, ty_eq}:
          Expr.ExtentExpr{vertex, ty_eq}
        case Expr.VarExpr{vertex, occ, ty_eq}:
          Expr.VarExpr{vertex, var_rename(s, f, ctx, vertex, occ), ty_eq}
        case Expr.MapExpr{edge, ty_eq}:
          Expr.MapExpr{edge, ty_eq}
        case Expr.AndExpr{left, right, ty_eq}:
          Expr.AndExpr{
            expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)),
            ty_eq}
        case Expr.NotExpr{arg, ty_eq}:
          Expr.NotExpr{
            expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, arg, fits),
            ty_eq}
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          Expr.EqualExpr{arg_ty,
            expr_rename_bounded(s, f, n, ctx, arg_ty, left,
              fits_left(
                Footprint.expr_size(s, ctx, arg_ty, left),
                Footprint.expr_size(s, ctx, arg_ty, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, arg_ty, right,
              fits_right(
                Footprint.expr_size(s, ctx, arg_ty, left),
                Footprint.expr_size(s, ctx, arg_ty, right), n, fits)),
            ty_eq}
        case Expr.LessExpr{left, right, ty_eq}:
          Expr.LessExpr{
            expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)),
            ty_eq}
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          Expr.ArithmeticExpr{op,
            expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)),
            ty_eq}
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          Expr.IntegerOfExpr{vertex, primitive,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg, fits),
            ty_eq}
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          Expr.CardinalityExpr{shape,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, arg, fits),
            ty_eq}
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          Expr.SetOpExpr{op, shape,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)),
            ty_eq}
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          Expr.SubsetExpr{shape,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)),
            ty_eq}
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          Expr.ImageExpr{src, dst,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{src}}, base,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel), n, fits)),
            ty_eq}
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          Expr.JoinExpr{x, y, z,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left,
              fits_left(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right), n, fits)),
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right,
              fits_right(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right), n, fits)),
            ty_eq}
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          Expr.WidenObjectsExpr{src, dst, widen,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg, fits),
            ty_eq}
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg, fits),
            ty_eq}
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          match binder:
            case Scope.Local{bid, bname, bel}:
              all_expr_rename_binder(s, f, ctx, ty, bid, bname, bel, fresh,
                expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain,
                  fits_left(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain),
                    Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n, fits)),
                expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body,
                  fits_right(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain),
                    Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n, fits)),
                ty_eq)

# [impl->req~clafer-constraint-denotation~1]
def expr_rename(+s: Support.Support, +f: Renamer, +ctx: List<&2, Scope.Local<s>>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) ->
    Expr.Expr<s, ctx_rename(s, f, ctx), ty>:
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  expr_rename_bounded(s, f, sz, ctx, ty, e, Order.refl(sz))

# ============================================================================
# 3. Environment lookup, push, and admissibility laws
# ============================================================================

def env_rename_this(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>) ->
    {Env.this_of(U, s, ctx_rename(s, f, ctx), env_rename(U, s, f, ctx, env)) ==
     Env.this_of(U, s, ctx, env) : U}:
  match env:
    case Env.Environment{this_obj, vals}: {==}

def env_vals_rename_lookup(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, -x: Support.Vertex(s),
    +vals: Env.EnvVals(U, s, ctx), +v: Scope.Var<s, ctx, x>) ->
    {Env.lookup_vals(U, s, ctx_rename(s, f, ctx), x,
       env_vals_rename(U, s, f, ctx, vals), var_rename(s, f, ctx, x, v)) ==
     Env.lookup_vals(U, s, ctx, x, vals, v) : U}:
  match ctx:
    case []:
      Empty.absurd(
        {Env.lookup_vals(U, s, [], x, vals, var_rename(s, f, [], x, v)) ==
         Env.lookup_vals(U, s, [], x, vals, v) : U},
        Env.var_closed_affine(s, x, v))
    case b <> rest:
      match vals:
        case Env.EnvCons{val, tail}:
          match v:
            case Scope.HereVar{b2, rest2, ctx_eq, elem_eq}: {==}
            case Scope.ThereVar{b2, rest2, ctx_eq, outer}:
              +rest_eq: {rest == rest2 : List<&2, Scope.Local<s>>} =
                Equal.cong(List<&2, Scope.Local<s>>, List<&2, Scope.Local<s>>,
                  xs => Env.list_tail(Scope.Local<s>, xs), b <> rest, b2 <> rest2, ctx_eq)
              env_vals_rename_lookup(U, s, f, rest, x, tail,
                Env.transport_var(s, rest, rest2, x, rest_eq, outer))

# [proof->req~clafer-constraint-environments~1]
def env_rename_lookup(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, -x: Support.Vertex(s),
    +env: Env.Environment<U, s, ctx>, +v: Scope.Var<s, ctx, x>) ->
    {Env.lookup(U, s, ctx_rename(s, f, ctx), x,
       env_rename(U, s, f, ctx, env), var_rename(s, f, ctx, x, v)) ==
     Env.lookup(U, s, ctx, x, env, v) : U}:
  match env:
    case Env.Environment{this_obj, vals}:
      env_vals_rename_lookup(U, s, f, ctx, x, vals, v)

# [proof->req~clafer-constraint-environments~1]
def env_rename_push(-U: Data, +s: Support.Support, +f: Renamer,
    +ctx: List<&2, Scope.Local<s>>, +b: Scope.Local<s>, +x: U,
    +env: Env.Environment<U, s, ctx>) ->
    {env_rename(U, s, f, b <> ctx, Env.push(U, s, ctx, b, x, env)) ==
     Env.push(U, s, ctx_rename(s, f, ctx), local_rename(s, f, b), x,
       env_rename(U, s, f, ctx, env))
     : Env.Environment<U, s, local_rename(s, f, b) <> ctx_rename(s, f, ctx)>}:
  match env:
    case Env.Environment{this_obj, vals}: {==}

def vals_admissible_rename_to(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +vals: Env.EnvVals(U, s, ctx),
    adm: Env.ValsAdmissible(U, s, m, ctx_rename(s, f, ctx), env_vals_rename(U, s, f, ctx, vals))) ->
    Env.ValsAdmissible(U, s, m, ctx, vals):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match b:
        case Scope.Local{bid, bname, bel}:
          match vals:
            case Env.EnvCons{val, tail}:
              match adm:
                case (hd, tl):
                  (hd, vals_admissible_rename_to(U, s, f, m, rest, tail, tl))

def vals_admissible_rename_of(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +vals: Env.EnvVals(U, s, ctx),
    adm: Env.ValsAdmissible(U, s, m, ctx, vals)) ->
    Env.ValsAdmissible(U, s, m, ctx_rename(s, f, ctx), env_vals_rename(U, s, f, ctx, vals)):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match b:
        case Scope.Local{bid, bname, bel}:
          match vals:
            case Env.EnvCons{val, tail}:
              match adm:
                case (hd, tl):
                  (hd, vals_admissible_rename_of(U, s, f, m, rest, tail, tl))

# [proof->req~clafer-constraint-environments~1]
def admissible_rename_to(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    adm: Env.Admissible(U, s, m, ctx_rename(s, f, ctx), env_rename(U, s, f, ctx, env))) ->
    Env.Admissible(U, s, m, ctx, env):
  match env:
    case Env.Environment{this_obj, vals}:
      match adm:
        case (h_this, h_vals):
          (h_this, vals_admissible_rename_to(U, s, f, m, ctx, vals, h_vals))

# [proof->req~clafer-constraint-environments~1]
def admissible_rename_of(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    adm: Env.Admissible(U, s, m, ctx, env)) ->
    Env.Admissible(U, s, m, ctx_rename(s, f, ctx), env_rename(U, s, f, ctx, env)):
  match env:
    case Env.Environment{this_obj, vals}:
      match adm:
        case (h_this, h_vals):
          (h_this, vals_admissible_rename_of(U, s, f, m, ctx, vals, h_vals))

# ============================================================================
# 4. Collection evaluation invariance under display-name renaming
# ============================================================================

def DirImp(dir: Bool, -A: Type, -B: Type) -> Type:
  match dir:
    case True{}: A -> B
    case False{}: B -> A

def dir_imp_refl(+dir: Bool, -A: Type) -> DirImp(dir, A, A):
  match dir:
    case True{}: x => x
    case False{}: x => x

def dir_imp_op_obj(-U: Data, op: Expr.SetOp,
    -P1: U -> Type, -P2: U -> Type, -Q1: U -> Type, -Q2: U -> Type,
    +dir: Bool, +elem: U,
    fp: DirImp(dir, P1(elem), P2(elem)),
    fq_same: DirImp(dir, Q1(elem), Q2(elem)),
    fq_flip: DirImp(Arith.bnot(dir), Q1(elem), Q2(elem))) ->
    DirImp(dir, Collection.OpObj(U, op, P1, Q1, elem), Collection.OpObj(U, op, P2, Q2, elem)):
  match op dir:
    case Expr.UnionOp{} True{}:
      e => Collection.either_map(P1(elem), P2(elem), Q1(elem), Q2(elem), fp, fq_same, e)
    case Expr.DifferenceOp{} True{}:
      d => Collection.diff_map(P1(elem), P2(elem), Q1(elem), Q2(elem), fp, fq_flip, d)
    case Expr.IntersectionOp{} True{}:
      p => Collection.inter_map(P1(elem), P2(elem), Q1(elem), Q2(elem), fp, fq_same, p)
    case Expr.UnionOp{} False{}:
      e => Collection.either_map(P2(elem), P1(elem), Q2(elem), Q1(elem), fp, fq_same, e)
    case Expr.DifferenceOp{} False{}:
      d => Collection.diff_map(P2(elem), P1(elem), Q2(elem), Q1(elem), fp, fq_flip, d)
    case Expr.IntersectionOp{} False{}:
      p => Collection.inter_map(P2(elem), P1(elem), Q2(elem), Q1(elem), fp, fq_same, p)

def map_rel_image_pair(-U: Data,
    -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    +y: U,
    fp: @+x: U -> P1(x) -> P2(x),
    fr: @+x: U -> R1(x, y) -> R2(x, y),
    +x: U, pair: P1(x) & R1(x, y)) ->
    Collection.RelImage(U, P2, R2, y):
  match pair:
    case (px, rxy): (x, (fp(x, px), fr(x, rxy)))

def map_rel_image_at(-U: Data,
    -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    +y: U,
    fp: @+x: U -> P1(x) -> P2(x),
    fr: @+x: U -> R1(x, y) -> R2(x, y),
    img: Collection.RelImage(U, P1, R1, y)) ->
    Collection.RelImage(U, P2, R2, y):
  match img:
    case (+x, pair): map_rel_image_pair(U, P1, P2, R1, R2, y, fp, fr, x, pair)

def dir_imp_image(-U: Data,
    -P1: U -> Type, -P2: U -> Type,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    +dir: Bool, +y: U,
    fp: @+x: U -> DirImp(dir, P1(x), P2(x)),
    fr: @+x: U -> DirImp(dir, R1(x, y), R2(x, y))) ->
    DirImp(dir, Collection.RelImage(U, P1, R1, y), Collection.RelImage(U, P2, R2, y)):
  match dir:
    case True{}:
      img => map_rel_image_at(U, P1, P2, R1, R2, y, fp, fr, img)
    case False{}:
      img => map_rel_image_at(U, P2, P1, R2, R1, y, fp, fr, img)

def map_rel_join_pair(-U: Data,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    +a: U, +c: U,
    fr: @+b: U -> R1(a, b) -> R2(a, b),
    fs: @+b: U -> S1(b, c) -> S2(b, c),
    +b: U, pair: R1(a, b) & S1(b, c)) ->
    Collection.RelJoin(U, R2, S2, a, c):
  match pair:
    case (rab, sbc): (b, (fr(b, rab), fs(b, sbc)))

def map_rel_join_at(-U: Data,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    +a: U, +c: U,
    fr: @+b: U -> R1(a, b) -> R2(a, b),
    fs: @+b: U -> S1(b, c) -> S2(b, c),
    j: Collection.RelJoin(U, R1, S1, a, c)) ->
    Collection.RelJoin(U, R2, S2, a, c):
  match j:
    case (+b, pair): map_rel_join_pair(U, R1, R2, S1, S2, a, c, fr, fs, b, pair)

def dir_imp_join(-U: Data,
    -R1: U -> U -> Type, -R2: U -> U -> Type,
    -S1: U -> U -> Type, -S2: U -> U -> Type,
    +dir: Bool, +a: U, +c: U,
    fr: @+b: U -> DirImp(dir, R1(a, b), R2(a, b)),
    fs: @+b: U -> DirImp(dir, S1(b, c), S2(b, c))) ->
    DirImp(dir, Collection.RelJoin(U, R1, S1, a, c), Collection.RelJoin(U, R2, S2, a, c)):
  match dir:
    case True{}:
      j => map_rel_join_at(U, R1, R2, S1, S2, a, c, fr, fs, j)
    case False{}:
      j => map_rel_join_at(U, R2, R1, S2, S1, a, c, fr, fs, j)

def dir_imp_singleton_eq(-U: Data, +a: U, +b: U, +eq: {a == b : U},
    +dir: Bool, +u: U) ->
    DirImp(dir, Collection.SingletonObj(U, a, u), Collection.SingletonObj(U, b, u)):
  match dir:
    case True{}:
      au => Equal.trans(U, b, a, u, Equal.sym(U, a, b, eq), au)
    case False{}:
      bu => Equal.trans(U, a, b, u, eq, bu)

def eval_coll_raw_rename_dir(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    +dir: Bool, +elem: Denotation.CollElem<U>) ->
    DirImp(dir,
      Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), ty, expr_rename_bounded(s, f, bound, ctx, ty, e, fits), elem),
      Denotation.eval_coll_raw(U, s, m, ctx, env, ty, e, elem)):
  match bound:
    case 0n:
      Index.absurd(
        DirImp(dir,
          Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), ty, expr_rename_bounded(s, f, 0n, ctx, ty, e, fits), elem),
          Denotation.eval_coll_raw(U, s, m, ctx, env, ty, e, elem)),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.IntegerExpr{value, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.EmptyExpr{shape, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.ThisExpr{ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              dir_imp_singleton_eq(U,
                Env.this_of(U, s, ctx_rename(s, f, ctx), env_rename(U, s, f, ctx, env)),
                Env.this_of(U, s, ctx, env),
                env_rename_this(U, s, f, ctx, env), dir, u)
            case Denotation.RelElem{p}:
              dir_imp_refl(dir, Empty)
        case Expr.ExtentExpr{vertex, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              dir_imp_refl(dir, Vertex.Contains(U, Binding.obj_at(s, U, m, vertex), u))
            case Denotation.RelElem{p}:
              dir_imp_refl(dir, Empty)
        case Expr.VarExpr{vertex, occ, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              dir_imp_singleton_eq(U,
                Env.lookup(U, s, ctx_rename(s, f, ctx), vertex,
                  env_rename(U, s, f, ctx, env), var_rename(s, f, ctx, vertex, occ)),
                Env.lookup(U, s, ctx, vertex, env, occ),
                env_rename_lookup(U, s, f, ctx, vertex, env, occ), dir, u)
            case Denotation.RelElem{p}:
              dir_imp_refl(dir, Empty)
        case Expr.MapExpr{edge, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              dir_imp_refl(dir, Empty)
            case Denotation.RelElem{p}:
              dir_imp_refl(dir,
                Collection.PairPred(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, edge)), p))
        case Expr.AndExpr{left, right, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.NotExpr{arg, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.LessExpr{left, right, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left), n) =
            fits_left(
              Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
              Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)
          +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n) =
            fits_right(
              Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
              Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)
          dir_imp_op_obj(Denotation.CollElem<U>, op,
            z => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
              env_rename(U, s, f, ctx, env), Scope.CollectionTy{shape},
              expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left, fits_l), z),
            z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, z),
            z => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
              env_rename(U, s, f, ctx, env), Scope.CollectionTy{shape},
              expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right, fits_r), z),
            z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, z),
            dir, elem,
            eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env, Scope.CollectionTy{shape}, left, fits_l, dir, elem),
            eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env, Scope.CollectionTy{shape}, right, fits_r, dir, elem),
            eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env, Scope.CollectionTy{shape}, right, fits_r, Arith.bnot(dir), elem))
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          dir_imp_refl(dir, Empty)
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          match elem:
            case Denotation.ObjElem{y}:
              +fits_b: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel), n, fits)
              dir_imp_image(U,
                x => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.CollectionTy{Scope.Objects{src}},
                  expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{src}}, base, fits_b), Denotation.ObjElem{x}),
                x => Denotation.eval_coll_raw(U, s, m, ctx, env,
                  Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
                a => b => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.CollectionTy{Scope.Relation{src, dst}},
                  expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, fits_r),
                  Denotation.RelElem{Pair.LinkPair{a, b}}),
                a => b => Denotation.eval_coll_raw(U, s, m, ctx, env,
                  Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
                  Denotation.RelElem{Pair.LinkPair{a, b}}),
                dir, y,
                x => eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
                  Scope.CollectionTy{Scope.Objects{src}}, base, fits_b, dir, Denotation.ObjElem{x}),
                x => eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
                  Scope.CollectionTy{Scope.Relation{src, dst}}, rel, fits_r, dir,
                  Denotation.RelElem{Pair.LinkPair{x, y}}))
            case Denotation.RelElem{p}:
              dir_imp_refl(dir, Empty)
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              dir_imp_refl(dir, Empty)
            case Denotation.RelElem{p}:
              match p:
                case Pair.LinkPair{a, c}:
                  +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left), n) =
                    fits_left(
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right), n, fits)
                  +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right), n) =
                    fits_right(
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right), n, fits)
                  dir_imp_join(U,
                    u => v => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
                      env_rename(U, s, f, ctx, env), Scope.CollectionTy{Scope.Relation{x, y}},
                      expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left, fits_l),
                      Denotation.RelElem{Pair.LinkPair{u, v}}),
                    u => v => Denotation.eval_coll_raw(U, s, m, ctx, env,
                      Scope.CollectionTy{Scope.Relation{x, y}}, left,
                      Denotation.RelElem{Pair.LinkPair{u, v}}),
                    v => w => Denotation.eval_coll_raw(U, s, m, ctx_rename(s, f, ctx),
                      env_rename(U, s, f, ctx, env), Scope.CollectionTy{Scope.Relation{y, z}},
                      expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right, fits_r),
                      Denotation.RelElem{Pair.LinkPair{v, w}}),
                    v => w => Denotation.eval_coll_raw(U, s, m, ctx, env,
                      Scope.CollectionTy{Scope.Relation{y, z}}, right,
                      Denotation.RelElem{Pair.LinkPair{v, w}}),
                    dir, a, c,
                    b => eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
                      Scope.CollectionTy{Scope.Relation{x, y}}, left, fits_l, dir,
                      Denotation.RelElem{Pair.LinkPair{a, b}}),
                    b => eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
                      Scope.CollectionTy{Scope.Relation{y, z}}, right, fits_r, dir,
                      Denotation.RelElem{Pair.LinkPair{b, c}}))
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
            Scope.CollectionTy{Scope.Objects{src}}, arg, fits, dir, elem)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          eval_coll_raw_rename_dir(U, s, f, m, n, ctx, env,
            Scope.CollectionTy{Scope.Relation{x, y}}, arg, fits, dir, elem)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          match binder:
            case Scope.Local{bid, bname, bel}:
              dir_imp_refl(dir, Empty)

def eval_coll_rename_to_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env), k,
         expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem)) ->
    Denotation.eval_coll(U, s, m, ctx, env, k, e, elem):
  eval_coll_raw_rename_dir(U, s, f, m, bound, ctx, env, Scope.CollectionTy{k}, e, fits, True{},
    Denotation.embed_elem(U, s, k, elem), h)

def eval_coll_rename_of_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env), k,
      expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem):
  eval_coll_raw_rename_dir(U, s, f, m, bound, ctx, env, Scope.CollectionTy{k}, e, fits, False{},
    Denotation.embed_elem(U, s, k, elem), h)

def eval_coll_rename_same_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound)) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), k,
        expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  (elem => h => eval_coll_rename_to_bounded(U, s, f, m, bound, ctx, env, k, e, fits, elem, h),
   elem => h => eval_coll_rename_of_bounded(U, s, f, m, bound, ctx, env, k, e, fits, elem, h))

def eval_obj_rename_same_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{x}}, e), bound)) ->
    Collection.SameObjSet(U,
      u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), x,
        expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{Scope.Objects{x}}, e, fits), u),
      u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u)):
  eval_coll_rename_same_bounded(U, s, f, m, bound, ctx, env, Scope.Objects{x}, e, fits)

def vec_all_eval_coll_rename_to_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound),
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    all: Collection.VecAll(Denotation.CollCarrier(U, s, k),
           elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
             env_rename(U, s, f, ctx, env), k,
             expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem),
           len, xs)) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), len, xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (hhd, htl):
              (eval_coll_rename_to_bounded(U, s, f, m, bound, ctx, env, k, e, fits, hd, hhd),
               vec_all_eval_coll_rename_to_bounded(U, s, f, m, bound, ctx, env, k, e, fits, p, tl, htl))

def vec_all_eval_coll_rename_of_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound),
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    all: Collection.VecAll(Denotation.CollCarrier(U, s, k),
           elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), len, xs)) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), k,
        expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem),
      len, xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (hhd, htl):
              (eval_coll_rename_of_bounded(U, s, f, m, bound, ctx, env, k, e, fits, hd, hhd),
               vec_all_eval_coll_rename_of_bounded(U, s, f, m, bound, ctx, env, k, e, fits, p, tl, htl))

def eval_coll_rename_batch_same_bounded(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e), bound)) ->
    Collection.BatchSame(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), k,
        expr_rename_bounded(s, f, bound, ctx, Scope.CollectionTy{k}, e, fits), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  (len => xs => all => vec_all_eval_coll_rename_to_bounded(U, s, f, m, bound, ctx, env, k, e, fits, len, xs, all),
   len => xs => all => vec_all_eval_coll_rename_of_bounded(U, s, f, m, bound, ctx, env, k, e, fits, len, xs, all))

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def eval_coll_rename_to(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env), k,
         expr_rename(s, f, ctx, Scope.CollectionTy{k}, e), elem)) ->
    Denotation.eval_coll(U, s, m, ctx, env, k, e, elem):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_rename_to_bounded(U, s, f, m, sz, ctx, env, k, e, Order.refl(sz), elem, h)

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def eval_coll_rename_of(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env), k,
      expr_rename(s, f, ctx, Scope.CollectionTy{k}, e), elem):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_rename_of_bounded(U, s, f, m, sz, ctx, env, k, e, Order.refl(sz), elem, h)

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def eval_coll_rename_same(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), k,
        expr_rename(s, f, ctx, Scope.CollectionTy{k}, e), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_rename_same_bounded(U, s, f, m, sz, ctx, env, k, e, Order.refl(sz))

def eval_obj_rename_same(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>) ->
    Collection.SameObjSet(U,
      u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), x,
        expr_rename(s, f, ctx, Scope.CollectionTy{Scope.Objects{x}}, e), u),
      u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u)):
  eval_coll_rename_same(U, s, f, m, ctx, env, Scope.Objects{x}, e)

def eval_rel_rename_same(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.SameRelSet(U,
      a => b => Denotation.eval_rel(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), x, y,
        expr_rename(s, f, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, e), a, b),
      a => b => Denotation.eval_rel(U, s, m, ctx, env, x, y, e, a, b)):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, e)
  (a => b => h => eval_coll_raw_rename_dir(U, s, f, m, sz, ctx, env,
     Scope.CollectionTy{Scope.Relation{x, y}}, e, Order.refl(sz), True{},
     Denotation.RelElem{Pair.LinkPair{a, b}}, h),
   a => b => h => eval_coll_raw_rename_dir(U, s, f, m, sz, ctx, env,
     Scope.CollectionTy{Scope.Relation{x, y}}, e, Order.refl(sz), False{},
     Denotation.RelElem{Pair.LinkPair{a, b}}, h))

def eval_coll_rename_batch_same(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Collection.BatchSame(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), k,
        expr_rename(s, f, ctx, Scope.CollectionTy{k}, e), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_rename_batch_same_bounded(U, s, f, m, sz, ctx, env, k, e, Order.refl(sz))

# ============================================================================
# 5. Expression denotation invariance under display-name renaming
# ============================================================================

def dir_imp_lift1(-A: Data, -B: Data, -op: A -> B,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    +dir: Bool, +out: Maybe<&2, B>,
    imp: @+oa: Maybe<&2, A> -> DirImp(dir, PA(oa), QA(oa))) ->
    DirImp(dir, Denotation.Lift1(A, B, op, PA, out), Denotation.Lift1(A, B, op, QA, out)):
  match dir:
    case True{}:
      h => Denotation.lift1_congr(A, B, op, PA, QA, imp, out, h)
    case False{}:
      h => Denotation.lift1_congr(A, B, op, QA, PA, imp, out, h)

def dir_imp_lift2(-A: Data, -B: Data, -C: Data, -op: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    -PB: Maybe<&2, B> -> Type, -QB: Maybe<&2, B> -> Type,
    +dir: Bool, +out: Maybe<&2, C>,
    imp_a: @+oa: Maybe<&2, A> -> DirImp(dir, PA(oa), QA(oa)),
    imp_b: @+ob: Maybe<&2, B> -> DirImp(dir, PB(ob), QB(ob))) ->
    DirImp(dir, Denotation.Lift2(A, B, C, op, PA, PB, out), Denotation.Lift2(A, B, C, op, QA, QB, out)):
  match dir:
    case True{}:
      h => Denotation.lift2_congr(A, B, C, op, PA, QA, PB, QB, imp_a, imp_b, out, h)
    case False{}:
      h => Denotation.lift2_congr(A, B, C, op, QA, PA, QB, PB, imp_a, imp_b, out, h)

def dir_imp_pred_result(-U: Data, +r: R.Code<U>, -P: U -> Type, -Q: U -> Type,
    +dir: Bool, +oi: Maybe<&2, Z.Integer>,
    pq1: Collection.SameObjSet(U, P, Q), pq2: Collection.SameObjSet(U, P, Q)) ->
    DirImp(dir, Navigation.PredResult(U, r, P, oi), Navigation.PredResult(U, r, Q, oi)):
  match dir:
    case True{}:
      h => Denotation.pred_result_transport(U, r, P, Q, pq1, pq2, oi, h)
    case False{}:
      h => Denotation.pred_result_transport(U, r, Q, P,
        Collection.same_obj_sym(U, P, Q, pq1),
        Collection.same_obj_sym(U, P, Q, pq2), oi, h)

def dir_imp_card_result(-A: Data, -P: A -> Type, -Q: A -> Type,
    +dir: Bool, +oi: Maybe<&2, Z.Integer>,
    pq: Collection.BatchSame(A, P, Q)) ->
    DirImp(dir, Collection.CardResult(A, P, oi), Collection.CardResult(A, Q, oi)):
  match dir:
    case True{}:
      h => Collection.card_result_congr(A, P, Q, pq, oi, h)
    case False{}:
      h => Collection.card_result_congr(A, Q, P, Collection.batch_same_sym(A, P, Q, pq), oi, h)

def dir_imp_bool_of_pred(-P: Type, -Q: Type, +dir: Bool, +out: Maybe<&2, Bool>,
    fwd: P -> Q, bwd: Q -> P) ->
    DirImp(dir, Denotation.BoolOfPred(P, out), Denotation.BoolOfPred(Q, out)):
  match dir:
    case True{}:
      h => Denotation.bool_of_pred_iff(P, Q, fwd, bwd, out, h)
    case False{}:
      h => Denotation.bool_of_pred_iff(Q, P, bwd, fwd, out, h)

def coll_same_congr_pair(-A: Data,
    -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    eq1: Collection.SameObjSet(A, L1, R1)) -> Collection.SameObjSet(A, L2, R2):
  Collection.same_obj_trans(A, L2, L1, R2,
    Collection.same_obj_sym(A, L1, L2, hl),
    Collection.same_obj_trans(A, L1, R1, R2, eq1, hr))

def coll_sub_congr_pair(-A: Data,
    -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    sub1: Collection.SubsetObj(A, L1, R1)) -> Collection.SubsetObj(A, L2, R2):
  Collection.subset_obj_trans(A, L2, L1, R2,
    Collection.same_obj_to_subset_right(A, L1, L2, hl),
    Collection.subset_obj_trans(A, L1, R1, R2, sub1,
      Collection.same_obj_to_subset_left(A, R1, R2, hr)))

def equal_rename_by_ty(-U: Data, +s: Support.Support, +f: Renamer,
    +m: Binding.ModelCode<s, U>,
    +n: Nat, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +arg_ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, arg_ty>, +right: Expr.Expr<s, ctx, arg_ty>,
    +fits_l: Order.LE(Footprint.expr_size(s, ctx, arg_ty, left), n),
    +fits_r: Order.LE(Footprint.expr_size(s, ctx, arg_ty, right), n),
    -DL1: Denotation.RawOutcome -> Type, -DL2: Denotation.RawOutcome -> Type,
    -DR1: Denotation.RawOutcome -> Type, -DR2: Denotation.RawOutcome -> Type,
    +dir: Bool, +ob: Maybe<&2, Bool>,
    imp_l: @+oa: Denotation.RawOutcome -> DirImp(dir, DL1(oa), DL2(oa)),
    imp_r: @+oa: Denotation.RawOutcome -> DirImp(dir, DR1(oa), DR2(oa))) ->
    DirImp(dir,
      Denotation.equal_denote_by_ty(U, s, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), arg_ty,
        expr_rename_bounded(s, f, n, ctx, arg_ty, left, fits_l),
        expr_rename_bounded(s, f, n, ctx, arg_ty, right, fits_r),
        DL1, DR1, ob),
      Denotation.equal_denote_by_ty(U, s, m, ctx, env, arg_ty, left, right, DL2, DR2, ob)):
  match arg_ty:
    case Scope.BooleanTy{}:
      dir_imp_lift2(Bool, Bool, Bool, Arith.biff,
        oa => DL1(Denotation.BoolOut{oa}), oa => DL2(Denotation.BoolOut{oa}),
        ob2 => DR1(Denotation.BoolOut{ob2}), ob2 => DR2(Denotation.BoolOut{ob2}),
        dir, ob,
        oa => imp_l(Denotation.BoolOut{oa}),
        ob2 => imp_r(Denotation.BoolOut{ob2}))
    case Scope.IntegerTy{}:
      dir_imp_lift2(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
        oa => DL1(Denotation.IntOut{oa}), oa => DL2(Denotation.IntOut{oa}),
        ob2 => DR1(Denotation.IntOut{ob2}), ob2 => DR2(Denotation.IntOut{ob2}),
        dir, ob,
        oa => imp_l(Denotation.IntOut{oa}),
        ob2 => imp_r(Denotation.IntOut{ob2}))
    case Scope.CollectionTy{k}:
      dir_imp_bool_of_pred(
        Denotation.CollSame(U, s, k,
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, left, fits_l), elem),
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, right, fits_r), elem)),
        Denotation.CollSame(U, s, k,
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, left, elem),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, right, elem)),
        dir, ob,
        eq1 => coll_same_congr_pair(Denotation.CollCarrier(U, s, k),
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, left, fits_l), elem),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, left, elem),
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, right, fits_r), elem),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, right, elem),
          eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, k, left, fits_l),
          eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, k, right, fits_r),
          eq1),
        eq2 => coll_same_congr_pair(Denotation.CollCarrier(U, s, k),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, left, elem),
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, left, fits_l), elem),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, right, elem),
          elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), k,
            expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, right, fits_r), elem),
          Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
            elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
              env_rename(U, s, f, ctx, env), k,
              expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, left, fits_l), elem),
            elem => Denotation.eval_coll(U, s, m, ctx, env, k, left, elem),
            eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, k, left, fits_l)),
          Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
            elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
              env_rename(U, s, f, ctx, env), k,
              expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{k}, right, fits_r), elem),
            elem => Denotation.eval_coll(U, s, m, ctx, env, k, right, elem),
            eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, k, right, fits_r)),
          eq2))

def map_bool_witness(-P: Maybe<&2, Bool> -> Type, -Q: Maybe<&2, Bool> -> Type,
    f: @+v: Bool -> P(Some{v}) -> Q(Some{v}),
    w: &v: Bool -> P(Some{v})) -> &v: Bool -> Q(Some{v}):
  match w:
    case (+v, pv): (v, f(v, pv))

def universal_congr_none_pair(-U: Data,
    -S1: U -> Type, -S2: U -> Type,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    s_to: Collection.SubsetObj(U, S1, S2),
    b_to: @+x: U -> @+ov: Maybe<&2, Bool> -> B1(x, ov) -> B2(x, ov),
    +x: U, pair: S1(x) & B1(x, None{})) ->
    Denotation.Universal(U, S2, B2, None{}):
  match pair:
    case (s1x, b1_none): (x, (s_to(x, s1x), b_to(x, None{}, b1_none)))

def universal_congr_both(-U: Data,
    -S1: U -> Type, -S2: U -> Type,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    same_s: Collection.SameObjSet(U, S1, S2),
    b_to: @+x: U -> @+ov: Maybe<&2, Bool> -> B1(x, ov) -> B2(x, ov),
    b_of: @+x: U -> @+ov: Maybe<&2, Bool> -> B2(x, ov) -> B1(x, ov),
    +out: Maybe<&2, Bool>,
    u1: Denotation.Universal(U, S1, B1, out)) ->
    Denotation.Universal(U, S2, B2, out):
  match same_s:
    case (s_to, s_of):
      match out:
        case None{}:
          match u1:
            case (+x, pair):
              universal_congr_none_pair(U, S1, S2, B1, B2, s_to, b_to, x, pair)
        case Some{b}:
          match b:
            case True{}:
              x => s2x => b_to(x, Some{True{}}, u1(x, s_of(x, s2x)))
            case False{}:
              match u1:
                case (all_def_1, not_all_true_1):
                  (x => s2x =>
                     map_bool_witness(ov => B1(x, ov), ov => B2(x, ov),
                       v => hv => b_to(x, Some{v}, hv),
                       all_def_1(x, s_of(x, s2x))),
                   all_true_2 =>
                     not_all_true_1(x => s1x =>
                       b_of(x, Some{True{}}, all_true_2(x, s_to(x, s1x)))))

def dir_imp_universal(-U: Data,
    -S1: U -> Type, -S2: U -> Type,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    +dir: Bool, +out: Maybe<&2, Bool>,
    same_s: Collection.SameObjSet(U, S1, S2),
    b_same: @+x: U -> @+ov: Maybe<&2, Bool> -> DirImp(dir, B1(x, ov), B2(x, ov)),
    b_flip: @+x: U -> @+ov: Maybe<&2, Bool> -> DirImp(Arith.bnot(dir), B1(x, ov), B2(x, ov))) ->
    DirImp(dir, Denotation.Universal(U, S1, B1, out), Denotation.Universal(U, S2, B2, out)):
  match dir:
    case True{}:
      u1 => universal_congr_both(U, S1, S2, B1, B2, same_s, b_same, b_flip, out, u1)
    case False{}:
      u2 => universal_congr_both(U, S2, S1, B2, B1,
        Collection.same_obj_sym(U, S1, S2, same_s), b_same, b_flip, out, u2)

def all_rename_dir_step(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +n: Nat,
    +ctx: List<&2, Scope.Local<s>>, +this_obj: U, +vals: Env.EnvVals(U, s, ctx),
    +bid: Context.BinderId, +bname: Name.Name, +bel: Support.Vertex(s),
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{bel}}>,
    +body: Expr.Expr<s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}>,
    +fits_d: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain), n),
    +fits_b: Order.LE(Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n),
    +dir: Bool, +ob: Maybe<&2, Bool>,
    b_same: @+x: U -> @+ov: Maybe<&2, Bool> ->
      DirImp(dir,
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          Env.Environment{this_obj, Env.EnvCons{x, env_vals_rename(U, s, f, ctx, vals)}},
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.Environment{this_obj, Env.EnvCons{x, vals}},
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov})),
    b_flip: @+x: U -> @+ov: Maybe<&2, Bool> ->
      DirImp(Arith.bnot(dir),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          Env.Environment{this_obj, Env.EnvCons{x, env_vals_rename(U, s, f, ctx, vals)}},
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.Environment{this_obj, Env.EnvCons{x, vals}},
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov}))) ->
    DirImp(dir,
      Denotation.Universal(U,
        u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
          Env.Environment{this_obj, env_vals_rename(U, s, f, ctx, vals)}, bel,
          expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain, fits_d), u),
        x => ov => Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          Env.Environment{this_obj, Env.EnvCons{x, env_vals_rename(U, s, f, ctx, vals)}},
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        ob),
      Denotation.Universal(U,
        u => Denotation.eval_obj(U, s, m, ctx, Env.Environment{this_obj, vals}, bel, domain, u),
        x => ov => Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.Environment{this_obj, Env.EnvCons{x, vals}},
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov}),
        ob)):
  dir_imp_universal(U,
    u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
      Env.Environment{this_obj, env_vals_rename(U, s, f, ctx, vals)}, bel,
      expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain, fits_d), u),
    u => Denotation.eval_obj(U, s, m, ctx, Env.Environment{this_obj, vals}, bel, domain, u),
    x => ov => Denotation.DenotesRaw(U, s, r, m,
      Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
      Env.Environment{this_obj, Env.EnvCons{x, env_vals_rename(U, s, f, ctx, vals)}},
      Scope.BooleanTy{},
      expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
      Denotation.BoolOut{ov}),
    x => ov => Denotation.DenotesRaw(U, s, r, m,
      Scope.Local{bid, bname, bel} <> ctx,
      Env.Environment{this_obj, Env.EnvCons{x, vals}},
      Scope.BooleanTy{},
      body,
      Denotation.BoolOut{ov}),
    dir, ob,
    eval_obj_rename_same_bounded(U, s, f, m, n, ctx, Env.Environment{this_obj, vals}, bel, domain, fits_d),
    b_same, b_flip)

def all_rename_dir_env(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +n: Nat,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +bid: Context.BinderId, +bname: Name.Name, +bel: Support.Vertex(s),
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{bel}}>,
    +body: Expr.Expr<s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}>,
    +fits_d: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain), n),
    +fits_b: Order.LE(Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n),
    +dir: Bool, +ob: Maybe<&2, Bool>,
    b_same: @+x: U -> @+ov: Maybe<&2, Bool> ->
      DirImp(dir,
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          env_rename(U, s, f, Scope.Local{bid, bname, bel} <> ctx,
            Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env)),
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env),
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov})),
    b_flip: @+x: U -> @+ov: Maybe<&2, Bool> ->
      DirImp(Arith.bnot(dir),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          env_rename(U, s, f, Scope.Local{bid, bname, bel} <> ctx,
            Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env)),
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env),
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov}))) ->
    DirImp(dir,
      Denotation.Universal(U,
        u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
          env_rename(U, s, f, ctx, env), bel,
          expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain, fits_d), u),
        x => ov => Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, apply_rename(f, bname), bel} <> ctx_rename(s, f, ctx),
          Env.push(U, s, ctx_rename(s, f, ctx),
            Scope.Local{bid, apply_rename(f, bname), bel}, x, env_rename(U, s, f, ctx, env)),
          Scope.BooleanTy{},
          expr_rename_bounded(s, f, n, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body, fits_b),
          Denotation.BoolOut{ov}),
        ob),
      Denotation.Universal(U,
        u => Denotation.eval_obj(U, s, m, ctx, env, bel, domain, u),
        x => ov => Denotation.DenotesRaw(U, s, r, m,
          Scope.Local{bid, bname, bel} <> ctx,
          Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env),
          Scope.BooleanTy{},
          body,
          Denotation.BoolOut{ov}),
        ob)):
  match env:
    case Env.Environment{this_obj, vals}:
      all_rename_dir_step(U, s, f, r, m, n, ctx, this_obj, vals, bid, bname, bel, domain, body,
        fits_d, fits_b, dir, ob, b_same, b_flip)

def denote_raw_rename_dir(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +bound: Nat,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    +dir: Bool, +out: Denotation.RawOutcome) ->
    DirImp(dir,
      Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
        env_rename(U, s, f, ctx, env), ty, expr_rename_bounded(s, f, bound, ctx, ty, e, fits), out),
      Denotation.DenotesRaw(U, s, r, m, ctx, env, ty, e, out)):
  match bound:
    case 0n:
      Index.absurd(
        DirImp(dir,
          Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
            env_rename(U, s, f, ctx, env), ty, expr_rename_bounded(s, f, 0n, ctx, ty, e, fits), out),
          Denotation.DenotesRaw(U, s, r, m, ctx, env, ty, e, out)),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: dir_imp_refl(dir, {Some{value} == ob : Maybe<&2, Bool>})
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.IntegerExpr{value, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: dir_imp_refl(dir, Empty)
            case Denotation.IntOut{oi}: dir_imp_refl(dir, {Some{value} == oi : Maybe<&2, Z.Integer>})
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.EmptyExpr{shape, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.ThisExpr{ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.ExtentExpr{vertex, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.VarExpr{vertex, occ, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.MapExpr{edge, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.AndExpr{left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)
              dir_imp_lift2(Bool, Bool, Bool, Arith.band,
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.BooleanTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, left, fits_l), Denotation.BoolOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.BooleanTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, right, fits_r), Denotation.BoolOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.BooleanTy{}, right, Denotation.BoolOut{ob2}),
                dir, ob,
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.BooleanTy{}, left, fits_l, dir, Denotation.BoolOut{oa}),
                ob2 => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.BooleanTy{}, right, fits_r, dir, Denotation.BoolOut{ob2}))
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.NotExpr{arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              dir_imp_lift1(Bool, Bool, Arith.bnot,
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.BooleanTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.BooleanTy{}, arg, fits), Denotation.BoolOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.BooleanTy{}, arg, Denotation.BoolOut{oa}),
                dir, ob,
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.BooleanTy{}, arg, fits, dir, Denotation.BoolOut{oa}))
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, arg_ty, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, arg_ty, left),
                  Footprint.expr_size(s, ctx, arg_ty, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, arg_ty, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, arg_ty, left),
                  Footprint.expr_size(s, ctx, arg_ty, right), n, fits)
              equal_rename_by_ty(U, s, f, m, n, ctx, env, arg_ty, left, right, fits_l, fits_r,
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), arg_ty,
                  expr_rename_bounded(s, f, n, ctx, arg_ty, left, fits_l), oa),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env, arg_ty, left, oa),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), arg_ty,
                  expr_rename_bounded(s, f, n, ctx, arg_ty, right, fits_r), oa),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env, arg_ty, right, oa),
                dir, ob,
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env, arg_ty, left, fits_l, dir, oa),
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env, arg_ty, right, fits_r, dir, oa))
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.LessExpr{left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              dir_imp_lift2(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.IntegerTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, left, fits_l), Denotation.IntOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.IntegerTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, right, fits_r), Denotation.IntOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                dir, ob,
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.IntegerTy{}, left, fits_l, dir, Denotation.IntOut{oa}),
                ob2 => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.IntegerTy{}, right, fits_r, dir, Denotation.IntOut{ob2}))
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: dir_imp_refl(dir, Empty)
            case Denotation.IntOut{oi}:
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              dir_imp_lift2(Z.Integer, Z.Integer, Z.Integer, a => b => Arith.apply_arith(op, a, b),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.IntegerTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, left, fits_l), Denotation.IntOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), Scope.IntegerTy{},
                  expr_rename_bounded(s, f, n, ctx, Scope.IntegerTy{}, right, fits_r), Denotation.IntOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m, ctx, env,
                  Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                dir, oi,
                oa => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.IntegerTy{}, left, fits_l, dir, Denotation.IntOut{oa}),
                ob2 => denote_raw_rename_dir(U, s, f, r, m, n, ctx, env,
                  Scope.IntegerTy{}, right, fits_r, dir, Denotation.IntOut{ob2}))
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: dir_imp_refl(dir, Empty)
            case Denotation.IntOut{oi}:
              dir_imp_pred_result(U, r,
                u => Denotation.eval_obj(U, s, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), vertex,
                  expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg, fits), u),
                u => Denotation.eval_obj(U, s, m, ctx, env, vertex, arg, u),
                dir, oi,
                eval_obj_rename_same_bounded(U, s, f, m, n, ctx, env, vertex, arg, fits),
                eval_obj_rename_same_bounded(U, s, f, m, n, ctx, env, vertex, arg, fits))
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: dir_imp_refl(dir, Empty)
            case Denotation.IntOut{oi}:
              dir_imp_card_result(Denotation.CollCarrier(U, s, shape),
                elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                  env_rename(U, s, f, ctx, env), shape,
                  expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, arg, fits), elem),
                elem => Denotation.eval_coll(U, s, m, ctx, env, shape, arg, elem),
                dir, oi,
                eval_coll_rename_batch_same_bounded(U, s, f, m, n, ctx, env, shape, arg, fits))
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right), n, fits)
              dir_imp_bool_of_pred(
                Denotation.CollSub(U, s, shape,
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left, fits_l), elem),
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right, fits_r), elem)),
                Denotation.CollSub(U, s, shape,
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, left, elem),
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, right, elem)),
                dir, ob,
                sub1 => coll_sub_congr_pair(Denotation.CollCarrier(U, s, shape),
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left, fits_l), elem),
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, left, elem),
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right, fits_r), elem),
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, right, elem),
                  eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, shape, left, fits_l),
                  eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, shape, right, fits_r),
                  sub1),
                sub2 => coll_sub_congr_pair(Denotation.CollCarrier(U, s, shape),
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, left, elem),
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left, fits_l), elem),
                  elem => Denotation.eval_coll(U, s, m, ctx, env, shape, right, elem),
                  elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                    env_rename(U, s, f, ctx, env), shape,
                    expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right, fits_r), elem),
                  Collection.same_obj_sym(Denotation.CollCarrier(U, s, shape),
                    elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                      env_rename(U, s, f, ctx, env), shape,
                      expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, left, fits_l), elem),
                    elem => Denotation.eval_coll(U, s, m, ctx, env, shape, left, elem),
                    eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, shape, left, fits_l)),
                  Collection.same_obj_sym(Denotation.CollCarrier(U, s, shape),
                    elem => Denotation.eval_coll(U, s, m, ctx_rename(s, f, ctx),
                      env_rename(U, s, f, ctx, env), shape,
                      expr_rename_bounded(s, f, n, ctx, Scope.CollectionTy{shape}, right, fits_r), elem),
                    elem => Denotation.eval_coll(U, s, m, ctx, env, shape, right, elem),
                    eval_coll_rename_same_bounded(U, s, f, m, n, ctx, env, shape, right, fits_r)),
                  sub2))
            case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
            case Denotation.CollOut{}: dir_imp_refl(dir, Empty)
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: dir_imp_refl(dir, Unit)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          match binder:
            case Scope.Local{bid, bname, bel}:
              match out:
                case Denotation.BoolOut{ob}:
                  +fits_d: Order.LE(Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain), n) =
                    fits_left(
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain),
                      Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n, fits)
                  +fits_b: Order.LE(Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n) =
                    fits_right(
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{bel}}, domain),
                      Footprint.expr_size(s, Scope.Local{bid, bname, bel} <> ctx, Scope.BooleanTy{}, body), n, fits)
                  all_rename_dir_env(U, s, f, r, m, n, ctx, env, bid, bname, bel, domain, body,
                    fits_d, fits_b, dir, ob,
                    x => ov => denote_raw_rename_dir(U, s, f, r, m, n,
                      Scope.Local{bid, bname, bel} <> ctx,
                      Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env),
                      Scope.BooleanTy{}, body, fits_b, dir, Denotation.BoolOut{ov}),
                    x => ov => denote_raw_rename_dir(U, s, f, r, m, n,
                      Scope.Local{bid, bname, bel} <> ctx,
                      Env.push(U, s, ctx, Scope.Local{bid, bname, bel}, x, env),
                      Scope.BooleanTy{}, body, fits_b, Arith.bnot(dir), Denotation.BoolOut{ov}))
                case Denotation.IntOut{oi}: dir_imp_refl(dir, Empty)
                case Denotation.CollOut{}: dir_imp_refl(dir, Empty)

def denote_raw_rename_to(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>, +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env), ty, expr_rename(s, f, ctx, ty, e), out)) ->
    Denotation.DenotesRaw(U, s, r, m, ctx, env, ty, e, out):
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  denote_raw_rename_dir(U, s, f, r, m, sz, ctx, env, ty, e, Order.refl(sz), True{}, out, h)

def denote_raw_rename_of(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>, +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m, ctx, env, ty, e, out)) ->
    Denotation.DenotesRaw(U, s, r, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env), ty, expr_rename(s, f, ctx, ty, e), out):
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  denote_raw_rename_dir(U, s, f, r, m, sz, ctx, env, ty, e, Order.refl(sz), False{}, out, h)

# All constructors, including nested shadowing, preserve meaning under
# display-name renaming (Clafer.Constraints.Expr.denote_rename).
# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def denote_rename_to(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>, +out: Denotation.Outcome(U, s, ty),
    h: Denotation.Denotes(U, s, r, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env), ty, expr_rename(s, f, ctx, ty, e), out)) ->
    Denotation.Denotes(U, s, r, m, ctx, env, ty, e, out):
  denote_raw_rename_to(U, s, f, r, m, ctx, env, ty, e,
    Denotation.embed_outcome(U, s, ty, out), h)

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def denote_rename_of(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>, +out: Denotation.Outcome(U, s, ty),
    h: Denotation.Denotes(U, s, r, m, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env), ty, expr_rename(s, f, ctx, ty, e), out):
  denote_raw_rename_of(U, s, f, r, m, ctx, env, ty, e,
    Denotation.embed_outcome(U, s, ty, out), h)

def denote_bool_rename_to(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, s, r, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env),
         expr_rename(s, f, ctx, Scope.BooleanTy{}, e), out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, e, out):
  denote_rename_to(U, s, f, r, m, ctx, env, Scope.BooleanTy{}, e, out, h)

def denote_bool_rename_of(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, s, r, m, ctx, env, e, out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env),
      expr_rename(s, f, ctx, Scope.BooleanTy{}, e), out):
  denote_rename_of(U, s, f, r, m, ctx, env, Scope.BooleanTy{}, e, out, h)

def denote_int_rename_to(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    h: Denotation.DenotesInt(U, s, r, m, ctx_rename(s, f, ctx),
         env_rename(U, s, f, ctx, env),
         expr_rename(s, f, ctx, Scope.IntegerTy{}, e), out)) ->
    Denotation.DenotesInt(U, s, r, m, ctx, env, e, out):
  denote_rename_to(U, s, f, r, m, ctx, env, Scope.IntegerTy{}, e, out, h)

def denote_int_rename_of(-U: Data, +s: Support.Support, +f: Renamer, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    h: Denotation.DenotesInt(U, s, r, m, ctx, env, e, out)) ->
    Denotation.DenotesInt(U, s, r, m, ctx_rename(s, f, ctx),
      env_rename(U, s, f, ctx, env),
      expr_rename(s, f, ctx, Scope.IntegerTy{}, e), out):
  denote_rename_of(U, s, f, r, m, ctx, env, Scope.IntegerTy{}, e, out, h)
