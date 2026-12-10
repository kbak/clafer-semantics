import Base
import ./Collection.bend as Collection
import ./Denotation.bend as Denotation
import ./Environment.bend as Env
import ./Footprint.bend as Footprint
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.3–D.4: typed collection meaning and local cardinality,
# singleton integer-extraction, and universal-quantifier definedness obligations.
# Collections have total set meanings even when extents are infinite; finiteness
# is derived locally for a counted typed collection, while integer extraction
# retains its independent singleton obligation.
# Mirrors Clafer/Constraints/CollectionMeaning.lean.

# ============================================================================
# 1. Typed collection predicates (single-element and batch-retaining)
# ============================================================================

# Pointwise intrinsic typing witness for an element of a collection sort k.
# [impl->req~clafer-constraint-denotation~1]
def CollectionTypedAt(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    k: Scope.Collection<s>, elem: Denotation.CollCarrier(U, s, k)) -> Type:
  match k:
    case Scope.Objects{x}:
      Vertex.Contains(U, Binding.obj_at(s, U, m, x), elem)
    case Scope.Relation{x, y}:
      Collection.ProdPred(U, U,
        a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a),
        b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b),
        elem)

# Every element of a collection predicate P belongs to the intrinsic extent(s) of k.
# [impl->req~clafer-constraint-denotation~1]
def CollectionTyped(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +k: Scope.Collection<s>, -P: Denotation.CollCarrier(U, s, k) -> Type) -> Type:
  Collection.SubsetObj(
    Denotation.CollCarrier(U, s, k),
    P,
    elem => CollectionTypedAt(U, s, m, k, elem))

# Batch-retaining version of CollectionTyped for constructive finite filtering.
# [impl->req~clafer-constraint-denotation~1]
def CollectionTypedBatch(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +k: Scope.Collection<s>, -P: Denotation.CollCarrier(U, s, k) -> Type) -> Type:
  Collection.BatchSubsetRetain(
    Denotation.CollCarrier(U, s, k),
    P,
    elem => CollectionTypedAt(U, s, m, k, elem))

def collection_typed_of_batch(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +k: Scope.Collection<s>, -P: Denotation.CollCarrier(U, s, k) -> Type,
    batch: CollectionTypedBatch(U, s, m, k, P)) -> CollectionTyped(U, s, m, k, P):
  Collection.batch_subset_to_single(
    Denotation.CollCarrier(U, s, k),
    P,
    elem => CollectionTypedAt(U, s, m, k, elem),
    Collection.batch_subset_retain_drop(
      Denotation.CollCarrier(U, s, k),
      P,
      elem => CollectionTypedAt(U, s, m, k, elem),
      batch))

# ============================================================================
# 2. Data-backed environment admissibility and widening resource budgets
# ============================================================================

# Copyable ambient-membership certificate (Data equivalent of Vertex.Contains).
type MemberData<-U: Data, +v: Vertex.Code<U>, -u: U> is Data:
  MemberData{
    +carrier: Vertex.Carrier(U, v),
    +owned: Ambient.Equal(Vertex.Carrier(U, v), U, U, Vertex.embedding(U, v), Fn.identity(U), carrier, u)
  }

def contains_to_member_data(-U: Data, +v: Vertex.Code<U>, -u: U,
    h: Vertex.Contains(U, v, u)) -> MemberData<U, v, u>:
  match h:
    case (+c, eq): MemberData{c, eq}

def member_data_to_contains(-U: Data, +v: Vertex.Code<U>, -u: U,
    +d: MemberData<U, v, u>) -> Vertex.Contains(U, v, u):
  match d:
    case MemberData{c, eq}: (c, eq)

def contains_transport_u(-U: Data, +v: Vertex.Code<U>, -x: U, -y: U,
    eq: {x == y : U}, h: Vertex.Contains(U, v, x)) -> Vertex.Contains(U, v, y):
  %eq : Vertex.Contains(U, v, _)
  h

def ValsAdmissibleData(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, env_vals: Env.EnvVals(U, s, ctx)) -> Data:
  match ctx:
    case []: Unit
    case b <> rest:
      match env_vals:
        case Env.EnvCons{val, tail}:
          Support.PairD<
            MemberData<U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), val>,
            ValsAdmissibleData(U, s, m, rest, tail)>

def AdmissibleData(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>) -> Data:
  Support.PairD<
    MemberData<U, Binding.obj_at(s, U, m, Support.context(s)), Env.this_of(U, s, ctx, env)>,
    ValsAdmissibleData(U, s, m, ctx, Env.vals_of(U, s, ctx, env))>

def vals_admissible_to_data(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env_vals: Env.EnvVals(U, s, ctx),
    adm: Env.ValsAdmissible(U, s, m, ctx, env_vals)) ->
    ValsAdmissibleData(U, s, m, ctx, env_vals):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match env_vals:
        case Env.EnvCons{val, tail}:
          match adm:
            case (h_hd, h_tl):
              Support.PairD{
                contains_to_member_data(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), val, h_hd),
                vals_admissible_to_data(U, s, m, rest, tail, h_tl)}

def vals_admissible_from_data(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env_vals: Env.EnvVals(U, s, ctx),
    +d: ValsAdmissibleData(U, s, m, ctx, env_vals)) ->
    Env.ValsAdmissible(U, s, m, ctx, env_vals):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match env_vals:
        case Env.EnvCons{val, tail}:
          match d:
            case Support.PairD{d_hd, d_tl}:
              (member_data_to_contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), val, d_hd),
               vals_admissible_from_data(U, s, m, rest, tail, d_tl))

def admissible_to_data(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    adm: Env.Admissible(U, s, m, ctx, env)) ->
    AdmissibleData(U, s, m, ctx, env):
  match adm:
    case (h_this, h_vals):
      Support.PairD{
        contains_to_member_data(U, Binding.obj_at(s, U, m, Support.context(s)), Env.this_of(U, s, ctx, env), h_this),
        vals_admissible_to_data(U, s, m, ctx, Env.vals_of(U, s, ctx, env), h_vals)}

def admissible_from_data(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +d: AdmissibleData(U, s, m, ctx, env)) ->
    Env.Admissible(U, s, m, ctx, env):
  match d:
    case Support.PairD{d_this, d_vals}:
      (member_data_to_contains(U, Binding.obj_at(s, U, m, Support.context(s)), Env.this_of(U, s, ctx, env), d_this),
       vals_admissible_from_data(U, s, m, ctx, Env.vals_of(U, s, ctx, env), d_vals))

# Exact count of widening steps referenced by a collection expression.
# [impl->req~clafer-constraint-denotation~1]
def expr_widen_steps(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>) -> Nat:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: 0n
    case Expr.IntegerExpr{value, ty_eq}: 0n
    case Expr.EmptyExpr{shape, ty_eq}: 0n
    case Expr.ThisExpr{ty_eq}: 0n
    case Expr.ExtentExpr{w, ty_eq}: 0n
    case Expr.VarExpr{vertex, var, ty_eq}: 0n
    case Expr.MapExpr{f, ty_eq}: 0n
    case Expr.AndExpr{left, right, ty_eq}: 0n
    case Expr.NotExpr{arg, ty_eq}: 0n
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}: 0n
    case Expr.LessExpr{left, right, ty_eq}: 0n
    case Expr.ArithmeticExpr{op, left, right, ty_eq}: 0n
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: 0n
    case Expr.CardinalityExpr{shape, arg, ty_eq}: 0n
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      Nat.add(
        expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, left),
        expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, right))
    case Expr.SubsetExpr{shape, left, right, ty_eq}: 0n
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      Nat.add(
        expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
        expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right))
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      Nat.add(
        Binding.widen_steps(s, src, dst, widen),
        expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg))
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      Nat.add(
        Binding.widen_steps(s, x, x2, widen_src),
        Nat.add(
          Binding.widen_steps(s, y, y2, widen_dst),
          expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)))
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}: 0n

# Affine widening supply provider for batches of arbitrary finite length.
# [impl->req~clafer-constraint-denotation~1]
def BatchWidenSupply(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>, +steps: Nat) -> Type:
  @+len: Nat -> Binding.WidenSupply(s, U, m, Nat.mul(len, steps))

def WidenOracle(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) -> Type:
  @+n: Nat -> Binding.WidenSupply(s, U, m, n)

def nat_mul_zero(+n: Nat) -> {Nat.mul(n, 0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: nat_mul_zero(p)

def transport_widen_supply(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -a: Nat, -b: Nat, eq: {a == b : Nat},
    sup: Binding.WidenSupply(s, U, m, a)) -> Binding.WidenSupply(s, U, m, b):
  %eq : Binding.WidenSupply(s, U, m, _)
  sup

def batch_widen_supply_zero(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) ->
    BatchWidenSupply(s, U, m, 0n):
  len =>
    transport_widen_supply(s, U, m, 0n, Nat.mul(len, 0n),
      Equal.sym(Nat, Nat.mul(len, 0n), 0n, nat_mul_zero(len)), Unit{})

def batch_widen_supply_of_oracle(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    +steps: Nat, oracle: WidenOracle(s, U, m)) -> BatchWidenSupply(s, U, m, steps):
  len => oracle(Nat.mul(len, steps))

# ============================================================================
# 3. Structural collection meaning (single-element and batch-retaining)
# ============================================================================

def TypedRaw(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    ty: Scope.Ty<s>, elem: Denotation.CollElem<U>) -> Type:
  match ty:
    case Scope.BooleanTy{}: Empty
    case Scope.IntegerTy{}: Empty
    case Scope.CollectionTy{k}:
      match k elem:
        case Scope.Objects{x} Denotation.ObjElem{u}:
          Vertex.Contains(U, Binding.obj_at(s, U, m, x), u)
        case Scope.Objects{x} Denotation.RelElem{p}:
          Empty
        case Scope.Relation{x, y} Denotation.ObjElem{u}:
          Empty
        case Scope.Relation{x, y} Denotation.RelElem{p}:
          Collection.ProdPred(U, U,
            a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a),
            b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b),
            p)

def transport_typed_raw(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -t1: Scope.Ty<s>, -t2: Scope.Ty<s>,
    eq: {t1 == t2 : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    h: TypedRaw(U, s, m, t2, elem)) -> TypedRaw(U, s, m, t1, elem):
  %Equal.sym(Scope.Ty<s>, t1, t2, eq) : TypedRaw(U, s, m, _, elem)
  h

def typed_raw_to_at(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    k: Scope.Collection<s>, elem: Denotation.CollCarrier(U, s, k),
    h: TypedRaw(U, s, m, Scope.CollectionTy{k}, Denotation.embed_elem(U, s, k, elem))) ->
    CollectionTypedAt(U, s, m, k, elem):
  match k:
    case Scope.Objects{x}: h
    case Scope.Relation{x, y}: h

def retain_this_obj(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    -ty: Scope.Ty<s>, +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{Support.context(s)}} : Scope.Ty<s>},
    +u: U, +h: {Env.this_of(U, s, ctx, env) == u : U}) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & {Env.this_of(U, s, ctx, env) == u : U}):
  (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Objects{Support.context(s)}}, ty_eq,
     Denotation.ObjElem{u},
     contains_transport_u(U, Binding.obj_at(s, U, m, Support.context(s)),
       Env.this_of(U, s, ctx, env), u, h,
       Env.admissible_this(U, s, m, ctx, env, admissible_from_data(U, s, m, ctx, env, adm_d)))),
   h)

def retain_extent_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +vertex: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    +u: U,
    dup: Vertex.Contains(U, Binding.obj_at(s, U, m, vertex), u) &
         Vertex.Contains(U, Binding.obj_at(s, U, m, vertex), u)) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & Vertex.Contains(U, Binding.obj_at(s, U, m, vertex), u)):
  match dup:
    case (h1, h2):
      (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Objects{vertex}}, ty_eq,
         Denotation.ObjElem{u}, h1),
       h2)

def retain_var_obj(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    -ty: Scope.Ty<s>, +vertex: Support.Vertex(s), +occ: Scope.Var<s, ctx, vertex>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    +u: U, +h: {Env.lookup(U, s, ctx, vertex, env, occ) == u : U}) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & {Env.lookup(U, s, ctx, vertex, env, occ) == u : U}):
  (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Objects{vertex}}, ty_eq,
     Denotation.ObjElem{u},
     contains_transport_u(U, Binding.obj_at(s, U, m, vertex),
       Env.lookup(U, s, ctx, vertex, env, occ), u, h,
       Env.admissible_lookup(U, s, m, ctx, vertex, env, admissible_from_data(U, s, m, ctx, env, adm_d), occ))),
   h)

def map_traversal_typed(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +edge: Support.Edge(s), +a: U, +b: U,
    +path: Navigation.ArrowTraversal(U, Binding.arrow_at(s, U, m, edge), a, b)) ->
    (Vertex.Contains(U, Binding.obj_at(s, U, m, Support.map_source(s, edge)), a) &
     Vertex.Contains(U, Binding.obj_at(s, U, m, Support.map_target(s, edge)), b)):
  match path:
    case Image.Traversal{link, src_c, tgt_c, src_eq, tgt_eq, from_eq, to_eq}:
      (Navigation.transport_contains(U,
         Arrow.source(U, Binding.arrow_at(s, U, m, edge)),
         Binding.obj_at(s, U, m, Support.map_source(s, edge)),
         a, Binding.arrow_source_eq(s, U, m, edge), (src_c, from_eq)),
       Navigation.transport_contains(U,
         Arrow.target(U, Binding.arrow_at(s, U, m, edge)),
         Binding.obj_at(s, U, m, Support.map_target(s, edge)),
         b, Binding.arrow_target_eq(s, U, m, edge), (tgt_c, to_eq)))

def retain_map_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +edge: Support.Edge(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}} : Scope.Ty<s>},
    +p: Collection.ObjPair(U),
    h: Collection.PairPred(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, edge)), p)) ->
    (TypedRaw(U, s, m, ty, Denotation.RelElem{p}) &
     Collection.PairPred(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, edge)), p)):
  match p:
    case Pair.LinkPair{a, b}:
      +path: Navigation.ArrowTraversal(U, Binding.arrow_at(s, U, m, edge), a, b) = h
      (transport_typed_raw(U, s, m, ty,
         Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}},
         ty_eq, Denotation.RelElem{Pair.LinkPair{a, b}},
         map_traversal_typed(U, s, m, edge, a, b, path)),
       path)

def retain_set_op_inl(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +shape: Scope.Collection<s>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    -PL: Type, -PR: Type,
    res: TypedRaw(U, s, m, Scope.CollectionTy{shape}, elem) & PL) ->
    (TypedRaw(U, s, m, ty, elem) & Either<&1, &1, PL, PR>):
  match res:
    case (t, pl):
      (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{shape}, ty_eq, elem, t), Inl{pl})

def retain_set_op_inr(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +shape: Scope.Collection<s>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    -PL: Type, -PR: Type,
    res: TypedRaw(U, s, m, Scope.CollectionTy{shape}, elem) & PR) ->
    (TypedRaw(U, s, m, ty, elem) & Either<&1, &1, PL, PR>):
  match res:
    case (t, pr):
      (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{shape}, ty_eq, elem, t), Inr{pr})

def retain_set_op_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +shape: Scope.Collection<s>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    -PL: Type, -Extra: Type,
    extra: Extra,
    res: TypedRaw(U, s, m, Scope.CollectionTy{shape}, elem) & PL) ->
    (TypedRaw(U, s, m, ty, elem) & (PL & Extra)):
  match res:
    case (t, pl):
      (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{shape}, ty_eq, elem, t), (pl, extra))

def retain_set_op_split(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +op: Expr.SetOp, +shape: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +ty_eq: {ty == Scope.CollectionTy{shape} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    run_left: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, left)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{shape}, elem) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem)),
    run_right: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, right)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{shape}, elem) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem)),
    split: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, left)) &
           Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, right)),
    h: Collection.OpObj(Denotation.CollElem<U>, op,
         z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, z),
         z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, z),
         elem)) ->
    (TypedRaw(U, s, m, ty, elem) &
     Collection.OpObj(Denotation.CollElem<U>, op,
       z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, z),
       z => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, z),
       elem)):
  match op:
    case Expr.UnionOp{}:
      match split:
        case (sup_l, sup_r):
          match h:
            case Inl{hl}:
              retain_set_op_inl(U, s, m, ty, shape, ty_eq, elem,
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem),
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem),
                run_left(sup_l, hl))
            case Inr{hr}:
              retain_set_op_inr(U, s, m, ty, shape, ty_eq, elem,
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem),
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem),
                run_right(sup_r, hr))
    case Expr.DifferenceOp{}:
      match split:
        case (sup_l, sup_r):
          match h:
            case (hl, not_hr):
              retain_set_op_pair(U, s, m, ty, shape, ty_eq, elem,
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem),
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem) -> Empty,
                not_hr,
                run_left(sup_l, hl))
    case Expr.IntersectionOp{}:
      match split:
        case (sup_l, sup_r):
          match h:
            case (hl, hr):
              retain_set_op_pair(U, s, m, ty, shape, ty_eq, elem,
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, elem),
                Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, elem),
                hr,
                run_left(sup_l, hl))

def retain_image_step(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    -BaseP: U -> Type, -RelP: U -> U -> Type,
    +y: U, +x: U, hb: BaseP(x),
    res: TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{src, dst}}, Denotation.RelElem{Pair.LinkPair{x, y}}) &
         RelP(x, y)) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{y}) & Collection.RelImage(U, BaseP, RelP, y)):
  match res:
    case ((tx, ty_dst), hr2):
      (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Objects{dst}}, ty_eq,
         Denotation.ObjElem{y}, ty_dst),
       (x, (hb, hr2)))

def retain_image_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    +y: U, +x: U,
    run_rel: @+u: U ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
        Denotation.RelElem{Pair.LinkPair{u, y}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{src, dst}}, Denotation.RelElem{Pair.LinkPair{u, y}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
         Denotation.RelElem{Pair.LinkPair{u, y}})),
    pair: Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}) &
          Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{x, y}})) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{y}) &
     Collection.RelImage(U,
       u => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{u}),
       u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{u, v}}),
       y)):
  match pair:
    case (hb, hr):
      retain_image_step(U, s, m, ty, src, dst, ty_eq,
        u => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{u}),
        u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{u, v}}),
        y, x, hb, run_rel(x, hr))

def retain_image_unwrap(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    +y: U,
    run_rel: @+u: U ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
        Denotation.RelElem{Pair.LinkPair{u, y}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{src, dst}}, Denotation.RelElem{Pair.LinkPair{u, y}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
         Denotation.RelElem{Pair.LinkPair{u, y}})),
    img: Collection.RelImage(U,
      u => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{u}),
      u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{u, v}}),
      y)) ->
    (TypedRaw(U, s, m, ty, Denotation.ObjElem{y}) &
     Collection.RelImage(U,
       u => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{u}),
       u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{u, v}}),
       y)):
  match img:
    case (+x, pair):
      retain_image_pair(U, s, m, ctx, env, ty, src, dst, base, rel, ty_eq, y, x, run_rel, pair)

def retain_join_finish(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    -LP: U -> U -> Type, -RP: U -> U -> Type,
    +a: U, +c: U, +b: U,
    res_l: TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, Denotation.RelElem{Pair.LinkPair{a, b}}) &
           LP(a, b),
    res_r: TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{y, z}}, Denotation.RelElem{Pair.LinkPair{b, c}}) &
           RP(b, c)) ->
    (TypedRaw(U, s, m, ty, Denotation.RelElem{Pair.LinkPair{a, c}}) &
     Collection.RelJoin(U, LP, RP, a, c)):
  match res_l:
    case ((ta, tb1), hl2):
      match res_r:
        case ((tb2, tc), hr2):
          (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Relation{x, z}}, ty_eq,
             Denotation.RelElem{Pair.LinkPair{a, c}}, (ta, tc)),
           (b, (hl2, hr2)))

def retain_join_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    +a: U, +c: U, +b: U,
    run_left: @+m_obj: U ->
      Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left,
        Denotation.RelElem{Pair.LinkPair{a, m_obj}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, Denotation.RelElem{Pair.LinkPair{a, m_obj}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left,
         Denotation.RelElem{Pair.LinkPair{a, m_obj}})),
    run_right: @+m_obj: U ->
      Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right,
        Denotation.RelElem{Pair.LinkPair{m_obj, c}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{y, z}}, Denotation.RelElem{Pair.LinkPair{m_obj, c}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right,
         Denotation.RelElem{Pair.LinkPair{m_obj, c}})),
    split: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) &
           Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
    pair: Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}) &
          Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})) ->
    (TypedRaw(U, s, m, ty, Denotation.RelElem{Pair.LinkPair{a, c}}) &
     Collection.RelJoin(U,
       u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
       v => w => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
       a, c)):
  match split:
    case (sup_l, sup_r):
      match pair:
        case (hl, hr):
          retain_join_finish(U, s, m, ty, x, y, z, ty_eq,
            u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
            v => w => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
            a, c, b, run_left(b, sup_l, hl), run_right(b, sup_r, hr))

def retain_join_unwrap(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    +a: U, +c: U,
    run_left: @+m_obj: U ->
      Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left,
        Denotation.RelElem{Pair.LinkPair{a, m_obj}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, Denotation.RelElem{Pair.LinkPair{a, m_obj}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left,
         Denotation.RelElem{Pair.LinkPair{a, m_obj}})),
    run_right: @+m_obj: U ->
      Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right,
        Denotation.RelElem{Pair.LinkPair{m_obj, c}}) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{y, z}}, Denotation.RelElem{Pair.LinkPair{m_obj, c}}) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right,
         Denotation.RelElem{Pair.LinkPair{m_obj, c}})),
    split: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) &
           Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
    joined: Collection.RelJoin(U,
      u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
      v => w => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
      a, c)) ->
    (TypedRaw(U, s, m, ty, Denotation.RelElem{Pair.LinkPair{a, c}}) &
     Collection.RelJoin(U,
       u => v => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
       v => w => Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
       a, c)):
  match joined:
    case (+b, pair):
      retain_join_pair(U, s, m, ctx, env, ty, x, y, z, left, right, ty_eq, a, c, b,
        run_left, run_right, split, pair)

def retain_widen_obj_finish(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +w: Widen.Widen<s, src, dst>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    -P: Type,
    sup_w: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, src, dst, w)),
    res: TypedRaw(U, s, m, Scope.CollectionTy{Scope.Objects{src}}, elem) & P) ->
    (TypedRaw(U, s, m, ty, elem) & P):
  match elem:
    case Denotation.ObjElem{u}:
      match res:
        case (t_src, h2):
          (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Objects{dst}}, ty_eq,
             Denotation.ObjElem{u},
             Vertex.contains_forward(U, Binding.obj_at(s, U, m, src), Binding.obj_at(s, U, m, dst), u,
               Binding.widen_subset(s, U, m, src, dst, w, sup_w), t_src)),
           h2)
    case Denotation.RelElem{p}:
      match res:
        case (t_src, h2):
          Index.absurd(TypedRaw(U, s, m, ty, Denotation.RelElem{p}) & P, t_src)

def retain_widen_obj_split(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +w: Widen.Widen<s, src, dst>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    run_arg: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Objects{src}}, elem) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem)),
    split: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, src, dst, w)) &
           Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg)),
    h: Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem)) ->
    (TypedRaw(U, s, m, ty, elem) &
     Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem)):
  match split:
    case (sup_w, sup_arg):
      retain_widen_obj_finish(U, s, m, ty, src, dst, w, ty_eq, elem,
        Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem),
        sup_w, run_arg(sup_arg, h))

def retain_widen_rel_finish(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws: Widen.Widen<s, x, x2>, +wd: Widen.Widen<s, y, y2>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x2, y2}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    -P: Type,
    sup_ws: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, x, x2, ws)),
    sup_wd: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, y, y2, wd)),
    res: TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, elem) & P) ->
    (TypedRaw(U, s, m, ty, elem) & P):
  match elem:
    case Denotation.ObjElem{u}:
      match res:
        case (t_rel, h2):
          Index.absurd(TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & P, t_rel)
    case Denotation.RelElem{p}:
      match p:
        case Pair.LinkPair{a, b}:
          match res:
            case ((ta, tb), h2):
              (transport_typed_raw(U, s, m, ty, Scope.CollectionTy{Scope.Relation{x2, y2}}, ty_eq,
                 Denotation.RelElem{Pair.LinkPair{a, b}},
                 (Vertex.contains_forward(U, Binding.obj_at(s, U, m, x), Binding.obj_at(s, U, m, x2), a,
                    Binding.widen_subset(s, U, m, x, x2, ws, sup_ws), ta),
                  Vertex.contains_forward(U, Binding.obj_at(s, U, m, y), Binding.obj_at(s, U, m, y2), b,
                    Binding.widen_subset(s, U, m, y, y2, wd, sup_wd), tb))),
               h2)

def retain_widen_rel_split2(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws: Widen.Widen<s, x, x2>, +wd: Widen.Widen<s, y, y2>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x2, y2}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    run_arg: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, elem) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)),
    sup_ws: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, x, x2, ws)),
    split2: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, y, y2, wd)) &
            Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)),
    h: Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)) ->
    (TypedRaw(U, s, m, ty, elem) &
     Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)):
  match split2:
    case (sup_wd, sup_arg):
      retain_widen_rel_finish(U, s, m, ty, x, y, x2, y2, ws, wd, ty_eq, elem,
        Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem),
        sup_ws, sup_wd, run_arg(sup_arg, h))

def retain_widen_rel_split(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws: Widen.Widen<s, x, x2>, +wd: Widen.Widen<s, y, y2>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x2, y2}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    run_arg: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)) ->
      Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem) ->
      (TypedRaw(U, s, m, Scope.CollectionTy{Scope.Relation{x, y}}, elem) &
       Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)),
    split1: Binding.WidenSupply(s, U, m, Binding.widen_steps(s, x, x2, ws)) &
            Binding.WidenSupply(s, U, m,
              Nat.add(Binding.widen_steps(s, y, y2, wd),
                expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg))),
    h: Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)) ->
    (TypedRaw(U, s, m, ty, elem) &
     Denotation.eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)):
  match split1:
    case (sup_ws, sup_rest):
      retain_widen_rel_split2(U, s, m, ctx, env, ty, x, y, x2, y2, ws, wd, arg, ty_eq, elem,
        run_arg, sup_ws,
        Binding.split_widen_supply(s, U, m, Binding.widen_steps(s, y, y2, wd),
          expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg), sup_rest),
        h)

# Structural induction over resolved expressions bounded by Footprint.expr_size.
def collection_meaning_retain_bounded(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    +bound: Nat, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    sup: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, ty, e)),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m, ctx, env, ty, e, elem)) ->
    (TypedRaw(U, s, m, ty, elem) & Denotation.eval_coll_raw(U, s, m, ctx, env, ty, e, elem)):
  match bound:
    case 0n:
      Index.absurd(
        TypedRaw(U, s, m, ty, elem) & Denotation.eval_coll_raw(U, s, m, ctx, env, ty, e, elem),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.IntegerExpr{value, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.EmptyExpr{shape, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.ThisExpr{ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              +eq_u: {Env.this_of(U, s, ctx, env) == u : U} = h
              retain_this_obj(U, s, m, ctx, env, adm_d, ty, ty_eq, u, eq_u)
            case Denotation.RelElem{p}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.RelElem{p}) & Empty, h)
        case Expr.ExtentExpr{vertex, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              retain_extent_pair(U, s, m, ty, vertex, ty_eq, u,
                Collection.contains_dup(U, Binding.obj_at(s, U, m, vertex), u, h))
            case Denotation.RelElem{p}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.RelElem{p}) & Empty, h)
        case Expr.VarExpr{vertex, occ, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              +eq_u: {Env.lookup(U, s, ctx, vertex, env, occ) == u : U} = h
              retain_var_obj(U, s, m, ctx, env, adm_d, ty, vertex, occ, ty_eq, u, eq_u)
            case Denotation.RelElem{p}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.RelElem{p}) & Empty, h)
        case Expr.MapExpr{edge, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & Empty, h)
            case Denotation.RelElem{p}:
              retain_map_pair(U, s, m, ty, edge, ty_eq, p, h)
        case Expr.AndExpr{left, right, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.NotExpr{arg, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.LessExpr{left, right, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          retain_set_op_split(U, s, m, ctx, env, ty, op, shape, left, right, ty_eq, elem,
            sup_l => hl =>
              collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                Scope.CollectionTy{shape}, left,
                Natural.trans(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Nat.add(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                  n,
                  Widen.le_add_left(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                  fits),
                sup_l, elem, hl),
            sup_r => hr =>
              collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                Scope.CollectionTy{shape}, right,
                Natural.trans(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right),
                  Nat.add(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                  n,
                  Widen.le_add_right(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                  fits),
                sup_r, elem, hr),
            Binding.split_widen_supply(s, U, m,
              expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, left),
              expr_widen_steps(s, ctx, Scope.CollectionTy{shape}, right),
              sup),
            h)
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          match elem:
            case Denotation.ObjElem{y}:
              retain_image_unwrap(U, s, m, ctx, env, ty, src, dst, base, rel, ty_eq, y,
                u => hr =>
                  collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                    Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
                    Natural.trans(
                      Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel),
                      Nat.add(
                        Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                        Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                      n,
                      Widen.le_add_right(
                        Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                        Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                      fits),
                    sup, Denotation.RelElem{Pair.LinkPair{u, y}}, hr),
                h)
            case Denotation.RelElem{p}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.RelElem{p}) & Empty, h)
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              Index.absurd(TypedRaw(U, s, m, ty, Denotation.ObjElem{u}) & Empty, h)
            case Denotation.RelElem{p}:
              match p:
                case Pair.LinkPair{a, c}:
                  retain_join_unwrap(U, s, m, ctx, env, ty, x, y, z, left, right, ty_eq, a, c,
                    m_obj => sup_l => hl2 =>
                      collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                        Scope.CollectionTy{Scope.Relation{x, y}}, left,
                        Natural.trans(
                          Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                          Nat.add(
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                          n,
                          Widen.le_add_left(
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                          fits),
                        sup_l, Denotation.RelElem{Pair.LinkPair{a, m_obj}}, hl2),
                    m_obj => sup_r => hr2 =>
                      collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                        Scope.CollectionTy{Scope.Relation{y, z}}, right,
                        Natural.trans(
                          Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right),
                          Nat.add(
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                          n,
                          Widen.le_add_right(
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                            Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                          fits),
                        sup_r, Denotation.RelElem{Pair.LinkPair{m_obj, c}}, hr2),
                    Binding.split_widen_supply(s, U, m,
                      expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                      expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right),
                      sup),
                    h)
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          retain_widen_obj_split(U, s, m, ctx, env, ty, src, dst, widen, arg, ty_eq, elem,
            sup_arg => ha =>
              collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                Scope.CollectionTy{Scope.Objects{src}}, arg, fits, sup_arg, elem, ha),
            Binding.split_widen_supply(s, U, m,
              Binding.widen_steps(s, src, dst, widen),
              expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg),
              sup),
            h)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          retain_widen_rel_split(U, s, m, ctx, env, ty, x, y, x2, y2, widen_src, widen_dst, arg, ty_eq, elem,
            sup_arg => ha =>
              collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, n,
                Scope.CollectionTy{Scope.Relation{x, y}}, arg, fits, sup_arg, elem, ha),
            Binding.split_widen_supply(s, U, m,
              Binding.widen_steps(s, x, x2, widen_src),
              Nat.add(Binding.widen_steps(s, y, y2, widen_dst),
                expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)),
              sup),
            h)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          Index.absurd(TypedRaw(U, s, m, ty, elem) & Empty, h)

def collection_meaning_retain_step(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +k: Scope.Collection<s>, +elem: Denotation.CollCarrier(U, s, k), -P: Type,
    res: TypedRaw(U, s, m, Scope.CollectionTy{k}, Denotation.embed_elem(U, s, k, elem)) & P) ->
    (CollectionTypedAt(U, s, m, k, elem) & P):
  match res:
    case (traw, h2):
      (typed_raw_to_at(U, s, m, k, elem, traw), h2)

def collection_meaning_retain_at(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)) ->
    (CollectionTypedAt(U, s, m, k, elem) & Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  collection_meaning_retain_step(U, s, m, k, elem,
    Denotation.eval_coll(U, s, m, ctx, env, k, e, elem),
    collection_meaning_retain_bounded(U, s, m, ctx, env, adm_d, sz,
      Scope.CollectionTy{k}, e, Order.refl(sz), sup,
      Denotation.embed_elem(U, s, k, elem), h))

def collection_meaning_at_data(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)) ->
    CollectionTypedAt(U, s, m, k, elem):
  Collection.fst_t(
    CollectionTypedAt(U, s, m, k, elem),
    Denotation.eval_coll(U, s, m, ctx, env, k, e, elem),
    collection_meaning_retain_at(U, s, m, ctx, env, adm_d, k, e, sup, elem, h))

# Every collection expression denotes a set of objects/tuples of its intrinsic type
# (Clafer.Constraints.Expr.collection_meaning).
# [proof->req~clafer-constraint-denotation~1]
def collection_meaning(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    adm: Env.Admissible(U, s, m, ctx, env),
    sup: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e))) ->
    CollectionTyped(U, s, m, k, elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  +adm_d: AdmissibleData(U, s, m, ctx, env) = admissible_to_data(U, s, m, ctx, env, adm)
  elem => h => collection_meaning_at_data(U, s, m, ctx, env, adm_d, k, e, sup, elem, h)

def batch_vec_combine(-A: Data, -P: A -> Type, -Q: A -> Type,
    +p: Nat, +hd: A, +tl: Finite.Vec(A, p),
    res_hd: Q(hd) & P(hd),
    res_tl: Collection.VecAll(A, Q, p, tl) & Collection.VecAll(A, P, p, tl)) ->
    (Collection.VecAll(A, Q, 1n+p, Finite.Cell{hd, tl}) &
     Collection.VecAll(A, P, 1n+p, Finite.Cell{hd, tl})):
  match res_hd:
    case (qhd, phd):
      match res_tl:
        case (qtl, ptl): ((qhd, qtl), (phd, ptl))

def batch_vec_split(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +p: Nat, +hd: Denotation.CollCarrier(U, s, k), +tl: Finite.Vec(Denotation.CollCarrier(U, s, k), p),
    h_hd: Denotation.eval_coll(U, s, m, ctx, env, k, e, hd),
    h_tl: Collection.VecAll(Denotation.CollCarrier(U, s, k),
            elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), p, tl),
    run_tl: Binding.WidenSupply(s, U, m, Nat.mul(p, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e))) ->
      Collection.VecAll(Denotation.CollCarrier(U, s, k),
        elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), p, tl) ->
      (Collection.VecAll(Denotation.CollCarrier(U, s, k),
         elem => CollectionTypedAt(U, s, m, k, elem), p, tl) &
       Collection.VecAll(Denotation.CollCarrier(U, s, k),
         elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), p, tl)),
    split: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)) &
           Binding.WidenSupply(s, U, m, Nat.mul(p, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)))) ->
    (Collection.VecAll(Denotation.CollCarrier(U, s, k),
       elem => CollectionTypedAt(U, s, m, k, elem), 1n+p, Finite.Cell{hd, tl}) &
     Collection.VecAll(Denotation.CollCarrier(U, s, k),
       elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), 1n+p, Finite.Cell{hd, tl})):
  match split:
    case (sup_hd, sup_tl):
      batch_vec_combine(
        Denotation.CollCarrier(U, s, k),
        elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem),
        elem => CollectionTypedAt(U, s, m, k, elem),
        p, hd, tl,
        collection_meaning_retain_at(U, s, m, ctx, env, adm_d, k, e, sup_hd, hd, h_hd),
        run_tl(sup_tl, h_tl))

def collection_meaning_batch_vec(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +adm_d: AdmissibleData(U, s, m, ctx, env),
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    ps: Collection.VecAll(Denotation.CollCarrier(U, s, k),
          elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), len, xs),
    sup: Binding.WidenSupply(s, U, m, Nat.mul(len, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)))) ->
    (Collection.VecAll(Denotation.CollCarrier(U, s, k),
       elem => CollectionTypedAt(U, s, m, k, elem), len, xs) &
     Collection.VecAll(Denotation.CollCarrier(U, s, k),
       elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), len, xs)):
  match len:
    case 0n: (Unit{}, Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match ps:
            case (h_hd, h_tl):
              +steps: Nat = expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e)
              batch_vec_split(U, s, m, ctx, env, adm_d, k, e, p, hd, tl, h_hd, h_tl,
                sup_tl => ps_tl => collection_meaning_batch_vec(U, s, m, ctx, env, adm_d, k, e, p, tl, ps_tl, sup_tl),
                Binding.split_widen_supply(s, U, m, steps, Nat.mul(p, steps), sup))

# Batch-retaining collection typing theorem for constructive finite cardinality filtering.
# [proof->req~clafer-constraint-denotation~1]
def collection_meaning_batch(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    adm: Env.Admissible(U, s, m, ctx, env),
    bsup: BatchWidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e))) ->
    CollectionTypedBatch(U, s, m, k, elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)):
  +adm_d: AdmissibleData(U, s, m, ctx, env) = admissible_to_data(U, s, m, ctx, env, adm)
  len => xs => ps =>
    collection_meaning_batch_vec(U, s, m, ctx, env, adm_d, k, e, len, xs, ps, bsup(len))

# ============================================================================
# 4. Local cardinality obligations (objects and relations)
# ============================================================================

def card_defined_of_has_card(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    res: &n: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), n)) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, k, e)):
  match res:
    case (+n, hn):
      Denotation.defined_int_intro(U, s, r, m, ctx, env,
        Expr.cardinality_expr(s, ctx, k, e),
        Z.Nonnegative{n},
        Denotation.denote_cardinality_intro(U, s, r, m, ctx, env, k, e,
          Some{Z.Nonnegative{n}},
          Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
            elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem), n, hn)))

# Finiteness of only the result class extent suffices for object cardinality
# (Clafer.Constraints.Expr.cardinality_objects_defined).
# [proof->req~clafer-constraint-semantic-laws~1]
def cardinality_objects_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    typed: CollectionTypedBatch(U, s, m, Scope.Objects{x},
      u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u)),
    +n: Nat,
    fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), n),
    dec: Collection.DecidablePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Objects{x}, e)):
  card_defined_of_has_card(U, s, r, m, ctx, env, Scope.Objects{x}, e,
    Collection.filter_has_card_of_pred(U,
      a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a),
      u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u),
      n, fin_x, typed, dec))

# [proof->req~clafer-constraint-semantic-laws~1]
def cardinality_objects_defined_of_admissible(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    adm: Env.Admissible(U, s, m, ctx, env),
    bsup: BatchWidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{x}}, e)),
    +n: Nat,
    fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), n),
    dec: Collection.DecidablePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Objects{x}, e)):
  cardinality_objects_defined(U, s, r, m, ctx, env, x, e,
    collection_meaning_batch(U, s, m, ctx, env, Scope.Objects{x}, e, adm, bsup),
    n, fin_x, dec)

# Binary relation cardinality uses a finite Cartesian product of just its endpoint extents
# (Clafer.Constraints.Expr.cardinality_relation_defined).
# [proof->req~clafer-constraint-semantic-laws~1]
def cardinality_relation_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    typed: CollectionTypedBatch(U, s, m, Scope.Relation{x, y},
      p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p)),
    +m1: Nat,
    fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), m1),
    +m2: Nat,
    fin_y: Collection.HasCard(U, b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b), m2),
    dec: Collection.DecidablePred(Collection.ObjPair(U),
      p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Relation{x, y}, e)):
  card_defined_of_has_card(U, s, r, m, ctx, env, Scope.Relation{x, y}, e,
    Collection.filter_has_card_of_pred(Collection.ObjPair(U),
      Collection.ProdPred(U, U,
        a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a),
        b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b)),
      p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p),
      Nat.mul(m1, m2),
      Collection.prod_has_card(U, U,
        a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a),
        b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b),
        m1, m2, fin_x, fin_y),
      typed, dec))

# [proof->req~clafer-constraint-semantic-laws~1]
def cardinality_relation_defined_of_admissible(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    adm: Env.Admissible(U, s, m, ctx, env),
    bsup: BatchWidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, e)),
    +m1: Nat,
    fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), m1),
    +m2: Nat,
    fin_y: Collection.HasCard(U, b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b), m2),
    dec: Collection.DecidablePred(Collection.ObjPair(U),
      p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Relation{x, y}, e)):
  cardinality_relation_defined(U, s, r, m, ctx, env, x, y, e,
    collection_meaning_batch(U, s, m, ctx, env, Scope.Relation{x, y}, e, adm, bsup),
    m1, fin_x, m2, fin_y, dec)

# ============================================================================
# 5. Singleton integer extraction obligation
# ============================================================================

def hit_one_eq(-U: Data, +a: U, +x: U,
    hits: Collection.VecHits(U, 1n, Finite.Cell{a, Unit{}}, 1n, Finite.Cell{x, Unit{}})) ->
    {a == x : U}:
  match hits:
    case Finite.Cell{Collection.HitIndex{Index.ZeroIndex{}, eq}, u}: eq
    case Finite.Cell{Collection.HitIndex{Index.NextIndex{bad}, eq}, u}:
      Index.absurd({a == x : U}, bad)

def hit_two_same_eq(-U: Data, +b: U, +a: U, +x: U,
    hits: Collection.VecHits(U, 1n, Finite.Cell{b, Unit{}}, 2n, Finite.Cell{a, Finite.Cell{x, Unit{}}})) ->
    {a == x : U}:
  match hits:
    case Finite.Cell{Collection.HitIndex{Index.ZeroIndex{}, eq1},
                     Finite.Cell{Collection.HitIndex{Index.ZeroIndex{}, eq2}, u}}:
      Equal.trans(U, a, b, x, Equal.sym(U, b, a, eq1), eq2)
    case Finite.Cell{Collection.HitIndex{Index.ZeroIndex{}, eq1},
                     Finite.Cell{Collection.HitIndex{Index.NextIndex{bad}, eq2}, u}}:
      Index.absurd({a == x : U}, bad)
    case Finite.Cell{Collection.HitIndex{Index.NextIndex{bad}, eq1}, rest}:
      Index.absurd({a == x : U}, bad)

def has_card_one_pair_pack(-U: Data, -P: U -> Type, +a: U, +b: U,
    cover_a: Collection.BatchCover(U, P, 1n, Finite.Cell{a, Unit{}}),
    cover_b: Collection.BatchCover(U, P, 1n, Finite.Cell{b, Unit{}}),
    four_pa: P(a) & (P(a) & (P(a) & (P(a) & Unit)))) ->
    &u: U -> (P(u) & (Navigation.SamePred(U, P, y => {u == y : U}) &
                      Navigation.SamePred(U, P, y => {u == y : U}))):
  match four_pa:
    case (pa0, (pa1, (pa2, (pa3, u)))):
      (a,
       (pa0,
        ((x => px => hit_one_eq(U, a, x, cover_a(1n, Finite.Cell{x, Unit{}}, (px, Unit{}))),
          x => eq => Collection.transport_pred(U, P, a, x, eq, pa1)),
         (x => px => hit_two_same_eq(U, b, a, x,
            cover_b(2n, Finite.Cell{a, Finite.Cell{x, Unit{}}}, (pa3, (px, Unit{})))),
          x => eq => Collection.transport_pred(U, P, a, x, eq, pa2)))))

# Two independent cardinality-1 witnesses yield a witness element a, membership P(a),
# and two independent extensional singleton equivalences for PredExtracts.
def has_card_one_pair_to_singleton(-U: Data, -P: U -> Type,
    h1a: Collection.HasCard(U, P, 1n),
    h1b: Collection.HasCard(U, P, 1n)) ->
    &a: U -> (P(a) & (Navigation.SamePred(U, P, y => {a == y : U}) &
                      Navigation.SamePred(U, P, y => {a == y : U}))):
  match h1a:
    case (Finite.Cell{+a, Unit{}}, (bs_a, (inj_a, cover_a))):
      match h1b:
        case (Finite.Cell{+b, Unit{}}, (bs_b, (inj_b, cover_b))):
          has_card_one_pair_pack(U, P, a, b, cover_a, cover_b,
            bs_a(4n,
              Finite.Cell{Index.ZeroIndex{},
                Finite.Cell{Index.ZeroIndex{},
                  Finite.Cell{Index.ZeroIndex{},
                    Finite.Cell{Index.ZeroIndex{}, Unit{}}}}}))

def finish_integer_of_singleton(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +a: U,
    sp1: Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}),
    sp2: Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}),
    decoded: &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), a, n) &
      Navigation.PredExtracts(U, r, u => {a == u : U}, n))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)):
  match decoded:
    case (+n, (dec_at, ext)):
      Denotation.defined_int_intro(U, s, r, m, ctx, env,
        Expr.integer_of_expr(s, ctx, v, primitive, e), n,
        Denotation.denote_integer_of_intro(U, s, r, m, ctx, env, v, primitive, e, Some{n},
          Navigation.pred_extracts_transport(U, r,
            u => {a == u : U},
            u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u),
            n,
            Navigation.same_pred_sym(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}, sp1),
            Navigation.same_pred_sym(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}, sp2),
            ext)))

# [proof->req~clafer-constraint-semantic-laws~1]
def integer_of_singleton_defined_of_same(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    rv: R.Valid(U, r),
    dom: Vertex.SameExtent(U, Binding.obj_at(s, U, m, v), R.domain(U, r)),
    typed: CollectionTyped(U, s, m, Scope.Objects{v},
      u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u)),
    +a: U,
    pa: Denotation.eval_obj(U, s, m, ctx, env, v, e, a),
    sp1: Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}),
    sp2: Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U})) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)):
  finish_integer_of_singleton(U, s, r, m, ctx, env, v, primitive, e, a, sp1, sp2,
    Navigation.pred_extracts_of_singleton_defined_step(U, r, a,
      Binding.singleton_defined(s, U, r, m, rv, v, primitive, dom, a, typed(a, pa))))

def integer_of_singleton_from_pair(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    rv: R.Valid(U, r),
    dom: Vertex.SameExtent(U, Binding.obj_at(s, U, m, v), R.domain(U, r)),
    typed: CollectionTyped(U, s, m, Scope.Objects{v},
      u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u)),
    sing: &a: U -> (Denotation.eval_obj(U, s, m, ctx, env, v, e, a) &
      (Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U}) &
       Navigation.SamePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), u => {a == u : U})))) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)):
  match sing:
    case (+a, (pa, (sp1, sp2))):
      integer_of_singleton_defined_of_same(U, s, r, m, ctx, env, v, primitive, e,
        rv, dom, typed, a, pa, sp1, sp2)

# Typed membership supplies the primitive-domain half of singleton extraction;
# the singleton obligation remains substantive (Clafer.Constraints.Expr.integerOf_singleton_defined).
# [proof->req~clafer-constraint-semantic-laws~1]
def integer_of_singleton_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    rv: R.Valid(U, r),
    dom: Vertex.SameExtent(U, Binding.obj_at(s, U, m, v), R.domain(U, r)),
    typed: CollectionTyped(U, s, m, Scope.Objects{v},
      u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u)),
    h1a: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n),
    h1b: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n)) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)):
  integer_of_singleton_from_pair(U, s, r, m, ctx, env, v, primitive, e, rv, dom, typed,
    has_card_one_pair_to_singleton(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), h1a, h1b))

# [proof->req~clafer-constraint-semantic-laws~1]
def integer_of_singleton_defined_of_admissible(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    rv: R.Valid(U, r),
    dom: Vertex.SameExtent(U, Binding.obj_at(s, U, m, v), R.domain(U, r)),
    adm: Env.Admissible(U, s, m, ctx, env),
    sup: Binding.WidenSupply(s, U, m, expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, e)),
    h1a: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n),
    h1b: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n)) ->
    Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)):
  integer_of_singleton_defined(U, s, r, m, ctx, env, v, primitive, e, rv, dom,
    collection_meaning(U, s, m, ctx, env, Scope.Objects{v}, e, adm, sup),
    h1a, h1b)

# ============================================================================
# 6. Universal quantifier definedness
# ============================================================================

# Quantified bodies need definedness only at well-typed bound objects
# (Clafer.Constraints.Expr.all_defined).
# [proof->req~clafer-constraint-semantic-laws~1]
def all_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    typed_dom: CollectionTyped(U, s, m, Scope.Objects{Scope.local_element(s, b)},
      u => Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u)),
    body_def: @+x: U ->
      Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x) ->
      Denotation.DefinedBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
    dec: Either<&1, &1,
      @+x: U ->
        Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
        Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
      (@+x: U ->
        Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
        Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body)) -> Empty>) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body)):
  Denotation.universal_defined(U,
    u => Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
    x => ob => Denotation.DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
    x => hx => body_def(x, typed_dom(x, hx)),
    dec)

# [proof->req~clafer-constraint-semantic-laws~1]
def all_defined_of_admissible(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    adm: Env.Admissible(U, s, m, ctx, env),
    sup: Binding.WidenSupply(s, U, m,
      expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}, domain)),
    body_def: @+x: U ->
      Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x) ->
      Denotation.DefinedBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
    dec: Either<&1, &1,
      @+x: U ->
        Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
        Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
      (@+x: U ->
        Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
        Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body)) -> Empty>) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body)):
  all_defined(U, s, r, m, ctx, env, b, fresh, domain, body,
    collection_meaning(U, s, m, ctx, env, Scope.Objects{Scope.local_element(s, b)}, domain, adm, sup),
    body_def, dec)

# Constructive non-undefinedness of universal quantification without excluded middle.
# [proof->req~clafer-constraint-semantic-laws~1]
def all_defined_not_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    typed_dom: CollectionTyped(U, s, m, Scope.Objects{Scope.local_element(s, b)},
      u => Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u)),
    body_def: @+x: U ->
      Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x) ->
      Denotation.DefinedBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
    disj: @+x: U -> @+v: Bool ->
      Denotation.DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, Some{v}) ->
      Denotation.DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, None{}) -> Empty,
    u_none: Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.all_expr(s, ctx, b, fresh, domain, body), None{})) -> Empty:
  Denotation.universal_defined_not_none(U,
    u => Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
    x => ob => Denotation.DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
    x => hx => body_def(x, typed_dom(x, hx)),
    disj, u_none)
