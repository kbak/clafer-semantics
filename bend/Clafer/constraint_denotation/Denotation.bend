import Base
import ./Arith.bend as Arith
import ./Collection.bend as Collection
import ./Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.1-D.4 / Figure 28, with Q3 ordinary intersection and
# adopted empty-collection extension (#134):
# total extensional denotation of collection expressions, relational partial
# denotation of Boolean and integer expressions, constructor equations, and
# universal-quantifier / strict-lifting semantic laws.

# ============================================================================
# 1. Collection carriers and total extensional collection evaluation
# ============================================================================

# Ambient element carrier for a unary or binary collection sort.
# [impl->req~clafer-constraint-denotation~1]
def CollCarrier(U: Data, +s: Support.Support, k: Scope.Collection<s>) -> Data:
  match k:
    case Scope.Objects{x}: U
    case Scope.Relation{x, y}: Collection.ObjPair(U)

# Untyped sum carrier for unary objects and binary object pairs, making
# structural collection evaluation independent of index equality proofs.
# [impl->req~clafer-constraint-denotation~1]
type CollElem<-U: Data> is Data:
  ObjElem{+obj: U}
  RelElem{+pair: Collection.ObjPair(U)}

def embed_elem(-U: Data, +s: Support.Support, k: Scope.Collection<s>,
    elem: CollCarrier(U, s, k)) -> CollElem<U>:
  match k:
    case Scope.Objects{x}: ObjElem{elem}
    case Scope.Relation{x, y}: RelElem{elem}

# Unified structural-recursion evaluator for all collection expressions.
# Independent of index equality proofs (`ty_eq`), so structural induction over
# `Expr<s, ctx, ty>` never gets stuck on equality casts.
# [impl->req~clafer-constraint-denotation~1]
def eval_coll_raw(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, e: Expr.Expr<s, ctx, ty>, elem: CollElem<U>) -> Type:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: Empty
    case Expr.IntegerExpr{value, ty_eq}: Empty
    case Expr.EmptyExpr{shape, ty_eq}: Empty
    case Expr.ThisExpr{ty_eq}:
      match elem:
        case ObjElem{u}: Collection.SingletonObj(U, Env.this_of(U, s, ctx, env), u)
        case RelElem{p}: Empty
    case Expr.ExtentExpr{vertex, ty_eq}:
      match elem:
        case ObjElem{u}: Vertex.Contains(U, Binding.obj_at(s, U, m, vertex), u)
        case RelElem{p}: Empty
    case Expr.VarExpr{vertex, occ, ty_eq}:
      match elem:
        case ObjElem{u}: Collection.SingletonObj(U, Env.lookup(U, s, ctx, vertex, env, occ), u)
        case RelElem{p}: Empty
    case Expr.MapExpr{edge, ty_eq}:
      match elem:
        case ObjElem{u}: Empty
        case RelElem{p}:
          Collection.PairPred(U,
            Collection.AmbientRel(U, Binding.arrow_at(s, U, m, edge)), p)
    case Expr.AndExpr{left, right, ty_eq}: Empty
    case Expr.NotExpr{arg, ty_eq}: Empty
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}: Empty
    case Expr.LessExpr{left, right, ty_eq}: Empty
    case Expr.ArithmeticExpr{op, left, right, ty_eq}: Empty
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: Empty
    case Expr.CardinalityExpr{shape, arg, ty_eq}: Empty
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      Collection.OpObj(CollElem<U>, op,
        z => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, left, z),
        z => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{shape}, right, z),
        elem)
    case Expr.SubsetExpr{shape, left, right, ty_eq}: Empty
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      match elem:
        case ObjElem{y}:
          Collection.RelImage(U,
            x => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, ObjElem{x}),
            a => b => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, RelElem{Pair.LinkPair{a, b}}),
            y)
        case RelElem{p}: Empty
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      match elem:
        case ObjElem{u}: Empty
        case RelElem{p}:
          Collection.PairPred(U,
            Collection.RelJoin(U,
              a => b => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, RelElem{Pair.LinkPair{a, b}}),
              b => c => eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, RelElem{Pair.LinkPair{b, c}})),
            p)
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, arg, elem)
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, arg, elem)
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}: Empty

# Total collection denotation specialized to a collection sort k.
# [impl->req~clafer-constraint-denotation~1]
def eval_coll(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    elem: CollCarrier(U, s, k)) -> Type:
  eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{k}, e, embed_elem(U, s, k, elem))

# Total unary object-collection denotation.
# [impl->req~clafer-constraint-denotation~1]
def eval_obj(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    u: U) -> Type:
  eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Objects{x}}, e, ObjElem{u})

# Total binary relation-collection denotation.
# [impl->req~clafer-constraint-denotation~1]
def eval_rel(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    a: U, b: U) -> Type:
  eval_coll_raw(U, s, m, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, e, RelElem{Pair.LinkPair{a, b}})

# Bridge between eval_coll at Relation{x, y} and Collection.PairPred(eval_rel).
def eval_coll_rel_to_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +p: Collection.ObjPair(U),
    h: eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p)) ->
    Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b), p):
  match p:
    case Pair.LinkPair{a, b}: h

def eval_coll_rel_from_pair(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +p: Collection.ObjPair(U),
    h: Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b), p)) ->
    eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p):
  match p:
    case Pair.LinkPair{a, b}: h

def eval_coll_rel_same(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.SameObjSet(Collection.ObjPair(U),
      p => eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p),
      Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b))):
  (p => h => eval_coll_rel_to_pair(U, s, m, ctx, env, x, y, e, p, h),
   p => h => eval_coll_rel_from_pair(U, s, m, ctx, env, x, y, e, p, h))

def vec_all_eval_coll_rel_to(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +k: Nat, +ps: Finite.Vec(Collection.ObjPair(U), k),
    all: Collection.VecAll(Collection.ObjPair(U),
           p => eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p), k, ps)) ->
    Collection.VecAll(Collection.ObjPair(U),
      Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b)), k, ps):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{p, rest}:
          match all:
            case (hd, tl):
              (eval_coll_rel_to_pair(U, s, m, ctx, env, x, y, e, p, hd),
               vec_all_eval_coll_rel_to(U, s, m, ctx, env, x, y, e, r, rest, tl))

def vec_all_eval_coll_rel_from(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +k: Nat, +ps: Finite.Vec(Collection.ObjPair(U), k),
    all: Collection.VecAll(Collection.ObjPair(U),
           Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b)), k, ps)) ->
    Collection.VecAll(Collection.ObjPair(U),
      p => eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p), k, ps):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match ps:
        case Finite.Cell{p, rest}:
          match all:
            case (hd, tl):
              (eval_coll_rel_from_pair(U, s, m, ctx, env, x, y, e, p, hd),
               vec_all_eval_coll_rel_from(U, s, m, ctx, env, x, y, e, r, rest, tl))

def eval_coll_rel_batch_same(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.BatchSame(Collection.ObjPair(U),
      p => eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p),
      Collection.PairPred(U, a => b => eval_rel(U, s, m, ctx, env, x, y, e, a, b))):
  (k => ps => all => vec_all_eval_coll_rel_to(U, s, m, ctx, env, x, y, e, k, ps, all),
   k => ps => all => vec_all_eval_coll_rel_from(U, s, m, ctx, env, x, y, e, k, ps, all))

# ============================================================================
# 2. Outcomes, strict lifting, Boolean predicates, and Universal quantifier
# ============================================================================

# [impl->req~clafer-constraint-denotation~1]
def BoolOutcome() -> Data:
  Maybe<&2, Bool>

# [impl->req~clafer-constraint-denotation~1]
def IntOutcome() -> Data:
  Maybe<&2, Z.Integer>

# [impl->req~clafer-constraint-denotation~1]
def Outcome(-U: Data, +s: Support.Support, ty: Scope.Ty<s>) -> Data:
  match ty:
    case Scope.BooleanTy{}: Maybe<&2, Bool>
    case Scope.IntegerTy{}: Maybe<&2, Z.Integer>
    case Scope.CollectionTy{k}: Unit

# Untyped sum of outcomes so DenotesRaw is independent of `ty_eq` casts.
# [impl->req~clafer-constraint-denotation~1]
type RawOutcome is Data:
  BoolOut{+val: Maybe<&2, Bool>}
  IntOut{+val: Maybe<&2, Z.Integer>}
  CollOut{}

def embed_outcome(-U: Data, +s: Support.Support, ty: Scope.Ty<s>,
    out: Outcome(U, s, ty)) -> RawOutcome:
  match ty:
    case Scope.BooleanTy{}: BoolOut{out}
    case Scope.IntegerTy{}: IntOut{out}
    case Scope.CollectionTy{k}: CollOut{}

# [impl->req~clafer-constraint-denotation~1]
def CollSame(-U: Data, +s: Support.Support, +k: Scope.Collection<s>,
    -P: CollCarrier(U, s, k) -> Type, -Q: CollCarrier(U, s, k) -> Type) -> Type:
  Collection.SameObjSet(CollCarrier(U, s, k), P, Q)

# [impl->req~clafer-constraint-denotation~1]
def CollSub(-U: Data, +s: Support.Support, +k: Scope.Collection<s>,
    -P: CollCarrier(U, s, k) -> Type, -Q: CollCarrier(U, s, k) -> Type) -> Type:
  Collection.SubsetObj(CollCarrier(U, s, k), P, Q)

# Boolean denotation of a total mathematical proposition (never undefined).
# [impl->req~clafer-constraint-denotation~1]
def BoolOfPred(P: Type, out: Maybe<&2, Bool>) -> Type:
  match out:
    case None{}: Empty
    case Some{b}:
      match b:
        case True{}: P
        case False{}: P -> Empty

# Strict unary lifting of a mathematical operation over partial outcomes.
# [impl->req~clafer-constraint-denotation~1]
def Lift1(-A: Data, -B: Data, -f: A -> B,
    PA: Maybe<&2, A> -> Type, out: Maybe<&2, B>) -> Type:
  match out:
    case None{}: PA(None{})
    case Some{b}: &a: A -> (PA(Some{a}) & {f(a) == b : B})

# Strict binary lifting of a mathematical operation over partial outcomes.
# [impl->req~clafer-constraint-denotation~1]
def Lift2(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type, out: Maybe<&2, C>) -> Type:
  match out:
    case None{}: Either<&1, &1, PA(None{}), PB(None{})>
    case Some{c}: &a: A -> (&b: B -> (PA(Some{a}) & (PB(Some{b}) & {f(a, b) == c : C})))

# Universal quantifier over an ambient object predicate S with strict
# propagation of any undefined body on a domain member.
# [impl->req~clafer-constraint-denotation~1]
def Universal(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    out: Maybe<&2, Bool>) -> Type:
  match out:
    case None{}:
      &x: U -> (S(x) & Body(x, None{}))
    case Some{b}:
      match b:
        case True{}:
          @+x: U -> S(x) -> Body(x, Some{True{}})
        case False{}:
          (@+x: U -> S(x) -> (&v: Bool -> Body(x, Some{v}))) &
          ((@+x: U -> S(x) -> Body(x, Some{True{}})) -> Empty)

# Helper dispatching EqualExpr by operand type so subexpressions keep their
# exact index type without equality transport on recursive calls.
def equal_denote_by_ty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    arg_ty: Scope.Ty<s>,
    left: Expr.Expr<s, ctx, arg_ty>,
    right: Expr.Expr<s, ctx, arg_ty>,
    -DL: RawOutcome -> Type,
    -DR: RawOutcome -> Type,
    out: Maybe<&2, Bool>) -> Type:
  match arg_ty:
    case Scope.BooleanTy{}:
      Lift2(Bool, Bool, Bool, Arith.biff, oa => DL(BoolOut{oa}), ob => DR(BoolOut{ob}), out)
    case Scope.IntegerTy{}:
      Lift2(Z.Integer, Z.Integer, Bool, Arith.eq_bool, oa => DL(IntOut{oa}), ob => DR(IntOut{ob}), out)
    case Scope.CollectionTy{k}:
      BoolOfPred(
        CollSame(U, s, k,
          x => eval_coll(U, s, m, ctx, env, k, left, x),
          x => eval_coll(U, s, m, ctx, env, k, right, x)),
        out)

# ============================================================================
# 3. Unified expression denotation, definedness, and satisfaction
# ============================================================================

# Independent partial denotation on raw outcomes (independent of `ty_eq`).
# [impl->req~clafer-constraint-denotation~1]
def DenotesRaw(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, e: Expr.Expr<s, ctx, ty>, out: RawOutcome) -> Type:
  match e:
    case Expr.BooleanExpr{value, ty_eq}:
      match out:
        case BoolOut{ob}: {Some{value} == ob : Maybe<&2, Bool>}
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.IntegerExpr{value, ty_eq}:
      match out:
        case BoolOut{ob}: Empty
        case IntOut{oi}: {Some{value} == oi : Maybe<&2, Z.Integer>}
        case CollOut{}: Empty
    case Expr.EmptyExpr{shape, ty_eq}: Unit
    case Expr.ThisExpr{ty_eq}: Unit
    case Expr.ExtentExpr{vertex, ty_eq}: Unit
    case Expr.VarExpr{vertex, occ, ty_eq}: Unit
    case Expr.MapExpr{edge, ty_eq}: Unit
    case Expr.AndExpr{left, right, ty_eq}:
      match out:
        case BoolOut{ob}:
          Lift2(Bool, Bool, Bool, Arith.band,
            oa => DenotesRaw(U, s, r, m, ctx, env, Scope.BooleanTy{}, left, BoolOut{oa}),
            ob2 => DenotesRaw(U, s, r, m, ctx, env, Scope.BooleanTy{}, right, BoolOut{ob2}),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.NotExpr{arg, ty_eq}:
      match out:
        case BoolOut{ob}:
          Lift1(Bool, Bool, Arith.bnot,
            oa => DenotesRaw(U, s, r, m, ctx, env, Scope.BooleanTy{}, arg, BoolOut{oa}),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.EqualExpr{+arg_ty, +left, +right, ty_eq}:
      match out:
        case BoolOut{ob}:
          equal_denote_by_ty(U, s, m, ctx, env, arg_ty, left, right,
            oa => DenotesRaw(U, s, r, m, ctx, env, arg_ty, left, oa),
            ob2 => DenotesRaw(U, s, r, m, ctx, env, arg_ty, right, ob2),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.LessExpr{left, right, ty_eq}:
      match out:
        case BoolOut{ob}:
          Lift2(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
            oa => DenotesRaw(U, s, r, m, ctx, env, Scope.IntegerTy{}, left, IntOut{oa}),
            ob2 => DenotesRaw(U, s, r, m, ctx, env, Scope.IntegerTy{}, right, IntOut{ob2}),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      match out:
        case BoolOut{ob}: Empty
        case IntOut{oi}:
          Lift2(Z.Integer, Z.Integer, Z.Integer, a => b => Arith.apply_arith(op, a, b),
            oa => DenotesRaw(U, s, r, m, ctx, env, Scope.IntegerTy{}, left, IntOut{oa}),
            ob2 => DenotesRaw(U, s, r, m, ctx, env, Scope.IntegerTy{}, right, IntOut{ob2}),
            oi)
        case CollOut{}: Empty
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
      match out:
        case BoolOut{ob}: Empty
        case IntOut{oi}:
          Navigation.PredResult(U, r,
            u => eval_obj(U, s, m, ctx, env, vertex, arg, u),
            oi)
        case CollOut{}: Empty
    case Expr.CardinalityExpr{shape, arg, ty_eq}:
      match out:
        case BoolOut{ob}: Empty
        case IntOut{oi}:
          Collection.CardResult(CollCarrier(U, s, shape),
            elem => eval_coll(U, s, m, ctx, env, shape, arg, elem),
            oi)
        case CollOut{}: Empty
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}: Unit
    case Expr.SubsetExpr{shape, left, right, ty_eq}:
      match out:
        case BoolOut{ob}:
          BoolOfPred(
            CollSub(U, s, shape,
              elem => eval_coll(U, s, m, ctx, env, shape, left, elem),
              elem => eval_coll(U, s, m, ctx, env, shape, right, elem)),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}: Unit
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}: Unit
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: Unit
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: Unit
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      match out:
        case BoolOut{ob}:
          Universal(U,
            u => eval_obj(U, s, m, ctx, env, Scope.local_element(s, binder), domain, u),
            x => ov => DenotesRaw(U, s, r, m, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, BoolOut{ov}),
            ob)
        case IntOut{oi}: Empty
        case CollOut{}: Empty

# Independent partial denotation of every resolved constraint expression
# (SoSyM Appendix 4 D.1-D.4 / Figure 28, with Q3 ordinary intersection).
# [impl->req~clafer-constraint-denotation~1]
def Denotes(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, e: Expr.Expr<s, ctx, ty>, out: Outcome(U, s, ty)) -> Type:
  DenotesRaw(U, s, r, m, ctx, env, ty, e, embed_outcome(U, s, ty, out))

# Specialized denotation predicates for Boolean and integer expressions.
# [impl->req~clafer-constraint-denotation~1]
def DenotesBool(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, out: Maybe<&2, Bool>) -> Type:
  DenotesRaw(U, s, r, m, ctx, env, Scope.BooleanTy{}, e, BoolOut{out})

# [impl->req~clafer-constraint-denotation~1]
def DenotesInt(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, out: Maybe<&2, Z.Integer>) -> Type:
  DenotesRaw(U, s, r, m, ctx, env, Scope.IntegerTy{}, e, IntOut{out})

# Definedness and satisfaction are separate: false is a defined result.
# [impl->req~clafer-constraint-denotation~1]
def DefinedBool(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    e: Expr.Expr<s, ctx, Scope.BooleanTy{}>) -> Type:
  &b: Bool -> DenotesBool(U, s, r, m, ctx, env, e, Some{b})

# [impl->req~clafer-constraint-denotation~1]
def DefinedInt(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    e: Expr.Expr<s, ctx, Scope.IntegerTy{}>) -> Type:
  &z: Z.Integer -> DenotesInt(U, s, r, m, ctx, env, e, Some{z})

# [impl->req~clafer-constraint-denotation~1]
def Defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    ty: Scope.Ty<s>, e: Expr.Expr<s, ctx, ty>) -> Type:
  match ty:
    case Scope.BooleanTy{}: DefinedBool(U, s, r, m, ctx, env, e)
    case Scope.IntegerTy{}: DefinedInt(U, s, r, m, ctx, env, e)
    case Scope.CollectionTy{k}: Unit

# [impl->req~clafer-constraint-denotation~1]
def Holds(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    e: Expr.Expr<s, ctx, Scope.BooleanTy{}>) -> Type:
  DenotesBool(U, s, r, m, ctx, env, e, Some{True{}})

# ============================================================================
# 4. Outcome, BoolOfPred, Lift1, Lift2, PredResult, and Universal semantic laws
# ============================================================================

def Iff(-A: Type, -B: Type) -> Type:
  (A -> B) & (B -> A)

def iff_refl(-A: Type) -> Iff(A, A):
  (a => a, a => a)

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{x}: True{}

def maybe_default(-A: Data, fallback: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}: fallback
    case Some{x}: x

def maybe_none_some(-A: Data, -a: A, eq: {None{} == Some{a} : Maybe<&2, A>}) -> Empty:
  Logic.false_true(Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{a}, eq))

def maybe_some_none(-A: Data, -a: A, eq: {Some{a} == None{} : Maybe<&2, A>}) -> Empty:
  maybe_none_some(A, a, Equal.sym(Maybe<&2, A>, Some{a}, None{}, eq))

def maybe_some_inj(-A: Data, +a: A, +b: A, eq: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => maybe_default(A, a, m), Some{a}, Some{b}, eq)

def bool_true_false(eq: {True{} == False{} : Bool}) -> Empty:
  Logic.false_true(Equal.sym(Bool, True{}, False{}, eq))

def maybe_true_false(eq: {Some{True{}} == Some{False{}} : Maybe<&2, Bool>}) -> Empty:
  bool_true_false(maybe_some_inj(Bool, True{}, False{}, eq))

def maybe_false_true(eq: {Some{False{}} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  Logic.false_true(maybe_some_inj(Bool, False{}, True{}, eq))

# Transport Navigation.PredResult along extensional predicate equivalence.
def pred_result_transport(-U: Data, +r: R.Code<U>, -P: U -> Type, -Q: U -> Type,
    pq1: Collection.SameObjSet(U, P, Q), pq2: Collection.SameObjSet(U, P, Q),
    +out: Maybe<&2, Z.Integer>,
    res: Navigation.PredResult(U, r, P, out)) -> Navigation.PredResult(U, r, Q, out):
  match out:
    case None{}:
      qwd => res(Navigation.pred_well_defined_transport(U, r, Q, P,
        Collection.same_obj_sym(U, P, Q, pq1),
        Collection.same_obj_sym(U, P, Q, pq2), qwd))
    case Some{n}:
      Navigation.pred_extracts_transport(U, r, P, Q, n, pq1, pq2, res)

# BoolOfPred laws.
def bool_of_pred_true(-P: Type, hp: P) -> BoolOfPred(P, Some{True{}}):
  hp

def bool_of_pred_false(-P: Type, hnp: P -> Empty) -> BoolOfPred(P, Some{False{}}):
  hnp

def bool_of_pred_not_none(-P: Type, h: BoolOfPred(P, None{})) -> Empty:
  h

def bool_of_pred_iff(-P: Type, -Q: Type, fwd: P -> Q, bwd: Q -> P,
    +out: Maybe<&2, Bool>, hp: BoolOfPred(P, out)) -> BoolOfPred(Q, out):
  match out:
    case None{}: hp
    case Some{b}:
      match b:
        case True{}: fwd(hp)
        case False{}: q => hp(bwd(q))

def bool_of_pred_unique(-P: Type, +o1: Maybe<&2, Bool>, +o2: Maybe<&2, Bool>,
    h1: BoolOfPred(P, o1), h2: BoolOfPred(P, o2)) -> {o1 == o2 : Maybe<&2, Bool>}:
  match o1 o2:
    case None{} _: Index.absurd({None{} == o2 : Maybe<&2, Bool>}, h1)
    case Some{b1} None{}: Index.absurd({Some{b1} == None{} : Maybe<&2, Bool>}, h2)
    case Some{True{}} Some{True{}}: {==}
    case Some{True{}} Some{False{}}: Index.absurd({Some{True{}} == Some{False{}} : Maybe<&2, Bool>}, h2(h1))
    case Some{False{}} Some{True{}}: Index.absurd({Some{False{}} == Some{True{}} : Maybe<&2, Bool>}, h1(h2))
    case Some{False{}} Some{False{}}: {==}

# Lift1 laws.
def lift1_some(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    +a: A, ha: PA(Some{a})) -> Lift1(A, B, f, PA, Some{f(a)}):
  (a, (ha, {==}))

def lift1_some_eq(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    +a: A, +b: B, ha: PA(Some{a}), eq: {f(a) == b : B}) -> Lift1(A, B, f, PA, Some{b}):
  (a, (ha, eq))

def lift1_none(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    h: PA(None{})) -> Lift1(A, B, f, PA, None{}):
  h

def lift1_defined_step(-A: Data, -B: Data, f: A -> B, -PA: Maybe<&2, A> -> Type,
    +a: A, ha: PA(Some{a})) -> &b: B -> Lift1(A, B, f, PA, Some{b}):
  (f(a), (a, (ha, {==})))

def lift1_defined(-A: Data, -B: Data, f: A -> B, -PA: Maybe<&2, A> -> Type,
    def_a: &a: A -> PA(Some{a})) -> &b: B -> Lift1(A, B, f, PA, Some{b}):
  match def_a:
    case (a, ha): lift1_defined_step(A, B, f, PA, a, ha)

def lift1_congr_some(-A: Data, -B: Data, -f: A -> B,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    imp: @+oa: Maybe<&2, A> -> PA(oa) -> QA(oa),
    +b: B, +a: A, pair: PA(Some{a}) & {f(a) == b : B}) -> Lift1(A, B, f, QA, Some{b}):
  match pair:
    case (ha, eq): (a, (imp(Some{a}, ha), eq))

def lift1_congr(-A: Data, -B: Data, -f: A -> B,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    imp: @+oa: Maybe<&2, A> -> PA(oa) -> QA(oa),
    +out: Maybe<&2, B>, h: Lift1(A, B, f, PA, out)) -> Lift1(A, B, f, QA, out):
  match out:
    case None{}: imp(None{}, h)
    case Some{b}:
      match h:
        case (a, pair): lift1_congr_some(A, B, f, PA, QA, imp, b, a, pair)

def lift1_unique_none_some(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    uniq: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    +b2: B, h1: PA(None{}), +a2: A, pair2: PA(Some{a2}) & {f(a2) == b2 : B}) ->
    {None{} == Some{b2} : Maybe<&2, B>}:
  match pair2:
    case (ha2, eq2):
      Index.absurd({None{} == Some{b2} : Maybe<&2, B>},
        maybe_none_some(A, a2, uniq(None{}, Some{a2}, h1, ha2)))

def lift1_unique_some_none(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    uniq: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    +b1: B, +a1: A, pair1: PA(Some{a1}) & {f(a1) == b1 : B}, h2: PA(None{})) ->
    {Some{b1} == None{} : Maybe<&2, B>}:
  match pair1:
    case (ha1, eq1):
      Index.absurd({Some{b1} == None{} : Maybe<&2, B>},
        maybe_some_none(A, a1, uniq(Some{a1}, None{}, ha1, h2)))

def lift1_unique_some_some(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    uniq: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    +b1: B, +b2: B,
    +a1: A, pair1: PA(Some{a1}) & {f(a1) == b1 : B},
    +a2: A, pair2: PA(Some{a2}) & {f(a2) == b2 : B}) ->
    {Some{b1} == Some{b2} : Maybe<&2, B>}:
  match pair1:
    case (ha1, eq1):
      match pair2:
        case (ha2, eq2):
          Equal.cong(B, Maybe<&2, B>, x => Some{x}, b1, b2,
            Equal.trans(B, b1, f(a1), b2,
              Equal.sym(B, f(a1), b1, eq1),
              Equal.trans(B, f(a1), f(a2), b2,
                Equal.cong(A, B, f, a1, a2, maybe_some_inj(A, a1, a2, uniq(Some{a1}, Some{a2}, ha1, ha2))),
                eq2)))

def lift1_unique_some_step(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    uniq: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    +b1: B, +b2: B, +a1: A, pair1: PA(Some{a1}) & {f(a1) == b1 : B},
    h2: Lift1(A, B, f, PA, Some{b2})) -> {Some{b1} == Some{b2} : Maybe<&2, B>}:
  match h2:
    case (a2, pair2): lift1_unique_some_some(A, B, f, PA, uniq, b1, b2, a1, pair1, a2, pair2)

def lift1_unique(-A: Data, -B: Data, -f: A -> B, -PA: Maybe<&2, A> -> Type,
    uniq: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    +o1: Maybe<&2, B>, +o2: Maybe<&2, B>,
    h1: Lift1(A, B, f, PA, o1), h2: Lift1(A, B, f, PA, o2)) -> {o1 == o2 : Maybe<&2, B>}:
  match o1 o2:
    case None{} None{}: {==}
    case None{} Some{b2}:
      match h2:
        case (a2, pair2): lift1_unique_none_some(A, B, f, PA, uniq, b2, h1, a2, pair2)
    case Some{b1} None{}:
      match h1:
        case (a1, pair1): lift1_unique_some_none(A, B, f, PA, uniq, b1, a1, pair1, h2)
    case Some{b1} Some{b2}:
      match h1:
        case (a1, pair1): lift1_unique_some_step(A, B, f, PA, uniq, b1, b2, a1, pair1, h2)

# Lift2 laws.
def lift2_some(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    +a: A, +b: B, ha: PA(Some{a}), hb: PB(Some{b})) -> Lift2(A, B, C, f, PA, PB, Some{f(a, b)}):
  (a, (b, (ha, (hb, {==}))))

def lift2_some_eq(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    +a: A, +b: B, +c: C, ha: PA(Some{a}), hb: PB(Some{b}), eq: {f(a, b) == c : C}) ->
    Lift2(A, B, C, f, PA, PB, Some{c}):
  (a, (b, (ha, (hb, eq))))

def lift2_none_left(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    h: PA(None{})) -> Lift2(A, B, C, f, PA, PB, None{}):
  Inl{h}

def lift2_none_right(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    h: PB(None{})) -> Lift2(A, B, C, f, PA, PB, None{}):
  Inr{h}

def lift2_defined_step(-A: Data, -B: Data, -C: Data, f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    +a: A, ha: PA(Some{a}), +b: B, hb: PB(Some{b})) ->
    &c: C -> Lift2(A, B, C, f, PA, PB, Some{c}):
  (f(a, b), (a, (b, (ha, (hb, {==})))))

def lift2_defined_a(-A: Data, -B: Data, -C: Data, f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    +a: A, ha: PA(Some{a}), def_b: &b: B -> PB(Some{b})) ->
    &c: C -> Lift2(A, B, C, f, PA, PB, Some{c}):
  match def_b:
    case (b, hb): lift2_defined_step(A, B, C, f, PA, PB, a, ha, b, hb)

def lift2_defined(-A: Data, -B: Data, -C: Data, f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    def_a: &a: A -> PA(Some{a}), def_b: &b: B -> PB(Some{b})) ->
    &c: C -> Lift2(A, B, C, f, PA, PB, Some{c}):
  match def_a:
    case (a, ha): lift2_defined_a(A, B, C, f, PA, PB, a, ha, def_b)

def lift2_congr_ab(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    -PB: Maybe<&2, B> -> Type, -QB: Maybe<&2, B> -> Type,
    imp_a: @+oa: Maybe<&2, A> -> PA(oa) -> QA(oa),
    imp_b: @+ob: Maybe<&2, B> -> PB(ob) -> QB(ob),
    +c: C, +a: A, +b: B, rest: PA(Some{a}) & (PB(Some{b}) & {f(a, b) == c : C})) ->
    Lift2(A, B, C, f, QA, QB, Some{c}):
  match rest:
    case (ha, (hb, eq)):
      (a, (b, (imp_a(Some{a}, ha), (imp_b(Some{b}, hb), eq))))

def lift2_congr_a(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    -PB: Maybe<&2, B> -> Type, -QB: Maybe<&2, B> -> Type,
    imp_a: @+oa: Maybe<&2, A> -> PA(oa) -> QA(oa),
    imp_b: @+ob: Maybe<&2, B> -> PB(ob) -> QB(ob),
    +c: C, +a: A, rest: &b: B -> (PA(Some{a}) & (PB(Some{b}) & {f(a, b) == c : C}))) ->
    Lift2(A, B, C, f, QA, QB, Some{c}):
  match rest:
    case (b, body): lift2_congr_ab(A, B, C, f, PA, QA, PB, QB, imp_a, imp_b, c, a, b, body)

def lift2_congr(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -QA: Maybe<&2, A> -> Type,
    -PB: Maybe<&2, B> -> Type, -QB: Maybe<&2, B> -> Type,
    imp_a: @+oa: Maybe<&2, A> -> PA(oa) -> QA(oa),
    imp_b: @+ob: Maybe<&2, B> -> PB(ob) -> QB(ob),
    +out: Maybe<&2, C>, h: Lift2(A, B, C, f, PA, PB, out)) -> Lift2(A, B, C, f, QA, QB, out):
  match out:
    case None{}:
      match h:
        case Inl{ha}: Inl{imp_a(None{}, ha)}
        case Inr{hb}: Inr{imp_b(None{}, hb)}
    case Some{c}:
      match h:
        case (a, rest): lift2_congr_a(A, B, C, f, PA, QA, PB, QB, imp_a, imp_b, c, a, rest)

def lift2_unique_none_some_ab(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c2: C, h1: Either<&1, &1, PA(None{}), PB(None{})>,
    +a2: A, +b2: B, rest2: PA(Some{a2}) & (PB(Some{b2}) & {f(a2, b2) == c2 : C})) ->
    {None{} == Some{c2} : Maybe<&2, C>}:
  match h1:
    case Inl{ha1}:
      match rest2:
        case (ha2, (hb2, eq2)):
          Index.absurd({None{} == Some{c2} : Maybe<&2, C>},
            maybe_none_some(A, a2, uniq_a(None{}, Some{a2}, ha1, ha2)))
    case Inr{hb1}:
      match rest2:
        case (ha2, (hb2, eq2)):
          Index.absurd({None{} == Some{c2} : Maybe<&2, C>},
            maybe_none_some(B, b2, uniq_b(None{}, Some{b2}, hb1, hb2)))

def lift2_unique_none_some_a(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c2: C, h1: Either<&1, &1, PA(None{}), PB(None{})>,
    +a2: A, rest2: &b2: B -> (PA(Some{a2}) & (PB(Some{b2}) & {f(a2, b2) == c2 : C}))) ->
    {None{} == Some{c2} : Maybe<&2, C>}:
  match rest2:
    case (b2, body2):
      lift2_unique_none_some_ab(A, B, C, f, PA, PB, uniq_a, uniq_b, c2, h1, a2, b2, body2)

def lift2_unique_some_none_ab(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +a1: A, +b1: B, rest1: PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C}),
    h2: Either<&1, &1, PA(None{}), PB(None{})>) ->
    {Some{c1} == None{} : Maybe<&2, C>}:
  match rest1:
    case (ha1, (hb1, eq1)):
      match h2:
        case Inl{ha2}:
          Index.absurd({Some{c1} == None{} : Maybe<&2, C>},
            maybe_some_none(A, a1, uniq_a(Some{a1}, None{}, ha1, ha2)))
        case Inr{hb2}:
          Index.absurd({Some{c1} == None{} : Maybe<&2, C>},
            maybe_some_none(B, b1, uniq_b(Some{b1}, None{}, hb1, hb2)))

def lift2_unique_some_none_a(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +a1: A, rest1: &b1: B -> (PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C})),
    h2: Either<&1, &1, PA(None{}), PB(None{})>) ->
    {Some{c1} == None{} : Maybe<&2, C>}:
  match rest1:
    case (b1, body1):
      lift2_unique_some_none_ab(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, a1, b1, body1, h2)

def lift2_unique_some_some_ab(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +c2: C,
    +a1: A, +b1: B, body1: PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C}),
    +a2: A, +b2: B, body2: PA(Some{a2}) & (PB(Some{b2}) & {f(a2, b2) == c2 : C})) ->
    {Some{c1} == Some{c2} : Maybe<&2, C>}:
  match body1:
    case (ha1, (hb1, eq1)):
      match body2:
        case (ha2, (hb2, eq2)):
          +eq_a: {a1 == a2 : A} = maybe_some_inj(A, a1, a2, uniq_a(Some{a1}, Some{a2}, ha1, ha2))
          +eq_b: {b1 == b2 : B} = maybe_some_inj(B, b1, b2, uniq_b(Some{b1}, Some{b2}, hb1, hb2))
          +eq_f: {f(a1, b1) == f(a2, b2) : C} =
            Equal.trans(C, f(a1, b1), f(a2, b1), f(a2, b2),
              Equal.cong(A, C, x => f(x, b1), a1, a2, eq_a),
              Equal.cong(B, C, y => f(a2, y), b1, b2, eq_b))
          Equal.cong(C, Maybe<&2, C>, x => Some{x}, c1, c2,
            Equal.trans(C, c1, f(a1, b1), c2,
              Equal.sym(C, f(a1, b1), c1, eq1),
              Equal.trans(C, f(a1, b1), f(a2, b2), c2, eq_f, eq2)))

def lift2_unique_some_some_a2(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +c2: C,
    +a1: A, +b1: B, body1: PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C}),
    +a2: A, rest2: &b2: B -> (PA(Some{a2}) & (PB(Some{b2}) & {f(a2, b2) == c2 : C}))) ->
    {Some{c1} == Some{c2} : Maybe<&2, C>}:
  match rest2:
    case (b2, body2):
      lift2_unique_some_some_ab(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, c2, a1, b1, body1, a2, b2, body2)

def lift2_unique_some_some_b1(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +c2: C,
    +a1: A, +b1: B, body1: PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C}),
    h2: Lift2(A, B, C, f, PA, PB, Some{c2})) ->
    {Some{c1} == Some{c2} : Maybe<&2, C>}:
  match h2:
    case (a2, rest2):
      lift2_unique_some_some_a2(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, c2, a1, b1, body1, a2, rest2)

def lift2_unique_some_some_a1(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +c1: C, +c2: C,
    +a1: A, rest1: &b1: B -> (PA(Some{a1}) & (PB(Some{b1}) & {f(a1, b1) == c1 : C})),
    h2: Lift2(A, B, C, f, PA, PB, Some{c2})) ->
    {Some{c1} == Some{c2} : Maybe<&2, C>}:
  match rest1:
    case (b1, body1):
      lift2_unique_some_some_b1(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, c2, a1, b1, body1, h2)

def lift2_unique(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    -PA: Maybe<&2, A> -> Type, -PB: Maybe<&2, B> -> Type,
    uniq_a: @+o1: Maybe<&2, A> -> @+o2: Maybe<&2, A> -> PA(o1) -> PA(o2) -> {o1 == o2 : Maybe<&2, A>},
    uniq_b: @+o1: Maybe<&2, B> -> @+o2: Maybe<&2, B> -> PB(o1) -> PB(o2) -> {o1 == o2 : Maybe<&2, B>},
    +o1: Maybe<&2, C>, +o2: Maybe<&2, C>,
    h1: Lift2(A, B, C, f, PA, PB, o1), h2: Lift2(A, B, C, f, PA, PB, o2)) -> {o1 == o2 : Maybe<&2, C>}:
  match o1 o2:
    case None{} None{}: {==}
    case None{} Some{c2}:
      match h2:
        case (a2, rest2):
          lift2_unique_none_some_a(A, B, C, f, PA, PB, uniq_a, uniq_b, c2, h1, a2, rest2)
    case Some{c1} None{}:
      match h1:
        case (a1, rest1):
          lift2_unique_some_none_a(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, a1, rest1, h2)
    case Some{c1} Some{c2}:
      match h1:
        case (a1, rest1):
          lift2_unique_some_some_a1(A, B, C, f, PA, PB, uniq_a, uniq_b, c1, c2, a1, rest1, h2)

# Universal quantifier laws (Clafer.Constraints.universal_empty / universal_defined / universal_undefined).
# [proof->req~clafer-constraint-semantic-laws~1]
def universal_empty(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    emp: @+x: U -> S(x) -> Empty) -> Universal(U, S, Body, Some{True{}}):
  x => sx => Index.absurd(Body(x, Some{True{}}), emp(x, sx))

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_defined_true(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_true: @+x: U -> S(x) -> Body(x, Some{True{}})) -> Universal(U, S, Body, Some{True{}}):
  all_true

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_defined_false(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b})),
    not_all_true: (@+x: U -> S(x) -> Body(x, Some{True{}})) -> Empty) ->
    Universal(U, S, Body, Some{False{}}):
  (all_def, not_all_true)

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_defined(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b})),
    dec: Either<&1, &1,
      @+x: U -> S(x) -> Body(x, Some{True{}}),
      (@+x: U -> S(x) -> Body(x, Some{True{}})) -> Empty>) ->
    &b: Bool -> Universal(U, S, Body, Some{b}):
  match dec:
    case Inl{all_true}: (True{}, all_true)
    case Inr{not_all_true}: (False{}, (all_def, not_all_true))

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_defined_of_counterexample(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b})),
    +c: U, sc: S(c), not_true: Body(c, Some{True{}}) -> Empty) ->
    Universal(U, S, Body, Some{False{}}):
  (all_def, all_true => not_true(all_true(c, sc)))

def universal_defined_not_none_step(-U: Data, -Body: U -> Maybe<&2, Bool> -> Type,
    +x: U,
    disj: @+y: U -> @+b: Bool -> Body(y, Some{b}) -> Body(y, None{}) -> Empty,
    b_none: Body(x, None{}),
    def_x: &b: Bool -> Body(x, Some{b})) -> Empty:
  match def_x:
    case (b, b_some): disj(x, b, b_some, b_none)

def universal_defined_not_none_at(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b})),
    disj: @+x: U -> @+b: Bool -> Body(x, Some{b}) -> Body(x, None{}) -> Empty,
    +x: U, pair: S(x) & Body(x, None{})) -> Empty:
  match pair:
    case (sx, b_none):
      universal_defined_not_none_step(U, Body, x, disj, b_none, all_def(x, sx))

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_defined_not_none(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b})),
    disj: @+x: U -> @+b: Bool -> Body(x, Some{b}) -> Body(x, None{}) -> Empty,
    u_none: Universal(U, S, Body, None{})) -> Empty:
  match u_none:
    case (x, pair):
      universal_defined_not_none_at(U, S, Body, all_def, disj, x, pair)

# [proof->req~clafer-constraint-semantic-laws~1]
def universal_undefined(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    +x: U, sx: S(x), hb: Body(x, None{})) -> Universal(U, S, Body, None{}):
  (x, (sx, hb))

def universal_congr_none_at(-U: Data, -S1: U -> Type, -S2: U -> Type,
    -Body: U -> Maybe<&2, Bool> -> Type,
    forth: Collection.SubsetObj(U, S1, S2),
    +x: U, pair: S1(x) & Body(x, None{})) -> Universal(U, S2, Body, None{}):
  match pair:
    case (sx, hb): (x, (forth(x, sx), hb))

def universal_congr_set(-U: Data, -S1: U -> Type, -S2: U -> Type,
    -Body: U -> Maybe<&2, Bool> -> Type,
    same: Collection.SameObjSet(U, S1, S2),
    +out: Maybe<&2, Bool>, u1: Universal(U, S1, Body, out)) -> Universal(U, S2, Body, out):
  match same:
    case (forth, back):
      match out:
        case None{}:
          match u1:
            case (x, pair): universal_congr_none_at(U, S1, S2, Body, forth, x, pair)
        case Some{b}:
          match b:
            case True{}:
              x => s2x => u1(x, back(x, s2x))
            case False{}:
              match u1:
                case (all_def, not_all_true):
                  (x => s2x => all_def(x, back(x, s2x)),
                   all_true_2 => not_all_true(x => s1x => all_true_2(x, forth(x, s1x))))

def universal_unique_none_true_at(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    disj: @+x: U -> @+b: Bool -> Body(x, Some{b}) -> Body(x, None{}) -> Empty,
    +x: U, pair: S(x) & Body(x, None{}),
    u2: @+y: U -> S(y) -> Body(y, Some{True{}})) -> Empty:
  match pair:
    case (sx, b_none): disj(x, True{}, u2(x, sx), b_none)

def universal_unique(-U: Data, -S: U -> Type, -Body: U -> Maybe<&2, Bool> -> Type,
    disj: @+x: U -> @+b: Bool -> Body(x, Some{b}) -> Body(x, None{}) -> Empty,
    +o1: Maybe<&2, Bool>, +o2: Maybe<&2, Bool>,
    u1: Universal(U, S, Body, o1), u2: Universal(U, S, Body, o2)) ->
    {o1 == o2 : Maybe<&2, Bool>}:
  match o1 o2:
    case None{} None{}: {==}
    case None{} Some{True{}}:
      match u1:
        case (x, pair):
          Index.absurd({None{} == Some{True{}} : Maybe<&2, Bool>},
            universal_unique_none_true_at(U, S, Body, disj, x, pair, u2))
    case None{} Some{False{}}:
      match u2:
        case (all_def, not_all_true):
          Index.absurd({None{} == Some{False{}} : Maybe<&2, Bool>},
            universal_defined_not_none(U, S, Body, all_def, disj, u1))
    case Some{True{}} None{}:
      match u2:
        case (x, pair):
          Index.absurd({Some{True{}} == None{} : Maybe<&2, Bool>},
            universal_unique_none_true_at(U, S, Body, disj, x, pair, u1))
    case Some{False{}} None{}:
      match u1:
        case (all_def, not_all_true):
          Index.absurd({Some{False{}} == None{} : Maybe<&2, Bool>},
            universal_defined_not_none(U, S, Body, all_def, disj, u2))
    case Some{True{}} Some{True{}}: {==}
    case Some{True{}} Some{False{}}:
      match u2:
        case (all_def, not_all_true):
          Index.absurd({Some{True{}} == Some{False{}} : Maybe<&2, Bool>}, not_all_true(u1))
    case Some{False{}} Some{True{}}:
      match u1:
        case (all_def, not_all_true):
          Index.absurd({Some{False{}} == Some{True{}} : Maybe<&2, Bool>}, not_all_true(u2))
    case Some{False{}} Some{False{}}: {==}

# ============================================================================
# 5. Collection constructor equations and relation-carrier bridges
# ============================================================================

def coll_same_rel_to(-U: Data, +s: Support.Support, +x: Support.Vertex(s), +y: Support.Vertex(s),
    -P: Collection.ObjPair(U) -> Type, -Q: Collection.ObjPair(U) -> Type,
    eq: CollSame(U, s, Scope.Relation{x, y}, P, Q)) ->
    Collection.SameRelSet(U, a => b => P(Pair.LinkPair{a, b}), a => b => Q(Pair.LinkPair{a, b})):
  match eq:
    case (forth, back):
      (a => b => h => forth(Pair.LinkPair{a, b}, h),
       a => b => h => back(Pair.LinkPair{a, b}, h))

def coll_same_rel_from_at(-U: Data, -P: Collection.ObjPair(U) -> Type, -Q: Collection.ObjPair(U) -> Type,
    f: @+a: U -> @+b: U -> P(Pair.LinkPair{a, b}) -> Q(Pair.LinkPair{a, b}),
    +p: Collection.ObjPair(U), h: P(p)) -> Q(p):
  match p:
    case Pair.LinkPair{a, b}: f(a, b, h)

def coll_same_rel_from(-U: Data, +s: Support.Support, +x: Support.Vertex(s), +y: Support.Vertex(s),
    -P: Collection.ObjPair(U) -> Type, -Q: Collection.ObjPair(U) -> Type,
    eq: Collection.SameRelSet(U, a => b => P(Pair.LinkPair{a, b}), a => b => Q(Pair.LinkPair{a, b}))) ->
    CollSame(U, s, Scope.Relation{x, y}, P, Q):
  match eq:
    case (forth, back):
      (p => h => coll_same_rel_from_at(U, P, Q, forth, p, h),
       p => h => coll_same_rel_from_at(U, Q, P, back, p, h))

def coll_sub_rel_to(-U: Data, +s: Support.Support, +x: Support.Vertex(s), +y: Support.Vertex(s),
    -P: Collection.ObjPair(U) -> Type, -Q: Collection.ObjPair(U) -> Type,
    sub: CollSub(U, s, Scope.Relation{x, y}, P, Q)) ->
    Collection.SubsetRel(U, a => b => P(Pair.LinkPair{a, b}), a => b => Q(Pair.LinkPair{a, b})):
  a => b => h => sub(Pair.LinkPair{a, b}, h)

def coll_sub_rel_from(-U: Data, +s: Support.Support, +x: Support.Vertex(s), +y: Support.Vertex(s),
    -P: Collection.ObjPair(U) -> Type, -Q: Collection.ObjPair(U) -> Type,
    sub: Collection.SubsetRel(U, a => b => P(Pair.LinkPair{a, b}), a => b => Q(Pair.LinkPair{a, b}))) ->
    CollSub(U, s, Scope.Relation{x, y}, P, Q):
  p => h => coll_same_rel_from_at(U, P, Q, sub, p, h)

# [proof->req~clafer-constraint-denotation~1]
def eval_empty_coll(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Collection.SameObjSet(CollCarrier(U, s, k),
      elem => eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem),
      Collection.EmptyObj(CollCarrier(U, s, k))):
  Collection.same_obj_refl(CollCarrier(U, s, k), Collection.EmptyObj(CollCarrier(U, s, k)))

# [proof->req~clafer-constraint-denotation~1]
def eval_empty_obj(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s)) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, x, Expr.empty_expr(s, ctx, Scope.Objects{x}), u),
      Collection.EmptyObj(U)):
  Collection.same_obj_refl(U, Collection.EmptyObj(U))

# [proof->req~clafer-constraint-denotation~1]
def eval_empty_rel(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s)) ->
    Collection.SameRelSet(U,
      a => b => eval_rel(U, s, m, ctx, env, x, y, Expr.empty_expr(s, ctx, Scope.Relation{x, y}), a, b),
      Collection.EmptyRel(U)):
  Collection.same_rel_refl(U, Collection.EmptyRel(U))

# [proof->req~clafer-constraint-environments~1]
def eval_this(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, Support.context(s), Expr.this_expr(s, ctx), u),
      Collection.SingletonObj(U, Env.this_of(U, s, ctx, env))):
  Collection.same_obj_refl(U, Collection.SingletonObj(U, Env.this_of(U, s, ctx, env)))

# [proof->req~clafer-constraint-denotation~1]
def eval_extent(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s)) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, x, Expr.extent_expr(s, ctx, x), u),
      u => Vertex.Contains(U, Binding.obj_at(s, U, m, x), u)):
  Collection.same_obj_refl(U, u => Vertex.Contains(U, Binding.obj_at(s, U, m, x), u))

# [proof->req~clafer-constraint-environments~1]
def eval_var(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +v: Scope.Var<s, ctx, x>) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, x, Expr.var_expr(s, ctx, x, v), u),
      Collection.SingletonObj(U, Env.lookup(U, s, ctx, x, env, v))):
  Collection.same_obj_refl(U, Collection.SingletonObj(U, Env.lookup(U, s, ctx, x, env, v)))

# [proof->req~clafer-constraint-denotation~1]
def eval_map(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +f: Support.Edge(s)) ->
    Collection.SameRelSet(U,
      a => b => eval_rel(U, s, m, ctx, env, Support.map_source(s, f), Support.map_target(s, f),
        Expr.map_expr(s, ctx, f), a, b),
      Collection.AmbientRel(U, Binding.arrow_at(s, U, m, f))):
  Collection.same_rel_refl(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, f)))

def eval_set_op_coll_to(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +elem: CollCarrier(U, s, k),
    h: eval_coll(U, s, m, ctx, env, k, Expr.set_op_expr(s, ctx, op, k, a, b), elem)) ->
    Collection.OpObj(CollCarrier(U, s, k), op,
      z => eval_coll(U, s, m, ctx, env, k, a, z),
      z => eval_coll(U, s, m, ctx, env, k, b, z), elem):
  match op:
    case Expr.UnionOp{}: h
    case Expr.DifferenceOp{}: h
    case Expr.IntersectionOp{}: h

def eval_set_op_coll_from(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +elem: CollCarrier(U, s, k),
    h: Collection.OpObj(CollCarrier(U, s, k), op,
      z => eval_coll(U, s, m, ctx, env, k, a, z),
      z => eval_coll(U, s, m, ctx, env, k, b, z), elem)) ->
    eval_coll(U, s, m, ctx, env, k, Expr.set_op_expr(s, ctx, op, k, a, b), elem):
  match op:
    case Expr.UnionOp{}: h
    case Expr.DifferenceOp{}: h
    case Expr.IntersectionOp{}: h

# [proof->req~clafer-constraint-denotation~1]
def eval_set_op_coll(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Collection.SameObjSet(CollCarrier(U, s, k),
      elem => eval_coll(U, s, m, ctx, env, k, Expr.set_op_expr(s, ctx, op, k, a, b), elem),
      Collection.OpObj(CollCarrier(U, s, k), op,
        elem => eval_coll(U, s, m, ctx, env, k, a, elem),
        elem => eval_coll(U, s, m, ctx, env, k, b, elem))):
  (elem => h => eval_set_op_coll_to(U, s, m, ctx, env, op, k, a, b, elem, h),
   elem => h => eval_set_op_coll_from(U, s, m, ctx, env, op, k, a, b, elem, h))

# [proof->req~clafer-constraint-denotation~1]
def eval_set_op_obj(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +x: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, x, Expr.set_op_expr(s, ctx, op, Scope.Objects{x}, a, b), u),
      Collection.OpObj(U, op,
        u => eval_obj(U, s, m, ctx, env, x, a, u),
        u => eval_obj(U, s, m, ctx, env, x, b, u))):
  eval_set_op_coll(U, s, m, ctx, env, op, Scope.Objects{x}, a, b)

def eval_set_op_rel_to(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +p: U, +q: U,
    h: eval_rel(U, s, m, ctx, env, x, y, Expr.set_op_expr(s, ctx, op, Scope.Relation{x, y}, a, b), p, q)) ->
    Collection.OpRel(U, op,
      u => v => eval_rel(U, s, m, ctx, env, x, y, a, u, v),
      u => v => eval_rel(U, s, m, ctx, env, x, y, b, u, v), p, q):
  match op:
    case Expr.UnionOp{}: h
    case Expr.DifferenceOp{}: h
    case Expr.IntersectionOp{}: h

def eval_set_op_rel_from(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +p: U, +q: U,
    h: Collection.OpRel(U, op,
      u => v => eval_rel(U, s, m, ctx, env, x, y, a, u, v),
      u => v => eval_rel(U, s, m, ctx, env, x, y, b, u, v), p, q)) ->
    eval_rel(U, s, m, ctx, env, x, y, Expr.set_op_expr(s, ctx, op, Scope.Relation{x, y}, a, b), p, q):
  match op:
    case Expr.UnionOp{}: h
    case Expr.DifferenceOp{}: h
    case Expr.IntersectionOp{}: h

# [proof->req~clafer-constraint-denotation~1]
def eval_set_op_rel(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +x: Support.Vertex(s), +y: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.SameRelSet(U,
      p => q => eval_rel(U, s, m, ctx, env, x, y, Expr.set_op_expr(s, ctx, op, Scope.Relation{x, y}, a, b), p, q),
      Collection.OpRel(U, op,
        p => q => eval_rel(U, s, m, ctx, env, x, y, a, p, q),
        p => q => eval_rel(U, s, m, ctx, env, x, y, b, p, q))):
  (p => q => h => eval_set_op_rel_to(U, s, m, ctx, env, op, x, y, a, b, p, q, h),
   p => q => h => eval_set_op_rel_from(U, s, m, ctx, env, op, x, y, a, b, p, q, h))

# [proof->req~clafer-constraint-denotation~1]
def eval_image(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>) ->
    Collection.SameObjSet(U,
      y => eval_obj(U, s, m, ctx, env, dst, Expr.image_expr(s, ctx, src, dst, base, rel), y),
      Collection.RelImage(U,
        x => eval_obj(U, s, m, ctx, env, src, base, x),
        x => y => eval_rel(U, s, m, ctx, env, src, dst, rel, x, y))):
  Collection.same_obj_refl(U,
    Collection.RelImage(U,
      x => eval_obj(U, s, m, ctx, env, src, base, x),
      x => y => eval_rel(U, s, m, ctx, env, src, dst, rel, x, y)))

# Direct bridge from image along a support map to Navigation.ArrowImage.
# [proof->req~clafer-constraint-denotation~1]
def eval_obj_rel_image_eq(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +f: Support.Edge(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Support.map_source(s, f)}}>) ->
    Collection.SameObjSet(U,
      y => eval_obj(U, s, m, ctx, env, Support.map_target(s, f),
        Expr.image_expr(s, ctx, Support.map_source(s, f), Support.map_target(s, f),
          base, Expr.map_expr(s, ctx, f)), y),
      y => Navigation.ArrowImage(U, Binding.arrow_at(s, U, m, f),
        x => eval_obj(U, s, m, ctx, env, Support.map_source(s, f), base, x), y)):
  Collection.rel_image_ambient_eq(U, Binding.arrow_at(s, U, m, f),
    x => eval_obj(U, s, m, ctx, env, Support.map_source(s, f), base, x))

# [proof->req~clafer-constraint-denotation~1]
def eval_join(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>) ->
    Collection.SameRelSet(U,
      a => c => eval_rel(U, s, m, ctx, env, x, z, Expr.join_expr(s, ctx, x, y, z, left, right), a, c),
      Collection.RelJoin(U,
        a => b => eval_rel(U, s, m, ctx, env, x, y, left, a, b),
        b => c => eval_rel(U, s, m, ctx, env, y, z, right, b, c))):
  Collection.same_rel_refl(U,
    Collection.RelJoin(U,
      a => b => eval_rel(U, s, m, ctx, env, x, y, left, a, b),
      b => c => eval_rel(U, s, m, ctx, env, y, z, right, b, c)))

# [proof->req~clafer-constraint-denotation~1]
def eval_widen_objects(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +w: Widen.Widen<s, src, dst>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, dst, Expr.widen_objects_expr(s, ctx, src, dst, w, arg), u),
      u => eval_obj(U, s, m, ctx, env, src, arg, u)):
  Collection.same_obj_refl(U, u => eval_obj(U, s, m, ctx, env, src, arg, u))

def eval_obj_widen_eq(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +w: Widen.Widen<s, src, dst>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>) ->
    Collection.SameObjSet(U,
      u => eval_obj(U, s, m, ctx, env, dst, Expr.widen_objects_expr(s, ctx, src, dst, w, arg), u),
      u => eval_obj(U, s, m, ctx, env, src, arg, u)):
  eval_widen_objects(U, s, m, ctx, env, src, dst, w, arg)

# [proof->req~clafer-constraint-denotation~1]
def eval_widen_relation(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws: Widen.Widen<s, x, x2>, +wd: Widen.Widen<s, y, y2>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.SameRelSet(U,
      a => b => eval_rel(U, s, m, ctx, env, x2, y2, Expr.widen_relation_expr(s, ctx, x, y, x2, y2, ws, wd, arg), a, b),
      a => b => eval_rel(U, s, m, ctx, env, x, y, arg, a, b)):
  Collection.same_rel_refl(U, a => b => eval_rel(U, s, m, ctx, env, x, y, arg, a, b))

# ============================================================================
# 6. Boolean and integer constructor equations (SoSyM D.4)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
def denote_boolean(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Bool, +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, b), out),
      {Some{b} == out : Maybe<&2, Bool>}):
  iff_refl({Some{b} == out : Maybe<&2, Bool>})

def denote_boolean_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>, +b: Bool) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, b), Some{b}):
  {==}

def denote_boolean_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Bool, +out: Maybe<&2, Bool>,
    h: DenotesBool(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, b), out)) ->
    {Some{b} == out : Maybe<&2, Bool>}:
  h

# [proof->req~clafer-constraint-denotation~1]
def denote_integer(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +z: Z.Integer, +out: Maybe<&2, Z.Integer>) ->
    Iff(
      DenotesInt(U, s, r, m, ctx, env, Expr.integer_expr(s, ctx, z), out),
      {Some{z} == out : Maybe<&2, Z.Integer>}):
  iff_refl({Some{z} == out : Maybe<&2, Z.Integer>})

def denote_integer_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>, +z: Z.Integer) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.integer_expr(s, ctx, z), Some{z}):
  {==}

def denote_integer_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +z: Z.Integer, +out: Maybe<&2, Z.Integer>,
    h: DenotesInt(U, s, r, m, ctx, env, Expr.integer_expr(s, ctx, z), out)) ->
    {Some{z} == out : Maybe<&2, Z.Integer>}:
  h

# [proof->req~clafer-constraint-denotation~1]
def denote_not(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a), out),
      Lift1(Bool, Bool, Arith.bnot,
        oa => DenotesBool(U, s, r, m, ctx, env, a, oa), out)):
  iff_refl(Lift1(Bool, Bool, Arith.bnot,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa), out))

def denote_not_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v: Bool,
    ha: DenotesBool(U, s, r, m, ctx, env, a, Some{v})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a), Some{Arith.bnot(v)}):
  (v, (ha, {==}))

def denotes_not_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    ha: DenotesBool(U, s, r, m, ctx, env, a, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a), None{}):
  ha

# [proof->req~clafer-constraint-denotation~1]
def denote_and(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b), out),
      Lift2(Bool, Bool, Bool, Arith.band,
        oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
        ob => DenotesBool(U, s, r, m, ctx, env, b, ob), out)):
  iff_refl(Lift2(Bool, Bool, Bool, Arith.band,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
    ob => DenotesBool(U, s, r, m, ctx, env, b, ob), out))

def denote_and_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +va: Bool, +vb: Bool,
    ha: DenotesBool(U, s, r, m, ctx, env, a, Some{va}),
    hb: DenotesBool(U, s, r, m, ctx, env, b, Some{vb})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b), Some{Arith.band(va, vb)}):
  (va, (vb, (ha, (hb, {==}))))

def denotes_and_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    ha: DenotesBool(U, s, r, m, ctx, env, a, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b), None{}):
  Inl{ha}

def denotes_and_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    hb: DenotesBool(U, s, r, m, ctx, env, b, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b), None{}):
  Inr{hb}

# [proof->req~clafer-constraint-denotation~1]
def denote_equal_bool(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b), out),
      Lift2(Bool, Bool, Bool, Arith.biff,
        oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
        ob => DenotesBool(U, s, r, m, ctx, env, b, ob), out)):
  iff_refl(Lift2(Bool, Bool, Bool, Arith.biff,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
    ob => DenotesBool(U, s, r, m, ctx, env, b, ob), out))

def denote_equal_bool_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +va: Bool, +vb: Bool,
    ha: DenotesBool(U, s, r, m, ctx, env, a, Some{va}),
    hb: DenotesBool(U, s, r, m, ctx, env, b, Some{vb})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b), Some{Arith.biff(va, vb)}):
  (va, (vb, (ha, (hb, {==}))))

def denotes_equal_bool_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    ha: DenotesBool(U, s, r, m, ctx, env, a, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b), None{}):
  Inl{ha}

def denotes_equal_bool_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    hb: DenotesBool(U, s, r, m, ctx, env, b, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b), None{}):
  Inr{hb}

# [proof->req~clafer-constraint-denotation~1]
def denote_equal_int(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b), out),
      Lift2(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
        oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
        ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out)):
  iff_refl(Lift2(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out))

def denote_equal_int_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +za: Z.Integer, +zb: Z.Integer,
    ha: DenotesInt(U, s, r, m, ctx, env, a, Some{za}),
    hb: DenotesInt(U, s, r, m, ctx, env, b, Some{zb})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b), Some{Arith.eq_bool(za, zb)}):
  (za, (zb, (ha, (hb, {==}))))

def denotes_equal_int_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    ha: DenotesInt(U, s, r, m, ctx, env, a, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b), None{}):
  Inl{ha}

def denotes_equal_int_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    hb: DenotesInt(U, s, r, m, ctx, env, b, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b), None{}):
  Inr{hb}

# [proof->req~clafer-constraint-denotation~1]
def denote_equal_coll(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.CollectionTy{k}, a, b), out),
      BoolOfPred(
        CollSame(U, s, k,
          elem => eval_coll(U, s, m, ctx, env, k, a, elem),
          elem => eval_coll(U, s, m, ctx, env, k, b, elem)),
        out)):
  iff_refl(BoolOfPred(
    CollSame(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem)),
    out))

def denote_equal_coll_true(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    same: CollSame(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem))) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.CollectionTy{k}, a, b), Some{True{}}):
  same

def denote_equal_coll_false(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    neq: CollSame(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem)) -> Empty) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.CollectionTy{k}, a, b), Some{False{}}):
  neq

# [proof->req~clafer-constraint-denotation~1]
def denote_less(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b), out),
      Lift2(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
        oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
        ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out)):
  iff_refl(Lift2(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out))

def denote_less_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +za: Z.Integer, +zb: Z.Integer,
    ha: DenotesInt(U, s, r, m, ctx, env, a, Some{za}),
    hb: DenotesInt(U, s, r, m, ctx, env, b, Some{zb})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b), Some{Arith.lt_bool(za, zb)}):
  (za, (zb, (ha, (hb, {==}))))

def denotes_less_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    ha: DenotesInt(U, s, r, m, ctx, env, a, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b), None{}):
  Inl{ha}

def denotes_less_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    hb: DenotesInt(U, s, r, m, ctx, env, b, None{})) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b), None{}):
  Inr{hb}

# [proof->req~clafer-constraint-denotation~1]
def denote_arithmetic(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.Arithmetic,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Z.Integer>) ->
    Iff(
      DenotesInt(U, s, r, m, ctx, env, Expr.arithmetic_expr(s, ctx, op, a, b), out),
      Lift2(Z.Integer, Z.Integer, Z.Integer, x => y => Arith.apply_arith(op, x, y),
        oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
        ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out)):
  iff_refl(Lift2(Z.Integer, Z.Integer, Z.Integer, x => y => Arith.apply_arith(op, x, y),
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), out))

def denote_arithmetic_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.Arithmetic,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +za: Z.Integer, +zb: Z.Integer,
    ha: DenotesInt(U, s, r, m, ctx, env, a, Some{za}),
    hb: DenotesInt(U, s, r, m, ctx, env, b, Some{zb})) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.arithmetic_expr(s, ctx, op, a, b), Some{Arith.apply_arith(op, za, zb)}):
  (za, (zb, (ha, (hb, {==}))))

def denotes_arithmetic_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.Arithmetic,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    ha: DenotesInt(U, s, r, m, ctx, env, a, None{})) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.arithmetic_expr(s, ctx, op, a, b), None{}):
  Inl{ha}

def denotes_arithmetic_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.Arithmetic,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    hb: DenotesInt(U, s, r, m, ctx, env, b, None{})) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.arithmetic_expr(s, ctx, op, a, b), None{}):
  Inr{hb}

# [proof->req~clafer-constraint-denotation~1]
def denote_integer_of(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +prim: {Support.is_integer(s, v) == True{} : Bool},
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +out: Maybe<&2, Z.Integer>) ->
    Iff(
      DenotesInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, prim, a), out),
      Navigation.PredResult(U, r, u => eval_obj(U, s, m, ctx, env, v, a, u), out)):
  iff_refl(Navigation.PredResult(U, r, u => eval_obj(U, s, m, ctx, env, v, a, u), out))

def denote_integer_of_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +prim: {Support.is_integer(s, v) == True{} : Bool},
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +out: Maybe<&2, Z.Integer>,
    h: Navigation.PredResult(U, r, u => eval_obj(U, s, m, ctx, env, v, a, u), out)) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, prim, a), out):
  h

def denote_integer_of_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +prim: {Support.is_integer(s, v) == True{} : Bool},
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +out: Maybe<&2, Z.Integer>,
    h: DenotesInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, prim, a), out)) ->
    Navigation.PredResult(U, r, u => eval_obj(U, s, m, ctx, env, v, a, u), out):
  h

# [proof->req~clafer-constraint-denotation~1]
def denote_cardinality(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +out: Maybe<&2, Z.Integer>) ->
    Iff(
      DenotesInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, k, a), out),
      Collection.CardResult(CollCarrier(U, s, k),
        elem => eval_coll(U, s, m, ctx, env, k, a, elem), out)):
  iff_refl(Collection.CardResult(CollCarrier(U, s, k),
    elem => eval_coll(U, s, m, ctx, env, k, a, elem), out))

def denote_cardinality_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +out: Maybe<&2, Z.Integer>,
    h: Collection.CardResult(CollCarrier(U, s, k),
      elem => eval_coll(U, s, m, ctx, env, k, a, elem), out)) ->
    DenotesInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, k, a), out):
  h

def denote_cardinality_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +out: Maybe<&2, Z.Integer>,
    h: DenotesInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, k, a), out)) ->
    Collection.CardResult(CollCarrier(U, s, k),
      elem => eval_coll(U, s, m, ctx, env, k, a, elem), out):
  h

# [proof->req~clafer-constraint-denotation~1]
def denote_subset(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.subset_expr(s, ctx, k, a, b), out),
      BoolOfPred(
        CollSub(U, s, k,
          elem => eval_coll(U, s, m, ctx, env, k, a, elem),
          elem => eval_coll(U, s, m, ctx, env, k, b, elem)),
        out)):
  iff_refl(BoolOfPred(
    CollSub(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem)),
    out))

def denote_subset_true(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sub: CollSub(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem))) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.subset_expr(s, ctx, k, a, b), Some{True{}}):
  sub

def denote_subset_false(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +b: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    nsub: CollSub(U, s, k,
      elem => eval_coll(U, s, m, ctx, env, k, a, elem),
      elem => eval_coll(U, s, m, ctx, env, k, b, elem)) -> Empty) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.subset_expr(s, ctx, k, a, b), Some{False{}}):
  nsub

# [proof->req~clafer-constraint-denotation~1]
def denote_all(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>, +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>) ->
    Iff(
      DenotesBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body), out),
      Universal(U,
        u => eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
        x => ob => DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
        out)):
  iff_refl(Universal(U,
    u => eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
    x => ob => DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
    out))

def denote_all_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>, +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    h: Universal(U,
      u => eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
      x => ob => DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
      out)) ->
    DenotesBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body), out):
  h

def denote_all_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>, +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    h: DenotesBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body), out)) ->
    Universal(U,
      u => eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, u),
      x => ob => DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
      out):
  h

# ============================================================================
# 7. Transport, Holds, and definedness combinator helpers
# ============================================================================

def denotes_bool_transport(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    -o1: Maybe<&2, Bool>, +o2: Maybe<&2, Bool>,
    eq: {o1 == o2 : Maybe<&2, Bool>},
    h: DenotesBool(U, s, r, m, ctx, env, e, o1)) ->
    DenotesBool(U, s, r, m, ctx, env, e, o2):
  %eq : DenotesBool(U, s, r, m, ctx, env, e, _)
  h

def denotes_int_transport(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    -o1: Maybe<&2, Z.Integer>, +o2: Maybe<&2, Z.Integer>,
    eq: {o1 == o2 : Maybe<&2, Z.Integer>},
    h: DenotesInt(U, s, r, m, ctx, env, e, o1)) ->
    DenotesInt(U, s, r, m, ctx, env, e, o2):
  %eq : DenotesInt(U, s, r, m, ctx, env, e, _)
  h

def holds_of_denotes_true(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    h: DenotesBool(U, s, r, m, ctx, env, e, Some{True{}})) ->
    Holds(U, s, r, m, ctx, env, e):
  h

def denotes_true_of_holds(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    h: Holds(U, s, r, m, ctx, env, e)) ->
    DenotesBool(U, s, r, m, ctx, env, e, Some{True{}}):
  h

def defined_bool_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Bool,
    h: DenotesBool(U, s, r, m, ctx, env, e, Some{b})) ->
    DefinedBool(U, s, r, m, ctx, env, e):
  (b, h)

def defined_int_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +z: Z.Integer,
    h: DenotesInt(U, s, r, m, ctx, env, e, Some{z})) ->
    DefinedInt(U, s, r, m, ctx, env, e):
  (z, h)

def defined_coll(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Defined(U, s, r, m, ctx, env, Scope.CollectionTy{k}, e):
  Unit{}

def denotes_not_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: DefinedBool(U, s, r, m, ctx, env, a)) ->
    DefinedBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a)):
  lift1_defined(Bool, Bool, Arith.bnot,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa), da)

def denotes_and_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: DefinedBool(U, s, r, m, ctx, env, a),
    db: DefinedBool(U, s, r, m, ctx, env, b)) ->
    DefinedBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b)):
  lift2_defined(Bool, Bool, Bool, Arith.band,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
    ob => DenotesBool(U, s, r, m, ctx, env, b, ob), da, db)

def denotes_equal_bool_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: DefinedBool(U, s, r, m, ctx, env, a),
    db: DefinedBool(U, s, r, m, ctx, env, b)) ->
    DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b)):
  lift2_defined(Bool, Bool, Bool, Arith.biff,
    oa => DenotesBool(U, s, r, m, ctx, env, a, oa),
    ob => DenotesBool(U, s, r, m, ctx, env, b, ob), da, db)

def denotes_equal_int_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: DefinedInt(U, s, r, m, ctx, env, a),
    db: DefinedInt(U, s, r, m, ctx, env, b)) ->
    DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b)):
  lift2_defined(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), da, db)

def denotes_less_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: DefinedInt(U, s, r, m, ctx, env, a),
    db: DefinedInt(U, s, r, m, ctx, env, b)) ->
    DefinedBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b)):
  lift2_defined(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), da, db)

def denotes_arithmetic_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.Arithmetic,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: DefinedInt(U, s, r, m, ctx, env, a),
    db: DefinedInt(U, s, r, m, ctx, env, b)) ->
    DefinedInt(U, s, r, m, ctx, env, Expr.arithmetic_expr(s, ctx, op, a, b)):
  lift2_defined(Z.Integer, Z.Integer, Z.Integer, x => y => Arith.apply_arith(op, x, y),
    oa => DenotesInt(U, s, r, m, ctx, env, a, oa),
    ob => DenotesInt(U, s, r, m, ctx, env, b, ob), da, db)
