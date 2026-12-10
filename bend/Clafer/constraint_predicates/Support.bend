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
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.2-D.4: independence of constraint denotation from
# unobserved support occurrences. Complete support graphs may contain isolated
# vertices and unused maps; changes outside the observed footprint of an
# expression leave collection and value denotations unchanged when the explicit
# environment and primitive realization stay fixed.
# Mirrors Clafer/Constraints/DenotationSupport.lean.

# ============================================================================
# 1. Generic affine copy supplies and arithmetic helpers
# ============================================================================

# [impl->req~clafer-constraint-denotation~1]
def Copies(k: Nat, -P: Type) -> Type:
  match k:
    case 0n: Unit
    case 1n+p: P & Copies(p, P)

def prepend_copies_split(-P: Type, -p: Nat, -b: Nat,
    hd: P, pair: Copies(p, P) & Copies(b, P)) -> Copies(1n+p, P) & Copies(b, P):
  match pair:
    case (left, right): ((hd, left), right)

def split_copies(-P: Type, +a: Nat, +b: Nat, cs: Copies(Nat.add(a, b), P)) ->
    Copies(a, P) & Copies(b, P):
  match a:
    case 0n: (Unit{}, cs)
    case 1n+p:
      match cs:
        case (hd, rest):
          prepend_copies_split(P, p, b, hd, split_copies(P, p, b, rest))

def fits_left(+a: Nat, +b: Nat, +n: Nat, +fits: Order.LE(Nat.add(a, b), n)) -> Order.LE(a, n):
  Natural.trans(a, Nat.add(a, b), n, Widen.le_add_left(a, b), fits)

def fits_right(+a: Nat, +b: Nat, +n: Nat, +fits: Order.LE(Nat.add(a, b), n)) -> Order.LE(b, n):
  Natural.trans(b, Nat.add(a, b), n, Widen.le_add_right(a, b), fits)

# ============================================================================
# 2. Observed-footprint agreement, oracle, and expression supply budgets
# ============================================================================

def ExtentsAgreeOn(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ObsV: Support.Vertex(s) -> Bool) -> Type:
  @+v: Support.Vertex(s) ->
    {ObsV(v) == True{} : Bool} ->
    Vertex.SameExtent(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v))

def MapsAgreeOn(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ObsE: Support.Edge(s) -> Bool) -> Type:
  @+edge: Support.Edge(s) ->
    {ObsE(edge) == True{} : Bool} ->
    Collection.SameRelSet(U,
      Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
      Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)))

def SupportAgreeOn(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ObsV: Support.Vertex(s) -> Bool, -ObsE: Support.Edge(s) -> Bool) -> Type:
  ExtentsAgreeOn(s, U, m1, m2, ObsV) & MapsAgreeOn(s, U, m1, m2, ObsE)

# Extents read by expression `e` agree between `m1` and `m2`.
# [impl->req~clafer-constraint-denotation~1]
def ExtentsAgree(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  ExtentsAgreeOn(s, U, m1, m2, v => Footprint.observes_extent(s, ctx, ty, e, v))

# Map occurrences read by expression `e` agree in ambient relation between `m1` and `m2`.
# [impl->req~clafer-constraint-denotation~1]
def MapsAgree(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  MapsAgreeOn(s, U, m1, m2, edge => Footprint.observes_map(s, ctx, ty, e, edge))

# Flat footprint-agreement hypothesis matching Lean's `DenotationSupport.denote_support_congr`.
# [impl->req~clafer-constraint-denotation~1]
def SupportAgree(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  SupportAgreeOn(s, U, m1, m2,
    v => Footprint.observes_extent(s, ctx, ty, e, v),
    edge => Footprint.observes_map(s, ctx, ty, e, edge))

# Batch-capable oracle supplying arbitrary finite copies of `SupportAgree` for `e`.
# [impl->req~clafer-constraint-denotation~1]
def SupportAgreeOracle(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  @+k: Nat -> Copies(k, SupportAgree(s, U, m1, m2, ctx, ty, e))

def equal_demand(+s: Support.Support, arg_ty: Scope.Ty<s>, dl: Nat, dr: Nat) -> Nat:
  match arg_ty:
    case Scope.BooleanTy{}: Nat.add(dl, dr)
    case Scope.IntegerTy{}: Nat.add(dl, dr)
    case Scope.CollectionTy{k}: 4n

# Exact number of `SupportAgreeOracle` handles needed by `denote_support_congr`.
# [impl->req~clafer-constraint-denotation~1]
def support_demand(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>) -> Nat:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: 0n
    case Expr.IntegerExpr{value, ty_eq}: 0n
    case Expr.EmptyExpr{shape, ty_eq}: 0n
    case Expr.ThisExpr{ty_eq}: 0n
    case Expr.ExtentExpr{w, ty_eq}: 0n
    case Expr.VarExpr{vertex, var, ty_eq}: 0n
    case Expr.MapExpr{f, ty_eq}: 0n
    case Expr.AndExpr{left, right, ty_eq}:
      Nat.add(
        support_demand(s, ctx, Scope.BooleanTy{}, left),
        support_demand(s, ctx, Scope.BooleanTy{}, right))
    case Expr.NotExpr{arg, ty_eq}:
      support_demand(s, ctx, Scope.BooleanTy{}, arg)
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
      equal_demand(s, arg_ty,
        support_demand(s, ctx, arg_ty, left),
        support_demand(s, ctx, arg_ty, right))
    case Expr.LessExpr{left, right, ty_eq}:
      Nat.add(
        support_demand(s, ctx, Scope.IntegerTy{}, left),
        support_demand(s, ctx, Scope.IntegerTy{}, right))
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      Nat.add(
        support_demand(s, ctx, Scope.IntegerTy{}, left),
        support_demand(s, ctx, Scope.IntegerTy{}, right))
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: 4n
    case Expr.CardinalityExpr{shape, arg, ty_eq}: 2n
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}: 0n
    case Expr.SubsetExpr{shape, left, right, ty_eq}: 2n
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}: 0n
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}: 0n
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: 0n
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: 0n
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      Nat.add(2n, Nat.add(
        support_demand(s, binder <> ctx, Scope.BooleanTy{}, body),
        support_demand(s, binder <> ctx, Scope.BooleanTy{}, body)))

# Expression-budgeted supply of footprint-agreement oracles for `denote_support_congr`.
# [impl->req~clafer-constraint-denotation~1]
def SupportAgreeSupply(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  Copies(support_demand(s, ctx, ty, e), SupportAgreeOracle(s, U, m1, m2, ctx, ty, e))

# ============================================================================
# 3. Reflexivity, symmetry, and binary-disjunction narrowing of SupportAgree
# ============================================================================

def agree_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) ->
    SupportAgree(s, U, m, m, ctx, ty, e):
  (v => hv => Vertex.refl(U, Binding.obj_at(s, U, m, v)),
   edge => he => Collection.same_rel_refl(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, edge))))

def copies_agree_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +k: Nat) -> Copies(k, SupportAgree(s, U, m, m, ctx, ty, e)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      (agree_refl(s, U, m, ctx, ty, e), copies_agree_refl(s, U, m, ctx, ty, e, p))

def oracle_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) ->
    SupportAgreeOracle(s, U, m, m, ctx, ty, e):
  k => copies_agree_refl(s, U, m, ctx, ty, e, k)

def copies_oracle_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +d: Nat) -> Copies(d, SupportAgreeOracle(s, U, m, m, ctx, ty, e)):
  match d:
    case 0n: Unit{}
    case 1n+p:
      (oracle_refl(s, U, m, ctx, ty, e), copies_oracle_refl(s, U, m, ctx, ty, e, p))

def supply_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) ->
    SupportAgreeSupply(s, U, m, m, ctx, ty, e):
  copies_oracle_refl(s, U, m, ctx, ty, e, support_demand(s, ctx, ty, e))

def agree_on_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ObsV: Support.Vertex(s) -> Bool, -ObsE: Support.Edge(s) -> Bool,
    ag: SupportAgreeOn(s, U, m1, m2, ObsV, ObsE)) ->
    SupportAgreeOn(s, U, m2, m1, ObsV, ObsE):
  match ag:
    case (ext, mp):
      (v => hv => Vertex.symm(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v), ext(v, hv)),
       edge => he => Collection.same_rel_sym(U,
         Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
         Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)),
         mp(edge, he)))

def agree_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    ag: SupportAgree(s, U, m1, m2, ctx, ty, e)) ->
    SupportAgree(s, U, m2, m1, ctx, ty, e):
  agree_on_sym(s, U, m1, m2,
    v => Footprint.observes_extent(s, ctx, ty, e, v),
    edge => Footprint.observes_map(s, ctx, ty, e, edge), ag)

def copies_agree_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +k: Nat, cs: Copies(k, SupportAgree(s, U, m1, m2, ctx, ty, e))) ->
    Copies(k, SupportAgree(s, U, m2, m1, ctx, ty, e)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (agree_sym(s, U, m1, m2, ctx, ty, e, hd),
           copies_agree_sym(s, U, m1, m2, ctx, ty, e, p, tl))

def oracle_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    oracle: SupportAgreeOracle(s, U, m1, m2, ctx, ty, e)) ->
    SupportAgreeOracle(s, U, m2, m1, ctx, ty, e):
  k => copies_agree_sym(s, U, m1, m2, ctx, ty, e, k, oracle(k))

def copies_oracle_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +d: Nat, cs: Copies(d, SupportAgreeOracle(s, U, m1, m2, ctx, ty, e))) ->
    Copies(d, SupportAgreeOracle(s, U, m2, m1, ctx, ty, e)):
  match d:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (oracle_sym(s, U, m1, m2, ctx, ty, e, hd),
           copies_oracle_sym(s, U, m1, m2, ctx, ty, e, p, tl))

def supply_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, ty, e)) ->
    SupportAgreeSupply(s, U, m2, m1, ctx, ty, e):
  copies_oracle_sym(s, U, m1, m2, ctx, ty, e, support_demand(s, ctx, ty, e), sup)

# Narrowing a disjunction of two subexpression footprints onto left or right.
def agree_bor_left(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    ag: SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge)))) ->
    SupportAgree(s, U, m1, m2, ctx1, ty1, e1):
  match ag:
    case (ext, mp):
      (v => hv => ext(v, Arith.bor_left_true(
         Footprint.observes_extent(s, ctx1, ty1, e1, v),
         Footprint.observes_extent(s, ctx2, ty2, e2, v), hv)),
       edge => he => mp(edge, Arith.bor_left_true(
         Footprint.observes_map(s, ctx1, ty1, e1, edge),
         Footprint.observes_map(s, ctx2, ty2, e2, edge), he)))

def agree_bor_right(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    ag: SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge)))) ->
    SupportAgree(s, U, m1, m2, ctx2, ty2, e2):
  match ag:
    case (ext, mp):
      (v => hv => ext(v, Arith.bor_right_true(
         Footprint.observes_extent(s, ctx1, ty1, e1, v),
         Footprint.observes_extent(s, ctx2, ty2, e2, v), hv)),
       edge => he => mp(edge, Arith.bor_right_true(
         Footprint.observes_map(s, ctx1, ty1, e1, edge),
         Footprint.observes_map(s, ctx2, ty2, e2, edge), he)))

def copies_bor_left(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    +k: Nat,
    cs: Copies(k, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge))))) ->
    Copies(k, SupportAgree(s, U, m1, m2, ctx1, ty1, e1)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (agree_bor_left(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, hd),
           copies_bor_left(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, p, tl))

def copies_bor_right(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    +k: Nat,
    cs: Copies(k, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge))))) ->
    Copies(k, SupportAgree(s, U, m1, m2, ctx2, ty2, e2)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (agree_bor_right(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, hd),
           copies_bor_right(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, p, tl))

def oracle_bor_left(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    oracle: @+k: Nat -> Copies(k, SupportAgreeOn(s, U, m1, m2,
              v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                             Footprint.observes_extent(s, ctx2, ty2, e2, v)),
              edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                                Footprint.observes_map(s, ctx2, ty2, e2, edge))))) ->
    SupportAgreeOracle(s, U, m1, m2, ctx1, ty1, e1):
  k => copies_bor_left(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, k, oracle(k))

def oracle_bor_right(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    oracle: @+k: Nat -> Copies(k, SupportAgreeOn(s, U, m1, m2,
              v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                             Footprint.observes_extent(s, ctx2, ty2, e2, v)),
              edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                                Footprint.observes_map(s, ctx2, ty2, e2, edge))))) ->
    SupportAgreeOracle(s, U, m1, m2, ctx2, ty2, e2):
  k => copies_bor_right(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, k, oracle(k))

def copies_oracle_bor_left(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    +d: Nat,
    cs: Copies(d, @+k: Nat -> Copies(k, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge)))))) ->
    Copies(d, SupportAgreeOracle(s, U, m1, m2, ctx1, ty1, e1)):
  match d:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (oracle_bor_left(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, hd),
           copies_oracle_bor_left(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, p, tl))

def copies_oracle_bor_right(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx1: List<&2, Scope.Local<s>>, -ty1: Scope.Ty<s>, +e1: Expr.Expr<s, ctx1, ty1>,
    -ctx2: List<&2, Scope.Local<s>>, -ty2: Scope.Ty<s>, +e2: Expr.Expr<s, ctx2, ty2>,
    +d: Nat,
    cs: Copies(d, @+k: Nat -> Copies(k, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx1, ty1, e1, v),
                         Footprint.observes_extent(s, ctx2, ty2, e2, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx1, ty1, e1, edge),
                            Footprint.observes_map(s, ctx2, ty2, e2, edge)))))) ->
    Copies(d, SupportAgreeOracle(s, U, m1, m2, ctx2, ty2, e2)):
  match d:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (oracle_bor_right(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, hd),
           copies_oracle_bor_right(s, U, m1, m2, ctx1, ty1, e1, ctx2, ty2, e2, p, tl))

# ============================================================================
# 4. Collection evaluation support congruence (single-element and batch)
# ============================================================================

def same_extent_contains_fwd(-U: Data, +v1: Vertex.Code<U>, +v2: Vertex.Code<U>,
    se: Vertex.SameExtent(U, v1, v2), +u: U, h: Vertex.Contains(U, v1, u)) ->
    Vertex.Contains(U, v2, u):
  match se:
    case (forth, back):
      Vertex.contains_forward(U, v1, v2, u, forth, h)

def same_rel_pair_fwd(-U: Data, -R1: U -> U -> Type, -R2: U -> U -> Type,
    sr: Collection.SameRelSet(U, R1, R2), +p: Collection.ObjPair(U),
    h: Collection.PairPred(U, R1, p)) -> Collection.PairPred(U, R2, p):
  match sr:
    case (forth, back):
      match p:
        case Pair.LinkPair{a, b}: forth(a, b, h)

def extent_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +vertex: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    sup: Copies(1n, SupportAgree(s, U, m1, m2, ctx, ty, Expr.ExtentExpr{vertex, ty_eq})),
    +u: U, h: Vertex.Contains(U, Binding.obj_at(s, U, m1, vertex), u)) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m2, vertex), u):
  match sup:
    case (ag, rest):
      match ag:
        case (ext, mp):
          same_extent_contains_fwd(U,
            Binding.obj_at(s, U, m1, vertex), Binding.obj_at(s, U, m2, vertex),
            ext(vertex, Footprint.idx_eq_refl(Support.class_count(s), vertex)), u, h)

def map_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +edge: Support.Edge(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}} : Scope.Ty<s>},
    sup: Copies(1n, SupportAgree(s, U, m1, m2, ctx, ty, Expr.MapExpr{edge, ty_eq})),
    +p: Collection.ObjPair(U),
    h: Collection.PairPred(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)), p)) ->
    Collection.PairPred(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)), p):
  match sup:
    case (ag, rest):
      match ag:
        case (ext, mp):
          same_rel_pair_fwd(U,
            Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
            Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)),
            mp(edge, Footprint.idx_eq_refl(Support.map_count(s), edge)), p, h)

def op_obj_support_step(-A: Data, op: Expr.SetOp,
    -P1: A -> Type, -P2: A -> Type, -Q1: A -> Type, -Q2: A -> Type,
    +elem: A, -SL: Type, -SR: Type,
    run_l: SL -> P1(elem) -> P2(elem),
    run_r_fwd: SR -> Q1(elem) -> Q2(elem),
    run_r_bwd: SR -> Q2(elem) -> Q1(elem),
    split: SL & SR,
    h: Collection.OpObj(A, op, P1, Q1, elem)) ->
    Collection.OpObj(A, op, P2, Q2, elem):
  match op:
    case Expr.UnionOp{}:
      match split:
        case (sl, sr):
          Collection.either_map(P1(elem), P2(elem), Q1(elem), Q2(elem), run_l(sl), run_r_fwd(sr), h)
    case Expr.DifferenceOp{}:
      match split:
        case (sl, sr):
          Collection.diff_map(P1(elem), P2(elem), Q1(elem), Q2(elem), run_l(sl), run_r_bwd(sr), h)
    case Expr.IntersectionOp{}:
      match split:
        case (sl, sr):
          Collection.inter_map(P1(elem), P2(elem), Q1(elem), Q2(elem), run_l(sl), run_r_fwd(sr), h)

def image_support_pair(-U: Data,
    -P1: U -> Type, -P2: U -> Type, -R1: U -> U -> Type, -R2: U -> U -> Type,
    +y: U, -SB: Type, -SR: Type,
    run_b: @+x: U -> SB -> P1(x) -> P2(x),
    run_r: @+x: U -> SR -> R1(x, y) -> R2(x, y),
    sb: SB, sr: SR, +x: U, pair: P1(x) & R1(x, y)) ->
    Collection.RelImage(U, P2, R2, y):
  match pair:
    case (px, rxy): (x, (run_b(x, sb, px), run_r(x, sr, rxy)))

def image_support_step(-U: Data,
    -P1: U -> Type, -P2: U -> Type, -R1: U -> U -> Type, -R2: U -> U -> Type,
    +y: U, -SB: Type, -SR: Type,
    run_b: @+x: U -> SB -> P1(x) -> P2(x),
    run_r: @+x: U -> SR -> R1(x, y) -> R2(x, y),
    split: SB & SR,
    img: Collection.RelImage(U, P1, R1, y)) ->
    Collection.RelImage(U, P2, R2, y):
  match split:
    case (sb, sr):
      match img:
        case (+x, pair):
          image_support_pair(U, P1, P2, R1, R2, y, SB, SR, run_b, run_r, sb, sr, x, pair)

def join_support_pair(-U: Data,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -S1: U -> U -> Type, -S2: U -> U -> Type,
    +a: U, +c: U, -SL: Type, -SR: Type,
    run_l: @+b: U -> SL -> R1(a, b) -> R2(a, b),
    run_r: @+b: U -> SR -> S1(b, c) -> S2(b, c),
    sl: SL, sr: SR, +b: U, pair: R1(a, b) & S1(b, c)) ->
    Collection.RelJoin(U, R2, S2, a, c):
  match pair:
    case (rab, sbc): (b, (run_l(b, sl, rab), run_r(b, sr, sbc)))

def join_support_step(-U: Data,
    -R1: U -> U -> Type, -R2: U -> U -> Type, -S1: U -> U -> Type, -S2: U -> U -> Type,
    +a: U, +c: U, -SL: Type, -SR: Type,
    run_l: @+b: U -> SL -> R1(a, b) -> R2(a, b),
    run_r: @+b: U -> SR -> S1(b, c) -> S2(b, c),
    split: SL & SR,
    j: Collection.RelJoin(U, R1, S1, a, c)) ->
    Collection.RelJoin(U, R2, S2, a, c):
  match split:
    case (sl, sr):
      match j:
        case (+b, pair):
          join_support_pair(U, R1, R2, S1, S2, a, c, SL, SR, run_l, run_r, sl, sr, b, pair)

def eval_coll_raw_support_congr_bounded(-U: Data, +s: Support.Support,
    +bound: Nat,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    sup: Copies(Footprint.expr_size(s, ctx, ty, e), SupportAgree(s, U, m1, m2, ctx, ty, e)),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, e, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, e, elem):
  match bound:
    case 0n:
      Index.absurd(
        Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, e, elem),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}: h
        case Expr.IntegerExpr{value, ty_eq}: h
        case Expr.EmptyExpr{shape, ty_eq}: h
        case Expr.ThisExpr{ty_eq}:
          match elem:
            case Denotation.ObjElem{u}: h
            case Denotation.RelElem{p}: h
        case Expr.ExtentExpr{vertex, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}:
              extent_step(U, s, m1, m2, ctx, ty, vertex, ty_eq, sup, u, h)
            case Denotation.RelElem{p}: h
        case Expr.VarExpr{vertex, occ, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}: h
            case Denotation.RelElem{p}: h
        case Expr.MapExpr{edge, ty_eq}:
          match elem:
            case Denotation.ObjElem{u}: h
            case Denotation.RelElem{p}:
              map_step(U, s, m1, m2, ctx, ty, edge, ty_eq, sup, p, h)
        case Expr.AndExpr{left, right, ty_eq}: h
        case Expr.NotExpr{arg, ty_eq}: h
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}: h
        case Expr.LessExpr{left, right, ty_eq}: h
        case Expr.ArithmeticExpr{op, left, right, ty_eq}: h
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: h
        case Expr.CardinalityExpr{shape, arg, ty_eq}: h
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          match sup:
            case (hd_ag, rest_both):
              +sz_l: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left)
              +sz_r: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)
              +fits_l: Order.LE(sz_l, n) = fits_left(sz_l, sz_r, n, fits)
              +fits_r: Order.LE(sz_r, n) = fits_right(sz_l, sz_r, n, fits)
              op_obj_support_step(Denotation.CollElem<U>, op,
                z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, left, z),
                z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, left, z),
                z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, right, z),
                z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, right, z),
                elem,
                Copies(sz_l, SupportAgree(s, U, m1, m2, ctx, ty, Expr.SetOpExpr{op, shape, left, right, ty_eq})),
                Copies(sz_r, SupportAgree(s, U, m1, m2, ctx, ty, Expr.SetOpExpr{op, shape, left, right, ty_eq})),
                sl => hl => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                  Scope.CollectionTy{shape}, left, fits_l,
                  copies_bor_left(s, U, m1, m2,
                    ctx, Scope.CollectionTy{shape}, left,
                    ctx, Scope.CollectionTy{shape}, right, sz_l, sl),
                  elem, hl),
                sr => hr => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                  Scope.CollectionTy{shape}, right, fits_r,
                  copies_bor_right(s, U, m1, m2,
                    ctx, Scope.CollectionTy{shape}, left,
                    ctx, Scope.CollectionTy{shape}, right, sz_r, sr),
                  elem, hr),
                sr => hr => eval_coll_raw_support_congr_bounded(U, s, n, m2, m1, ctx, env,
                  Scope.CollectionTy{shape}, right, fits_r,
                  copies_agree_sym(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, right, sz_r,
                    copies_bor_right(s, U, m1, m2,
                      ctx, Scope.CollectionTy{shape}, left,
                      ctx, Scope.CollectionTy{shape}, right, sz_r, sr)),
                  elem, hr),
                split_copies(
                  SupportAgree(s, U, m1, m2, ctx, ty, Expr.SetOpExpr{op, shape, left, right, ty_eq}),
                  sz_l, sz_r, rest_both),
                h)
        case Expr.SubsetExpr{shape, left, right, ty_eq}: h
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          match sup:
            case (hd_ag, rest_both):
              match elem:
                case Denotation.ObjElem{y}:
                  +sz_b: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base)
                  +sz_r: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)
                  +fits_b: Order.LE(sz_b, n) = fits_left(sz_b, sz_r, n, fits)
                  +fits_r: Order.LE(sz_r, n) = fits_right(sz_b, sz_r, n, fits)
                  image_support_step(U,
                    x => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
                    x => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
                    a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}}),
                    a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}}),
                    y,
                    Copies(sz_b, SupportAgree(s, U, m1, m2, ctx, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq})),
                    Copies(sz_r, SupportAgree(s, U, m1, m2, ctx, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq})),
                    x => sb => hb => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                      Scope.CollectionTy{Scope.Objects{src}}, base, fits_b,
                      copies_bor_left(s, U, m1, m2,
                        ctx, Scope.CollectionTy{Scope.Objects{src}}, base,
                        ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, sz_b, sb),
                      Denotation.ObjElem{x}, hb),
                    x => sr => hr => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                      Scope.CollectionTy{Scope.Relation{src, dst}}, rel, fits_r,
                      copies_bor_right(s, U, m1, m2,
                        ctx, Scope.CollectionTy{Scope.Objects{src}}, base,
                        ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, sz_r, sr),
                      Denotation.RelElem{Pair.LinkPair{x, y}}, hr),
                    split_copies(
                      SupportAgree(s, U, m1, m2, ctx, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}),
                      sz_b, sz_r, rest_both),
                    h)
                case Denotation.RelElem{p}: h
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          match sup:
            case (hd_ag, rest_both):
              match elem:
                case Denotation.ObjElem{u}: h
                case Denotation.RelElem{p}:
                  match p:
                    case Pair.LinkPair{a, c}:
                      +sz_l: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)
                      +sz_r: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)
                      +fits_l: Order.LE(sz_l, n) = fits_left(sz_l, sz_r, n, fits)
                      +fits_r: Order.LE(sz_r, n) = fits_right(sz_l, sz_r, n, fits)
                      join_support_step(U,
                        u => v => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
                        u => v => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{u, v}}),
                        v => w => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
                        v => w => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{v, w}}),
                        a, c,
                        Copies(sz_l, SupportAgree(s, U, m1, m2, ctx, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq})),
                        Copies(sz_r, SupportAgree(s, U, m1, m2, ctx, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq})),
                        b => sl => hl => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                          Scope.CollectionTy{Scope.Relation{x, y}}, left, fits_l,
                          copies_bor_left(s, U, m1, m2,
                            ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left,
                            ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right, sz_l, sl),
                          Denotation.RelElem{Pair.LinkPair{a, b}}, hl),
                        b => sr => hr => eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                          Scope.CollectionTy{Scope.Relation{y, z}}, right, fits_r,
                          copies_bor_right(s, U, m1, m2,
                            ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left,
                            ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right, sz_r, sr),
                          Denotation.RelElem{Pair.LinkPair{b, c}}, hr),
                        split_copies(
                          SupportAgree(s, U, m1, m2, ctx, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}),
                          sz_l, sz_r, rest_both),
                        h)
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          match sup:
            case (hd_ag, sup_arg):
              eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                Scope.CollectionTy{Scope.Objects{src}}, arg, fits, sup_arg, elem, h)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          match sup:
            case (hd_ag, sup_arg):
              eval_coll_raw_support_congr_bounded(U, s, n, m1, m2, ctx, env,
                Scope.CollectionTy{Scope.Relation{x, y}}, arg, fits, sup_arg, elem, h)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}: h

# Collection-evaluation independence from unobserved support occurrences.
# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-environments~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def eval_coll_support_congr_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Copies(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e),
           SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_raw_support_congr_bounded(U, s, sz, m1, m2, ctx, env,
    Scope.CollectionTy{k}, e, Order.refl(sz), sup, Denotation.embed_elem(U, s, k, elem), h)

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-environments~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def eval_coll_support_congr_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Copies(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e),
           SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem):
  +sz: Nat = Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)
  eval_coll_support_congr_to(U, s, m2, m1, ctx, env, k, e,
    copies_agree_sym(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e, sz, sup), elem, h)

def eval_coll_support_subset_of_oracle(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    oracle: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) ->
    Denotation.CollSub(U, s, k,
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  elem => h =>
    eval_coll_support_congr_to(U, s, m1, m2, ctx, env, k, e,
      oracle(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)), elem, h)

def eval_coll_support_same_of_oracles(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  (eval_coll_support_subset_of_oracle(U, s, m1, m2, ctx, env, k, e, o1),
   eval_coll_support_subset_of_oracle(U, s, m2, m1, ctx, env, k, e,
     oracle_sym(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e, o2)))

def eval_obj_support_same_of_oracles(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{x}}, e),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{x}}, e)) ->
    Collection.SameObjSet(U,
      u => Denotation.eval_obj(U, s, m1, ctx, env, x, e, u),
      u => Denotation.eval_obj(U, s, m2, ctx, env, x, e, u)):
  eval_coll_support_same_of_oracles(U, s, m1, m2, ctx, env, Scope.Objects{x}, e, o1, o2)

def vec_all_eval_coll_support_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +p: Nat, +hd: Denotation.CollCarrier(U, s, k), +tl: Finite.Vec(Denotation.CollCarrier(U, s, k), p),
    hhd: Denotation.eval_coll(U, s, m1, ctx, env, k, e, hd),
    rec: Copies(Nat.mul(p, Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)),
           SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) ->
         Collection.VecAll(Denotation.CollCarrier(U, s, k),
           elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem), p, tl),
    split: Copies(Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e),
             SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) &
           Copies(Nat.mul(p, Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)),
             SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e))) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem),
      1n+p, Finite.Cell{hd, tl}):
  match split:
    case (sup_hd, sup_tl):
      (eval_coll_support_congr_to(U, s, m1, m2, ctx, env, k, e, sup_hd, hd, hhd),
       rec(sup_tl))

def vec_all_eval_coll_support_congr(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    sup: Copies(Nat.mul(len, Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)),
           SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)),
    all: Collection.VecAll(Denotation.CollCarrier(U, s, k),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem), len, xs)) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem), len, xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (hhd, htl):
              vec_all_eval_coll_support_step(U, s, m1, m2, ctx, env, k, e, p, hd, tl, hhd,
                sup_tl => vec_all_eval_coll_support_congr(U, s, m1, m2, ctx, env, k, e, p, tl, sup_tl, htl),
                split_copies(SupportAgree(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e),
                  Nat.mul(p, Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e)),
                  sup))

def eval_coll_support_batch_subset(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    oracle: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) ->
    Collection.BatchSubset(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  len => xs => all =>
    vec_all_eval_coll_support_congr(U, s, m1, m2, ctx, env, k, e, len, xs,
      oracle(Nat.mul(len, Footprint.expr_size(s, ctx, Scope.CollectionTy{k}, e))), all)

def eval_coll_support_batch_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e)) ->
    Collection.BatchSame(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  (eval_coll_support_batch_subset(U, s, m1, m2, ctx, env, k, e, o1),
   eval_coll_support_batch_subset(U, s, m2, m1, ctx, env, k, e,
     oracle_sym(s, U, m1, m2, ctx, Scope.CollectionTy{k}, e, o2)))

# ============================================================================
# 5. Unified expression denotation support congruence
# ============================================================================

def lift2_support_step(-A: Data, -B: Data, -C: Data, -op: A -> B -> C,
    -PA1: Maybe<&2, A> -> Type, -PA2: Maybe<&2, A> -> Type,
    -PB1: Maybe<&2, B> -> Type, -PB2: Maybe<&2, B> -> Type,
    -SL: Type, -SR: Type,
    run_a: SL -> @+oa: Maybe<&2, A> -> PA1(oa) -> PA2(oa),
    run_b: SR -> @+ob: Maybe<&2, B> -> PB1(ob) -> PB2(ob),
    split: SL & SR,
    +out: Maybe<&2, C>,
    h: Denotation.Lift2(A, B, C, op, PA1, PB1, out)) ->
    Denotation.Lift2(A, B, C, op, PA2, PB2, out):
  match split:
    case (sl, sr):
      Denotation.lift2_congr(A, B, C, op, PA1, PA2, PB1, PB2, run_a(sl), run_b(sr), out, h)

def coll_same_congr_pair(-A: Data,
    -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    eq1: Collection.SameObjSet(A, L1, R1)) -> Collection.SameObjSet(A, L2, R2):
  Collection.same_obj_trans(A, L2, L1, R2,
    Collection.same_obj_sym(A, L1, L2, hl),
    Collection.same_obj_trans(A, L1, R1, R2, eq1, hr))

def bool_of_coll_same_support(-A: Data,
    -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(Collection.SameObjSet(A, L1, R1), ob)) ->
    Denotation.BoolOfPred(Collection.SameObjSet(A, L2, R2), ob):
  match ob:
    case None{}: h
    case Some{b}:
      match b:
        case True{}: coll_same_congr_pair(A, L1, L2, R1, R2, hl, hr, h)
        case False{}:
          eq2 => h(coll_same_congr_pair(A, L2, L1, R2, R1,
            Collection.same_obj_sym(A, L1, L2, hl),
            Collection.same_obj_sym(A, R1, R2, hr), eq2))

def unpack4_equal_coll(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    o3: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, right),
    o4: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, right),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, right, elem)), ob):
  bool_of_coll_same_support(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m1, ctx, env, k, left, elem),
    elem => Denotation.eval_coll(U, s, m2, ctx, env, k, left, elem),
    elem => Denotation.eval_coll(U, s, m1, ctx, env, k, right, elem),
    elem => Denotation.eval_coll(U, s, m2, ctx, env, k, right, elem),
    eval_coll_support_same_of_oracles(U, s, m1, m2, ctx, env, k, left, o1, o2),
    eval_coll_support_same_of_oracles(U, s, m1, m2, ctx, env, k, right, o3, o4),
    ob, h)

def equal_coll_step3(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    o3: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, right),
    rest3: Copies(1n, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, left, v),
                            Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, right, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, left, edge),
                               Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, right, elem)), ob):
  match rest3:
    case (r4, u):
      unpack4_equal_coll(U, s, m1, m2, ctx, env, k, left, right, o1, o2, o3,
        oracle_bor_right(s, U, m1, m2,
          ctx, Scope.CollectionTy{k}, left, ctx, Scope.CollectionTy{k}, right, r4),
        ob, h)

def equal_coll_step2(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    rest2: Copies(2n, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, left, v),
                            Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, right, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, left, edge),
                               Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, right, elem)), ob):
  match rest2:
    case (r3, rest3):
      equal_coll_step3(U, s, m1, m2, ctx, env, k, left, right, o1, o2,
        oracle_bor_right(s, U, m1, m2,
          ctx, Scope.CollectionTy{k}, left, ctx, Scope.CollectionTy{k}, right, r3),
        rest3, ob, h)

def equal_coll_step1(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{k}, left),
    rest1: Copies(3n, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, left, v),
                            Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, right, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, left, edge),
                               Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, k, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, right, elem)), ob):
  match rest1:
    case (r2, rest2):
      equal_coll_step2(U, s, m1, m2, ctx, env, k, left, right, o1,
        oracle_bor_left(s, U, m1, m2,
          ctx, Scope.CollectionTy{k}, left, ctx, Scope.CollectionTy{k}, right, r2),
        rest2, ob, h)

def equal_support_by_ty(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +arg_ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, arg_ty>, +right: Expr.Expr<s, ctx, arg_ty>,
    -DL1: Denotation.RawOutcome -> Type, -DL2: Denotation.RawOutcome -> Type,
    -DR1: Denotation.RawOutcome -> Type, -DR2: Denotation.RawOutcome -> Type,
    run_l: SupportAgreeSupply(s, U, m1, m2, ctx, arg_ty, left) ->
           @+oa: Denotation.RawOutcome -> DL1(oa) -> DL2(oa),
    run_r: SupportAgreeSupply(s, U, m1, m2, ctx, arg_ty, right) ->
           @+oa: Denotation.RawOutcome -> DR1(oa) -> DR2(oa),
    sup: Copies(
           equal_demand(s, arg_ty,
             support_demand(s, ctx, arg_ty, left),
             support_demand(s, ctx, arg_ty, right)),
           @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, arg_ty, left, v),
                            Footprint.observes_extent(s, ctx, arg_ty, right, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, arg_ty, left, edge),
                               Footprint.observes_map(s, ctx, arg_ty, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.equal_denote_by_ty(U, s, m1, ctx, env, arg_ty, left, right, DL1, DR1, ob)) ->
    Denotation.equal_denote_by_ty(U, s, m2, ctx, env, arg_ty, left, right, DL2, DR2, ob):
  match arg_ty:
    case Scope.BooleanTy{}:
      +dl: Nat = support_demand(s, ctx, Scope.BooleanTy{}, left)
      +dr: Nat = support_demand(s, ctx, Scope.BooleanTy{}, right)
      lift2_support_step(Bool, Bool, Bool, Arith.biff,
        oa => DL1(Denotation.BoolOut{oa}), oa => DL2(Denotation.BoolOut{oa}),
        ob2 => DR1(Denotation.BoolOut{ob2}), ob2 => DR2(Denotation.BoolOut{ob2}),
        Copies(dl, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, left, v),
                         Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, right, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.BooleanTy{}, left, edge),
                            Footprint.observes_map(s, ctx, Scope.BooleanTy{}, right, edge))))),
        Copies(dr, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, left, v),
                         Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, right, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.BooleanTy{}, left, edge),
                            Footprint.observes_map(s, ctx, Scope.BooleanTy{}, right, edge))))),
        sl => oa => ha => run_l(
          copies_oracle_bor_left(s, U, m1, m2,
            ctx, Scope.BooleanTy{}, left, ctx, Scope.BooleanTy{}, right, dl, sl),
          Denotation.BoolOut{oa}, ha),
        sr => ob2 => hb => run_r(
          copies_oracle_bor_right(s, U, m1, m2,
            ctx, Scope.BooleanTy{}, left, ctx, Scope.BooleanTy{}, right, dr, sr),
          Denotation.BoolOut{ob2}, hb),
        split_copies(
          @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
            v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, left, v),
                           Footprint.observes_extent(s, ctx, Scope.BooleanTy{}, right, v)),
            edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.BooleanTy{}, left, edge),
                              Footprint.observes_map(s, ctx, Scope.BooleanTy{}, right, edge)))),
          dl, dr, sup),
        ob, h)
    case Scope.IntegerTy{}:
      +dl: Nat = support_demand(s, ctx, Scope.IntegerTy{}, left)
      +dr: Nat = support_demand(s, ctx, Scope.IntegerTy{}, right)
      lift2_support_step(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
        oa => DL1(Denotation.IntOut{oa}), oa => DL2(Denotation.IntOut{oa}),
        ob2 => DR1(Denotation.IntOut{ob2}), ob2 => DR2(Denotation.IntOut{ob2}),
        Copies(dl, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, left, v),
                         Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, right, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.IntegerTy{}, left, edge),
                            Footprint.observes_map(s, ctx, Scope.IntegerTy{}, right, edge))))),
        Copies(dr, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
          v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, left, v),
                         Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, right, v)),
          edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.IntegerTy{}, left, edge),
                            Footprint.observes_map(s, ctx, Scope.IntegerTy{}, right, edge))))),
        sl => oa => ha => run_l(
          copies_oracle_bor_left(s, U, m1, m2,
            ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dl, sl),
          Denotation.IntOut{oa}, ha),
        sr => ob2 => hb => run_r(
          copies_oracle_bor_right(s, U, m1, m2,
            ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dr, sr),
          Denotation.IntOut{ob2}, hb),
        split_copies(
          @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
            v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, left, v),
                           Footprint.observes_extent(s, ctx, Scope.IntegerTy{}, right, v)),
            edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.IntegerTy{}, left, edge),
                              Footprint.observes_map(s, ctx, Scope.IntegerTy{}, right, edge)))),
          dl, dr, sup),
        ob, h)
    case Scope.CollectionTy{k}:
      match sup:
        case (r1, rest1):
          equal_coll_step1(U, s, m1, m2, ctx, env, k, left, right,
            oracle_bor_left(s, U, m1, m2,
              ctx, Scope.CollectionTy{k}, left, ctx, Scope.CollectionTy{k}, right, r1),
            rest1, ob, h)

def integer_of_step3(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +vertex: Support.Vertex(s),
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    o3: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    rest3: Copies(1n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, vertex, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, vertex, arg, u), oi):
  match rest3:
    case (o4, u):
      Denotation.pred_result_transport(U, r,
        u => Denotation.eval_obj(U, s, m1, ctx, env, vertex, arg, u),
        u => Denotation.eval_obj(U, s, m2, ctx, env, vertex, arg, u),
        eval_obj_support_same_of_oracles(U, s, m1, m2, ctx, env, vertex, arg, o1, o2),
        eval_obj_support_same_of_oracles(U, s, m1, m2, ctx, env, vertex, arg, o3, o4),
        oi, h)

def integer_of_step2(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +vertex: Support.Vertex(s),
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    o2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    rest2: Copies(2n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, vertex, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, vertex, arg, u), oi):
  match rest2:
    case (o3, rest3):
      integer_of_step3(U, s, r, m1, m2, ctx, env, vertex, arg, o1, o2, o3, rest3, oi, h)

def integer_of_step1(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +vertex: Support.Vertex(s),
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg),
    rest1: Copies(3n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, vertex, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, vertex, arg, u), oi):
  match rest1:
    case (o2, rest2):
      integer_of_step2(U, s, r, m1, m2, ctx, env, vertex, arg, o1, o2, rest2, oi, h)

def integer_of_support_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +vertex: Support.Vertex(s),
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{vertex}}>,
    sup: Copies(4n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{vertex}}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, vertex, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, vertex, arg, u), oi):
  match sup:
    case (o1, rest1):
      integer_of_step1(U, s, r, m1, m2, ctx, env, vertex, arg, o1, rest1, oi, h)

def card_step1(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +shape: Scope.Collection<s>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    o1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, arg),
    rest1: Copies(1n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Collection.CardResult(Denotation.CollCarrier(U, s, shape),
         elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, arg, elem), oi)) ->
    Collection.CardResult(Denotation.CollCarrier(U, s, shape),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, arg, elem), oi):
  match rest1:
    case (o2, u):
      Collection.card_result_congr(Denotation.CollCarrier(U, s, shape),
        elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, arg, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, arg, elem),
        eval_coll_support_batch_same(U, s, m1, m2, ctx, env, shape, arg, o1, o2),
        oi, h)

def card_support_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +shape: Scope.Collection<s>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    sup: Copies(2n, SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, arg)),
    +oi: Maybe<&2, Z.Integer>,
    h: Collection.CardResult(Denotation.CollCarrier(U, s, shape),
         elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, arg, elem), oi)) ->
    Collection.CardResult(Denotation.CollCarrier(U, s, shape),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, arg, elem), oi):
  match sup:
    case (o1, rest1):
      card_step1(U, s, m1, m2, ctx, env, shape, arg, o1, rest1, oi, h)

def subset_support_oracles(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +shape: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    o_l: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, left),
    o_r: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, right),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSub(U, s, shape,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSub(U, s, shape,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem)), ob):
  match ob:
    case None{}: h
    case Some{b}:
      match b:
        case True{}:
          Collection.subset_obj_trans(Denotation.CollCarrier(U, s, shape),
            elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
            elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
            elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem),
            eval_coll_support_subset_of_oracle(U, s, m2, m1, ctx, env, shape, left,
              oracle_sym(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, left, o_l)),
            Collection.subset_obj_trans(Denotation.CollCarrier(U, s, shape),
              elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
              elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem),
              elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem),
              h,
              eval_coll_support_subset_of_oracle(U, s, m1, m2, ctx, env, shape, right, o_r)))
        case False{}:
          sub2 =>
            h(Collection.subset_obj_trans(Denotation.CollCarrier(U, s, shape),
                elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
                elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
                elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem),
                eval_coll_support_subset_of_oracle(U, s, m1, m2, ctx, env, shape, left, o_l),
                Collection.subset_obj_trans(Denotation.CollCarrier(U, s, shape),
                  elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
                  elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem),
                  elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem),
                  sub2,
                  eval_coll_support_subset_of_oracle(U, s, m2, m1, ctx, env, shape, right,
                    oracle_sym(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, right, o_r)))))

def subset_step1(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +shape: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    o_l: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{shape}, left),
    rest1: Copies(1n, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{shape}, left, v),
                            Footprint.observes_extent(s, ctx, Scope.CollectionTy{shape}, right, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{shape}, left, edge),
                               Footprint.observes_map(s, ctx, Scope.CollectionTy{shape}, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSub(U, s, shape,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSub(U, s, shape,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem)), ob):
  match rest1:
    case (r2, u):
      subset_support_oracles(U, s, m1, m2, ctx, env, shape, left, right, o_l,
        oracle_bor_right(s, U, m1, m2,
          ctx, Scope.CollectionTy{shape}, left, ctx, Scope.CollectionTy{shape}, right, r2),
        ob, h)

def subset_support_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +shape: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    sup: Copies(2n, @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
           v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{shape}, left, v),
                          Footprint.observes_extent(s, ctx, Scope.CollectionTy{shape}, right, v)),
           edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{shape}, left, edge),
                             Footprint.observes_map(s, ctx, Scope.CollectionTy{shape}, right, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(
         Denotation.CollSub(U, s, shape,
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, left, elem),
           elem => Denotation.eval_coll(U, s, m1, ctx, env, shape, right, elem)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSub(U, s, shape,
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, left, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, shape, right, elem)), ob):
  match sup:
    case (r1, rest1):
      subset_step1(U, s, m1, m2, ctx, env, shape, left, right,
        oracle_bor_left(s, U, m1, m2,
          ctx, Scope.CollectionTy{shape}, left, ctx, Scope.CollectionTy{shape}, right, r1),
        rest1, ob, h)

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

def all_support_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +binder: Scope.Local<s>,
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}>,
    +body: Expr.Expr<s, binder <> ctx, Scope.BooleanTy{}>,
    o_d1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
    o_d2: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
    run_to: SupportAgreeSupply(s, U, m1, m2, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    run_of: SupportAgreeSupply(s, U, m2, m1, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    split: Copies(support_demand(s, binder <> ctx, Scope.BooleanTy{}, body),
             @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
               v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
                              Footprint.observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v)),
               edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
                                 Footprint.observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge))))) &
           Copies(support_demand(s, binder <> ctx, Scope.BooleanTy{}, body),
             @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
               v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
                              Footprint.observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v)),
               edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
                                 Footprint.observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge))))),
    +ob: Maybe<&2, Bool>,
    h: Denotation.Universal(U,
         u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, binder), domain, u),
         x => ov => Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
         ob)) ->
    Denotation.Universal(U,
      u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, binder), domain, u),
      x => ov => Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
      ob):
  match split:
    case (sb1, sb2):
      +db: Nat = support_demand(s, binder <> ctx, Scope.BooleanTy{}, body)
      universal_congr_both(U,
        u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, binder), domain, u),
        u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, binder), domain, u),
        x => ov => Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
        x => ov => Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
        eval_obj_support_same_of_oracles(U, s, m1, m2, ctx, env, Scope.local_element(s, binder), domain, o_d1, o_d2),
        run_to(copies_oracle_bor_right(s, U, m1, m2,
          ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain,
          binder <> ctx, Scope.BooleanTy{}, body, db, sb1)),
        run_of(supply_sym(s, U, m1, m2, binder <> ctx, Scope.BooleanTy{}, body,
          copies_oracle_bor_right(s, U, m1, m2,
            ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain,
            binder <> ctx, Scope.BooleanTy{}, body, db, sb2))),
        ob, h)

def all_support_step1(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +binder: Scope.Local<s>,
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}>,
    +body: Expr.Expr<s, binder <> ctx, Scope.BooleanTy{}>,
    o_d1: SupportAgreeOracle(s, U, m1, m2, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
    rest1: Copies(1n+Nat.add(
             support_demand(s, binder <> ctx, Scope.BooleanTy{}, body),
             support_demand(s, binder <> ctx, Scope.BooleanTy{}, body)),
             @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
               v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
                              Footprint.observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v)),
               edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
                                 Footprint.observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge))))),
    run_to: SupportAgreeSupply(s, U, m1, m2, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    run_of: SupportAgreeSupply(s, U, m2, m1, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    +ob: Maybe<&2, Bool>,
    h: Denotation.Universal(U,
         u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, binder), domain, u),
         x => ov => Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
         ob)) ->
    Denotation.Universal(U,
      u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, binder), domain, u),
      x => ov => Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
      ob):
  match rest1:
    case (r2, sup_b_both):
      +db: Nat = support_demand(s, binder <> ctx, Scope.BooleanTy{}, body)
      all_support_split(U, s, r, m1, m2, ctx, env, binder, domain, body, o_d1,
        oracle_bor_left(s, U, m1, m2,
          ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain,
          binder <> ctx, Scope.BooleanTy{}, body, r2),
        run_to, run_of,
        split_copies(
          @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
            v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
                           Footprint.observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v)),
            edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
                              Footprint.observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge)))),
          db, db, sup_b_both),
        ob, h)

def all_support_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +binder: Scope.Local<s>,
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}>,
    +body: Expr.Expr<s, binder <> ctx, Scope.BooleanTy{}>,
    sup: Copies(Nat.add(2n, Nat.add(
           support_demand(s, binder <> ctx, Scope.BooleanTy{}, body),
           support_demand(s, binder <> ctx, Scope.BooleanTy{}, body))),
           @+c: Nat -> Copies(c, SupportAgreeOn(s, U, m1, m2,
             v => Arith.bor(Footprint.observes_extent(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, v),
                            Footprint.observes_extent(s, binder <> ctx, Scope.BooleanTy{}, body, v)),
             edge => Arith.bor(Footprint.observes_map(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain, edge),
                               Footprint.observes_map(s, binder <> ctx, Scope.BooleanTy{}, body, edge))))),
    run_to: SupportAgreeSupply(s, U, m1, m2, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    run_of: SupportAgreeSupply(s, U, m2, m1, binder <> ctx, Scope.BooleanTy{}, body) ->
            @+x: U -> @+ov: Maybe<&2, Bool> ->
            Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}) ->
            Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
    +ob: Maybe<&2, Bool>,
    h: Denotation.Universal(U,
         u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, binder), domain, u),
         x => ov => Denotation.DenotesRaw(U, s, r, m1, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
         ob)) ->
    Denotation.Universal(U,
      u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, binder), domain, u),
      x => ov => Denotation.DenotesRaw(U, s, r, m2, binder <> ctx, Env.push(U, s, ctx, binder, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
      ob):
  match sup:
    case (r1, rest1):
      all_support_step1(U, s, r, m1, m2, ctx, env, binder, domain, body,
        oracle_bor_left(s, U, m1, m2,
          ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain,
          binder <> ctx, Scope.BooleanTy{}, body, r1),
        rest1, run_to, run_of, ob, h)

def denote_raw_support_congr_bounded(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +bound: Nat,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, ty, e),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, e, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, e, out):
  match bound:
    case 0n:
      Index.absurd(
        Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, e, out),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: h
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.IntegerExpr{value, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: h
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.EmptyExpr{shape, ty_eq}: h
        case Expr.ThisExpr{ty_eq}: h
        case Expr.ExtentExpr{vertex, ty_eq}: h
        case Expr.VarExpr{vertex, occ, ty_eq}: h
        case Expr.MapExpr{edge, ty_eq}: h
        case Expr.AndExpr{left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +dl: Nat = support_demand(s, ctx, Scope.BooleanTy{}, left)
              +dr: Nat = support_demand(s, ctx, Scope.BooleanTy{}, right)
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right), n, fits)
              lift2_support_step(Bool, Bool, Bool, Arith.band,
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob2}),
                Copies(dl, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.AndExpr{left, right, ty_eq})),
                Copies(dr, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.AndExpr{left, right, ty_eq})),
                sl => oa => ha => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.BooleanTy{}, left, fits_l,
                  copies_oracle_bor_left(s, U, m1, m2,
                    ctx, Scope.BooleanTy{}, left, ctx, Scope.BooleanTy{}, right, dl, sl),
                  Denotation.BoolOut{oa}, ha),
                sr => ob2 => hb => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.BooleanTy{}, right, fits_r,
                  copies_oracle_bor_right(s, U, m1, m2,
                    ctx, Scope.BooleanTy{}, left, ctx, Scope.BooleanTy{}, right, dr, sr),
                  Denotation.BoolOut{ob2}, hb),
                split_copies(SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.AndExpr{left, right, ty_eq}),
                  dl, dr, sup),
                ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.NotExpr{arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              Denotation.lift1_congr(Bool, Bool, Arith.bnot,
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{oa}),
                oa => ha => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.BooleanTy{}, arg, fits, sup, Denotation.BoolOut{oa}, ha),
                ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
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
              equal_support_by_ty(U, s, m1, m2, ctx, env, arg_ty, left, right,
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, arg_ty, left, oa),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, arg_ty, left, oa),
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, arg_ty, right, oa),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, arg_ty, right, oa),
                sl => oa => ha => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  arg_ty, left, fits_l, sl, oa, ha),
                sr => oa => hb => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  arg_ty, right, fits_r, sr, oa, hb),
                sup, ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.LessExpr{left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +dl: Nat = support_demand(s, ctx, Scope.IntegerTy{}, left)
              +dr: Nat = support_demand(s, ctx, Scope.IntegerTy{}, right)
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              lift2_support_step(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                Copies(dl, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.LessExpr{left, right, ty_eq})),
                Copies(dr, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.LessExpr{left, right, ty_eq})),
                sl => oa => ha => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.IntegerTy{}, left, fits_l,
                  copies_oracle_bor_left(s, U, m1, m2,
                    ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dl, sl),
                  Denotation.IntOut{oa}, ha),
                sr => ob2 => hb => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.IntegerTy{}, right, fits_r,
                  copies_oracle_bor_right(s, U, m1, m2,
                    ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dr, sr),
                  Denotation.IntOut{ob2}, hb),
                split_copies(SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.LessExpr{left, right, ty_eq}),
                  dl, dr, sup),
                ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: h
            case Denotation.IntOut{oi}:
              +dl: Nat = support_demand(s, ctx, Scope.IntegerTy{}, left)
              +dr: Nat = support_demand(s, ctx, Scope.IntegerTy{}, right)
              +fits_l: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left), n) =
                fits_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              +fits_r: Order.LE(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right), n, fits)
              lift2_support_step(Z.Integer, Z.Integer, Z.Integer, a => b => Arith.apply_arith(op, a, b),
                oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
                ob2 => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                ob2 => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob2}),
                Copies(dl, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.ArithmeticExpr{op, left, right, ty_eq})),
                Copies(dr, SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.ArithmeticExpr{op, left, right, ty_eq})),
                sl => oa => ha => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.IntegerTy{}, left, fits_l,
                  copies_oracle_bor_left(s, U, m1, m2,
                    ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dl, sl),
                  Denotation.IntOut{oa}, ha),
                sr => ob2 => hb => denote_raw_support_congr_bounded(U, s, r, n, m1, m2, ctx, env,
                  Scope.IntegerTy{}, right, fits_r,
                  copies_oracle_bor_right(s, U, m1, m2,
                    ctx, Scope.IntegerTy{}, left, ctx, Scope.IntegerTy{}, right, dr, sr),
                  Denotation.IntOut{ob2}, hb),
                split_copies(SupportAgreeOracle(s, U, m1, m2, ctx, ty, Expr.ArithmeticExpr{op, left, right, ty_eq}),
                  dl, dr, sup),
                oi, h)
            case Denotation.CollOut{}: h
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: h
            case Denotation.IntOut{oi}:
              integer_of_support_step(U, s, r, m1, m2, ctx, env, vertex, arg, sup, oi, h)
            case Denotation.CollOut{}: h
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}: h
            case Denotation.IntOut{oi}:
              card_support_step(U, s, m1, m2, ctx, env, shape, arg, sup, oi, h)
            case Denotation.CollOut{}: h
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}: h
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              subset_support_step(U, s, m1, m2, ctx, env, shape, left, right, sup, ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}: h
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}: h
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: h
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: h
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          match out:
            case Denotation.BoolOut{ob}:
              +fits_b: Order.LE(Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body), n) =
                fits_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
                  Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body), n, fits)
              all_support_step(U, s, r, m1, m2, ctx, env, binder, domain, body, sup,
                sb => x => ov => hb =>
                  denote_raw_support_congr_bounded(U, s, r, n, m1, m2,
                    binder <> ctx, Env.push(U, s, ctx, binder, x, env),
                    Scope.BooleanTy{}, body, fits_b, sb, Denotation.BoolOut{ov}, hb),
                sb => x => ov => hb =>
                  denote_raw_support_congr_bounded(U, s, r, n, m2, m1,
                    binder <> ctx, Env.push(U, s, ctx, binder, x, env),
                    Scope.BooleanTy{}, body, fits_b, sb, Denotation.BoolOut{ov}, hb),
                ob, h)
            case Denotation.IntOut{oi}: h
            case Denotation.CollOut{}: h

def denote_raw_support_congr_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.RawOutcome,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, ty, e),
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, e, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, e, out):
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  denote_raw_support_congr_bounded(U, s, r, sz, m1, m2, ctx, env, ty, e, Order.refl(sz), sup, out, h)

# Changes to unobserved extents or maps leave the meaning unchanged when the
# explicit environment and primitive realization remain fixed
# (Clafer.Constraints.Expr.denote_support_congr).
# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-environments~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def denote_support_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, ty, e),
    h: Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out):
  %hr : Denotation.Denotes(U, s, _, m2, ctx, env, ty, e, out)
  denote_raw_support_congr_at(U, s, r1, m1, m2, ctx, env, ty, e,
    Denotation.embed_outcome(U, s, ty, out), sup, h)

# [proof->req~clafer-constraint-denotation~1]
# [proof->req~clafer-constraint-environments~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def denote_support_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, ty, e),
    h: Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out):
  denote_support_congr_to(U, s, r2, r1, Equal.sym(R.Code<U>, r1, r2, hr),
    m2, m1, ctx, env, ty, e, out, supply_sym(s, U, m1, m2, ctx, ty, e, sup), h)

def denote_bool_support_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, Scope.BooleanTy{}, e),
    h: Denotation.DenotesBool(U, s, r1, m1, ctx, env, e, out)) ->
    Denotation.DenotesBool(U, s, r2, m2, ctx, env, e, out):
  denote_support_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, out, sup, h)

def denote_bool_support_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, Scope.BooleanTy{}, e),
    h: Denotation.DenotesBool(U, s, r2, m2, ctx, env, e, out)) ->
    Denotation.DenotesBool(U, s, r1, m1, ctx, env, e, out):
  denote_support_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, out, sup, h)

def denote_int_support_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, Scope.IntegerTy{}, e),
    h: Denotation.DenotesInt(U, s, r1, m1, ctx, env, e, out)) ->
    Denotation.DenotesInt(U, s, r2, m2, ctx, env, e, out):
  denote_support_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.IntegerTy{}, e, out, sup, h)

def denote_int_support_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    sup: SupportAgreeSupply(s, U, m1, m2, ctx, Scope.IntegerTy{}, e),
    h: Denotation.DenotesInt(U, s, r2, m2, ctx, env, e, out)) ->
    Denotation.DenotesInt(U, s, r1, m1, ctx, env, e, out):
  denote_support_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.IntegerTy{}, e, out, sup, h)
