import Base
import ./Arith.bend as Arith
import ./Collection.bend as Collection
import ./Denotation.bend as Denotation
import ./Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Compare.bend as Compare
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Vertex.bend as Vertex

# SoSyM Appendix 6 (PDF p.34) and Appendix 4 D.3-D.4:
# structural definedness combinators for derived and core Boolean/integer
# expressions, plus the VersionNavigation bridge linking the general constraint
# denotation to the Appendix 6 partial comparison semantics.
# Mirrors Clafer/Constraints/DenotationDefined.lean.

# ============================================================================
# 1. Generic equivalence helpers and Defined combinators
# ============================================================================

def iff_fwd(-A: Type, -B: Type, ab: Denotation.Iff(A, B), a: A) -> B:
  match ab:
    case (fwd, bwd): fwd(a)

def iff_bwd(-A: Type, -B: Type, ab: Denotation.Iff(A, B), b: B) -> A:
  match ab:
    case (fwd, bwd): bwd(b)

def iff_trans(-A: Type, -B: Type, -C: Type,
    ab: Denotation.Iff(A, B), bc: Denotation.Iff(B, C)) -> Denotation.Iff(A, C):
  match ab:
    case (ab_f, ab_b):
      match bc:
        case (bc_f, bc_b):
          (a => bc_f(ab_f(a)), c => ab_b(bc_b(c)))

# [proof->req~clafer-constraint-denotation~1]
def defined_not(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: Denotation.DefinedBool(U, s, r, m, ctx, env, a)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a)):
  Denotation.denotes_not_defined(U, s, r, m, ctx, env, a, da)

# [proof->req~clafer-constraint-denotation~1]
def defined_and(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: Denotation.DefinedBool(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedBool(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b)):
  Denotation.denotes_and_defined(U, s, r, m, ctx, env, a, b, da, db)

# [proof->req~clafer-constraint-denotation~1]
def defined_equal_bool(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: Denotation.DefinedBool(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedBool(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b)):
  Denotation.denotes_equal_bool_defined(U, s, r, m, ctx, env, a, b, da, db)

# [proof->req~clafer-constraint-denotation~1]
def defined_equal_int(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: Denotation.DefinedInt(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedInt(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b)):
  Denotation.denotes_equal_int_defined(U, s, r, m, ctx, env, a, b, da, db)

# [proof->req~clafer-constraint-denotation~1]
def defined_less(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: Denotation.DefinedInt(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedInt(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b)):
  Denotation.denotes_less_defined(U, s, r, m, ctx, env, a, b, da, db)

# [proof->req~clafer-constraint-denotation~1]
def defined_ge(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    da: Denotation.DefinedInt(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedInt(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b)):
  defined_not(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b),
    defined_less(U, s, r, m, ctx, env, a, b, da, db))

# [proof->req~clafer-constraint-denotation~1]
def defined_implies(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da: Denotation.DefinedBool(U, s, r, m, ctx, env, a),
    db: Denotation.DefinedBool(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b)):
  defined_not(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, Expr.not_expr(s, ctx, b)),
    defined_and(U, s, r, m, ctx, env, a, Expr.not_expr(s, ctx, b), da,
      defined_not(U, s, r, m, ctx, env, b, db)))

# [proof->req~clafer-constraint-denotation~1]
def defined_iff(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    da1: Denotation.DefinedBool(U, s, r, m, ctx, env, a),
    da2: Denotation.DefinedBool(U, s, r, m, ctx, env, a),
    db1: Denotation.DefinedBool(U, s, r, m, ctx, env, b),
    db2: Denotation.DefinedBool(U, s, r, m, ctx, env, b)) ->
    Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.iff_expr(s, ctx, a, b)):
  defined_and(U, s, r, m, ctx, env,
    Expr.implies_expr(s, ctx, a, b), Expr.implies_expr(s, ctx, b, a),
    defined_implies(U, s, r, m, ctx, env, a, b, da1, db1),
    defined_implies(U, s, r, m, ctx, env, b, a, db2, da2))

def DefinedCombinators(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>) -> Type:
  (@+a: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, a))) &
  ((@+a: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, b))) &
  ((@+a: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.BooleanTy{}, a, b))) &
  ((@+a: Expr.Expr<s, ctx, Scope.IntegerTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.IntegerTy{}> ->
     Denotation.DefinedInt(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedInt(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.equal_expr(s, ctx, Scope.IntegerTy{}, a, b))) &
  ((@+a: Expr.Expr<s, ctx, Scope.IntegerTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.IntegerTy{}> ->
     Denotation.DefinedInt(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedInt(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b))) &
  ((@+a: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b))) &
   (@+a: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
    @+b: Expr.Expr<s, ctx, Scope.BooleanTy{}> ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, a) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, b) ->
     Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.iff_expr(s, ctx, a, b))))))))

# [proof->req~clafer-constraint-denotation~1]
def defined_combinators(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>) ->
    DefinedCombinators(U, s, r, m, ctx, env):
  (a => da => defined_not(U, s, r, m, ctx, env, a, da),
   (a => b => da => db => defined_and(U, s, r, m, ctx, env, a, b, da, db),
    (a => b => da => db => defined_equal_bool(U, s, r, m, ctx, env, a, b, da, db),
     (a => b => da => db => defined_equal_int(U, s, r, m, ctx, env, a, b, da, db),
      (a => b => da => db => defined_less(U, s, r, m, ctx, env, a, b, da, db),
       (a => b => da => db => defined_implies(U, s, r, m, ctx, env, a, b, da, db),
        a => b => da1 => da2 => db1 => db2 =>
          defined_iff(U, s, r, m, ctx, env, a, b, da1, da2, db1, db2)))))))

# ============================================================================
# 2. VersionNavigation denotation bridges (Appendix 6 PDF p.34, D.3-D.4)
# ============================================================================

def version_head_image(+ctx: List<&2, Scope.Local<Fragment.support()>>,
    c: Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_version()}}>:
  Expr.image_expr(Fragment.support(), ctx, Fragment.v_comp(), Fragment.v_version(),
    c, Expr.map_expr(Fragment.support(), ctx, Fragment.e_version_head()))

def version_dref_image(+ctx: List<&2, Scope.Local<Fragment.support()>>,
    c: Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_int()}}>:
  Expr.image_expr(Fragment.support(), ctx, Fragment.v_version(), Fragment.v_int(),
    version_head_image(ctx, c),
    Expr.map_expr(Fragment.support(), ctx, Fragment.e_version_dref()))

def version_eval_same(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>,
    +ctx: List<&2, Scope.Local<Fragment.support()>>,
    +env: Env.Environment<U, Fragment.support(), ctx>,
    +c: Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>) ->
    Collection.SameObjSet(U,
      Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_int(),
        version_dref_image(ctx, c)),
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c))):
  Collection.same_obj_trans(U,
    Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_int(),
      version_dref_image(ctx, c)),
    u => Navigation.ArrowImage(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
      Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_version(),
        version_head_image(ctx, c)),
      u),
    Navigation.version_objects(U, m,
      Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c)),
    Denotation.eval_obj_rel_image_eq(U, Fragment.support(), m, ctx, env,
      Fragment.e_version_dref(), version_head_image(ctx, c)),
    Navigation.navigation_image_congr(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
      Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_version(),
        version_head_image(ctx, c)),
      w => Navigation.ArrowImage(U,
        Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()),
        Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c),
        w),
      Denotation.eval_obj_rel_image_eq(U, Fragment.support(), m, ctx, env,
        Fragment.e_version_head(), c)))

def pred_result_iff(-U: Data, +r: R.Code<U>, -P: U -> Type, -Q: U -> Type,
    pq1: Collection.SameObjSet(U, P, Q), pq2: Collection.SameObjSet(U, P, Q),
    pq3: Collection.SameObjSet(U, P, Q), pq4: Collection.SameObjSet(U, P, Q),
    +out: Maybe<&2, Z.Integer>) ->
    Denotation.Iff(Navigation.PredResult(U, r, P, out), Navigation.PredResult(U, r, Q, out)):
  (h => Denotation.pred_result_transport(U, r, P, Q, pq1, pq2, out, h),
   h => Denotation.pred_result_transport(U, r, Q, P,
     Collection.same_obj_sym(U, P, Q, pq3),
     Collection.same_obj_sym(U, P, Q, pq4), out, h))

def version_objects_congr(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>,
    -P: U -> Type, -Q: U -> Type, pq: Collection.SameObjSet(U, P, Q)) ->
    Collection.SameObjSet(U,
      Navigation.version_objects(U, m, P),
      Navigation.version_objects(U, m, Q)):
  Navigation.navigation_image_congr(U,
    Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_dref()),
    w => Navigation.ArrowImage(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()), P, w),
    w => Navigation.ArrowImage(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()), Q, w),
    Navigation.navigation_image_congr(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_version_head()), P, Q, pq))

# General version navigation bridge: DenotesInt(version_expr c) <-> PredResult(version_objects (eval_obj c)).
# [proof->req~clafer-constraint-denotation~1]
def version_denote(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +ctx: List<&2, Scope.Local<Fragment.support()>>,
    +env: Env.Environment<U, Fragment.support(), ctx>,
    +c: Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>,
    +out: Maybe<&2, Z.Integer>) ->
    Denotation.Iff(
      Denotation.DenotesInt(U, Fragment.support(), r, m, ctx, env, Fragment.version_expr(ctx, c), out),
      Navigation.PredResult(U, r,
        Navigation.version_objects(U, m,
          Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c)),
        out)):
  pred_result_iff(U, r,
    Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_int(),
      version_dref_image(ctx, c)),
    Navigation.version_objects(U, m,
      Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c)),
    version_eval_same(U, m, ctx, env, c),
    version_eval_same(U, m, ctx, env, c),
    version_eval_same(U, m, ctx, env, c),
    version_eval_same(U, m, ctx, env, c),
    out)

def display_comp_expr() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.widen_objects_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_comp(),
    Fragment.display_widen(), Expr.this_expr(Fragment.support(), []))

def display_version_objects_same(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, +d: U) ->
    Collection.SameObjSet(U,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), display_comp_expr())),
      Navigation.display_version_objects(U, m, d)):
  version_objects_congr(U, m,
    Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
      Fragment.v_comp(), display_comp_expr()),
    x => {d == x : U},
    Collection.same_obj_refl(U, x => {d == x : U}))

# Display version denotation agrees with Navigation.display_version_objects.
# [proof->req~clafer-constraint-denotation~1]
def display_version_denote(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U, +out: Maybe<&2, Z.Integer>) ->
    Denotation.Iff(
      Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.display_version(), out),
      Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), out)):
  iff_trans(
    Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.display_version(), out),
    Navigation.PredResult(U, r,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), display_comp_expr())),
      out),
    Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), out),
    version_denote(U, r, m, [], Env.closed(U, Fragment.support(), d), display_comp_expr(), out),
    pred_result_iff(U, r,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), display_comp_expr())),
      Navigation.display_version_objects(U, m, d),
      display_version_objects_same(U, m, d),
      display_version_objects_same(U, m, d),
      display_version_objects_same(U, m, d),
      display_version_objects_same(U, m, d),
      out))

def server_head_image() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_server()}}>:
  Expr.image_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_server(),
    Expr.this_expr(Fragment.support(), []),
    Expr.map_expr(Fragment.support(), [], Fragment.e_server_head()))

def server_dref_image() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_ecu()}}>:
  Expr.image_expr(Fragment.support(), [], Fragment.v_server(), Fragment.v_ecu(),
    server_head_image(),
    Expr.map_expr(Fragment.support(), [], Fragment.e_server_dref()))

def server_comp_expr() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.widen_objects_expr(Fragment.support(), [], Fragment.v_ecu(), Fragment.v_comp(),
    Fragment.ecu_widen(), server_dref_image())

def server_eval_same(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, +d: U) ->
    Collection.SameObjSet(U,
      Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
        Fragment.v_comp(), server_comp_expr()),
      Navigation.server_objects(U, m, x => {d == x : U})):
  Collection.same_obj_trans(U,
    Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
      Fragment.v_ecu(), server_dref_image()),
    u => Navigation.ArrowImage(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()),
      Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
        Fragment.v_server(), server_head_image()),
      u),
    Navigation.server_objects(U, m, x => {d == x : U}),
    Denotation.eval_obj_rel_image_eq(U, Fragment.support(), m, [],
      Env.closed(U, Fragment.support(), d), Fragment.e_server_dref(), server_head_image()),
    Navigation.navigation_image_congr(U,
      Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_dref()),
      Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
        Fragment.v_server(), server_head_image()),
      w => Navigation.ArrowImage(U,
        Binding.arrow_at(Fragment.support(), U, m, Fragment.e_server_head()),
        x => {d == x : U},
        w),
      Denotation.eval_obj_rel_image_eq(U, Fragment.support(), m, [],
        Env.closed(U, Fragment.support(), d), Fragment.e_server_head(),
        Expr.this_expr(Fragment.support(), []))))

def server_version_objects_same(-U: Data, +m: Binding.ModelCode<Fragment.support(), U>, +d: U) ->
    Collection.SameObjSet(U,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), server_comp_expr())),
      Navigation.server_version_objects(U, m, d)):
  version_objects_congr(U, m,
    Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
      Fragment.v_comp(), server_comp_expr()),
    Navigation.server_objects(U, m, x => {d == x : U}),
    server_eval_same(U, m, d))

# Server version denotation agrees with Navigation.server_version_objects.
# [proof->req~clafer-constraint-denotation~1]
def server_version_denote(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U, +out: Maybe<&2, Z.Integer>) ->
    Denotation.Iff(
      Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.server_version(), out),
      Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), out)):
  iff_trans(
    Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.server_version(), out),
    Navigation.PredResult(U, r,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), server_comp_expr())),
      out),
    Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), out),
    version_denote(U, r, m, [], Env.closed(U, Fragment.support(), d), server_comp_expr(), out),
    pred_result_iff(U, r,
      Navigation.version_objects(U, m,
        Denotation.eval_obj(U, Fragment.support(), m, [], Env.closed(U, Fragment.support(), d),
          Fragment.v_comp(), server_comp_expr())),
      Navigation.server_version_objects(U, m, d),
      server_version_objects_same(U, m, d),
      server_version_objects_same(U, m, d),
      server_version_objects_same(U, m, d),
      server_version_objects_same(U, m, d),
      out))

# Well-definedness of Fragment.comparison() derived from the four 1..1 source
# map obligations in Navigation.Model (no evaluator success or inequality assumed).
def defined_display_from_wd(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U, wd: Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d))) ->
    Denotation.DefinedInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.display_version()):
  match wd:
    case (+i, hi):
      (i, iff_bwd(
        Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
          Fragment.display_version(), Some{i}),
        Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), Some{i}),
        display_version_denote(U, r, m, d, Some{i}), hi))

def defined_server_from_wd(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    +d: U, wd: Navigation.PredWellDefined(U, r, Navigation.server_version_objects(U, m, d))) ->
    Denotation.DefinedInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.server_version()):
  match wd:
    case (+j, hj):
      (j, iff_bwd(
        Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
          Fragment.server_version(), Some{j}),
        Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), Some{j}),
        server_version_denote(U, r, m, d, Some{j}), hj))

def version_denotation_defined_from_ops(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U,
    ops: Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d)) &
         Navigation.PredWellDefined(U, r, Navigation.server_version_objects(U, m, d))) ->
    Denotation.DefinedBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison()):
  match ops:
    case (wd_d, wd_s):
      defined_ge(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.display_version(), Fragment.server_version(),
        defined_display_from_wd(U, r, m, d, wd_d),
        defined_server_from_wd(U, r, m, d, wd_s))

# [proof->req~clafer-constraint-environments~1]
def version_denotation_defined(-U: Data, +r: R.Code<U>, +m: Binding.ModelCode<Fragment.support(), U>,
    m_display1: Navigation.Model<U, r, m>, m_display2: Navigation.Model<U, r, m>,
    m_server1: Navigation.Model<U, r, m>, m_server2: Navigation.Model<U, r, m>,
    +d: U,
    hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)) ->
    Denotation.DefinedBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison()):
  version_denotation_defined_from_ops(U, r, m, d,
    Navigation.operands_defined(U, r, m, m_display1, m_display2, m_server1, m_server2, d, hd))

# ============================================================================
# 3. Agreement with Compare.CompareVersionsValid (Appendix 6 / Q7 direction)
# ============================================================================

def version_comparison_some_fwd_ij(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool, +c: Bool,
    eq_not: {Arith.bnot(c) == b : Bool},
    +i: Z.Integer, +j: Z.Integer,
    body: Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
            Fragment.display_version(), Some{i}) &
          (Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
            Fragment.server_version(), Some{j}) &
           {Arith.lt_bool(i, j) == c : Bool})) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), Some{b}):
  match body:
    case (hi, (hj, eq_lt)):
      (i,
       (j,
        (iff_fwd(
           Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
             Fragment.display_version(), Some{i}),
           Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), Some{i}),
           display_version_denote(U, r, m, d, Some{i}), hi),
         (iff_fwd(
            Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
              Fragment.server_version(), Some{j}),
            Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), Some{j}),
            server_version_denote(U, r, m, d, Some{j}), hj),
          Equal.trans(Bool, Order.compare(j, i), Arith.bnot(Arith.lt_bool(i, j)), b,
            Equal.sym(Bool, Arith.bnot(Arith.lt_bool(i, j)), Order.compare(j, i),
              Arith.not_lt_eq_le(i, j)),
            Equal.trans(Bool, Arith.bnot(Arith.lt_bool(i, j)), Arith.bnot(c), b,
              Equal.cong(Bool, Bool, Arith.bnot, Arith.lt_bool(i, j), c, eq_lt),
              eq_not))))))

def version_comparison_some_fwd_i(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool, +c: Bool,
    eq_not: {Arith.bnot(c) == b : Bool},
    +i: Z.Integer,
    rest: &j: Z.Integer ->
      (Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
         Fragment.display_version(), Some{i}) &
       (Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
         Fragment.server_version(), Some{j}) &
        {Arith.lt_bool(i, j) == c : Bool}))) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), Some{b}):
  match rest:
    case (+j, body):
      version_comparison_some_fwd_ij(U, r, m, d, b, c, eq_not, i, j, body)

def version_comparison_some_fwd_c(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool, +c: Bool,
    pair: Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
            Expr.less_expr(Fragment.support(), [], Fragment.display_version(), Fragment.server_version()),
            Some{c}) &
          {Arith.bnot(c) == b : Bool}) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), Some{b}):
  match pair:
    case (h_less, eq_not):
      match h_less:
        case (+i, rest):
          version_comparison_some_fwd_i(U, r, m, d, b, c, eq_not, i, rest)

def version_comparison_some_fwd(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool,
    h: Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
         Fragment.comparison(), Some{b})) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), Some{b}):
  match h:
    case (+c, pair):
      version_comparison_some_fwd_c(U, r, m, d, b, c, pair)

def version_comparison_some_bwd_ij(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool,
    +i: Z.Integer, +j: Z.Integer,
    body: Navigation.PredExtracts(U, r, Navigation.display_version_objects(U, m, d), i) &
          (Navigation.PredExtracts(U, r, Navigation.server_version_objects(U, m, d), j) &
           {Order.compare(j, i) == b : Bool})) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), Some{b}):
  match body:
    case (hd, (hs, eq_cmp)):
      (Arith.lt_bool(i, j),
       ((i,
         (j,
          (iff_bwd(
             Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
               Fragment.display_version(), Some{i}),
             Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), Some{i}),
             display_version_denote(U, r, m, d, Some{i}), hd),
           (iff_bwd(
              Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
                Fragment.server_version(), Some{j}),
              Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), Some{j}),
              server_version_denote(U, r, m, d, Some{j}), hs),
            {==})))),
        Equal.trans(Bool, Arith.bnot(Arith.lt_bool(i, j)), Order.compare(j, i), b,
          Arith.not_lt_eq_le(i, j), eq_cmp)))

def version_comparison_some_bwd_i(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool,
    +i: Z.Integer,
    rest: &j: Z.Integer ->
      (Navigation.PredExtracts(U, r, Navigation.display_version_objects(U, m, d), i) &
       (Navigation.PredExtracts(U, r, Navigation.server_version_objects(U, m, d), j) &
        {Order.compare(j, i) == b : Bool}))) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), Some{b}):
  match rest:
    case (+j, body):
      version_comparison_some_bwd_ij(U, r, m, d, b, i, j, body)

def version_comparison_some_bwd(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool,
    h: Compare.CompareVersionsValid(U, r,
         Navigation.display_version_objects(U, m, d),
         Navigation.server_version_objects(U, m, d), Some{b})) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), Some{b}):
  match h:
    case (+i, rest):
      version_comparison_some_bwd_i(U, r, m, d, b, i, rest)

# Unconditional constructive equivalence on all defined Boolean outcomes `Some{b}`.
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees_some(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +b: Bool) ->
    Denotation.Iff(
      Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.comparison(), Some{b}),
      Compare.CompareVersionsValid(U, r,
        Navigation.display_version_objects(U, m, d),
        Navigation.server_version_objects(U, m, d), Some{b})):
  (h => version_comparison_some_fwd(U, r, m, d, b, h),
   h => version_comparison_some_bwd(U, r, m, d, b, h))

# Direct counterpart of Clafer.Constraints.VersionNavigation.comparison_agrees:
# given encoded singleton extractions i and j, Fragment.comparison() denotes Some{j <= i}.
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees_encoded(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U,
    +i: Z.Integer, +j: Z.Integer,
    hd: Navigation.PredExtracts(U, r, Navigation.display_version_objects(U, m, d), i),
    hs: Navigation.PredExtracts(U, r, Navigation.server_version_objects(U, m, d), j)) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), Some{Order.compare(j, i)}):
  version_comparison_some_bwd(U, r, m, d, Order.compare(j, i),
    Compare.compare_versions_encoded(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), i, j, hd, hs))

def version_comparison_none_fwd(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U,
    h: Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
         Fragment.comparison(), None{})) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), None{}):
  match h:
    case Inl{h_disp}:
      Compare.compare_versions_none_left(U, r,
        Navigation.display_version_objects(U, m, d),
        Navigation.server_version_objects(U, m, d),
        iff_fwd(
          Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
            Fragment.display_version(), None{}),
          Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{}),
          display_version_denote(U, r, m, d, None{}), h_disp))
    case Inr{h_srv}:
      Compare.compare_versions_none_right(U, r,
        Navigation.display_version_objects(U, m, d),
        Navigation.server_version_objects(U, m, d),
        iff_fwd(
          Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
            Fragment.server_version(), None{}),
          Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), None{}),
          server_version_denote(U, r, m, d, None{}), h_srv))

# Unconditional forward implication for ALL outcomes (both Some{b} and None{}).
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees_forward(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
         Fragment.comparison(), out)) ->
    Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), out):
  match out:
    case None{}: version_comparison_none_fwd(U, r, m, d, h)
    case Some{b}: version_comparison_some_fwd(U, r, m, d, b, h)

# Constructive case split on display definedness, required only when out = None{}
# to split `not (disp_wd & srv_wd)` into `Either<disp_none, srv_none>`.
def DisplayDefinedDec(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, out: Maybe<&2, Bool>) -> Type:
  match out:
    case None{}:
      Either<&1, &1,
        Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d)),
        Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{})>
    case Some{b}: Unit

def display_defined_dec_of_either(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +out: Maybe<&2, Bool>,
    dec: Either<&1, &1,
      Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d)),
      Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{})>) ->
    DisplayDefinedDec(U, r, m, d, out):
  match out:
    case None{}: dec
    case Some{b}: Unit{}

def version_comparison_none_bwd(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U,
    dec_disp: Either<&1, &1,
      Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d)),
      Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{})>,
    no_both: Compare.CompareVersionsValid(U, r,
      Navigation.display_version_objects(U, m, d),
      Navigation.server_version_objects(U, m, d), None{})) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), None{}):
  match dec_disp:
    case Inl{wd_disp}:
      Inr{iff_bwd(
        Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
          Fragment.server_version(), None{}),
        Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), None{}),
        server_version_denote(U, r, m, d, None{}),
        wd_srv => no_both((wd_disp, wd_srv)))}
    case Inr{no_disp}:
      Inl{iff_bwd(
        Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
          Fragment.display_version(), None{}),
        Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{}),
        display_version_denote(U, r, m, d, None{}), no_disp)}

# Equivalence for None{} given display-operand definedness split.
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees_none(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U,
    dec_disp: Either<&1, &1,
      Navigation.PredWellDefined(U, r, Navigation.display_version_objects(U, m, d)),
      Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), None{})>) ->
    Denotation.Iff(
      Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.comparison(), None{}),
      Compare.CompareVersionsValid(U, r,
        Navigation.display_version_objects(U, m, d),
        Navigation.server_version_objects(U, m, d), None{})):
  (h => version_comparison_none_fwd(U, r, m, d, h),
   h => version_comparison_none_bwd(U, r, m, d, dec_disp, h))

# Backward implication for ALL outcomes (unconditional for Some{b}; uses dec_disp for None{}).
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees_backward(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +out: Maybe<&2, Bool>,
    dec_disp: DisplayDefinedDec(U, r, m, d, out),
    h: Compare.CompareVersionsValid(U, r,
         Navigation.display_version_objects(U, m, d),
         Navigation.server_version_objects(U, m, d), out)) ->
    Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
      Fragment.comparison(), out):
  match out:
    case None{}: version_comparison_none_bwd(U, r, m, d, dec_disp, h)
    case Some{b}: version_comparison_some_bwd(U, r, m, d, b, h)

# Full equivalence for ALL outcomes (unconditional for Some{b}; uses a single
# Either<PredWellDefined(disp), PredResult(disp, None{})> witness when out = None{}).
# [proof->req~clafer-constraint-semantic-laws~1]
def version_comparison_agrees(-U: Data, +r: R.Code<U>,
    +m: Binding.ModelCode<Fragment.support(), U>, +d: U, +out: Maybe<&2, Bool>,
    dec_disp: DisplayDefinedDec(U, r, m, d, out)) ->
    Denotation.Iff(
      Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
        Fragment.comparison(), out),
      Compare.CompareVersionsValid(U, r,
        Navigation.display_version_objects(U, m, d),
        Navigation.server_version_objects(U, m, d), out)):
  (h => version_comparison_agrees_forward(U, r, m, d, out, h),
   h => version_comparison_agrees_backward(U, r, m, d, out, dec_disp, h))
