import Base
import ./Collection.bend as Collection
import ./CollectionMeaning.bend as CollectionMeaning
import ./Denotation.bend as Denotation
import ./Environment.bend as Env
import ./Empty.bend as EmptyLaws
import ./Defined.bend as Defined
import ./Candidate.bend as Candidate
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Context.bend as Context
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Concrete constraint-denotation witnesses over the Appendix 6 model
# (`IntFixture.model_code`), mirroring `Clafer/BendConstraintDenotationExamples.lean`
# for #385 (SoSyM Appendix 4 D.1-D.4 / Figure 28, accepted Q3 and Q7, #134).

# ============================================================================
# 1. Shared model instance, closed display environment, and fixture expressions
# ============================================================================

def m23() -> Binding.ModelCode<Fragment.support(), IntFixture.U()>:
  IntFixture.model_code(Z.Nonnegative{2n}, Z.Nonnegative{3n})

def m22() -> Binding.ModelCode<Fragment.support(), IntFixture.U()>:
  IntFixture.model_code(Z.Nonnegative{2n}, Z.Nonnegative{2n})

def m32() -> Binding.ModelCode<Fragment.support(), IntFixture.U()>:
  IntFixture.model_code(Z.Nonnegative{3n}, Z.Nonnegative{2n})

def env_display() -> Env.Environment<IntFixture.U(), Fragment.support(), []>:
  Env.closed(IntFixture.U(), Fragment.support(), IntFixture.display_obj())

def comp_expr(+ctx: List<&2, Scope.Local<Fragment.support()>>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.extent_expr(Fragment.support(), ctx, Fragment.v_comp())

def self_expr(+ctx: List<&2, Scope.Local<Fragment.support()>>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.widen_objects_expr(Fragment.support(), ctx, Fragment.v_display(), Fragment.v_comp(),
    Fragment.display_widen(), Expr.this_expr(Fragment.support(), ctx))

def q3_inter_expr() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.set_op_expr(Fragment.support(), [], Expr.IntersectionOp{},
    Scope.Objects{Fragment.v_comp()}, comp_expr([]), self_expr([]))

def diff_expr() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.set_op_expr(Fragment.support(), [], Expr.DifferenceOp{},
    Scope.Objects{Fragment.v_comp()}, comp_expr([]), self_expr([]))

def joined_server_expr() ->
    Expr.Expr<Fragment.support(), [], Scope.CollectionTy{Scope.Objects{Fragment.v_ecu()}}>:
  Expr.image_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_ecu(),
    Expr.this_expr(Fragment.support(), []),
    Expr.join_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_server(), Fragment.v_ecu(),
      Expr.map_expr(Fragment.support(), [], Fragment.e_server_head()),
      Expr.map_expr(Fragment.support(), [], Fragment.e_server_dref())))

# (-3) - 4 = -7 (`Negative{n}` denotes -(n+1)).
def signed_sub_expr() -> Expr.Expr<Fragment.support(), [], Scope.IntegerTy{}>:
  Expr.arithmetic_expr(Fragment.support(), [], Expr.SubtractOp{},
    Expr.integer_expr(Fragment.support(), [], Z.Negative{2n}),
    Expr.integer_expr(Fragment.support(), [], Z.Nonnegative{4n}))

def empty_comp_expr(+ctx: List<&2, Scope.Local<Fragment.support()>>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>:
  Expr.empty_expr(Fragment.support(), ctx, Scope.Objects{Fragment.v_comp()})

def empty_int_expr(+ctx: List<&2, Scope.Local<Fragment.support()>>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_int()}}>:
  Expr.empty_expr(Fragment.support(), ctx, Scope.Objects{Fragment.v_int()})

def undef_less_expr(+ctx: List<&2, Scope.Local<Fragment.support()>>) ->
    Expr.Expr<Fragment.support(), ctx, Scope.BooleanTy{}>:
  Expr.less_expr(Fragment.support(), ctx,
    Expr.integer_of_expr(Fragment.support(), ctx, Fragment.v_int(), {==}, empty_int_expr(ctx)),
    Expr.integer_expr(Fragment.support(), ctx, Z.Nonnegative{0n}))

# Two shadowing local binders with identical display name `"x"` and distinct fresh IDs.
def outer_binder() -> Scope.Local<Fragment.support()>:
  Scope.Local{Context.BinderId{10n}, Name.Name{"x", {==}}, Fragment.v_comp()}

def inner_binder() -> Scope.Local<Fragment.support()>:
  Scope.Local{Context.BinderId{11n}, Name.Name{"x", {==}}, Fragment.v_comp()}

def all_empty_undef_expr() -> Expr.Expr<Fragment.support(), [], Scope.BooleanTy{}>:
  Expr.all_expr(Fragment.support(), [], outer_binder(), {==},
    empty_comp_expr([]), undef_less_expr([outer_binder()]))

def all_comp_undef_expr() -> Expr.Expr<Fragment.support(), [], Scope.BooleanTy{}>:
  Expr.all_expr(Fragment.support(), [], outer_binder(), {==},
    comp_expr([]), undef_less_expr([outer_binder()]))

def card_int_extent_expr() -> Expr.Expr<Fragment.support(), [], Scope.IntegerTy{}>:
  Expr.cardinality_expr(Fragment.support(), [], Scope.Objects{Fragment.v_int()},
    Expr.extent_expr(Fragment.support(), [], Fragment.v_int()))

def nested_shadowing_expr() -> Expr.Expr<Fragment.support(), [], Scope.BooleanTy{}>:
  Expr.all_expr(Fragment.support(), [], outer_binder(), {==}, comp_expr([]),
    Expr.all_expr(Fragment.support(), [outer_binder()], inner_binder(), {==},
      Expr.var_expr(Fragment.support(), [outer_binder()], Fragment.v_comp(),
        Scope.var_here(Fragment.support(), outer_binder(), [])),
      Expr.equal_expr(Fragment.support(), [inner_binder(), outer_binder()],
        Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}},
        Expr.var_expr(Fragment.support(), [inner_binder(), outer_binder()], Fragment.v_comp(),
          Scope.var_here(Fragment.support(), inner_binder(), [outer_binder()])),
        Expr.var_expr(Fragment.support(), [inner_binder(), outer_binder()], Fragment.v_comp(),
          Scope.var_there(Fragment.support(), inner_binder(), [outer_binder()], Fragment.v_comp(),
            Scope.var_here(Fragment.support(), outer_binder(), []))))))

# ============================================================================
# 2. Q3 intersection, set difference, and joined navigation (Slots 1-4)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def q3_intersection_has_display() ->
    Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
      Fragment.v_comp(), q3_inter_expr(), IntFixture.display_obj()):
  ((Vertex.Box{True{}}, {==}), {==})

# [proof->req~clafer-constraint-semantic-laws~1]
def q3_intersection_excludes_ecu(
    h: Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
         Fragment.v_comp(), q3_inter_expr(), IntFixture.ecu_obj())) -> Empty:
  match h:
    case (h_comp, h_self):
      IntFixture.ecu_neq_display(
        Equal.sym(IntFixture.U(), IntFixture.display_obj(), IntFixture.ecu_obj(), h_self))

# [proof->req~clafer-constraint-semantic-laws~1]
def difference_has_ecu() ->
    Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
      Fragment.v_comp(), diff_expr(), IntFixture.ecu_obj()):
  ((Vertex.Box{False{}}, {==}),
   eq => IntFixture.ecu_neq_display(
     Equal.sym(IntFixture.U(), IntFixture.display_obj(), IntFixture.ecu_obj(), eq)))

# [proof->req~clafer-constraint-denotation~1]
def joined_navigation_server_is_ecu() ->
    Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
      Fragment.v_ecu(), joined_server_expr(), IntFixture.ecu_obj()):
  (IntFixture.display_obj(),
   ({==},
    (IntFixture.server_ref_obj(),
     (Image.Traversal{Vertex.Box{Vertex.Box{Unit{}}}, Vertex.Box{Unit{}}, Vertex.Box{Unit{}}, {==}, {==}, {==}, {==}},
      Image.Traversal{Vertex.Box{Vertex.Box{Unit{}}}, Vertex.Box{Unit{}}, Vertex.Box{Unit{}}, {==}, {==}, {==}, {==}}))))

# ============================================================================
# 3. Signed arithmetic and Appendix 6 version comparison (Slots 5-8)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
def signed_arithmetic_negative() ->
    Denotation.DenotesInt(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), signed_sub_expr(), Some{Z.Negative{6n}}):
  Denotation.denote_arithmetic_some(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(), Expr.SubtractOp{},
    Expr.integer_expr(Fragment.support(), [], Z.Negative{2n}),
    Expr.integer_expr(Fragment.support(), [], Z.Nonnegative{4n}),
    Z.Negative{2n}, Z.Nonnegative{4n},
    Denotation.denote_integer_intro(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), Z.Negative{2n}),
    Denotation.denote_integer_intro(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), Z.Nonnegative{4n}))

# [proof->req~clafer-constraint-semantic-laws~1]
def version_greater_holds() ->
    Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), Fragment.comparison()):
  Defined.version_comparison_some_bwd(IntFixture.U(), IntFixture.integers(), m23(),
    IntFixture.display_obj(), True{}, IntFixture.greater_true())

# [proof->req~clafer-constraint-semantic-laws~1]
def version_equal_holds() ->
    Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m22(),
      [], env_display(), Fragment.comparison()):
  Defined.version_comparison_some_bwd(IntFixture.U(), IntFixture.integers(), m22(),
    IntFixture.display_obj(), True{}, IntFixture.equal_true())

# [proof->req~clafer-constraint-semantic-laws~1]
def version_lower_false() ->
    Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m32(),
      [], env_display(), Fragment.comparison(), Some{False{}}):
  Defined.version_comparison_some_bwd(IntFixture.U(), IntFixture.integers(), m32(),
    IntFixture.display_obj(), False{}, IntFixture.lower_false())

# ============================================================================
# 4. Empty collections, strict undefinedness, infinite extent, shadowing (Slots 9-14)
# ============================================================================

def EmptyCardNoLone() -> Type:
  Denotation.DenotesInt(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(),
    Expr.cardinality_expr(Fragment.support(), [], Scope.Objects{Fragment.v_comp()}, empty_comp_expr([])),
    Some{Z.Nonnegative{0n}}) &
  (Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(),
     Expr.no_expr(Fragment.support(), [], Scope.Objects{Fragment.v_comp()}, empty_comp_expr([]))) &
   Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(),
     Expr.lone_expr(Fragment.support(), [], Scope.Objects{Fragment.v_comp()}, empty_comp_expr([]))))

# [proof->req~clafer-constraint-denotation~1]
def empty_cardinality_and_no_lone() -> EmptyCardNoLone():
  (EmptyLaws.cardinality_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(), Scope.Objects{Fragment.v_comp()}),
   (EmptyLaws.no_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), Scope.Objects{Fragment.v_comp()}),
    EmptyLaws.lone_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), Scope.Objects{Fragment.v_comp()})))

def EmptySomeOneFalse() -> Type:
  Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(),
    Expr.some_expr(Fragment.support(), [], Scope.Objects{Fragment.v_comp()}, empty_comp_expr([])),
    Some{False{}}) &
  Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(),
    Expr.one_expr(Fragment.support(), [], Scope.Objects{Fragment.v_comp()}, empty_comp_expr([])),
    Some{False{}})

# [proof->req~clafer-constraint-denotation~1]
def empty_some_one_false() -> EmptySomeOneFalse():
  (EmptyLaws.some_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(), Scope.Objects{Fragment.v_comp()}),
   EmptyLaws.one_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(), Scope.Objects{Fragment.v_comp()}))

# [proof->req~clafer-constraint-semantic-laws~1]
def all_empty_vacuous_holds() ->
    Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), all_empty_undef_expr()):
  EmptyLaws.all_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(), outer_binder(), {==}, undef_less_expr([outer_binder()]))

def undef_less_none(+ctx: List<&2, Scope.Local<Fragment.support()>>,
    +env: Env.Environment<IntFixture.U(), Fragment.support(), ctx>) ->
    Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      ctx, env, undef_less_expr(ctx), None{}):
  Denotation.denotes_less_none_left(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    ctx, env,
    Expr.integer_of_expr(Fragment.support(), ctx, Fragment.v_int(), {==}, empty_int_expr(ctx)),
    Expr.integer_expr(Fragment.support(), ctx, Z.Nonnegative{0n}),
    EmptyLaws.integer_of_empty(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      ctx, env, Fragment.v_int(), {==}, IntFixture.encode_live()))

def UndefinedStrictPropagates() -> Type:
  Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(), undef_less_expr([]), None{}) &
  Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(), all_comp_undef_expr(), None{})

# [proof->req~clafer-constraint-semantic-laws~1]
def undefined_strict_propagates() -> UndefinedStrictPropagates():
  (undef_less_none([], env_display()),
   Denotation.denote_all_intro(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
     [], env_display(), outer_binder(), {==}, comp_expr([]), undef_less_expr([outer_binder()]),
     None{},
     Denotation.universal_undefined(IntFixture.U(),
       u => Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
         Fragment.v_comp(), comp_expr([]), u),
       x => ob => Denotation.DenotesBool(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
         [outer_binder()], Env.push(IntFixture.U(), Fragment.support(), [], outer_binder(), x, env_display()),
         undef_less_expr([outer_binder()]), ob),
       IntFixture.ecu_obj(),
       (Vertex.Box{False{}}, {==}),
       undef_less_none([outer_binder()],
         Env.push(IntFixture.U(), Fragment.support(), [], outer_binder(), IntFixture.ecu_obj(), env_display())))))

# [proof->req~clafer-constraint-denotation~1]
def infinite_extent_card_none() ->
    Denotation.DenotesInt(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), card_int_extent_expr(), None{}):
  Denotation.denote_cardinality_intro(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
    [], env_display(), Scope.Objects{Fragment.v_int()},
    Expr.extent_expr(Fragment.support(), [], Fragment.v_int()),
    None{},
    Collection.finite_card_infinite(IntFixture.U(),
      u => Denotation.eval_obj(IntFixture.U(), Fragment.support(), m23(), [], env_display(),
        Fragment.v_int(), Expr.extent_expr(Fragment.support(), [], Fragment.v_int()), u),
      Collection.realization_vertex_not_finite(IntFixture.U(), IntFixture.integers(), IntFixture.integers_valid())))

# [proof->req~clafer-constraint-environments~1]
def nested_shadowing_holds() ->
    Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(), m23(),
      [], env_display(), nested_shadowing_expr()):
  x => hx => y => hy =>
    Collection.same_obj_singleton_eq(IntFixture.U(), y, x,
      Equal.sym(IntFixture.U(), x, y, hy))

# ============================================================================
# 5. Parametric Q3 candidate invariant: typed subset of comp & cardinality 1 (Slot 15)
# ============================================================================

def CandidateMember(x: IntFixture.U()) -> Type:
  {Candidate.selected_member(x) == True{} : Bool}

def comp_member_to_contains(+x: IntFixture.U(),
    h: {Candidate.is_in_comp(x) == True{} : Bool}) ->
    Vertex.Contains(IntFixture.U(), Binding.obj_at(Fragment.support(), IntFixture.U(), m23(), Fragment.v_comp()), x):
  match x:
    case Inl{i}:
      match i:
        case Index.ZeroIndex{}: (Vertex.Box{False{}}, {==})
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: (Vertex.Box{True{}}, {==})
            case Index.NextIndex{k}:
              Index.absurd(
                Vertex.Contains(IntFixture.U(),
                  Binding.obj_at(Fragment.support(), IntFixture.U(), m23(), Fragment.v_comp()),
                  Inl{Index.NextIndex{Index.NextIndex{k}}}),
                Logic.false_true(h))
    case Inr{n}:
      Index.absurd(
        Vertex.Contains(IntFixture.U(),
          Binding.obj_at(Fragment.support(), IntFixture.U(), m23(), Fragment.v_comp()),
          Inr{n}),
        Logic.false_true(h))

def cand_of_singleton(+x: IntFixture.U(),
    eq: Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem(), x)) ->
    CandidateMember(x):
  %eq : {Candidate.selected_member(_) == True{} : Bool}
  Candidate.selected_witness_in()

def cand_to_singleton(+x: IntFixture.U(), h: CandidateMember(x)) ->
    Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem(), x):
  Equal.sym(IntFixture.U(), x, Candidate.selected_witness_elem(),
    Candidate.selected_witness_unique(x, h))

def vec_all_cand_of_singleton(+k: Nat, +xs: Finite.Vec(IntFixture.U(), k),
    all: Collection.VecAll(IntFixture.U(),
           Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem()), k, xs)) ->
    Collection.VecAll(IntFixture.U(), CandidateMember, k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (hd, tl):
              (cand_of_singleton(x, hd), vec_all_cand_of_singleton(p, xt, tl))

def vec_all_cand_to_singleton(+k: Nat, +xs: Finite.Vec(IntFixture.U(), k),
    all: Collection.VecAll(IntFixture.U(), CandidateMember, k, xs)) ->
    Collection.VecAll(IntFixture.U(),
      Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem()), k, xs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          match all:
            case (hd, tl):
              (cand_to_singleton(x, hd), vec_all_cand_to_singleton(p, xt, tl))

def cand_batch_same() ->
    Collection.BatchSame(IntFixture.U(),
      Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem()),
      CandidateMember):
  (k => xs => all => vec_all_cand_of_singleton(k, xs, all),
   k => xs => all => vec_all_cand_to_singleton(k, xs, all))

def CandidateTypedAndCardOne() -> Type:
  CollectionMeaning.CollectionTyped(IntFixture.U(), Fragment.support(), m23(),
    Scope.Objects{Fragment.v_comp()}, CandidateMember) &
  Collection.HasCard(IntFixture.U(), CandidateMember, 1n)

# Holds identically for both `Candidate.use_ordinary_intersection() = True{}` and `False{}`.
# [proof->req~clafer-constraint-semantic-laws~1]
def candidate_typed_and_card_one() -> CandidateTypedAndCardOne():
  (x => hx => comp_member_to_contains(x, Candidate.selected_in_comp(x, hx)),
   Collection.has_card_congr(IntFixture.U(),
     Collection.SingletonObj(IntFixture.U(), Candidate.selected_witness_elem()),
     CandidateMember, 1n,
     cand_batch_same(),
     Collection.has_card_one_of_singleton(IntFixture.U(), Candidate.selected_witness_elem())))
