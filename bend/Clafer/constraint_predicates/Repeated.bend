import Base
import ./Invariance.bend as Invariance
import ../constraint_denotation/Collection.bend as Collection
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.2-D.4 and §6.2.2: distinct support occurrences of the
# same resolved map retain the exact same span link carrier and do not
# duplicate elements of a set-valued expression.
# Mirrors Clafer/Constraints/RepeatedDenotation.lean.

# ============================================================================
# 1. Duplicated support graph (6 classes, 2 occurrences of server-head map)
# ============================================================================

def server_head_ref() -> Support.MapRef<6n>:
  Support.map_ref(Fragment.support(), Fragment.e_server_head())

def duplicated_maps() -> List<&2, Support.MapRef<6n>>:
  [server_head_ref(), server_head_ref()]

# Same 6 classes and display context as Fragment.support(), with two distinct
# support edge occurrences of map 4 (e_server_head: v_display -> v_server,
# owner 6, HeadKind).
def duplicated_support() -> Support.Support:
  Support.Support{Fragment.support_classes(), duplicated_maps(), Fragment.v_display()}

def edge0() -> Support.Edge(duplicated_support()):
  Index.ZeroIndex{}

def edge1() -> Support.Edge(duplicated_support()):
  Index.NextIndex{Index.ZeroIndex{}}

# ============================================================================
# 2. Duplicated model code, IntegerBinding, and coherence witness
# ============================================================================

def original_model_code() -> Binding.ModelCode<Fragment.support(), IntFixture.U()>:
  IntFixture.model_code(Z.Nonnegative{2n}, Z.Nonnegative{3n})

def duplicated_edges() ->
    Support.AllD(
      Support.MapRef<6n>,
      r => Binding.EdgeEntry(
        IntFixture.U(),
        6n,
        Binding.objects(Fragment.support(), IntFixture.U(), original_model_code()),
        r),
      Support.maps(duplicated_support())):
  Support.PairD{
    Binding.edge_at(Fragment.support(), IntFixture.U(), original_model_code(), Fragment.e_server_head()),
    Support.PairD{
      Binding.edge_at(Fragment.support(), IntFixture.U(), original_model_code(), Fragment.e_server_head()),
      Unit{}}}

def duplicated_model_code() -> Binding.ModelCode<duplicated_support(), IntFixture.U()>:
  Binding.ModelCode{
    Binding.objects(Fragment.support(), IntFixture.U(), original_model_code()),
    duplicated_edges()}

def duplicated_arrows_valid() ->
    Binding.ArrowsValid(duplicated_support(), IntFixture.U(), duplicated_model_code()):
  (IntFixture.valid_edge_server_head(),
   (IntFixture.valid_edge_server_head(),
    Unit{}))

def duplicated_inclusions() ->
    Binding.Inclusions(duplicated_support(), IntFixture.U(), duplicated_model_code()):
  (Unit{}, (Unit{}, Unit{}))

# [proof->req~clafer-constraint-environments~1]
def duplicated_model() ->
    Binding.IntegerBinding<duplicated_support(), IntFixture.U(), IntFixture.integers(), duplicated_model_code()>:
  Binding.IntegerBinding{
    IntFixture.integers_valid(),
    (IntFixture.vertices_valid(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
     duplicated_arrows_valid()),
    IntFixture.same_id_proof(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
    duplicated_inclusions(),
    IntFixture.integer_domains_proof(Z.Nonnegative{2n}, Z.Nonnegative{3n})}

def duplicated_arrow_eq(+e: Support.Edge(duplicated_support())) ->
    {Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), e) ==
     Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()) :
     Arrow.Code<IntFixture.U()>}:
  match e:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(
        {Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), e) ==
         Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()) :
         Arrow.Code<IntFixture.U()>},
        emp)

# [proof->req~clafer-constraint-environments~1]
def duplicated_coherent() ->
    Invariance.Coherent(duplicated_support(), IntFixture.U(), duplicated_model_code()):
  e => f => ho => hk =>
    Invariance.link_equiv_of_arrow_eq(
      IntFixture.U(),
      Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), e),
      Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), f),
      Equal.trans(
        Arrow.Code<IntFixture.U()>,
        Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), e),
        Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()),
        Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), f),
        duplicated_arrow_eq(e),
        Equal.sym(
          Arrow.Code<IntFixture.U()>,
          Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), f),
          Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()),
          duplicated_arrow_eq(f))))

# ============================================================================
# 3. Repeated-occurrence theorems (mirroring RepeatedDenotation.lean)
# ============================================================================

def is_edge1(e: Support.Edge(duplicated_support())) -> Bool:
  match e:
    case Index.ZeroIndex{}: False{}
    case Index.NextIndex{j}: True{}

# Edges 0 and 1 are distinct support occurrences of the same server-head map.
def distinct_occurrences(eq: {edge0() == edge1() : Support.Edge(duplicated_support())}) -> Empty:
  Logic.false_true(
    Equal.cong(Support.Edge(duplicated_support()), Bool, is_edge1, edge0(), edge1(), eq))

def same_resolved_identity() ->
    {Support.map_ref(duplicated_support(), edge0()) ==
     Support.map_ref(duplicated_support(), edge1()) : Support.MapRef<6n>}:
  {==}

# [proof->req~clafer-constraint-environments~1]
def repeated_distinct_and_same_id() ->
    (({edge0() == edge1() : Support.Edge(duplicated_support())} -> Empty) &
     {Support.map_ref(duplicated_support(), edge0()) ==
      Support.map_ref(duplicated_support(), edge1()) : Support.MapRef<6n>}):
  (distinct_occurrences, same_resolved_identity())

# [proof->req~clafer-constraint-environments~1]
def same_links() ->
    Invariance.LinkEquivalence<
      IntFixture.U(),
      Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()),
      Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge1())>:
  Invariance.link_equiv_refl(
    IntFixture.U(),
    Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()))

# [proof->req~clafer-appendix-f-expressions~1]
def repeated_meaning(
    +ctx: List<&2, Scope.Local<duplicated_support()>>,
    +env: Env.Environment<IntFixture.U(), duplicated_support(), ctx>) ->
    Denotation.CollSame(
      IntFixture.U(),
      duplicated_support(),
      Scope.Relation{Fragment.v_display(), Fragment.v_server()},
      elem => Denotation.eval_coll(
        IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
        Scope.Relation{Fragment.v_display(), Fragment.v_server()},
        Expr.map_expr(duplicated_support(), ctx, edge0()), elem),
      elem => Denotation.eval_coll(
        IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
        Scope.Relation{Fragment.v_display(), Fragment.v_server()},
        Expr.map_expr(duplicated_support(), ctx, edge1()), elem)):
  (elem => h => h, elem => h => h)

# [proof->req~clafer-appendix-f-expressions~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_same_links_and_meaning(
    +ctx: List<&2, Scope.Local<duplicated_support()>>,
    +env: Env.Environment<IntFixture.U(), duplicated_support(), ctx>) ->
    (Invariance.LinkEquivalence<
       IntFixture.U(),
       Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge0()),
       Binding.arrow_at(duplicated_support(), IntFixture.U(), duplicated_model_code(), edge1())> &
     Denotation.CollSame(
       IntFixture.U(),
       duplicated_support(),
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       elem => Denotation.eval_coll(
         IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
         Scope.Relation{Fragment.v_display(), Fragment.v_server()},
         Expr.map_expr(duplicated_support(), ctx, edge0()), elem),
       elem => Denotation.eval_coll(
         IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
         Scope.Relation{Fragment.v_display(), Fragment.v_server()},
         Expr.map_expr(duplicated_support(), ctx, edge1()), elem))):
  (same_links(), repeated_meaning(ctx, env))

# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_union(
    +ctx: List<&2, Scope.Local<duplicated_support()>>,
    +env: Env.Environment<IntFixture.U(), duplicated_support(), ctx>) ->
    Denotation.CollSame(
      IntFixture.U(),
      duplicated_support(),
      Scope.Relation{Fragment.v_display(), Fragment.v_server()},
      elem => Denotation.eval_coll(
        IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
        Scope.Relation{Fragment.v_display(), Fragment.v_server()},
        Expr.set_op_expr(
          duplicated_support(), ctx, Expr.UnionOp{},
          Scope.Relation{Fragment.v_display(), Fragment.v_server()},
          Expr.map_expr(duplicated_support(), ctx, edge0()),
          Expr.map_expr(duplicated_support(), ctx, edge1())),
        elem),
      elem => Denotation.eval_coll(
        IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
        Scope.Relation{Fragment.v_display(), Fragment.v_server()},
        Expr.map_expr(duplicated_support(), ctx, edge0()), elem)):
  (elem => e => Collection.either_idemp(
     Denotation.eval_coll(
       IntFixture.U(), duplicated_support(), duplicated_model_code(), ctx, env,
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(duplicated_support(), ctx, edge0()), elem),
     e),
   elem => h => Inl{h})
