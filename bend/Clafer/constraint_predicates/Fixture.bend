import Base
import ./Invariance.bend as Invariance
import ./Renaming.bend as Renaming
import ./Support.bend as SupportCongr
import ./Predicate.bend as Predicate
import ./Repeated.bend as Repeated
import ./Candidate.bend as Candidate
import ../constraint_denotation/Collection.bend as Collection
import ../constraint_denotation/Defined.bend as Defined
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_denotation/Fixture.bend as DenotFixture
import ../constraint_denotation/Footprint.bend as Footprint
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Compare.bend as Compare
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Constraint.bend as Constraint
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Context.bend as Context
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw

# Concrete constraint invariance, renaming, support-footprint, repeated-map,
# predicate meaning, and external-domain witnesses over the Appendix 6 model
# (`IntFixture.model_code`), mirroring `Clafer/BendConstraintPredicatesExamples.lean`
# for #387 (SoSyM §6.2.2, Appendix 4 D.2-D.4, Appendix 2 B.1 & B.5).

# ============================================================================
# 1. Shared coherence and context-singleton helpers on `IntFixture.model_code`
# ============================================================================

def edge_of_owner_kind(owner: Context.DeclId, kind: Support.MapKind) -> Index.At(6n):
  match owner:
    case Context.DeclId{k}:
      match k:
        case 5n: Fragment.e_display_inc()
        case 4n: Fragment.e_ecu_inc()
        case 3n:
          match kind:
            case Support.HeadKind{}: Fragment.e_version_head()
            case Support.DereferenceKind{}: Fragment.e_version_dref()
            case _: Fragment.e_display_inc()
        case 6n:
          match kind:
            case Support.HeadKind{}: Fragment.e_server_head()
            case Support.DereferenceKind{}: Fragment.e_server_dref()
            case _: Fragment.e_display_inc()
        case _: Fragment.e_display_inc()

def inv_edge_owner_kind(+i: Index.At(6n)) ->
    {edge_of_owner_kind(Support.map_owner(Fragment.support(), i),
       Support.map_kind(Fragment.support(), i)) == i : Index.At(6n)}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(
        {edge_of_owner_kind(Support.map_owner(Fragment.support(), i),
           Support.map_kind(Fragment.support(), i)) == i : Index.At(6n)}, emp)

def edge_eq_of_owner_kind(+i: Index.At(6n), +j: Index.At(6n),
    ho: {Support.map_owner(Fragment.support(), i) == Support.map_owner(Fragment.support(), j) : Context.DeclId},
    hk: {Support.map_kind(Fragment.support(), i) == Support.map_kind(Fragment.support(), j) : Support.MapKind}) ->
    {i == j : Index.At(6n)}:
  +oi: Context.DeclId = Support.map_owner(Fragment.support(), i)
  +oj: Context.DeclId = Support.map_owner(Fragment.support(), j)
  +ki: Support.MapKind = Support.map_kind(Fragment.support(), i)
  +kj: Support.MapKind = Support.map_kind(Fragment.support(), j)
  Equal.trans(Index.At(6n), i, edge_of_owner_kind(oi, ki), j,
    Equal.sym(Index.At(6n), edge_of_owner_kind(oi, ki), i, inv_edge_owner_kind(i)),
    Equal.trans(Index.At(6n), edge_of_owner_kind(oi, ki), edge_of_owner_kind(oj, ki), j,
      Equal.cong(Context.DeclId, Index.At(6n), o => edge_of_owner_kind(o, ki), oi, oj, ho),
      Equal.trans(Index.At(6n), edge_of_owner_kind(oj, ki), edge_of_owner_kind(oj, kj), j,
        Equal.cong(Support.MapKind, Index.At(6n), k => edge_of_owner_kind(oj, k), ki, kj, hk),
        inv_edge_owner_kind(j))))

# [proof->req~clafer-constraint-environments~1]
def model_coherent(+e: Z.Integer, +d: Z.Integer) ->
    Invariance.Coherent(Fragment.support(), IntFixture.U(), IntFixture.model_code(e, d)):
  i => j => ho => hk =>
    Invariance.link_equiv_of_arrow_eq(
      IntFixture.U(),
      Binding.arrow_at(Fragment.support(), IntFixture.U(), IntFixture.model_code(e, d), i),
      Binding.arrow_at(Fragment.support(), IntFixture.U(), IntFixture.model_code(e, d), j),
      Equal.cong(Index.At(6n), Arrow.Code<IntFixture.U()>,
        k => Binding.arrow_at(Fragment.support(), IntFixture.U(), IntFixture.model_code(e, d), k),
        i, j, edge_eq_of_owner_kind(i, j, ho, hk)))

def contains_display_eq(+x: IntFixture.U(),
    hx: Vertex.Contains(IntFixture.U(), IntFixture.obj_display(), x)) ->
    {IntFixture.display_obj() == x : IntFixture.U()}:
  match hx:
    case (w, eq): eq

def holds_at_display_of_eq(+m: Binding.ModelCode<Fragment.support(), IntFixture.U()>,
    +e: Expr.Expr<Fragment.support(), [], Scope.BooleanTy{}>,
    +x: IntFixture.U(),
    eq: {IntFixture.display_obj() == x : IntFixture.U()},
    h: Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(),
         m, [], DenotFixture.env_display(), e)) ->
    Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(),
      m, [], Env.closed(IntFixture.U(), Fragment.support(), x), e):
  %eq : Denotation.Holds(IntFixture.U(), Fragment.support(), IntFixture.integers(),
          m, [], Env.closed(IntFixture.U(), Fragment.support(), _), e)
  h

# ============================================================================
# 2. Repeated Support Occurrences (Slots 1-2)
# ============================================================================

def env_dup_display() ->
    Env.Environment<IntFixture.U(), Repeated.duplicated_support(), []>:
  Env.closed(IntFixture.U(), Repeated.duplicated_support(), IntFixture.display_obj())

def RepeatedDistinctSameId() -> Type:
  ({Repeated.edge0() == Repeated.edge1() : Support.Edge(Repeated.duplicated_support())} -> Empty) &
  {Support.map_ref(Repeated.duplicated_support(), Repeated.edge0()) ==
   Support.map_ref(Repeated.duplicated_support(), Repeated.edge1()) : Support.MapRef<6n>}

# [proof->req~clafer-constraint-environments~1]
def repeated_distinct_and_same_id() -> RepeatedDistinctSameId():
  Repeated.repeated_distinct_and_same_id()

def RepeatedSameLinksAndMeaning() -> Type:
  (Invariance.LinkEquivalence<
     IntFixture.U(),
     Binding.arrow_at(Repeated.duplicated_support(), IntFixture.U(),
       Repeated.duplicated_model_code(), Repeated.edge0()),
     Binding.arrow_at(Repeated.duplicated_support(), IntFixture.U(),
       Repeated.duplicated_model_code(), Repeated.edge1())> &
   Denotation.CollSame(
     IntFixture.U(),
     Repeated.duplicated_support(),
     Scope.Relation{Fragment.v_display(), Fragment.v_server()},
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(),
       [], env_dup_display(),
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(Repeated.duplicated_support(), [], Repeated.edge0()), elem),
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(),
       [], env_dup_display(),
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(Repeated.duplicated_support(), [], Repeated.edge1()), elem))) &
  Denotation.CollSame(
    IntFixture.U(),
    Repeated.duplicated_support(),
    Scope.Relation{Fragment.v_display(), Fragment.v_server()},
    elem => Denotation.eval_coll(
      IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(),
      [], env_dup_display(),
      Scope.Relation{Fragment.v_display(), Fragment.v_server()},
      Expr.set_op_expr(
        Repeated.duplicated_support(), [], Expr.UnionOp{},
        Scope.Relation{Fragment.v_display(), Fragment.v_server()},
        Expr.map_expr(Repeated.duplicated_support(), [], Repeated.edge0()),
        Expr.map_expr(Repeated.duplicated_support(), [], Repeated.edge1())),
      elem),
    elem => Denotation.eval_coll(
      IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(),
      [], env_dup_display(),
      Scope.Relation{Fragment.v_display(), Fragment.v_server()},
      Expr.map_expr(Repeated.duplicated_support(), [], Repeated.edge0()), elem))

# [proof->req~clafer-appendix-f-expressions~1]
# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_same_links_and_meaning() -> RepeatedSameLinksAndMeaning():
  (Repeated.repeated_same_links_and_meaning([], env_dup_display()),
   Repeated.repeated_union([], env_dup_display()))

# ============================================================================
# 3. Lexical Alpha-Renaming on Nested Shadowing (Slot 3)
# ============================================================================

def shadowing_renamer() -> Renaming.Renamer:
  Renaming.RenameConst{Name.Name{"renamed_x", {==}}}

def RenamingPreservesShadowing() -> Type:
  Denotation.Holds(
    IntFixture.U(),
    Fragment.support(),
    IntFixture.integers(),
    DenotFixture.m23(),
    Renaming.ctx_rename(Fragment.support(), shadowing_renamer(), []),
    Renaming.env_rename(IntFixture.U(), Fragment.support(), shadowing_renamer(), [],
      DenotFixture.env_display()),
    Renaming.expr_rename(Fragment.support(), shadowing_renamer(), [], Scope.BooleanTy{},
      DenotFixture.nested_shadowing_expr()))

# [proof->req~clafer-constraint-semantic-laws~1]
def renaming_preserves_nested_shadowing() -> RenamingPreservesShadowing():
  Renaming.denote_rename_of(
    IntFixture.U(),
    Fragment.support(),
    shadowing_renamer(),
    IntFixture.integers(),
    DenotFixture.m23(),
    [],
    DenotFixture.env_display(),
    Scope.BooleanTy{},
    DenotFixture.nested_shadowing_expr(),
    Some{True{}},
    DenotFixture.nested_shadowing_holds())

# ============================================================================
# 4. Support-Footprint Congruence on `display_version` (Slot 4)
# ============================================================================

def empty_emb(e: Empty) -> IntFixture.U():
  match e:

def obj_empty() -> Vertex.Code<IntFixture.U()>:
  Vertex.Code{Empty, Fn.Code{empty_emb}}

def empty_to_display(e: Empty) -> Vertex.Carrier(IntFixture.U(), IntFixture.obj_display()):
  match e:

def empty_to_empty(e: Empty) -> Vertex.Carrier(IntFixture.U(), obj_empty()):
  match e:

def empty_to_ecu(e: Empty) -> Vertex.Carrier(IntFixture.U(), IntFixture.obj_ecu()):
  match e:

def empty_server_head_edge() -> Packet.Edge<IntFixture.U(), IntFixture.obj_display(), obj_empty()>:
  Packet.Edge{
    Empty, Empty,
    Raw.Code{Fn.Code{empty_to_display}, Fn.Code{empty_to_empty}},
    Fn.identity(Empty)}

def empty_server_dref_edge() -> Packet.Edge<IntFixture.U(), obj_empty(), IntFixture.obj_ecu()>:
  Packet.Edge{
    Empty, Empty,
    Raw.Code{Fn.Code{empty_to_empty}, Fn.Code{empty_to_ecu}},
    Fn.identity(Empty)}

def alt_model_objects() -> Finite.Vec(Vertex.Code<IntFixture.U()>, 6n):
  Finite.Cell{IntFixture.obj_display(),
  Finite.Cell{IntFixture.obj_ecu(),
  Finite.Cell{IntFixture.obj_comp(),
  Finite.Cell{IntFixture.obj_version(),
  Finite.Cell{obj_empty(),
  Finite.Cell{IntFixture.obj_int(),
  Unit{}}}}}}}

def alt_model_edges() ->
    Support.AllD(
      Support.MapRef<6n>,
      r => Binding.EdgeEntry(IntFixture.U(), 6n, alt_model_objects(), r),
      Support.maps(Fragment.support())):
  Support.PairD{IntFixture.edge_display_inc(),
  Support.PairD{IntFixture.edge_ecu_inc(),
  Support.PairD{IntFixture.edge_version_head(),
  Support.PairD{IntFixture.edge_version_dref(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
  Support.PairD{empty_server_head_edge(),
  Support.PairD{empty_server_dref_edge(),
  Unit{}}}}}}}

def alt_model_code() -> Binding.ModelCode<Fragment.support(), IntFixture.U()>:
  Binding.ModelCode{alt_model_objects(), alt_model_edges()}

def unbox_empty(b: Vertex.Box<Empty>) -> Empty:
  match b:
    case Vertex.Box{e}: e

def lift_at_empty(
    lift: Vertex.LiftAt(IntFixture.U(), IntFixture.obj_server(), obj_empty(), Vertex.Box{Unit{}})) -> Empty:
  match lift:
    case (y, eq): unbox_empty(y)

def alt_server_extent_differs(
    se: Vertex.SameExtent(
          IntFixture.U(),
          Binding.obj_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.v_server()),
          Binding.obj_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.v_server()))) -> Empty:
  match se:
    case (forth, back):
      lift_at_empty(forth(Vertex.Box{Unit{}}))

def traversal_box_empty(-U: Data, -A: Data, -B: Data,
    -q: Raw.Code<A, B, Vertex.Box<Empty>>,
    -fa: Fn.Code<A, U>, -fb: Fn.Code<B, U>, -x: U, -y: U,
    tr: Image.Traversal<U, A, B, Vertex.Box<Empty>, q, fa, fb, x, y>) -> Empty:
  match tr:
    case Image.Traversal{h, a, b, hs, ht, fe, te}:
      unbox_empty(h)

def alt_server_head_differs(
    sr: Collection.SameRelSet(
          IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_server_head())),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_server_head())))) -> Empty:
  match sr:
    case (forth, back):
      traversal_box_empty(
        IntFixture.U(),
        Vertex.Carrier(IntFixture.U(), IntFixture.obj_display()),
        Vertex.Carrier(IntFixture.U(), obj_empty()),
        Arrow.span(IntFixture.U(),
          Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_server_head())),
        Vertex.embedding(IntFixture.U(), IntFixture.obj_display()),
        Vertex.embedding(IntFixture.U(), obj_empty()),
        IntFixture.display_obj(), IntFixture.server_ref_obj(),
        forth(
          IntFixture.display_obj(),
          IntFixture.server_ref_obj(),
          Image.Traversal{
            Vertex.Box{Vertex.Box{Unit{}}}, Vertex.Box{Unit{}}, Vertex.Box{Unit{}},
            {==}, {==}, {==}, {==}}))

def alt_maps_agree_display(+edge: Support.Edge(Fragment.support()),
    he: {Footprint.observes_map(Fragment.support(), [], Scope.IntegerTy{},
           Fragment.display_version(), edge) == True{} : Bool}) ->
    Collection.SameRelSet(
      IntFixture.U(),
      Collection.AmbientRel(IntFixture.U(),
        Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), edge)),
      Collection.AmbientRel(IntFixture.U(),
        Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), edge))):
  match edge:
    case Index.ZeroIndex{}:
      Empty.absurd(
        Collection.SameRelSet(IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Index.ZeroIndex{})),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Index.ZeroIndex{}))),
        Logic.false_true(he))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Empty.absurd(
        Collection.SameRelSet(IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_ecu_inc())),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_ecu_inc()))),
        Logic.false_true(he))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Collection.same_rel_refl(IntFixture.U(),
        Collection.AmbientRel(IntFixture.U(),
          Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_version_head())))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Collection.same_rel_refl(IntFixture.U(),
        Collection.AmbientRel(IntFixture.U(),
          Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_version_dref())))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Empty.absurd(
        Collection.SameRelSet(IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_server_head())),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_server_head()))),
        Logic.false_true(he))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Empty.absurd(
        Collection.SameRelSet(IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_server_dref())),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_server_dref()))),
        Logic.false_true(he))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}}:
      Index.absurd(
        Collection.SameRelSet(IntFixture.U(),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), edge)),
          Collection.AmbientRel(IntFixture.U(),
            Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), edge))),
        emp)

def alt_support_agree_display() ->
    SupportCongr.SupportAgree(
      Fragment.support(), IntFixture.U(), DenotFixture.m23(), alt_model_code(),
      [], Scope.IntegerTy{}, Fragment.display_version()):
  (v => hv =>
     Empty.absurd(
       Vertex.SameExtent(IntFixture.U(),
         Binding.obj_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), v),
         Binding.obj_at(Fragment.support(), IntFixture.U(), alt_model_code(), v)),
       Logic.false_true(hv)),
   alt_maps_agree_display)

def alt_support_copies(+k: Nat) ->
    SupportCongr.Copies(k,
      SupportCongr.SupportAgree(
        Fragment.support(), IntFixture.U(), DenotFixture.m23(), alt_model_code(),
        [], Scope.IntegerTy{}, Fragment.display_version())):
  match k:
    case 0n: Unit{}
    case 1n+p: (alt_support_agree_display(), alt_support_copies(p))

def alt_support_oracle() ->
    SupportCongr.SupportAgreeOracle(
      Fragment.support(), IntFixture.U(), DenotFixture.m23(), alt_model_code(),
      [], Scope.IntegerTy{}, Fragment.display_version()):
  k => alt_support_copies(k)

def alt_support_supply() ->
    SupportCongr.SupportAgreeSupply(
      Fragment.support(), IntFixture.U(), DenotFixture.m23(), alt_model_code(),
      [], Scope.IntegerTy{}, Fragment.display_version()):
  (alt_support_oracle(),
   (alt_support_oracle(),
    (alt_support_oracle(),
     (alt_support_oracle(), Unit{}))))

def display_version_m23_three() ->
    Denotation.DenotesInt(
      IntFixture.U(), Fragment.support(), IntFixture.integers(), DenotFixture.m23(),
      [], DenotFixture.env_display(), Fragment.display_version(), Some{Z.Nonnegative{3n}}):
  Defined.iff_bwd(
    Denotation.DenotesInt(
      IntFixture.U(), Fragment.support(), IntFixture.integers(), DenotFixture.m23(),
      [], DenotFixture.env_display(), Fragment.display_version(), Some{Z.Nonnegative{3n}}),
    Navigation.PredResult(
      IntFixture.U(), IntFixture.integers(),
      Navigation.display_version_objects(IntFixture.U(), DenotFixture.m23(), IntFixture.display_obj()),
      Some{Z.Nonnegative{3n}}),
    Defined.display_version_denote(
      IntFixture.U(), IntFixture.integers(), DenotFixture.m23(),
      IntFixture.display_obj(), Some{Z.Nonnegative{3n}}),
    IntFixture.display_extracts(Z.Nonnegative{2n}, Z.Nonnegative{3n}))

def display_version_alt_three() ->
    Denotation.DenotesInt(
      IntFixture.U(), Fragment.support(), IntFixture.integers(), alt_model_code(),
      [], DenotFixture.env_display(), Fragment.display_version(), Some{Z.Nonnegative{3n}}):
  SupportCongr.denote_support_congr_to(
    IntFixture.U(), Fragment.support(),
    IntFixture.integers(), IntFixture.integers(), {==},
    DenotFixture.m23(), alt_model_code(),
    [], DenotFixture.env_display(),
    Scope.IntegerTy{}, Fragment.display_version(), Some{Z.Nonnegative{3n}},
    alt_support_supply(),
    display_version_m23_three())

def SupportCongrIgnoresUnobserved() -> Type:
  (Vertex.SameExtent(
     IntFixture.U(),
     Binding.obj_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.v_server()),
     Binding.obj_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.v_server())) -> Empty) &
  ((Collection.SameRelSet(
      IntFixture.U(),
      Collection.AmbientRel(IntFixture.U(),
        Binding.arrow_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.e_server_head())),
      Collection.AmbientRel(IntFixture.U(),
        Binding.arrow_at(Fragment.support(), IntFixture.U(), alt_model_code(), Fragment.e_server_head()))) -> Empty) &
   (Denotation.DenotesInt(
      IntFixture.U(), Fragment.support(), IntFixture.integers(), alt_model_code(),
      [], DenotFixture.env_display(), Fragment.display_version(), Some{Z.Nonnegative{3n}}) &
    Denotation.DenotesInt(
      IntFixture.U(), Fragment.support(), IntFixture.integers(), DenotFixture.m23(),
      [], DenotFixture.env_display(), Fragment.display_version(), Some{Z.Nonnegative{3n}})))

# [proof->req~clafer-constraint-semantic-laws~1]
def support_congr_ignores_unobserved_extent() -> SupportCongrIgnoresUnobserved():
  (alt_server_extent_differs,
   (alt_server_head_differs,
    (display_version_alt_three(),
     SupportCongr.denote_support_congr_of(
       IntFixture.U(), Fragment.support(),
       IntFixture.integers(), IntFixture.integers(), {==},
       DenotFixture.m23(), alt_model_code(),
       [], DenotFixture.env_display(),
       Scope.IntegerTy{}, Fragment.display_version(), Some{Z.Nonnegative{3n}},
       alt_support_supply(),
       display_version_alt_three()))))

# ============================================================================
# 5. Widening-Path Irrelevance (Slot 5)
# ============================================================================

def widen_direct() -> Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>:
  Fragment.display_widen()

def widen_via_refl() -> Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>:
  Widen.TransWiden{
    Fragment.v_display(),
    Widen.widen_refl(Fragment.support(), Fragment.v_display()),
    Fragment.display_widen()}

def is_trans_widen(w: Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>) -> Bool:
  match w:
    case Widen.SameWiden{same}: False{}
    case Widen.InclusionWiden{edge, is_incl, src_eq, dst_eq}: False{}
    case Widen.TransWiden{mid, left, right}: True{}

def widen_paths_distinct(
    eq: {widen_direct() == widen_via_refl() :
         Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>}) -> Empty:
  Logic.false_true(
    Equal.cong(
      Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>,
      Bool, is_trans_widen, widen_direct(), widen_via_refl(), eq))

def WideningPathIrrelevantAgrees() -> Type:
  ({widen_direct() == widen_via_refl() :
    Widen.Widen<Fragment.support(), Fragment.v_display(), Fragment.v_comp()>} -> Empty) &
  Denotation.CollSame(
    IntFixture.U(), Fragment.support(), Scope.Objects{Fragment.v_comp()},
    elem => Denotation.eval_coll(
      IntFixture.U(), Fragment.support(), DenotFixture.m23(), [], DenotFixture.env_display(),
      Scope.Objects{Fragment.v_comp()},
      Expr.widen_objects_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_comp(),
        widen_direct(), Expr.this_expr(Fragment.support(), [])), elem),
    elem => Denotation.eval_coll(
      IntFixture.U(), Fragment.support(), DenotFixture.m23(), [], DenotFixture.env_display(),
      Scope.Objects{Fragment.v_comp()},
      Expr.widen_objects_expr(Fragment.support(), [], Fragment.v_display(), Fragment.v_comp(),
        widen_via_refl(), Expr.this_expr(Fragment.support(), [])), elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def widening_path_irrelevant_agrees() -> WideningPathIrrelevantAgrees():
  (widen_paths_distinct,
   Invariance.widening_path_irrelevant(
     IntFixture.U(), Fragment.support(), DenotFixture.m23(), [], DenotFixture.env_display(),
     Fragment.v_display(), Fragment.v_comp(),
     widen_direct(), widen_via_refl(),
     Expr.this_expr(Fragment.support(), [])))

# ============================================================================
# 6. Derived Closed-Version Predicate Meaning (Slots 6-8)
# ============================================================================

def version_holds_m23() ->
    Predicate.ConstraintHolds(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m23()):
  Predicate.closed_constraint_of(
    IntFixture.U(), Fragment.support(), Fragment.comparison(),
    IntFixture.integers(), DenotFixture.m23(),
    x => hx =>
      holds_at_display_of_eq(
        DenotFixture.m23(), Fragment.comparison(), x,
        contains_display_eq(x, hx),
        DenotFixture.version_greater_holds()))

# [proof->req~clafer-constraint-predicates~1]
def closed_version_predicate_greater_holds() ->
    Predicate.ConstraintMeaning(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(),
      Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23())):
  Predicate.constraint_meaning_of(
    IntFixture.U(), Fragment.constraint(),
    Constraint.domains_nil(Fragment.support()),
    IntFixture.integers(), DenotFixture.m23(),
    IntFixture.binding(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
    model_coherent(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
    version_holds_m23())

def version_holds_m22() ->
    Predicate.ConstraintHolds(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m22()):
  Predicate.closed_constraint_of(
    IntFixture.U(), Fragment.support(), Fragment.comparison(),
    IntFixture.integers(), DenotFixture.m22(),
    x => hx =>
      holds_at_display_of_eq(
        DenotFixture.m22(), Fragment.comparison(), x,
        contains_display_eq(x, hx),
        DenotFixture.version_equal_holds()))

# [proof->req~clafer-constraint-predicates~1]
def closed_version_predicate_equal_holds() ->
    Predicate.ConstraintMeaning(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(),
      Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m22())):
  Predicate.constraint_meaning_of(
    IntFixture.U(), Fragment.constraint(),
    Constraint.domains_nil(Fragment.support()),
    IntFixture.integers(), DenotFixture.m22(),
    IntFixture.binding(Z.Nonnegative{2n}, Z.Nonnegative{2n}),
    model_coherent(Z.Nonnegative{2n}, Z.Nonnegative{2n}),
    version_holds_m22())

def version_holds_m32_rejected(
    h: Predicate.ConstraintHolds(
         IntFixture.U(), Fragment.constraint(),
         Constraint.domains_nil(Fragment.support()),
         IntFixture.integers(), DenotFixture.m32())) -> Empty:
  Denotation.maybe_true_false(
    Compare.compare_versions_unique(
      IntFixture.U(), IntFixture.integers(),
      Navigation.display_version_objects(IntFixture.U(), DenotFixture.m32(), IntFixture.display_obj()),
      Navigation.server_version_objects(IntFixture.U(), DenotFixture.m32(), IntFixture.display_obj()),
      IntFixture.integers_valid(), IntFixture.integers_valid(),
      Some{True{}}, Some{False{}},
      Defined.version_comparison_agrees_forward(
        IntFixture.U(), IntFixture.integers(), DenotFixture.m32(),
        IntFixture.display_obj(), Some{True{}},
        h(IntFixture.display_obj(), (Vertex.Box{Unit{}}, {==}))),
      Defined.version_comparison_agrees_forward(
        IntFixture.U(), IntFixture.integers(), DenotFixture.m32(),
        IntFixture.display_obj(), Some{False{}},
        DenotFixture.version_lower_false())))

def ClosedVersionLowerHolds() -> Type:
  Either<&1, &1,
    Predicate.PredicateCert<
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(),
      Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m32())>,
    Predicate.ConstraintHolds(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m32())>

# [proof->req~clafer-constraint-predicates~1]
def closed_version_predicate_lower_rejected(h: ClosedVersionLowerHolds()) -> Empty:
  match h:
    case Inl{cert}:
      version_holds_m32_rejected(
        Predicate.predicate_cert_to(
          IntFixture.U(), Fragment.constraint(),
          Constraint.domains_nil(Fragment.support()),
          IntFixture.integers(), DenotFixture.m32(), cert))
    case Inr{holds}:
      version_holds_m32_rejected(holds)

# ============================================================================
# 7. External-Binder Closure: Empty vs. Live Domain (Slots 9-10)
# ============================================================================

def diff_self_empty(-P: Type, h: P & (P -> Empty)) -> Empty:
  match h:
    case (p, np): np(p)

# [proof->req~clafer-constraint-predicates~1]
def external_empty_domain_predicate_holds() ->
    Predicate.ConstraintHolds(
      IntFixture.U(), Candidate.ext_constraint(),
      Candidate.domains_at(True{}),
      IntFixture.integers(), DenotFixture.m23()):
  x => hx => y => hy =>
    Empty.absurd(
      {Some{False{}} == Some{True{}} : Maybe<&2, Bool>},
      diff_self_empty(
        Vertex.Contains(IntFixture.U(),
          Binding.obj_at(Fragment.support(), IntFixture.U(), DenotFixture.m23(), Fragment.v_comp()),
          y),
        hy))

# [proof->req~clafer-constraint-predicates~1]
def external_live_domain_predicate_rejected(
    h: Predicate.ConstraintHolds(
         IntFixture.U(), Candidate.ext_constraint(),
         Candidate.domains_at(False{}),
         IntFixture.integers(), DenotFixture.m23())) -> Empty:
  Denotation.maybe_false_true(
    h(IntFixture.display_obj(), (Vertex.Box{Unit{}}, {==}),
      IntFixture.display_obj(), (Vertex.Box{True{}}, {==})))

# ============================================================================
# 8. Predicate Respects `Graph.Same` & Coherent Equivalence (Slots 11-12)
# ============================================================================

def transport_version_meaning(
    resp: Diagram.Extensional(
            Unit,
            Constraint.SigVertices(Unit, u => Fragment.constraint()),
            Constraint.SigEdges(Unit, u => Fragment.constraint()),
            Vertex.Code<IntFixture.U()>,
            Arrow.Code<IntFixture.U()>,
            Predicate.predicate_meaning(
              Unit,
              u => Fragment.constraint(),
              u => Constraint.domains_nil(Fragment.support()),
              IntFixture.U(),
              IntFixture.integers())),
    +d: Graph.Code<Support.Vertex(Fragment.support()), Support.Edge(Fragment.support()),
          Vertex.Code<IntFixture.U()>, Arrow.Code<IntFixture.U()>>,
    ev: Predicate.ConstraintMeaning(
          IntFixture.U(), Fragment.constraint(),
          Constraint.domains_nil(Fragment.support()), IntFixture.integers(), d)) ->
    Predicate.ConstraintMeaning(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()), IntFixture.integers(), d):
  resp(
    Unit{}, d, d,
    Graph.refl(
      Support.Vertex(Fragment.support()), Support.Edge(Fragment.support()),
      Vertex.Code<IntFixture.U()>, Arrow.Code<IntFixture.U()>, d),
    ev)

# [proof->req~clafer-constraint-predicates~1]
def predicate_respects_graph_same() ->
    Predicate.ConstraintMeaning(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(),
      Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23())):
  transport_version_meaning(
    Predicate.predicate_respects(
      Unit,
      u => Fragment.constraint(),
      u => Constraint.domains_nil(Fragment.support()),
      IntFixture.U(),
      IntFixture.integers()),
    Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23()),
    closed_version_predicate_greater_holds())

def CoherentSatisfiesIffHolds() -> Type:
  Invariance.Coherent(Fragment.support(), IntFixture.U(), DenotFixture.m23()) &
  Denotation.Iff(
    Predicate.PredicateCert<
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(),
      Binding.to_graph_code(Fragment.support(), IntFixture.U(), DenotFixture.m23())>,
    Predicate.ConstraintHolds(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m23()))

# [proof->req~clafer-constraint-predicates~1]
def coherent_model_satisfies_iff_holds() -> CoherentSatisfiesIffHolds():
  (model_coherent(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
   (cert => Predicate.predicate_cert_to(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m23(), cert),
    holds => Predicate.predicate_cert_of(
      IntFixture.U(), Fragment.constraint(),
      Constraint.domains_nil(Fragment.support()),
      IntFixture.integers(), DenotFixture.m23(),
      IntFixture.binding(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
      model_coherent(Z.Nonnegative{2n}, Z.Nonnegative{3n}),
      holds)))

# ============================================================================
# 9. Single-Site External-Domain Candidate Well-Typedness (Slot 13)
# ============================================================================

# Holds identically for both `Candidate.use_empty_external_domain() = True{}` and `False{}`.
# [proof->req~clafer-constraint-predicates~1]
def candidate_domains_well_typed() ->
    Constraint.Domains<Fragment.support(), Candidate.ext_ctx()>:
  Candidate.selected_domains()
