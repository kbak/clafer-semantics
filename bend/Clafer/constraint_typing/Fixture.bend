import Base
import ./Scope.bend as Scope
import ./Expr.bend as Expr
import ./Path.bend as Path
import ./Constraint.bend as Constraint
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../constraint_support/Support.bend as Support
import ../constraint_support/Fixture.bend as SupportFixture
import ../constraint_support/Source.bend as SupportSource
import ../syntax/Context.bend as Context
import ../syntax/Resolution.bend as SyntaxResolution
import ../validity/Occurrence.bend as Occurrence
import ../validity/Positive.bend as ValidityPositive
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

def is_binder_10(id: Context.BinderId) -> Bool:
  Nat.is_eq(Context.binder_value(id),10n)

def b10_ne_b11(same: {Context.BinderId{10n} == Context.BinderId{11n} : Context.BinderId}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Context.BinderId,Bool,is_binder_10,Context.BinderId{10n},Context.BinderId{11n},same)))

# [proof->req~clafer-core-typing~1]
def shadowed_name_keeps_ids() ->
    (Name.Same(Scope.local_name(Source.support(),Source.binder_b()),
       Scope.local_name(Source.support(),Source.binder_inner())) &
     ({Scope.local_id(Source.support(),Source.binder_b()) ==
       Scope.local_id(Source.support(),Source.binder_inner()) : Context.BinderId} -> Empty)):
  ({==},b10_ne_b11)

# [proof->req~clafer-core-typing~1]
def outer_variable_position() ->
    {Scope.var_index(Source.support(),Source.nested_ctx(),Source.v3(),Source.outer_var()) == 1n : Nat}:
  {==}

def extract_lookup_binder(-idx: Nat,
    lk: Scope.VarLookup<Source.support(),Source.nested_ctx(),Source.v3(),idx>) ->
    Scope.Local<Source.support()>:
  match lk:
    case Scope.VarLookup{found,at_eq,elem_eq}: found

def lookup_binder(+v: Scope.Var<Source.support(),Source.nested_ctx(),Source.v3()>) ->
    Scope.Local<Source.support()>:
  extract_lookup_binder(Scope.var_index(Source.support(),Source.nested_ctx(),Source.v3(),v),
    Scope.var_lookup(Source.support(),Source.nested_ctx(),Source.v3(),v))

# [proof->req~clafer-core-typing~1]
def outer_lookup_recovers_b() ->
    {lookup_binder(Source.outer_var()) == Source.binder_b() : Scope.Local<Source.support()>}:
  {==}

# [proof->req~clafer-core-typing~1]
def path_len_exact() ->
    {Path.path_len(Source.support(),Source.v1(),Source.v3(),Source.sample_path()) == 3n : Nat}:
  {==}

def scope_known() ->
    (Occurrence.Known(Source.ast(),Context.DeclId{2n}) &
    (Occurrence.Known(Source.ast(),Context.DeclId{2n}) &
    (Occurrence.Known(Source.ast(),Context.DeclId{6n}) &
    (Occurrence.Known(Source.ast(),Context.DeclId{7n}) &
    (Occurrence.Known(Source.ast(),Context.DeclId{0n}) & Unit))))):
  ((SupportSource.ast_pos2(),{==}),
  ((SupportSource.ast_pos2(),{==}),
  ((SupportSource.ast_pos8(),{==}),
  ((SupportSource.ast_pos5(),{==}),
  ((SupportSource.ast_pos0(),{==}),Unit{})))))

# [proof->req~clafer-constraint-boundary~1]
def boundary_resolved() ->
    SyntaxResolution.Resolved(value => Occurrence.Known(Source.ast(),value),Source.boundary()):
  ((SupportSource.ast_pos5(),{==}),(scope_known(),(Unit{},Unit{})))

def empty_member_refuted(m: Empty) -> Empty:
  Index.absurd(Empty,m)

# [proof->req~clafer-constraint-boundary~1]
def external_boundary_resolved() ->
    SyntaxResolution.Resolved(value => Occurrence.Known(Source.ast(),value),Source.external_boundary()):
  ((SupportSource.ast_pos5(),{==}),
   (scope_known(),
    ((empty_member_refuted,Unit{}),
     (((SupportSource.ast_pos2(),{==}),((SupportSource.ast_pos2(),{==}),Unit{})),Unit{}))))

# [proof->req~clafer-core-support~1]
def constraint_input_valid() ->
    Constraint.Input<Source.ast(),Source.constraint(),Source.boundary()>:
  Constraint.Input{
    ValidityPositive.sample_valid(),
    SupportFixture.support_resolved(),
    boundary_resolved(),
    SupportFixture.boundary_valid(),
    {==},
    Constraint.domains_nil(Source.support())}

# [proof->req~clafer-core-support~1]
def resolved_constraint() -> Constraint.ResolvedConstraint<Source.ast()>:
  Constraint.ResolvedConstraint{Source.boundary(),Source.constraint(),constraint_input_valid()}

# [proof->req~clafer-core-support~1]
def external_input_valid() ->
    Constraint.Input<Source.ast(),Source.external_constraint(),Source.external_boundary()>:
  Constraint.Input{
    ValidityPositive.sample_valid(),
    SupportFixture.support_resolved(),
    external_boundary_resolved(),
    SupportFixture.external_boundary_valid(),
    {==},
    Constraint.domains_cons(Source.support(),Source.binder_b(),[],
      Constraint.domains_nil(Source.support()),{==},Source.navigation([]))}

def one_constraint(u: Unit) -> Constraint.Constraint:
  Source.constraint()

def id_binding() ->
    Graph.Code<Support.Vertex(Source.support()),Support.Edge(Source.support()),
      Support.Vertex(Source.support()),Support.Edge(Source.support())>:
  Graph.identity(Support.Vertex(Source.support()),Support.Edge(Source.support()))

def sample_formula() ->
    Formula.Code<Unit,
      k => Constraint.SigVertices(Unit,one_constraint,k),
      k => Constraint.SigEdges(Unit,one_constraint,k),
      Support.Vertex(Source.support()),Support.Edge(Source.support())>:
  Constraint.formula(Unit,one_constraint,
    Support.Vertex(Source.support()),Support.Edge(Source.support()),
    Unit{},id_binding())

# [proof->req~clafer-core-binding~1]
def full_graph_binding() ->
    {Formula.binding(Unit,
      k => Constraint.SigVertices(Unit,one_constraint,k),
      k => Constraint.SigEdges(Unit,one_constraint,k),
      Support.Vertex(Source.support()),Support.Edge(Source.support()),
      sample_formula()) == id_binding() :
      Graph.Code<Support.Vertex(Source.support()),Support.Edge(Source.support()),
        Support.Vertex(Source.support()),Support.Edge(Source.support())>}:
  {==}

# [proof->req~clafer-core-binding~1]
def sample_formula_valid() ->
    Formula.Valid(Unit,
      k => Constraint.SigVertices(Unit,one_constraint,k),
      k => Constraint.SigEdges(Unit,one_constraint,k),
      k => Constraint.sig_arity(Unit,one_constraint,k),
      Support.Vertex(Source.support()),Support.Edge(Source.support()),
      Support.shape(Source.support()),sample_formula()):
  Constraint.formula_valid(Unit,one_constraint,
    Support.Vertex(Source.support()),Support.Edge(Source.support()),
    Support.shape(Source.support()),Unit{},id_binding(),
    Graph.valid_identity(Support.Vertex(Source.support()),Support.Edge(Source.support()),
      Support.shape(Source.support())))

# Negative typing and scoping boundary witnesses.
# [proof->req~clafer-core-typing~1]
def closed_var_rejected(+v: Scope.Var<Source.support(),[],Source.v3()>) -> Empty:
  Scope.var_closed(Source.support(),Source.v3(),v)

# [proof->req~clafer-core-typing~1]
def duplicate_binder_id_rejected(bad: {Scope.fresh_in(Source.support(),Context.BinderId{10n},[Source.binder_b()]) == True{} : Bool}) -> Empty:
  Logic.false_true(bad)

# [proof->req~clafer-integer-extraction~1]
def non_primitive_integer_of_rejected(bad: {Support.is_integer(Source.support(),Source.v1()) == True{} : Bool}) -> Empty:
  Logic.false_true(bad)

# [proof->req~clafer-core-typing~1]
def mismatched_path_step_rejected(bad: {Support.map_source(Source.support(),Source.e0()) == Source.v1() : Index.At(5n)}) -> Empty:
  Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),1n),Source.v0(),Source.v1(),bad))

def first_key_is_10(ks: List<&2,Support.PairD<Context.BinderId,String>>) -> Bool:
  match ks:
    case []: False{}
    case Support.PairD{id,nm} <> rest: is_binder_10(id)

# [proof->req~clafer-core-typing~1]
def wrong_locals_order_rejected(
    bad: {Constraint.local_keys(Source.support(),
            Constraint.reverse_locals(Source.support(),[Source.binder_b(),Source.binder_inner()])) ==
          Constraint.binder_keys(Context.constraint_binders(Source.two_binder_boundary())) :
          List<&2,Support.PairD<Context.BinderId,String>>}) -> Empty:
  Logic.false_true(Equal.cong(List<&2,Support.PairD<Context.BinderId,String>>,Bool,first_key_is_10,
    Constraint.local_keys(Source.support(),
      Constraint.reverse_locals(Source.support(),[Source.binder_b(),Source.binder_inner()])),
    Constraint.binder_keys(Context.constraint_binders(Source.two_binder_boundary())),
    bad))

# Candidate agreement at True{}, well-typed input admission for both True{} and False{},
# and rejection of the shadowed inner-binder capture at False{}.
# [proof->req~clafer-core-typing~1]
def original_exact() -> {Candidate.constraint_at(True{}) == Source.nested_constraint() : Constraint.Constraint}:
  {==}

# [proof->req~clafer-core-support~1]
def candidate_input_valid(+keep: Bool) ->
    Constraint.Input<Source.ast(),Candidate.constraint_at(keep),Source.boundary()>:
  Constraint.Input{
    ValidityPositive.sample_valid(),
    SupportFixture.support_resolved(),
    boundary_resolved(),
    SupportFixture.boundary_valid(),
    {==},
    Constraint.domains_nil(Source.support())}

# [proof->req~clafer-core-typing~1]
def mutated_capture_rejected(
    bad: {Scope.local_id(Source.support(),lookup_binder(Candidate.rhs_var_at(False{}))) ==
          Context.BinderId{10n} : Context.BinderId}) -> Empty:
  b10_ne_b11(Equal.sym(Context.BinderId,Context.BinderId{11n},Context.BinderId{10n},bad))
