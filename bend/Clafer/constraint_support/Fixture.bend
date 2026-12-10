import Base
import ./Support.bend as Support
import ./Resolution.bend as Resolution
import ./Widen.bend as Widen
import ./Boundary.bend as Boundary
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# [proof->req~clafer-core-support~1]
def support_shape_valid() ->
    Graph.ShapeValid(Support.Vertex(Source.support()),Support.Edge(Source.support()),Support.shape(Source.support())):
  Support.shape_valid(Source.support())

def classes_resolved() ->
    Support.AllD(Support.ClassNode,n => Resolution.KnownAt<Source.ast(),Support.node_id(n)>,Source.support_classes()):
  Support.PairD{Resolution.KnownAt{Source.ast_pos0(),{==}},
  Support.PairD{Resolution.KnownAt{Source.ast_pos5(),{==}},
  Support.PairD{Resolution.KnownAt{Source.ast_pos8(),{==}},
  Support.PairD{Resolution.KnownAt{Source.ast_pos2(),{==}},
  Support.PairD{Resolution.KnownAt{Source.ast_pos2(),{==}},
  Unit{}}}}}}

def maps_resolved() ->
    Support.AllD(Support.MapRef<5n>,r => Resolution.MapRefResolved<Source.ast(),Source.support(),r>,Support.maps(Source.support())):
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos8(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{Source.ast_pos5(),{==},Support.PairD{{==},{==}}},
  Unit{}}}}}}}}

def integers_resolved() ->
    Support.AllD(Support.ClassNode,n => Resolution.NodeIntegerResolved(Source.ast(),n),Source.support_classes()):
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Unit{}}}}}}

# [proof->req~clafer-core-support~1]
def support_resolved() -> Resolution.Resolved<Source.ast(),Source.support()>:
  Resolution.Resolved{classes_resolved(),maps_resolved(),integers_resolved()}

# [proof->req~clafer-integer-extraction~1]
def int_support_resolved() -> Resolution.Resolved<Source.ast(),Source.int_support()>:
  Resolution.Resolved{
    Support.PairD{Resolution.KnownAt{Source.ast_pos5(),{==}},
    Support.PairD{Resolution.KnownAt{Source.ast_pos1(),{==}},Unit{}}},
    Unit{},
    Support.PairD{Unit{},
    Support.PairD{Resolution.IntOrigin{Source.ast_pos1(),{==},{==}},Unit{}}}}

def inherited_widen() -> Widen.Widen<Source.support(),Source.v1(),Source.v2()>:
  Widen.InclusionWiden{Source.e3(),{==},{==},{==}}

# [proof->req~clafer-core-support~1]
def widening_follows_super() -> Widen.Extends<Source.ast(),Context.DeclId{7n},Context.DeclId{6n}>:
  Widen.widen_resolved(Source.ast(),Source.support(),support_resolved(),Source.v1(),Source.v2(),inherited_widen())

# [proof->req~clafer-core-typing~1]
def duplicate_id_widen() -> Widen.Widen<Source.support(),Source.v3(),Source.v4()>:
  Widen.SameWiden{{==}}

def scope_occurrences() ->
    Support.AllD(Context.DeclId,id => Boundary.VertexFor<Source.support(),id>,Context.constraint_scope(Source.boundary())):
  Support.PairD{Boundary.VertexFor{Source.v3(),{==}},
  Support.PairD{Boundary.VertexFor{Source.v4(),{==}},
  Support.PairD{Boundary.VertexFor{Source.v2(),{==}},
  Support.PairD{Boundary.VertexFor{Source.v1(),{==}},
  Support.PairD{Boundary.VertexFor{Source.v0(),{==}},
  Unit{}}}}}}

# [proof->req~clafer-core-binding~1]
def boundary_valid() -> Boundary.Boundary<Source.support(),Source.boundary()>:
  Boundary.Boundary{{==},scope_occurrences(),Unit{}}

# [proof->req~clafer-core-binding~1]
def external_boundary_valid() -> Boundary.Boundary<Source.support(),Source.external_boundary()>:
  Boundary.Boundary{
    {==},
    scope_occurrences(),
    Support.PairD{
      Support.PairD{Boundary.VertexFor{Source.v3(),{==}},
      Support.PairD{Boundary.VertexFor{Source.v4(),{==}},Unit{}}},
      Unit{}}}

def is_v3(v: Index.At(5n)) -> Bool:
  Nat.is_eq(Index.value(5n,v),3n)

def v3_ne_v4(same: {Source.v3() == Source.v4() : Index.At(5n)}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Index.At(5n),Bool,is_v3,Source.v3(),Source.v4(),same)))

# [proof->req~clafer-core-binding~1]
def repeated_scope_retained() ->
    (({Boundary.occurrence(Source.support(),Source.boundary(),boundary_valid(),Index.ZeroIndex{}) ==
       Boundary.occurrence(Source.support(),Source.boundary(),boundary_valid(),Index.NextIndex{Index.ZeroIndex{}}) : Index.At(5n)} -> Empty) &
     {Support.class_id(Source.support(),Boundary.occurrence(Source.support(),Source.boundary(),boundary_valid(),Index.ZeroIndex{})) ==
      Support.class_id(Source.support(),Boundary.occurrence(Source.support(),Source.boundary(),boundary_valid(),Index.NextIndex{Index.ZeroIndex{}})) : Context.DeclId}):
  (v3_ne_v4,{==})

# [proof->req~clafer-core-binding~1]
def repeated_domain_retained() ->
    (({Boundary.domain(Source.support(),Source.external_boundary(),external_boundary_valid(),Index.ZeroIndex{},Index.ZeroIndex{}) ==
       Boundary.domain(Source.support(),Source.external_boundary(),external_boundary_valid(),Index.ZeroIndex{},Index.NextIndex{Index.ZeroIndex{}}) : Index.At(5n)} -> Empty) &
     {Support.class_id(Source.support(),Boundary.domain(Source.support(),Source.external_boundary(),external_boundary_valid(),Index.ZeroIndex{},Index.ZeroIndex{})) ==
      Support.class_id(Source.support(),Boundary.domain(Source.support(),Source.external_boundary(),external_boundary_valid(),Index.ZeroIndex{},Index.NextIndex{Index.ZeroIndex{}})) : Context.DeclId}):
  (v3_ne_v4,{==})

def is_e1(e: Index.At(7n)) -> Bool:
  Nat.is_eq(Index.value(7n,e),1n)

def e1_ne_e6(same: {Source.e1() == Source.e6() : Index.At(7n)}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Index.At(7n),Bool,is_e1,Source.e1(),Source.e6(),same)))

# [proof->req~clafer-core-support~1]
def repeated_maps_retained() ->
    ({Support.map_ref(Source.support(),Source.e1()) == Support.map_ref(Source.support(),Source.e6()) : Support.MapRef<5n>} &
     ({Source.e1() == Source.e6() : Support.Edge(Source.support())} -> Empty)):
  ({==},e1_ne_e6)

# [proof->req~clafer-core-typing~1]
def non_inclusion_cannot_widen(bad: {Support.map_kind(Source.support(),Source.e1()) == Support.InclusionKind{} : Support.MapKind}) -> Empty:
  Logic.false_true(Equal.cong(Support.MapKind,Bool,Widen.is_incl_kind,Support.DereferenceKind{},Support.InclusionKind{},bad))

# Reject unrelated widening Widen<support, v1, v0> (derived -> root) using
# widen_resolved + extends_preserves on the invariant id == 7 || id == 6.
def in_derived_chain(+id: Context.DeclId) -> Bool:
  Bool.or(Nat.is_eq(Context.decl_value(id),7n),Nat.is_eq(Context.decl_value(id),6n))

def ChainInv(id: Context.DeclId) -> Data:
  {in_derived_chain(id) == True{} : Bool}

def is_decl_7(id: Context.DeclId) -> Bool:
  Nat.is_eq(Context.decl_value(id),7n)

def check_sample_pos_7_or_6(+at: Index.At(9n)) ->
    ({Syntax.id(Traversal.declaration(Lists.get(Traversal.Located,Traversal.ast_entries(Source.ast()),at))) == Context.DeclId{7n} : Context.DeclId} ->
     {Syntax.super(Traversal.declaration(Lists.get(Traversal.Located,Traversal.ast_entries(Source.ast()),at))) == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>}):
  match at:
    case Index.ZeroIndex{}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{0n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.ZeroIndex{}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{1n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{2n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{3n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{4n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      eq => {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{5n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{8n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}:
      eq => Index.absurd({None{} == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>},
        Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{6n},Context.DeclId{7n},eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{empty}}}}}}}}}:
      Index.absurd(({Syntax.id(Traversal.declaration(Lists.get(Traversal.Located,Traversal.ast_entries(Source.ast()),at))) == Context.DeclId{7n} : Context.DeclId} ->
        {Syntax.super(Traversal.declaration(Lists.get(Traversal.Located,Traversal.ast_entries(Source.ast()),at))) == Some{Context.DeclId{6n}} : Maybe<&2,Context.DeclId>}),empty)

def is_some(m: Maybe<&2,Context.DeclId>) -> Bool:
  match m:
    case None{}: False{}
    case Some{v}: True{}

def some_decl_value(m: Maybe<&2,Context.DeclId>) -> Nat:
  match m:
    case None{}: 0n
    case Some{Context.DeclId{n}}: n

def step_at_index(+at: Index.At(9n), +y: Context.DeclId,
    +sup_eq: {Syntax.super(Occurrence.declaration(Source.ast(),at)) == Some{y} : Maybe<&2,Context.DeclId>},
    +inv_at: ChainInv(Occurrence.id(Source.ast(),at))) -> ChainInv(y):
  match at:
    case Index.ZeroIndex{}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      match y:
        case Context.DeclId{yn}:
          %Equal.cong(Maybe<&2,Context.DeclId>,Nat,some_decl_value,Some{Context.DeclId{6n}},Some{Context.DeclId{yn}},sup_eq) :
            {in_derived_chain(Context.DeclId{_}) == True{} : Bool}
          {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}:
      Index.absurd(ChainInv(y),Logic.false_true(inv_at))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}:
      Index.absurd(ChainInv(y),Logic.false_true(Equal.cong(Maybe<&2,Context.DeclId>,Bool,is_some,None{},Some{y},sup_eq)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{empty}}}}}}}}}:
      Index.absurd(ChainInv(y),empty)

def derived_chain_step(+x: Context.DeclId, +y: Context.DeclId,
    ds: Widen.DirectSuper<Source.ast(),x,y>, inv: ChainInv(x)) -> ChainInv(y):
  match ds:
    case Widen.DirectSuper{at,sub_eq,sup_eq}:
      step_at_index(at,y,sup_eq,
        Widen.transport_p(ChainInv,x,Occurrence.id(Source.ast(),at),
          Equal.sym(Context.DeclId,Occurrence.id(Source.ast(),at),x,sub_eq))(inv))

def build_chain_supply(+n: Nat) -> Widen.StepSupply(Source.ast(),ChainInv,n):
  match n:
    case 0n: Unit{}
    case 1n+p: (derived_chain_step,build_chain_supply(p))

# [proof->req~clafer-core-support~1]
def unrelated_widening_rejected(+w: Widen.Widen<Source.support(),Source.v1(),Source.v0()>) -> Empty:
  +ext: Widen.Extends<Source.ast(),Context.DeclId{7n},Context.DeclId{0n}> =
    Widen.widen_resolved(Source.ast(),Source.support(),support_resolved(),Source.v1(),Source.v0(),w)
  Logic.false_true(Widen.extends_preserves(Source.ast(),ChainInv,Context.DeclId{7n},Context.DeclId{0n},ext,
    build_chain_supply(Widen.extends_steps(Source.ast(),Context.DeclId{7n},Context.DeclId{0n},ext)),{==}))

def edge_not_0_to_2(+e: Index.At(7n),
    +src_eq: {Support.map_source(Source.support(),e) == Source.v0() : Index.At(5n)},
    +dst_eq: {Support.map_target(Source.support(),e) == Source.v2() : Index.At(5n)}) -> Empty:
  match e:
    case Index.ZeroIndex{}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),2n),Source.v1(),Source.v2(),dst_eq))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),0n),Source.v1(),Source.v0(),src_eq))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),0n),Source.v2(),Source.v0(),src_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),0n),Source.v1(),Source.v0(),src_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),0n),Source.v1(),Source.v0(),src_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),2n),Source.v3(),Source.v2(),dst_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      Logic.false_true(Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),0n),Source.v1(),Source.v0(),src_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{empty}}}}}}}:
      Index.absurd(Empty,empty)

# [proof->req~clafer-core-support~1]
def wrong_map_incidence_rejected(+a: Support.Arrow<Source.support(),Source.v0(),Source.v2()>) -> Empty:
  match a:
    case Support.Arrow{edge,src_eq,dst_eq}:
      edge_not_0_to_2(edge,src_eq,dst_eq)

def is_int_origin(o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.Primitive{Syntax.IntDomain{}}: True{}
    case _: False{}

def reject_int_at_7(+at: Index.At(9n),
    +id_eq: {Occurrence.id(Source.ast(),at) == Context.DeclId{7n} : Context.DeclId},
    +orig_eq: {Syntax.origin(Occurrence.declaration(Source.ast(),at)) == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}) -> Empty:
  match at:
    case Index.ZeroIndex{}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{0n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{1n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{2n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{3n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{4n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_int_origin,Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},orig_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{5n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{8n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_7,Context.DeclId{6n},Context.DeclId{7n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{empty}}}}}}}}}:
      Index.absurd(Empty,empty)

def reject_int_origin_7(cert: Resolution.IntOrigin<Source.ast(),Context.DeclId{7n}>) -> Empty:
  match cert:
    case Resolution.IntOrigin{at,id_eq,orig_eq}:
      reject_int_at_7(at,id_eq,orig_eq)

# [proof->req~clafer-integer-extraction~1]
def bad_integer_origin_rejected(+res: Resolution.Resolved<Source.ast(),Source.bad_int_support()>) -> Empty:
  reject_int_origin_7(Resolution.integer_resolved(Source.ast(),Source.bad_int_support(),Index.ZeroIndex{},res,{==}))

# Candidate agreement at True{} and rejection of the mutated inclusion target.
# [proof->req~clafer-core-support~1]
def original_exact() -> {Candidate.support_at(True{}) == Source.support() : Support.Support}:
  {==}

def reject_mutated_e3(mr: Resolution.MapResolved(Source.ast(),Candidate.support_at(False{}),Source.e3())) -> Empty:
  match mr:
    case Resolution.MapRefResolved{at,owner_eq,Support.PairD{sub_eq,sup_eq}}:
      Logic.false_true(Equal.cong(Maybe<&2,Context.DeclId>,Bool,
        m => Nat.is_eq(some_decl_value(m),0n),
        Some{Context.DeclId{6n}},Some{Context.DeclId{0n}},
        Equal.trans(Maybe<&2,Context.DeclId>,Some{Context.DeclId{6n}},
          Syntax.super(Occurrence.declaration(Source.ast(),at)),Some{Context.DeclId{0n}},
          Equal.sym(Maybe<&2,Context.DeclId>,Syntax.super(Occurrence.declaration(Source.ast(),at)),Some{Context.DeclId{6n}},
            check_sample_pos_7_or_6(at)(owner_eq)),
          sup_eq)))

# [proof->req~clafer-core-support~1]
def mutated_resolution_rejected(+res: Resolution.Resolved<Source.ast(),Candidate.support_at(False{})>) -> Empty:
  reject_mutated_e3(Resolution.map_resolved(Source.ast(),Candidate.support_at(False{}),Source.e3(),res))
