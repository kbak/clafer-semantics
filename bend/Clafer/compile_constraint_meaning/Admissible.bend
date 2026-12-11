import Base
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_groups/Groups.bend as Groups
import ../compile_local/Bank.bend as LocalBank
import ../compile_local/Id.bend as LocalId
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Lookup.bend as Lookup
import ../constraint_integer/Binding.bend as Binding
import ../constraint_predicates/Invariance.bend as Invariance
import ../constraint_predicates/Predicate.bend as Predicate
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Support.bend as Support
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Shared.bend as Shared
import ../mcs_formulas/Code.bend as BankCode
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Structural.bend as Structural
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.2.2–5, B.4 Definition 10, B.5 and Appendix D.4
# (Clafer.Compile.ConstraintMeaning lines 1–176, 198–206):
# admissibility of ambient-presented role-graph models, local-bank inclusion
# discharge, support class/map/integer identity resolution laws, copyable
# finite role-model endpoint tables, and certified support model construction.

# ============================================================================
# Section 1: Role Graph Shorthands, Application Predicates & Dependent Tables
# ============================================================================

def RoleMapId(+ast: Traversal.AST, +rf: Occurrence.At(ast)) -> Data:
  FamOcc.MapId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>

def RoleGraph(+ast: Traversal.AST, +rf: Occurrence.At(ast)) ->
    Graph.Shape<Occurrence.At(ast), RoleMapId(ast, rf)>:
  Roles.graph(Occurrence.At(ast), Occurrence.At(ast),
    CompileFamily.family_code(ast, rf), CompileFamily.roles_code(ast, rf))

def RoleModelCode(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data) -> Data:
  Graph.Code<Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>>

def role_source(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    a: RoleMapId(ast, rf)) -> Occurrence.At(ast):
  Roles.source_function(Occurrence.At(ast), Occurrence.At(ast),
    CompileFamily.root_at(ast, rf), u => CompileFamily.row_at(ast, u),
    u => slot => Canonical.vertex(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
      w => CompileFamily.row_at(ast, w), u, slot),
    a)

def role_target(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    a: RoleMapId(ast, rf)) -> Occurrence.At(ast):
  Roles.target_function(Occurrence.At(ast), Occurrence.At(ast),
    CompileFamily.root_at(ast, rf), u => CompileFamily.row_at(ast, u),
    u => slot => Canonical.vertex(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
      w => CompileFamily.row_at(ast, w), u, slot),
    a)

def GraphVertexAt(-V: Data, -E: Data, -W: Data, -F: Data,
    g: Graph.Code<V, E, W, F>, -v: V, -w: W) -> Data:
  match g:
    case Graph.Code{Fn.Code{fv}, fe}:
      {fv(v) == w : W}

def GraphEdgeAt(-V: Data, -E: Data, -W: Data, -F: Data,
    g: Graph.Code<V, E, W, F>, -e: E, -f: F) -> Data:
  match g:
    case Graph.Code{fv, Fn.Code{fe}}:
      {fe(e) == f : F}

def VertexEqAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    m: RoleModelCode(ast, rf, U), -c: Occurrence.At(ast), -v: Vertex.Code<U>) -> Data:
  match m:
    case Graph.Code{Fn.Code{mv}, me}:
      {v == mv(c) : Vertex.Code<U>}

def EdgeEqAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    m: RoleModelCode(ast, rf, U), -a: RoleMapId(ast, rf), -arr: Arrow.Code<U>) -> Data:
  match m:
    case Graph.Code{mv, Fn.Code{me}}:
      {arr == me(a) : Arrow.Code<U>}

def vertex_eq_to_graph(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), -c: Occurrence.At(ast), -v: Vertex.Code<U>,
    eq: VertexEqAt(ast, rf, U, m, c, v)) ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, c, v):
  match m:
    case Graph.Code{Fn.Code{mv}, me}:
      Equal.sym(Vertex.Code<U>, v, mv(c), eq)

def edge_eq_to_graph(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), -a: RoleMapId(ast, rf), -arr: Arrow.Code<U>,
    eq: EdgeEqAt(ast, rf, U, m, a, arr)) ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a, arr):
  match m:
    case Graph.Code{mv, Fn.Code{me}}:
      Equal.sym(Arrow.Code<U>, arr, me(a), eq)

def EdgeInclusionAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf)) -> Type:
  @+arr: Arrow.Code<U> ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a, arr) ->
    Binding.ArrowInclusion(U, arr)

def VertexIntExtentAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast)) -> Type:
  @+obj: Vertex.Code<U> ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, c, obj) ->
    Vertex.SameExtent(U, obj, R.domain(U, r))

def VertexValidAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast)) -> Type:
  @+obj: Vertex.Code<U> ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, c, obj) ->
    Vertex.Valid(U, obj)

def ArrowValidAt(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf)) -> Type:
  @+arr: Arrow.Code<U> ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a, arr) ->
    Arrow.Valid(U, arr)

def EdgeLinkEquiv(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a1: RoleMapId(ast, rf), +a2: RoleMapId(ast, rf)) -> Type:
  @+arr1: Arrow.Code<U> -> @+arr2: Arrow.Code<U> ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a1, arr1) ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a2, arr2) ->
    Invariance.LinkEquivalence<U, arr1, arr2>

def AllVecFor(-A: Data, -P: A -> Data, k: Nat, xs: Finite.Vec(A, k)) -> Data:
  match k:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}:
          Support.PairD<P(x), AllVecFor(A, P, p, xt)>

def all_vec_for_at(-A: Data, -P: A -> Data, +k: Nat, +xs: Finite.Vec(A, k),
    +tab: AllVecFor(A, P, k, xs), +i: Index.At(k)) -> P(Finite.get(A, k, xs, i)):
  match k:
    case 0n: Index.absurd(P(Finite.get(A, 0n, xs, i)), i)
    case 1n+p:
      match xs tab:
        case Finite.Cell{x, xt} Support.PairD{hd, tl}:
          match i:
            case Index.ZeroIndex{}: hd
            case Index.NextIndex{j}: all_vec_for_at(A, P, p, xt, tl, j)

def enabled_unique(+b: Bool, +x: Slots.Enabled(b), +y: Slots.Enabled(b)) ->
    {x == y : Slots.Enabled(b)}:
  match b:
    case False{}: Index.absurd({x == y : Empty}, x)
    case True{}:
      match x y:
        case Unit{} Unit{}: {==}

def has_parent(+ast: Traversal.AST, +c: Occurrence.At(ast)) -> Bool:
  FamilyRef.present(Occurrence.At(ast),
    Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)))

def has_ref(+ast: Traversal.AST, +c: Occurrence.At(ast)) -> Bool:
  ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),
    Family.reference(Occurrence.At(ast), CompileFamily.row_at(ast, c))))

def super_at(+ast: Traversal.AST, +c: Occurrence.At(ast)) -> Maybe<&2, Occurrence.At(ast)>:
  Family.super(Occurrence.At(ast), CompileFamily.row_at(ast, c))

def bridge_to_binding_arrow_inclusion(-U: Data, +a: Arrow.Code<U>,
    h: Bridge.ArrowInclusion(U, a)) -> Binding.ArrowInclusion(U, a):
  match a:
    case Arrow.Code{s, t, H, I, q, k}: h

def binding_to_bridge_arrow_inclusion(-U: Data, +a: Arrow.Code<U>,
    h: Binding.ArrowInclusion(U, a)) -> Bridge.ArrowInclusion(U, a):
  match a:
    case Arrow.Code{s, t, H, I, q, k}: h

def transport_arrow_inclusion(-U: Data, -a1: Arrow.Code<U>, -a2: Arrow.Code<U>,
    eq: {a1 == a2 : Arrow.Code<U>}, h: Binding.ArrowInclusion(U, a1)) ->
    Binding.ArrowInclusion(U, a2):
  %eq : Binding.ArrowInclusion(U, _)
  h

def transport_arrow_valid(-U: Data, -a1: Arrow.Code<U>, -a2: Arrow.Code<U>,
    eq: {a1 == a2 : Arrow.Code<U>}, h: Arrow.Valid(U, a1)) -> Arrow.Valid(U, a2):
  %eq : Arrow.Valid(U, _)
  h

def transport_same_extent_left(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>,
    +w: Vertex.Code<U>, eq: {v1 == v2 : Vertex.Code<U>},
    h: Vertex.SameExtent(U, v1, w)) -> Vertex.SameExtent(U, v2, w):
  %eq : Vertex.SameExtent(U, _, w)
  h

def cast_enabled(-b1: Bool, -b2: Bool, eq: {b1 == b2 : Bool},
    x: Slots.Enabled(b1)) -> Slots.Enabled(b2):
  %eq : Slots.Enabled(_)
  x

def cast_selected(+ast: Traversal.AST, +c: Occurrence.At(ast),
    -m1: Maybe<&2, Occurrence.At(ast)>, -m2: Maybe<&2, Occurrence.At(ast)>,
    eq: {m1 == m2 : Maybe<&2, Occurrence.At(ast)>},
    sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, m1)) ->
    FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, m2):
  %eq : FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, _)
  sel

# ============================================================================
# Section 2: Copyable Model Endpoints Table, Constructors & ModelAdmitted
# ============================================================================

type VertexEntry<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U), -c: Occurrence.At(ast)> is Data:
  VertexEntry{
    +obj: Vertex.Code<U>,
    +obj_eq: GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, c, obj)
  }

type ArrowEntry<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U), -a: RoleMapId(ast, rf)> is Data:
  ArrowEntry{
    +arr: Arrow.Code<U>,
    +arr_eq: GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a, arr),
    +src_eq: GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m,
               role_source(ast, rf, a), Arrow.source(U, arr)),
    +tgt_eq: GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m,
               role_target(ast, rf, a), Arrow.target(U, arr))
  }

def HeadEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    b: Bool, hb: {has_parent(ast, c) == b : Bool}) -> Data:
  match b:
    case False{}: Unit
    case True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{
          CompileBinding.enabled_for(has_parent(ast, c), hb)}}}>

def ParentEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    b: Bool, hb: {has_parent(ast, c) == b : Bool}) -> Data:
  match b:
    case False{}: Unit
    case True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{
          CompileBinding.enabled_for(has_parent(ast, c), hb)}}}>

def DerefEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    b: Bool, hb: {has_ref(ast, c) == b : Bool}) -> Data:
  match b:
    case False{}: Unit
    case True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{
          CompileBinding.enabled_for(has_ref(ast, c), hb)}}}>

def TargetEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    bp: Bool, hp: {has_parent(ast, c) == bp : Bool},
    br: Bool, hr: {has_ref(ast, c) == br : Bool}) -> Data:
  match bp br:
    case True{} True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{
          CompileBinding.enabled_for(has_parent(ast, c), hp),
          CompileBinding.enabled_for(has_ref(ast, c), hr)}}}>
    case True{} False{}: Unit
    case False{} True{}: Unit
    case False{} False{}: Unit

def InclSourceEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    bc: Bool, hbc: {has_parent(ast, c) == bc : Bool},
    bs: Bool, hbs: {has_parent(ast, sup) == bs : Bool}) -> Data:
  match bc bs:
    case True{} True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
            Shared.Source{
              CompileBinding.enabled_for(has_parent(ast, c), hbc),
              CompileBinding.enabled_for(has_parent(ast, sup), hbs)})}}>
    case True{} False{}: Unit
    case False{} True{}: Unit
    case False{} False{}: Unit

def InclTargetEntryBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    bc: Bool, hbc: {has_ref(ast, c) == bc : Bool},
    bs: Bool, hbs: {has_ref(ast, sup) == bs : Bool}) -> Data:
  match bc bs:
    case True{} True{}:
      ArrowEntry<ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
            Shared.Target{
              CompileBinding.enabled_for(has_ref(ast, c), hbc),
              CompileBinding.enabled_for(has_ref(ast, sup), hbs)})}}>
    case True{} False{}: Unit
    case False{} True{}: Unit
    case False{} False{}: Unit

type InclSomeEntries<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U), -c: Occurrence.At(ast), -sup: Occurrence.At(ast),
    -hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>}> is Data:
  InclSomeEntries{
    +incl_head: ArrowEntry<ast, rf, U, m,
      FamOcc.Inclusion{c, FamOcc.SelectedBox{
        cast_selected(ast, c, Some{sup}, super_at(ast, c),
          Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
          Shared.Head{})}}>,
    +incl_source: InclSourceEntryBy(ast, rf, U, m, c, sup, hsup,
      has_parent(ast, c), {==}, has_parent(ast, sup), {==}),
    +incl_target: InclTargetEntryBy(ast, rf, U, m, c, sup, hsup,
      has_ref(ast, c), {==}, has_ref(ast, sup), {==})
  }

def InclEntriesBy(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    opt: Maybe<&2, Occurrence.At(ast)>,
    hopt: {super_at(ast, c) == opt : Maybe<&2, Occurrence.At(ast)>}) -> Data:
  match opt:
    case None{}: Unit
    case Some{sup}: InclSomeEntries<ast, rf, U, m, c, sup, hopt>

type DeclEntry<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U), -c: Occurrence.At(ast)> is Data:
  DeclEntry{
    +vertex: VertexEntry<ast, rf, U, m, c>,
    +head_arr: HeadEntryBy(ast, rf, U, m, c, has_parent(ast, c), {==}),
    +parent_arr: ParentEntryBy(ast, rf, U, m, c, has_parent(ast, c), {==}),
    +deref_arr: DerefEntryBy(ast, rf, U, m, c, has_ref(ast, c), {==}),
    +target_arr: TargetEntryBy(ast, rf, U, m, c, has_parent(ast, c), {==}, has_ref(ast, c), {==}),
    +incl_arrs: InclEntriesBy(ast, rf, U, m, c, super_at(ast, c), {==})
  }

# Pure copyable finite presentation and incidence certificate for an ambient
# model `m` on the compiled canonical role graph.
# [impl->req~clafer-constraint-preservation~1]
type ModelEndpoints<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U)> is Data:
  ModelEndpoints{
    +entries: AllVecFor(Occurrence.At(ast),
      c => DeclEntry<ast, rf, U, m, c>,
      Core.entry_count(ast),
      Core.indices_vec(Core.entry_count(ast)))
  }

def cast_decl_entry(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), -c1: Occurrence.At(ast), -c2: Occurrence.At(ast),
    eq: {c1 == c2 : Occurrence.At(ast)},
    de: DeclEntry<ast, rf, U, m, c1>) -> DeclEntry<ast, rf, U, m, c2>:
  %eq : DeclEntry<ast, rf, U, m, _>
  de

def ep_decl(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +c: Occurrence.At(ast)) -> DeclEntry<ast, rf, U, m, c>:
  match ep:
    case ModelEndpoints{entries}:
      +n: Nat = Core.entry_count(ast)
      cast_decl_entry(ast, rf, U, m,
        Finite.get(Occurrence.At(ast), n, Core.indices_vec(n), c), c,
        Core.get_indices_vec(n, c),
        all_vec_for_at(Occurrence.At(ast), k => DeclEntry<ast, rf, U, m, k>,
          n, Core.indices_vec(n), entries, c))

def decl_vertex(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    de: DeclEntry<ast, rf, U, m, c>) -> VertexEntry<ast, rf, U, m, c>:
  match de:
    case DeclEntry{v, ha, pa, da, ta, ia}: v

def ep_vertex(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +c: Occurrence.At(ast)) -> VertexEntry<ast, rf, U, m, c>:
  decl_vertex(ast, rf, U, m, c, ep_decl(ast, rf, U, m, ep, c))

def vertex_entry_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    ve: VertexEntry<ast, rf, U, m, c>) -> Vertex.Code<U>:
  match ve:
    case VertexEntry{obj, eq}: obj

def vertex_entry_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +ve: VertexEntry<ast, rf, U, m, c>) ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, c, vertex_entry_code(ast, rf, U, m, c, ve)):
  match ve:
    case VertexEntry{obj, eq}: eq

def ep_vertex_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +c: Occurrence.At(ast)) -> Vertex.Code<U>:
  vertex_entry_code(ast, rf, U, m, c, ep_vertex(ast, rf, U, m, ep, c))

def ep_vertex_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +c: Occurrence.At(ast)) ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, c, ep_vertex_code(ast, rf, U, m, ep, c)):
  vertex_entry_eq(ast, rf, U, m, c, ep_vertex(ast, rf, U, m, ep, c))

def cast_arrow_entry(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), -a1: RoleMapId(ast, rf), -a2: RoleMapId(ast, rf),
    eq: {a1 == a2 : RoleMapId(ast, rf)},
    ae: ArrowEntry<ast, rf, U, m, a1>) -> ArrowEntry<ast, rf, U, m, a2>:
  %eq : ArrowEntry<ast, rf, U, m, _>
  ae

def lookup_head_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_parent(ast, c) == b : Bool},
    +p: Slots.Enabled(has_parent(ast, c)),
    +entry: HeadEntryBy(ast, rf, U, m, c, b, hb)) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{p}}}>:
  match b:
    case False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{p}}}>,
        cast_enabled(has_parent(ast, c), False{}, hb, p))
    case True{}:
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{CompileBinding.enabled_for(has_parent(ast, c), hb)}}},
        FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{p}}},
        Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
          x => FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{x}}},
          CompileBinding.enabled_for(has_parent(ast, c), hb), p,
          enabled_unique(has_parent(ast, c), CompileBinding.enabled_for(has_parent(ast, c), hb), p)),
        entry)

def lookup_parent_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_parent(ast, c) == b : Bool},
    +p: Slots.Enabled(has_parent(ast, c)),
    +entry: ParentEntryBy(ast, rf, U, m, c, b, hb)) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{p}}}>:
  match b:
    case False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{p}}}>,
        cast_enabled(has_parent(ast, c), False{}, hb, p))
    case True{}:
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{CompileBinding.enabled_for(has_parent(ast, c), hb)}}},
        FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{p}}},
        Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
          x => FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{x}}},
          CompileBinding.enabled_for(has_parent(ast, c), hb), p,
          enabled_unique(has_parent(ast, c), CompileBinding.enabled_for(has_parent(ast, c), hb), p)),
        entry)

def lookup_deref_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_ref(ast, c) == b : Bool},
    +r: Slots.Enabled(has_ref(ast, c)),
    +entry: DerefEntryBy(ast, rf, U, m, c, b, hb)) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{r}}}>:
  match b:
    case False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{r}}}>,
        cast_enabled(has_ref(ast, c), False{}, hb, r))
    case True{}:
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{CompileBinding.enabled_for(has_ref(ast, c), hb)}}},
        FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{r}}},
        Equal.cong(Slots.Enabled(has_ref(ast, c)), RoleMapId(ast, rf),
          x => FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{x}}},
          CompileBinding.enabled_for(has_ref(ast, c), hb), r,
          enabled_unique(has_ref(ast, c), CompileBinding.enabled_for(has_ref(ast, c), hb), r)),
        entry)

def lookup_target_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +bp: Bool, +hp: {has_parent(ast, c) == bp : Bool},
    +br: Bool, +hr: {has_ref(ast, c) == br : Bool},
    +p: Slots.Enabled(has_parent(ast, c)),
    +r: Slots.Enabled(has_ref(ast, c)),
    +entry: TargetEntryBy(ast, rf, U, m, c, bp, hp, br, hr)) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r}}}>:
  match bp br:
    case False{} _:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r}}}>,
        cast_enabled(has_parent(ast, c), False{}, hp, p))
    case True{} False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r}}}>,
        cast_enabled(has_ref(ast, c), False{}, hr, r))
    case True{} True{}:
      +p0: Slots.Enabled(has_parent(ast, c)) = CompileBinding.enabled_for(has_parent(ast, c), hp)
      +r0: Slots.Enabled(has_ref(ast, c)) = CompileBinding.enabled_for(has_ref(ast, c), hr)
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p0, r0}}},
        FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r}}},
        Equal.trans(RoleMapId(ast, rf),
          FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p0, r0}}},
          FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r0}}},
          FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, r}}},
          Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{x, r0}}},
            p0, p, enabled_unique(has_parent(ast, c), p0, p)),
          Equal.cong(Slots.Enabled(has_ref(ast, c)), RoleMapId(ast, rf),
            y => FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{p, y}}},
            r0, r, enabled_unique(has_ref(ast, c), r0, r))),
        entry)

def cast_selected_roundtrip(+ast: Traversal.AST, +c: Occurrence.At(ast),
    +m1: Maybe<&2, Occurrence.At(ast)>, +m2: Maybe<&2, Occurrence.At(ast)>,
    +eq: {m1 == m2 : Maybe<&2, Occurrence.At(ast)>},
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, m1)) ->
    {cast_selected(ast, c, m2, m1, Equal.sym(Maybe<&2, Occurrence.At(ast)>, m1, m2, eq),
       cast_selected(ast, c, m1, m2, eq, sel)) == sel :
     FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, m1)}:
  %h@eq : {cast_selected(ast, c, _, m1, Equal.sym(Maybe<&2, Occurrence.At(ast)>, m1, _, h),
             cast_selected(ast, c, m1, _, h, sel)) == sel :
           FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, m1)}
  {==}

def lookup_incl_source_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    +bc: Bool, +hbc: {has_parent(ast, c) == bc : Bool},
    +bs: Bool, +hbs: {has_parent(ast, sup) == bs : Bool},
    +pc: Slots.Enabled(has_parent(ast, c)),
    +ps: Slots.Enabled(has_parent(ast, sup)),
    +entry: InclSourceEntryBy(ast, rf, U, m, c, sup, hsup, bc, hbc, bs, hbs)) ->
    ArrowEntry<ast, rf, U, m,
      FamOcc.Inclusion{c, FamOcc.SelectedBox{
        cast_selected(ast, c, Some{sup}, super_at(ast, c),
          Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
          Shared.Source{pc, ps})}}>:
  match bc bs:
    case False{} _:
      Index.absurd(
        ArrowEntry<ast, rf, U, m,
          FamOcc.Inclusion{c, FamOcc.SelectedBox{
            cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
              Shared.Source{pc, ps})}}>,
        cast_enabled(has_parent(ast, c), False{}, hbc, pc))
    case True{} False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m,
          FamOcc.Inclusion{c, FamOcc.SelectedBox{
            cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
              Shared.Source{pc, ps})}}>,
        cast_enabled(has_parent(ast, sup), False{}, hbs, ps))
    case True{} True{}:
      +pc0: Slots.Enabled(has_parent(ast, c)) = CompileBinding.enabled_for(has_parent(ast, c), hbc)
      +ps0: Slots.Enabled(has_parent(ast, sup)) = CompileBinding.enabled_for(has_parent(ast, sup), hbs)
      +back: {Some{sup} == super_at(ast, c) : Maybe<&2, Occurrence.At(ast)>} =
        Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup)
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc0, ps0})}},
        FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc, ps})}},
        Equal.trans(RoleMapId(ast, rf),
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc0, ps0})}},
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc, ps0})}},
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc, ps})}},
          Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{x, ps0})}},
            pc0, pc, enabled_unique(has_parent(ast, c), pc0, pc)),
          Equal.cong(Slots.Enabled(has_parent(ast, sup)), RoleMapId(ast, rf),
            y => FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Source{pc, y})}},
            ps0, ps, enabled_unique(has_parent(ast, sup), ps0, ps))),
        entry)

def lookup_incl_target_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    +bc: Bool, +hbc: {has_ref(ast, c) == bc : Bool},
    +bs: Bool, +hbs: {has_ref(ast, sup) == bs : Bool},
    +rc: Slots.Enabled(has_ref(ast, c)),
    +rs: Slots.Enabled(has_ref(ast, sup)),
    +entry: InclTargetEntryBy(ast, rf, U, m, c, sup, hsup, bc, hbc, bs, hbs)) ->
    ArrowEntry<ast, rf, U, m,
      FamOcc.Inclusion{c, FamOcc.SelectedBox{
        cast_selected(ast, c, Some{sup}, super_at(ast, c),
          Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
          Shared.Target{rc, rs})}}>:
  match bc bs:
    case False{} _:
      Index.absurd(
        ArrowEntry<ast, rf, U, m,
          FamOcc.Inclusion{c, FamOcc.SelectedBox{
            cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
              Shared.Target{rc, rs})}}>,
        cast_enabled(has_ref(ast, c), False{}, hbc, rc))
    case True{} False{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m,
          FamOcc.Inclusion{c, FamOcc.SelectedBox{
            cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
              Shared.Target{rc, rs})}}>,
        cast_enabled(has_ref(ast, sup), False{}, hbs, rs))
    case True{} True{}:
      +rc0: Slots.Enabled(has_ref(ast, c)) = CompileBinding.enabled_for(has_ref(ast, c), hbc)
      +rs0: Slots.Enabled(has_ref(ast, sup)) = CompileBinding.enabled_for(has_ref(ast, sup), hbs)
      +back: {Some{sup} == super_at(ast, c) : Maybe<&2, Occurrence.At(ast)>} =
        Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup)
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc0, rs0})}},
        FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc, rs})}},
        Equal.trans(RoleMapId(ast, rf),
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc0, rs0})}},
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc, rs0})}},
          FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc, rs})}},
          Equal.cong(Slots.Enabled(has_ref(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{x, rs0})}},
            rc0, rc, enabled_unique(has_ref(ast, c), rc0, rc)),
          Equal.cong(Slots.Enabled(has_ref(ast, sup)), RoleMapId(ast, rf),
            y => FamOcc.Inclusion{c, FamOcc.SelectedBox{cast_selected(ast, c, Some{sup}, super_at(ast, c), back, Shared.Target{rc, y})}},
            rs0, rs, enabled_unique(has_ref(ast, sup), rs0, rs))),
        entry)

def lookup_incl_some(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    +sel_some: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, Some{sup}),
    +entries: InclSomeEntries<ast, rf, U, m, c, sup, hsup>) ->
    ArrowEntry<ast, rf, U, m,
      FamOcc.Inclusion{c, FamOcc.SelectedBox{
        cast_selected(ast, c, Some{sup}, super_at(ast, c),
          Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
          sel_some)}}>:
  match sel_some entries:
    case Shared.Head{} InclSomeEntries{ih, isrc, itgt}: ih
    case Shared.Source{pc, ps} InclSomeEntries{ih, isrc, itgt}:
      lookup_incl_source_by(ast, rf, U, m, c, sup, hsup,
        has_parent(ast, c), {==}, has_parent(ast, sup), {==}, pc, ps, isrc)
    case Shared.Target{rc, rs} InclSomeEntries{ih, isrc, itgt}:
      lookup_incl_target_by(ast, rf, U, m, c, sup, hsup,
        has_ref(ast, c), {==}, has_ref(ast, sup), {==}, rc, rs, itgt)

def lookup_incl_by(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +opt: Maybe<&2, Occurrence.At(ast)>,
    +hopt: {super_at(ast, c) == opt : Maybe<&2, Occurrence.At(ast)>},
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    +entries: InclEntriesBy(ast, rf, U, m, c, opt, hopt)) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}>:
  match opt:
    case None{}:
      Index.absurd(
        ArrowEntry<ast, rf, U, m, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}>,
        cast_selected(ast, c, super_at(ast, c), None{}, hopt, sel))
    case Some{sup}:
      +sel_some: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, Some{sup}) =
        cast_selected(ast, c, super_at(ast, c), Some{sup}, hopt, sel)
      +rt: {cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hopt),
              sel_some) == sel :
            FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c))} =
        cast_selected_roundtrip(ast, c, super_at(ast, c), Some{sup}, hopt, sel)
      cast_arrow_entry(ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hopt),
            sel_some)}},
        FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}},
        Equal.cong(
          FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
          RoleMapId(ast, rf),
          x => FamOcc.Inclusion{c, FamOcc.SelectedBox{x}},
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hopt),
            sel_some),
          sel, rt),
        lookup_incl_some(ast, rf, U, m, c, sup, hopt, sel_some, entries))

def lookup_decl_ordinary(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +slot: Slots.MapSlots<Slots.Enabled(has_parent(ast, c)), Slots.Enabled(has_ref(ast, c))>,
    +de: DeclEntry<ast, rf, U, m, c>) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Ordinary{c, Family.MapBox{slot}}>:
  match slot de:
    case Slots.HeadMap{p} DeclEntry{v, ha, pa, da, ta, ia}:
      lookup_head_by(ast, rf, U, m, c, has_parent(ast, c), {==}, p, ha)
    case Slots.ParentMap{p} DeclEntry{v, ha, pa, da, ta, ia}:
      lookup_parent_by(ast, rf, U, m, c, has_parent(ast, c), {==}, p, pa)
    case Slots.DereferenceMap{r} DeclEntry{v, ha, pa, da, ta, ia}:
      lookup_deref_by(ast, rf, U, m, c, has_ref(ast, c), {==}, r, da)
    case Slots.TargetMap{p, r} DeclEntry{v, ha, pa, da, ta, ia}:
      lookup_target_by(ast, rf, U, m, c, has_parent(ast, c), {==}, has_ref(ast, c), {==}, p, r, ta)

def lookup_decl_incl(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    +de: DeclEntry<ast, rf, U, m, c>) ->
    ArrowEntry<ast, rf, U, m, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}>:
  match de:
    case DeclEntry{v, ha, pa, da, ta, ia}:
      lookup_incl_by(ast, rf, U, m, c, super_at(ast, c), {==}, sel, ia)

def ep_arrow(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +a: RoleMapId(ast, rf)) -> ArrowEntry<ast, rf, U, m, a>:
  match a:
    case FamOcc.Ordinary{c, Family.MapBox{slot}}:
      lookup_decl_ordinary(ast, rf, U, m, c, slot, ep_decl(ast, rf, U, m, ep, c))
    case FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}:
      lookup_decl_incl(ast, rf, U, m, c, sel, ep_decl(ast, rf, U, m, ep, c))

def arrow_entry_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf),
    ae: ArrowEntry<ast, rf, U, m, a>) -> Arrow.Code<U>:
  match ae:
    case ArrowEntry{arr, aeq, seq, teq}: arr

def arrow_entry_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf),
    +ae: ArrowEntry<ast, rf, U, m, a>) ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, a, arrow_entry_code(ast, rf, U, m, a, ae)):
  match ae:
    case ArrowEntry{arr, aeq, seq, teq}: aeq

def arrow_entry_src_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf),
    +ae: ArrowEntry<ast, rf, U, m, a>) ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, role_source(ast, rf, a), Arrow.source(U, arrow_entry_code(ast, rf, U, m, a, ae))):
  match ae:
    case ArrowEntry{arr, aeq, seq, teq}: seq

def arrow_entry_tgt_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf),
    +ae: ArrowEntry<ast, rf, U, m, a>) ->
    GraphVertexAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, role_target(ast, rf, a), Arrow.target(U, arrow_entry_code(ast, rf, U, m, a, ae))):
  match ae:
    case ArrowEntry{arr, aeq, seq, teq}: teq

def ep_arrow_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +a: RoleMapId(ast, rf)) -> Arrow.Code<U>:
  arrow_entry_code(ast, rf, U, m, a, ep_arrow(ast, rf, U, m, ep, a))

def ep_arrow_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +a: RoleMapId(ast, rf)) ->
    GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
      m, a, ep_arrow_code(ast, rf, U, m, ep, a)):
  arrow_entry_eq(ast, rf, U, m, a, ep_arrow(ast, rf, U, m, ep, a))

def graph_vertex_at_same(-V: Data, -E: Data, -W: Data, -F: Data,
    +g: Graph.Code<V, E, W, F>, -v: V, +w1: W, +w2: W,
    h1: GraphVertexAt(V, E, W, F, g, v, w1),
    h2: GraphVertexAt(V, E, W, F, g, v, w2)) -> {w1 == w2 : W}:
  match g:
    case Graph.Code{Fn.Code{fv}, fe}:
      Equal.trans(W, w1, fv(v), w2, Equal.sym(W, fv(v), w1, h1), h2)

def graph_edge_at_same(-V: Data, -E: Data, -W: Data, -F: Data,
    +g: Graph.Code<V, E, W, F>, -e: E, +f1: F, +f2: F,
    h1: GraphEdgeAt(V, E, W, F, g, e, f1),
    h2: GraphEdgeAt(V, E, W, F, g, e, f2)) -> {f1 == f2 : F}:
  match g:
    case Graph.Code{fv, Fn.Code{fe}}:
      Equal.trans(F, f1, fe(e), f2, Equal.sym(F, fe(e), f1, h1), h2)

def ep_arrow_source_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +a: RoleMapId(ast, rf)) ->
    {Arrow.source(U, ep_arrow_code(ast, rf, U, m, ep, a)) ==
     ep_vertex_code(ast, rf, U, m, ep, role_source(ast, rf, a)) : Vertex.Code<U>}:
  graph_vertex_at_same(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
    m, role_source(ast, rf, a),
    Arrow.source(U, ep_arrow_code(ast, rf, U, m, ep, a)),
    ep_vertex_code(ast, rf, U, m, ep, role_source(ast, rf, a)),
    arrow_entry_src_eq(ast, rf, U, m, a, ep_arrow(ast, rf, U, m, ep, a)),
    ep_vertex_eq(ast, rf, U, m, ep, role_source(ast, rf, a)))

def ep_arrow_target_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +a: RoleMapId(ast, rf)) ->
    {Arrow.target(U, ep_arrow_code(ast, rf, U, m, ep, a)) ==
     ep_vertex_code(ast, rf, U, m, ep, role_target(ast, rf, a)) : Vertex.Code<U>}:
  graph_vertex_at_same(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
    m, role_target(ast, rf, a),
    Arrow.target(U, ep_arrow_code(ast, rf, U, m, ep, a)),
    ep_vertex_code(ast, rf, U, m, ep, role_target(ast, rf, a)),
    arrow_entry_tgt_eq(ast, rf, U, m, a, ep_arrow(ast, rf, U, m, ep, a)),
    ep_vertex_eq(ast, rf, U, m, ep, role_target(ast, rf, a)))

# Constructing ModelEndpoints from Graph.Valid (for arbitrary valid m or interpret_ast_code).
def vertex_entry_of_real(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    -mv: Occurrence.At(ast) -> Vertex.Code<U>,
    -me: RoleMapId(ast, rf) -> Arrow.Code<U>,
    +c: Occurrence.At(ast),
    r: &v: Vertex.Code<U> -> {v == mv(c) : Vertex.Code<U>}) ->
    VertexEntry<ast, rf, U, Graph.Code{Fn.Code{mv}, Fn.Code{me}}, c>:
  match r:
    case (+v, hv):
      VertexEntry{v, Equal.sym(Vertex.Code<U>, v, mv(c), hv)}

def vertex_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    gv: Graph.Valid(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
          RoleGraph(ast, rf), AmbientBinding.shape(U), m)) ->
    VertexEntry<ast, rf, U, m, c>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      match gv:
        case (vev, eev):
          vertex_entry_of_real(ast, rf, U, mv, me, c, vev(c))

def arrow_entry_of_edge_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    -mv: Occurrence.At(ast) -> Vertex.Code<U>,
    -me: RoleMapId(ast, rf) -> Arrow.Code<U>,
    +a: RoleMapId(ast, rf),
    r: &arr: Arrow.Code<U> ->
         ({arr == me(a) : Arrow.Code<U>} &
          ({Arrow.source(U, arr) == mv(role_source(ast, rf, a)) : Vertex.Code<U>} &
           {Arrow.target(U, arr) == mv(role_target(ast, rf, a)) : Vertex.Code<U>}))) ->
    ArrowEntry<ast, rf, U, Graph.Code{Fn.Code{mv}, Fn.Code{me}}, a>:
  match r:
    case (+arr, (ha, (hs, ht))):
      ArrowEntry{
        arr,
        Equal.sym(Arrow.Code<U>, arr, me(a), ha),
        Equal.sym(Vertex.Code<U>, Arrow.source(U, arr), mv(role_source(ast, rf, a)), hs),
        Equal.sym(Vertex.Code<U>, Arrow.target(U, arr), mv(role_target(ast, rf, a)), ht)
      }

def arrow_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +a: RoleMapId(ast, rf),
    gv: Graph.Valid(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
          RoleGraph(ast, rf), AmbientBinding.shape(U), m)) ->
    ArrowEntry<ast, rf, U, m, a>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      match gv:
        case (vev, eev):
          arrow_entry_of_edge_at(ast, rf, U, mv, me, a, eev(a))

def RoleGraphValid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  Graph.Valid(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
    RoleGraph(ast, rf), AmbientBinding.shape(U), m)

def RoleGraphValidOracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  @+k: Nat -> Invariance.Copies(RoleGraphValid(ast, rf, U, m), k)

def head_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_parent(ast, c) == b : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    HeadEntryBy(ast, rf, U, m, c, b, hb):
  match b:
    case False{}: Unit{}
    case True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{CompileBinding.enabled_for(has_parent(ast, c), hb)}}},
        gv)

def parent_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_parent(ast, c) == b : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    ParentEntryBy(ast, rf, U, m, c, b, hb):
  match b:
    case False{}: Unit{}
    case True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{CompileBinding.enabled_for(has_parent(ast, c), hb)}}},
        gv)

def deref_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +b: Bool, +hb: {has_ref(ast, c) == b : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    DerefEntryBy(ast, rf, U, m, c, b, hb):
  match b:
    case False{}: Unit{}
    case True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{CompileBinding.enabled_for(has_ref(ast, c), hb)}}},
        gv)

def target_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +bp: Bool, +hp: {has_parent(ast, c) == bp : Bool},
    +br: Bool, +hr: {has_ref(ast, c) == br : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    TargetEntryBy(ast, rf, U, m, c, bp, hp, br, hr):
  match bp br:
    case True{} True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{
          CompileBinding.enabled_for(has_parent(ast, c), hp),
          CompileBinding.enabled_for(has_ref(ast, c), hr)}}},
        gv)
    case True{} False{}: Unit{}
    case False{} True{}: Unit{}
    case False{} False{}: Unit{}

def incl_source_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    +bc: Bool, +hbc: {has_parent(ast, c) == bc : Bool},
    +bs: Bool, +hbs: {has_parent(ast, sup) == bs : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    InclSourceEntryBy(ast, rf, U, m, c, sup, hsup, bc, hbc, bs, hbs):
  match bc bs:
    case True{} True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
            Shared.Source{
              CompileBinding.enabled_for(has_parent(ast, c), hbc),
              CompileBinding.enabled_for(has_parent(ast, sup), hbs)})}},
        gv)
    case True{} False{}: Unit{}
    case False{} True{}: Unit{}
    case False{} False{}: Unit{}

def incl_target_entry_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast), +sup: Occurrence.At(ast),
    +hsup: {super_at(ast, c) == Some{sup} : Maybe<&2, Occurrence.At(ast)>},
    +bc: Bool, +hbc: {has_ref(ast, c) == bc : Bool},
    +bs: Bool, +hbs: {has_ref(ast, sup) == bs : Bool},
    gv: RoleGraphValid(ast, rf, U, m)) ->
    InclTargetEntryBy(ast, rf, U, m, c, sup, hsup, bc, hbc, bs, hbs):
  match bc bs:
    case True{} True{}:
      arrow_entry_of_valid(ast, rf, U, m,
        FamOcc.Inclusion{c, FamOcc.SelectedBox{
          cast_selected(ast, c, Some{sup}, super_at(ast, c),
            Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hsup),
            Shared.Target{
              CompileBinding.enabled_for(has_ref(ast, c), hbc),
              CompileBinding.enabled_for(has_ref(ast, sup), hbs)})}},
        gv)
    case True{} False{}: Unit{}
    case False{} True{}: Unit{}
    case False{} False{}: Unit{}

def incl_entries_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    +opt: Maybe<&2, Occurrence.At(ast)>,
    +hopt: {super_at(ast, c) == opt : Maybe<&2, Occurrence.At(ast)>},
    gv1: RoleGraphValid(ast, rf, U, m),
    gv2: RoleGraphValid(ast, rf, U, m),
    gv3: RoleGraphValid(ast, rf, U, m)) ->
    InclEntriesBy(ast, rf, U, m, c, opt, hopt):
  match opt:
    case None{}: Unit{}
    case Some{sup}:
      InclSomeEntries{
        arrow_entry_of_valid(ast, rf, U, m,
          FamOcc.Inclusion{c, FamOcc.SelectedBox{
            cast_selected(ast, c, Some{sup}, super_at(ast, c),
              Equal.sym(Maybe<&2, Occurrence.At(ast)>, super_at(ast, c), Some{sup}, hopt),
              Shared.Head{})}},
          gv1),
        incl_source_entry_of_valid(ast, rf, U, m, c, sup, hopt,
          has_parent(ast, c), {==}, has_parent(ast, sup), {==}, gv2),
        incl_target_entry_of_valid(ast, rf, U, m, c, sup, hopt,
          has_ref(ast, c), {==}, has_ref(ast, sup), {==}, gv3)
      }

def decl_entry_of_valid8(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +c: Occurrence.At(ast),
    gvs: Invariance.Copies(RoleGraphValid(ast, rf, U, m), 8n)) ->
    DeclEntry<ast, rf, U, m, c>:
  match gvs:
    case (g1, (g2, (g3, (g4, (g5, (g6, (g7, (g8, rest)))))))):
      DeclEntry{
        vertex_entry_of_valid(ast, rf, U, m, c, g1),
        head_entry_of_valid(ast, rf, U, m, c, has_parent(ast, c), {==}, g2),
        parent_entry_of_valid(ast, rf, U, m, c, has_parent(ast, c), {==}, g3),
        deref_entry_of_valid(ast, rf, U, m, c, has_ref(ast, c), {==}, g4),
        target_entry_of_valid(ast, rf, U, m, c, has_parent(ast, c), {==}, has_ref(ast, c), {==}, g5),
        incl_entries_of_valid(ast, rf, U, m, c, super_at(ast, c), {==}, g6, g7, g8)
      }

def mul8(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p: Nat.add(8n, mul8(p))

def entries_of_valid_step(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +p: Nat,
    +c: Occurrence.At(ast), +ct: Finite.Vec(Occurrence.At(ast), p),
    split: Invariance.Copies(RoleGraphValid(ast, rf, U, m), 8n) &
           Invariance.Copies(RoleGraphValid(ast, rf, U, m), mul8(p)),
    rec: Invariance.Copies(RoleGraphValid(ast, rf, U, m), mul8(p)) ->
         AllVecFor(Occurrence.At(ast), k => DeclEntry<ast, rf, U, m, k>, p, ct)) ->
    AllVecFor(Occurrence.At(ast), k => DeclEntry<ast, rf, U, m, k>, 1n+p, Finite.Cell{c, ct}):
  match split:
    case (g8, grest):
      Support.PairD{decl_entry_of_valid8(ast, rf, U, m, c, g8), rec(grest)}

def entries_of_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +k: Nat, +cs: Finite.Vec(Occurrence.At(ast), k),
    gvs: Invariance.Copies(RoleGraphValid(ast, rf, U, m), mul8(k))) ->
    AllVecFor(Occurrence.At(ast), d => DeclEntry<ast, rf, U, m, d>, k, cs):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c, ct}:
          entries_of_valid_step(ast, rf, U, m, p, c, ct,
            Invariance.split_copies(RoleGraphValid(ast, rf, U, m), 8n, mul8(p), gvs),
            grest => entries_of_valid(ast, rf, U, m, p, ct, grest))

def model_endpoints_of_valid_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    gvo: RoleGraphValidOracle(ast, rf, U, m)) -> ModelEndpoints<ast, rf, U, m>:
  +n: Nat = Core.entry_count(ast)
  ModelEndpoints{
    entries_of_valid(ast, rf, U, m, n, Core.indices_vec(n), gvo(mul8(n)))
  }

def interpret_ast_valid_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>, +k: Nat) ->
    Invariance.Copies(RoleGraphValid(ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      (Bridge.interpret_ast_graph_valid(ast, rf, U, s),
       interpret_ast_valid_copies(ast, rf, U, s, p))

# Automatic copyable ModelEndpoints for any Structural.Configuration interpretation.
# [proof->req~clafer-constraint-preservation~1]
def interpret_ast_endpoints(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>) ->
    ModelEndpoints<ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)>:
  model_endpoints_of_valid_oracle(ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s),
    k => interpret_ast_valid_copies(ast, rf, U, s, k))

def relabel_endpoints(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +ep: ModelEndpoints<ast, rf, U, m>) ->
    ModelEndpoints<ast, rf, U,
      Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        Groups.group_label(ast, rf), m)>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: ep

def unrelabel_endpoints(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +ep: ModelEndpoints<ast, rf, U,
           Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
             Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
             Groups.group_label(ast, rf), m)>) ->
    ModelEndpoints<ast, rf, U, m>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: ep

# Ambient admission of a role-graph model (vertex and arrow validity).
def VertexValidClause(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  @+c: Occurrence.At(ast) -> VertexValidAt(ast, rf, U, m, c)

def ArrowValidClause(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  @+a: RoleMapId(ast, rf) -> ArrowValidAt(ast, rf, U, m, a)

# [impl->req~clafer-constraint-preservation~1]
type ModelAdmitted<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -m: RoleModelCode(ast, rf, U)> is Type:
  ModelAdmitted{
    vertices: VertexValidClause(ast, rf, U, m),
    arrows: ArrowValidClause(ast, rf, U, m)
  }

def ModelAdmittedOracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  @+k: Nat -> Invariance.Copies(ModelAdmitted<ast, rf, U, m>, k)

def vertex_valid_of_ambient_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    -mv: Occurrence.At(ast) -> Vertex.Code<U>,
    -me: RoleMapId(ast, rf) -> Arrow.Code<U>,
    +c: Occurrence.At(ast),
    +obj: Vertex.Code<U>,
    obj_eq: {mv(c) == obj : Vertex.Code<U>},
    va: AmbientBinding.VertexAt(U, Occurrence.At(ast), Fn.Code{mv}, c)) ->
    Vertex.Valid(U, obj):
  match va:
    case (v, (eq, valid)):
      Vertex.transport_valid(U, v, obj, Equal.trans(Vertex.Code<U>, v, mv(c), obj, eq, obj_eq), valid)

def arrow_valid_of_ambient_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    -mv: Occurrence.At(ast) -> Vertex.Code<U>,
    -me: RoleMapId(ast, rf) -> Arrow.Code<U>,
    +a: RoleMapId(ast, rf),
    +arr: Arrow.Code<U>,
    arr_eq: {me(a) == arr : Arrow.Code<U>},
    ea: AmbientBinding.ArrowAt(U, RoleMapId(ast, rf), Fn.Code{me}, a)) ->
    Arrow.Valid(U, arr):
  match ea:
    case (a0, (eq, valid)):
      transport_arrow_valid(U, a0, arr, Equal.trans(Arrow.Code<U>, a0, me(a), arr, eq, arr_eq), valid)

def model_admitted_of_ambient(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    amb: AmbientBinding.Admission(U, Occurrence.At(ast), RoleMapId(ast, rf), m)) ->
    ModelAdmitted<ast, rf, U, m>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      match amb:
        case (va, ea):
          ModelAdmitted{
            c => obj => obj_eq => vertex_valid_of_ambient_at(ast, rf, U, mv, me, c, obj, obj_eq, va(c)),
            a => arr => arr_eq => arrow_valid_of_ambient_at(ast, rf, U, mv, me, a, arr, arr_eq, ea(a))
          }

# [proof->req~clafer-constraint-preservation~1]
def interpret_ast_admitted(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>,
    adm_v: Structural.Admitted(Core.entry_count(ast), U, s),
    adm_e1: Structural.Admitted(Core.entry_count(ast), U, s),
    adm_e2: Structural.Admitted(Core.entry_count(ast), U, s)) ->
    ModelAdmitted<ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)>:
  +n: Nat = Core.entry_count(ast)
  +ec: Core.Core<n> = Core.erase_code(ast, rf)
  ModelAdmitted{
    c => obj => obj_eq =>
      Vertex.transport_valid(U, Structural.head_fn_at(n, U, s, c), obj, obj_eq, adm_v(c)),
    a => arr => arr_eq =>
      transport_arrow_valid(U,
        Interpret.interpret_edge(n, U, ec, s, Bridge.ast_to_core_edge(ast, rf, a)),
        arr, arr_eq,
        Interpret.interpret_arrow_valid(n, U, ec, s, Bridge.ast_to_core_edge(ast, rf, a), adm_e1, adm_e2))
  }

def mul3(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p: Nat.add(3n, mul3(p))

def interpret_admitted_copies_step(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>, +p: Nat,
    split: Invariance.Copies(Structural.Admitted(Core.entry_count(ast), U, s), 3n) &
           Invariance.Copies(Structural.Admitted(Core.entry_count(ast), U, s), mul3(p)),
    rec: Invariance.Copies(Structural.Admitted(Core.entry_count(ast), U, s), mul3(p)) ->
         Invariance.Copies(ModelAdmitted<ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)>, p)) ->
    Invariance.Copies(ModelAdmitted<ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)>, 1n+p):
  match split:
    case ((a1, (a2, (a3, u))), rest):
      (interpret_ast_admitted(ast, rf, U, s, a1, a2, a3), rec(rest))

def interpret_admitted_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>, +k: Nat,
    adms: Invariance.Copies(Structural.Admitted(Core.entry_count(ast), U, s), mul3(k))) ->
    Invariance.Copies(ModelAdmitted<ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      interpret_admitted_copies_step(ast, rf, U, s, p,
        Invariance.split_copies(Structural.Admitted(Core.entry_count(ast), U, s), 3n, mul3(p), adms),
        rest => interpret_admitted_copies(ast, rf, U, s, p, rest))

def interpret_ast_admitted_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>,
    adm_o: @+k: Nat -> Invariance.Copies(Structural.Admitted(Core.entry_count(ast), U, s), k)) ->
    ModelAdmittedOracle(ast, rf, U, Bridge.interpret_ast_code(ast, rf, U, s)):
  k => interpret_admitted_copies(ast, rf, U, s, k, adm_o(mul3(k)))

def relabel_model_admitted(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    ma: ModelAdmitted<ast, rf, U, m>) ->
    ModelAdmitted<ast, rf, U,
      Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        Groups.group_label(ast, rf), m)>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: ma

def relabel_model_admitted_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(ModelAdmitted<ast, rf, U, m>, k)) ->
    Invariance.Copies(
      ModelAdmitted<ast, rf, U,
        Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
          Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
          Groups.group_label(ast, rf), m)>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (relabel_model_admitted(ast, rf, U, m, hd),
           relabel_model_admitted_copies(ast, rf, U, m, p, tl))

def relabel_model_admitted_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    mao: ModelAdmittedOracle(ast, rf, U, m)) ->
    ModelAdmittedOracle(ast, rf, U,
      Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        Groups.group_label(ast, rf), m)):
  k => relabel_model_admitted_copies(ast, rf, U, m, k, mao(k))

def unrelabel_model_admitted(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    ma: ModelAdmitted<ast, rf, U,
          Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
            Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
            Groups.group_label(ast, rf), m)>) ->
    ModelAdmitted<ast, rf, U, m>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: ma

def unrelabel_model_admitted_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(
          ModelAdmitted<ast, rf, U,
            Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
              Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
              Groups.group_label(ast, rf), m)>, k)) ->
    Invariance.Copies(ModelAdmitted<ast, rf, U, m>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (unrelabel_model_admitted(ast, rf, U, m, hd),
           unrelabel_model_admitted_copies(ast, rf, U, m, p, tl))

def unrelabel_model_admitted_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    mao: ModelAdmittedOracle(ast, rf, U,
           Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
             Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
             Groups.group_label(ast, rf), m))) ->
    ModelAdmittedOracle(ast, rf, U, m):
  k => unrelabel_model_admitted_copies(ast, rf, U, m, k, mao(k))

# ============================================================================
# Section 3: Admissibility & Local-Bank Inclusion Discharge
# ============================================================================

def InclusionClause(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  @+c: Occurrence.At(ast) ->
    @+sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c,
             Family.super(Occurrence.At(ast), CompileFamily.row_at(ast, c))) ->
    EdgeInclusionAt(ast, rf, U, m, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}})

def IntegerClause(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U)) -> Type:
  @+c: Occurrence.At(ast) ->
    {Syntax.origin(Occurrence.declaration(ast, c)) == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin} ->
    VertexIntExtentAt(ast, rf, U, r, m, c)

# Integer-domain realization and actual inclusion meanings are admissibility
# conditions, independent of truth of authored bodies.
# Mirrors Clafer.Compile.ConstraintMeaning.Admissible (SoSyM §6.2.2–5, B.4–B.5, D.4).
# [impl->req~clafer-constraint-preservation~1]
type Admissible<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -r: R.Code<U>, -m: RoleModelCode(ast, rf, U)> is Type:
  Admissible{
    inclusions: InclusionClause(ast, rf, U, m),
    integers: IntegerClause(ast, rf, U, r, m)
  }

def AdmissibleOracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U)) -> Type:
  @+k: Nat -> Invariance.Copies(Admissible<ast, rf, U, r, m>, k)

def admissible_inclusions(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    h: Admissible<ast, rf, U, r, m>) -> InclusionClause(ast, rf, U, m):
  match h:
    case Admissible{incs, ints}: incs

def admissible_integers(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    h: Admissible<ast, rf, U, r, m>) -> IntegerClause(ast, rf, U, r, m):
  match h:
    case Admissible{incs, ints}: ints

def relabel_admissible(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    h: Admissible<ast, rf, U, r, m>) ->
    Admissible<ast, rf, U, r,
      Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        Groups.group_label(ast, rf), m)>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: h

def relabel_admissible_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(Admissible<ast, rf, U, r, m>, k)) ->
    Invariance.Copies(
      Admissible<ast, rf, U, r,
        Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
          Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
          Groups.group_label(ast, rf), m)>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (relabel_admissible(ast, rf, U, r, m, hd),
           relabel_admissible_copies(ast, rf, U, r, m, p, tl))

def relabel_admissible_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    ao: AdmissibleOracle(ast, rf, U, r, m)) ->
    AdmissibleOracle(ast, rf, U, r,
      Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        Groups.group_label(ast, rf), m)):
  k => relabel_admissible_copies(ast, rf, U, r, m, k, ao(k))

def unrelabel_admissible(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    h: Admissible<ast, rf, U, r,
         Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
           Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
           Groups.group_label(ast, rf), m)>) ->
    Admissible<ast, rf, U, r, m>:
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}: h

def unrelabel_admissible_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(
          Admissible<ast, rf, U, r,
            Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
              Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
              Groups.group_label(ast, rf), m)>, k)) ->
    Invariance.Copies(Admissible<ast, rf, U, r, m>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (unrelabel_admissible(ast, rf, U, r, m, hd),
           unrelabel_admissible_copies(ast, rf, U, r, m, p, tl))

def unrelabel_admissible_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    ao: AdmissibleOracle(ast, rf, U, r,
          Graph.compose(Occurrence.At(ast), RoleMapId(ast, rf),
            Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
            Groups.group_label(ast, rf), m))) ->
    AdmissibleOracle(ast, rf, U, r, m):
  k => unrelabel_admissible_copies(ast, rf, U, r, m, k, ao(k))

# LocalBank IsModel directly on the compiled AST family (localFormulas (family i)).
def LocalASTIsModel(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U)) -> Type:
  Model.IsModel(
    Builtin.Symbol, Arity.vertices, Arity.edges, Arity.shape,
    Occurrence.At(ast), RoleMapId(ast, rf),
    Vertex.Code<U>, Arrow.Code<U>,
    RoleGraph(ast, rf),
    BankCode.Member(Occurrence.At(ast), Occurrence.At(ast),
      RoleMapId(ast, rf),
      LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>,
      Builtin.Symbol, Arity.vertices, Arity.edges,
      LocalBank.code(Occurrence.At(ast), CompileFamily.family_code(ast, rf))),
    Concrete.Meaning(U),
    m)

def reflect_local_ast_inclusion_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +c: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    +arr: Arrow.Code<U>,
    arr_eq: GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
              m, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}, arr),
    hm: LocalASTIsModel(ast, rf, U, m)) ->
    Binding.ArrowInclusion(U, arr):
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      +a: RoleMapId(ast, rf) = FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}
      +lid: LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)> =
        LocalId.Inclusion{c, FamOcc.SelectedBox{sel}}
      +b: Graph.Code<Arity.Unary, Unit, Occurrence.At(ast), RoleMapId(ast, rf)> =
        SchemaArrow.inclusion(Builtin.Symbol, Arity.vertices, Arity.edges, Builtins.include,
          Occurrence.At(ast), RoleMapId(ast, rf), Builtins.code(),
          RoleGraph(ast, rf), a)
      +f: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges, Occurrence.At(ast), RoleMapId(ast, rf)> =
        Formula.Formula{Builtin.Inclusion{}, b}
      sat: Concrete.Meaning(U, Builtin.Inclusion{},
             Graph.compose(Arity.Unary, Unit, Occurrence.At(ast), RoleMapId(ast, rf),
               Vertex.Code<U>, Arrow.Code<U>, b, Graph.Code{Fn.Code{mv}, Fn.Code{me}})) =
        hm(Builtin.Inclusion{}, b,
          (Bridge.ast_local_formula_valid(ast, rf, lid),
           BankCode.contains(Occurrence.At(ast), Occurrence.At(ast),
             RoleMapId(ast, rf),
             LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>,
             Builtin.Symbol, Arity.vertices, Arity.edges,
             LocalBank.code(Occurrence.At(ast), CompileFamily.family_code(ast, rf)),
             lid, f, {==})))
      bridge_to_binding_arrow_inclusion(U, arr,
        Bridge.reflect_inclusion(U,
          Graph.compose(Arity.Unary, Unit, Occurrence.At(ast), RoleMapId(ast, rf),
            Vertex.Code<U>, Arrow.Code<U>, b, Graph.Code{Fn.Code{mv}, Fn.Code{me}}),
          arr, Equal.sym(Arrow.Code<U>, me(a), arr, arr_eq), sat))

# Local generation discharges the inclusion part of admissibility. Primitive
# realization remains explicit: structural names do not identify a value domain.
# Mirrors Clafer.Compile.ConstraintMeaning.admissible_of_local.
# [proof->req~clafer-constraint-preservation~1]
def admissible_of_local(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    hm: LocalASTIsModel(ast, rf, U, m),
    hi: IntegerClause(ast, rf, U, r, m)) -> Admissible<ast, rf, U, r, m>:
  Admissible{
    c => sel => arr => arr_eq =>
      reflect_local_ast_inclusion_at(ast, rf, U, m, c, sel, arr, arr_eq, hm),
    hi
  }

def admissible_of_local_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +k: Nat,
    hms: Invariance.Copies(LocalASTIsModel(ast, rf, U, m), k),
    his: Invariance.Copies(IntegerClause(ast, rf, U, r, m), k)) ->
    Invariance.Copies(Admissible<ast, rf, U, r, m>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match hms:
        case (hm, hmt):
          match his:
            case (hi, hit):
              (admissible_of_local(ast, rf, U, r, m, hm, hi),
               admissible_of_local_copies(ast, rf, U, r, m, p, hmt, hit))

def admissible_of_local_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    hmo: @+k: Nat -> Invariance.Copies(LocalASTIsModel(ast, rf, U, m), k),
    hio: @+k: Nat -> Invariance.Copies(IntegerClause(ast, rf, U, r, m), k)) ->
    AdmissibleOracle(ast, rf, U, r, m):
  k => admissible_of_local_copies(ast, rf, U, r, m, k, hmo(k), hio(k))

# Direct discharge from Bridge.LocalIsModel on Interpret.interpret_code for
# any Structural.Configuration.
def reflect_core_local_inclusion_sbox(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast), U>,
    +c: Occurrence.At(ast),
    +sbox: FamOcc.SelectedBox<Occurrence.At(ast), Core.row_fn(Core.entry_count(ast), Core.erase_code(ast, rf)), c>,
    +arr: Arrow.Code<U>,
    arr_eq: {Interpret.inclusion_arrow(Core.entry_count(ast), U, Core.erase_code(ast, rf), s, c, sbox) == arr : Arrow.Code<U>},
    hm: Bridge.LocalIsModel(Core.entry_count(ast), U, Core.erase_code(ast, rf),
          Interpret.interpret_code(Core.entry_count(ast), U, Core.erase_code(ast, rf), s))) ->
    Binding.ArrowInclusion(U, arr):
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +n: Nat = Core.entry_count(ast)
      +ec: Core.Core<n> = Core.erase_code(ast, rf)
      +a0: Arrow.Code<U> = Interpret.inclusion_arrow(n, U, ec, s, c, FamOcc.SelectedBox{slot})
      transport_arrow_inclusion(U, a0, arr, arr_eq,
        bridge_to_binding_arrow_inclusion(U, a0,
          Bridge.bh_reflect_slot(n, U, ec, s, c, slot,
            Bridge.bh_holds_slot(n, U, ec, s, c, slot, hm))))

# [proof->req~clafer-constraint-preservation~1]
def admissible_of_core_local(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>,
    +s: Structural.Configuration<Core.entry_count(ast), U>,
    hm: Bridge.LocalIsModel(Core.entry_count(ast), U, Core.erase_code(ast, rf),
          Interpret.interpret_code(Core.entry_count(ast), U, Core.erase_code(ast, rf), s)),
    hi: IntegerClause(ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s))) ->
    Admissible<ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s)>:
  Admissible{
    c => sel => arr => arr_eq =>
      reflect_core_local_inclusion_sbox(ast, rf, U, s, c,
        Bridge.ast_to_core_selected(ast, rf, c, FamOcc.SelectedBox{sel}), arr, arr_eq, hm),
    hi
  }

def admissible_of_core_local_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>,
    +s: Structural.Configuration<Core.entry_count(ast), U>, +k: Nat,
    hms: Invariance.Copies(
           Bridge.LocalIsModel(Core.entry_count(ast), U, Core.erase_code(ast, rf),
             Interpret.interpret_code(Core.entry_count(ast), U, Core.erase_code(ast, rf), s)), k),
    his: Invariance.Copies(IntegerClause(ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s)), k)) ->
    Invariance.Copies(Admissible<ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s)>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match hms:
        case (hm, hmt):
          match his:
            case (hi, hit):
              (admissible_of_core_local(ast, rf, U, r, s, hm, hi),
               admissible_of_core_local_copies(ast, rf, U, r, s, p, hmt, hit))

def admissible_of_core_local_oracle(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>,
    +s: Structural.Configuration<Core.entry_count(ast), U>,
    hmo: @+k: Nat -> Invariance.Copies(
           Bridge.LocalIsModel(Core.entry_count(ast), U, Core.erase_code(ast, rf),
             Interpret.interpret_code(Core.entry_count(ast), U, Core.erase_code(ast, rf), s)), k),
    hio: @+k: Nat -> Invariance.Copies(
           IntegerClause(ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s)), k)) ->
    AdmissibleOracle(ast, rf, U, r, Bridge.interpret_ast_code(ast, rf, U, s)):
  k => admissible_of_core_local_copies(ast, rf, U, r, s, k, hmo(k), hio(k))

# ============================================================================
# Section 4: Identity Resolution Laws
# ============================================================================

# [proof->req~clafer-constraint-preservation~1]
def vertex_same_id(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +w: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    h: {Support.class_id(CompileBinding.support_at(ast, att, q), v) ==
        Support.class_id(CompileBinding.support_at(ast, att, q), w) : Context.DeclId}) ->
    {CompileBinding.vertex(ast, att, q, v) ==
     CompileBinding.vertex(ast, att, q, w) : Occurrence.At(ast)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  Lookup.source_id_injective_cert(ast, hnodup,
    CompileBinding.vertex(ast, att, q, v),
    CompileBinding.vertex(ast, att, q, w),
    Equal.trans(Context.DeclId,
      Lookup.source_id(ast, CompileBinding.vertex(ast, att, q, v)),
      Support.class_id(s, v),
      Lookup.source_id(ast, CompileBinding.vertex(ast, att, q, w)),
      CompileBinding.vertex_id(ast, att, q, v),
      Equal.trans(Context.DeclId,
        Support.class_id(s, v),
        Support.class_id(s, w),
        Lookup.source_id(ast, CompileBinding.vertex(ast, att, q, w)),
        h,
        Equal.sym(Context.DeclId,
          Lookup.source_id(ast, CompileBinding.vertex(ast, att, q, w)),
          Support.class_id(s, w),
          CompileBinding.vertex_id(ast, att, q, w)))))

# [proof->req~clafer-constraint-preservation~1]
def map_owner_same_id(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q)),
    +f: Support.Edge(CompileBinding.support_at(ast, att, q)),
    h: {Support.map_owner(CompileBinding.support_at(ast, att, q), e) ==
        Support.map_owner(CompileBinding.support_at(ast, att, q), f) : Context.DeclId}) ->
    {CompileBinding.map_owner(ast, att, q, e) ==
     CompileBinding.map_owner(ast, att, q, f) : Occurrence.At(ast)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  Lookup.source_id_injective_cert(ast, hnodup,
    CompileBinding.map_owner(ast, att, q, e),
    CompileBinding.map_owner(ast, att, q, f),
    Equal.trans(Context.DeclId,
      Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, e)),
      Support.map_owner(s, e),
      Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, f)),
      CompileBinding.map_owner_id(ast, att, q, e),
      Equal.trans(Context.DeclId,
        Support.map_owner(s, e),
        Support.map_owner(s, f),
        Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, f)),
        h,
        Equal.sym(Context.DeclId,
          Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, f)),
          Support.map_owner(s, f),
          CompileBinding.map_owner_id(ast, att, q, f)))))

def map_kind_tag(k: Support.MapKind) -> Nat:
  match k:
    case Support.HeadKind{}: 0n
    case Support.ParentKind{}: 1n
    case Support.DereferenceKind{}: 2n
    case Support.TargetKind{}: 3n
    case Support.InclusionKind{}: 4n

def nat_eq_bool(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 1n+p 1n+q: nat_eq_bool(p, q)
    case _ _: False{}

def map_kind_eq_bool(k1: Support.MapKind, k2: Support.MapKind) -> Bool:
  nat_eq_bool(map_kind_tag(k1), map_kind_tag(k2))

def map_kind_eq_refl(+k: Support.MapKind) -> {map_kind_eq_bool(k, k) == True{} : Bool}:
  match k:
    case Support.HeadKind{}: {==}
    case Support.ParentKind{}: {==}
    case Support.DereferenceKind{}: {==}
    case Support.TargetKind{}: {==}
    case Support.InclusionKind{}: {==}

def map_kind_absurd(-R: Type, +k1: Support.MapKind, +k2: Support.MapKind,
    neq: {map_kind_eq_bool(k1, k2) == False{} : Bool},
    eq: {k1 == k2 : Support.MapKind}) -> R:
  Index.absurd(R,
    Logic.false_true(
      Equal.trans(Bool, False{}, map_kind_eq_bool(k1, k2), True{},
        Equal.sym(Bool, map_kind_eq_bool(k1, k2), False{}, neq),
        Equal.trans(Bool, map_kind_eq_bool(k1, k2), map_kind_eq_bool(k1, k1), True{},
          Equal.cong(Support.MapKind, Bool, x => map_kind_eq_bool(k1, x), k2, k1,
            Equal.sym(Support.MapKind, k1, k2, eq)),
          map_kind_eq_refl(k1)))))

def map_kind_absurd_arrow_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    -a1: RoleMapId(ast, rf), -a2: RoleMapId(ast, rf),
    +k1: Support.MapKind, +k2: Support.MapKind,
    neq: {map_kind_eq_bool(k1, k2) == False{} : Bool},
    eq: {k1 == k2 : Support.MapKind}) -> {a1 == a2 : RoleMapId(ast, rf)}:
  map_kind_absurd({a1 == a2 : RoleMapId(ast, rf)}, k1, k2, neq, eq)

def head_selected_same(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    +m: Maybe<&2, C>, -y1: C, -y2: C,
    hm1: {m == Some{y1} : Maybe<&2, C>},
    hm2: {m == Some{y2} : Maybe<&2, C>}) ->
    {CompileBinding.head_selected_for(C, lookup, c, m, y1, hm1) ==
     CompileBinding.head_selected_for(C, lookup, c, m, y2, hm2) :
     FamOcc.Selected(C, lookup, c, m)}:
  match m:
    case None{}:
      Lookup.none_some_absurd(C,
        {CompileBinding.head_selected_for(C, lookup, c, None{}, y1, hm1) ==
         CompileBinding.head_selected_for(C, lookup, c, None{}, y2, hm2) : Empty},
        y1, hm1)
    case Some{s}: {==}

def bound_arrow_same_fields(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +o1: Context.DeclId, +k1: Support.MapKind,
    +s1: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +d1: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +n1: Name.Name,
    +o2: Context.DeclId, +k2: Support.MapKind,
    +s2: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +d2: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +n2: Name.Name,
    +hk: {k1 == k2 : Support.MapKind},
    +spec1: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c,
              Support.MapRef{o1, k1, s1, d1, n1}),
    +spec2: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c,
              Support.MapRef{o2, k2, s2, d2, n2})) ->
    {CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c,
       Support.MapRef{o1, k1, s1, d1, n1}, spec1) ==
     CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c,
       Support.MapRef{o2, k2, s2, d2, n2}, spec2) : RoleMapId(ast, rf)}:
  match k1 k2:
    case Support.HeadKind{} Support.HeadKind{}:
      match spec1 spec2:
        case Support.PairD{hp1, ht1} Support.PairD{hp2, ht2}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +x1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, s1)
          +x2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, s2)
          +hp_id1: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, x1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, s1)}, Some{Lookup.source_id(ast, x1)}, hp1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, s1), Lookup.source_id(ast, x1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, x1), Support.class_id(s, s1),
                  CompileBinding.vertex_id(ast, att, q, s1))))
          +hp_id2: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, x2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, s2)}, Some{Lookup.source_id(ast, x2)}, hp2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, s2), Lookup.source_id(ast, x2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, x2), Support.class_id(s, s2),
                  CompileBinding.vertex_id(ast, att, q, s2))))
          +e1: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), x1,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, x1, hp_id1)))
          +e2: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), x2,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, x2, hp_id2)))
          Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Ordinary{c, Family.MapBox{Slots.HeadMap{x}}},
            e1, e2, enabled_unique(has_parent(ast, c), e1, e2))
    case Support.ParentKind{} Support.ParentKind{}:
      match spec1 spec2:
        case Support.PairD{hs1, hp1} Support.PairD{hs2, hp2}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +y1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d1)
          +y2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d2)
          +hp_id1: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, y1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, d1)}, Some{Lookup.source_id(ast, y1)}, hp1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d1), Lookup.source_id(ast, y1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y1), Support.class_id(s, d1),
                  CompileBinding.vertex_id(ast, att, q, d1))))
          +hp_id2: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, y2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, d2)}, Some{Lookup.source_id(ast, y2)}, hp2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d2), Lookup.source_id(ast, y2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y2), Support.class_id(s, d2),
                  CompileBinding.vertex_id(ast, att, q, d2))))
          +e1: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y1,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, y1, hp_id1)))
          +e2: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y2,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, y2, hp_id2)))
          Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Ordinary{c, Family.MapBox{Slots.ParentMap{x}}},
            e1, e2, enabled_unique(has_parent(ast, c), e1, e2))
    case Support.DereferenceKind{} Support.DereferenceKind{}:
      match spec1 spec2:
        case Support.PairD{hs1, ht1} Support.PairD{hs2, ht2}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +y1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d1)
          +y2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d2)
          +ht_id1: {Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))) == Some{Lookup.source_id(ast, y1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))),
              Some{Support.class_id(s, d1)}, Some{Lookup.source_id(ast, y1)}, ht1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d1), Lookup.source_id(ast, y1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y1), Support.class_id(s, d1),
                  CompileBinding.vertex_id(ast, att, q, d1))))
          +ht_id2: {Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))) == Some{Lookup.source_id(ast, y2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))),
              Some{Support.class_id(s, d2)}, Some{Lookup.source_id(ast, y2)}, ht2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d2), Lookup.source_id(ast, y2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y2), Support.class_id(s, d2),
                  CompileBinding.vertex_id(ast, att, q, d2))))
          +e1: Slots.Enabled(has_ref(ast, c)) =
            CompileBinding.enabled_for(has_ref(ast, c),
              CompileBinding.ref_flag_of_target(Occurrence.At(ast),
                Family.reference(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y1,
                CompileFamily.target_id_to_eq(ast, rf, hnodup, c, y1, ht_id1)))
          +e2: Slots.Enabled(has_ref(ast, c)) =
            CompileBinding.enabled_for(has_ref(ast, c),
              CompileBinding.ref_flag_of_target(Occurrence.At(ast),
                Family.reference(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y2,
                CompileFamily.target_id_to_eq(ast, rf, hnodup, c, y2, ht_id2)))
          Equal.cong(Slots.Enabled(has_ref(ast, c)), RoleMapId(ast, rf),
            x => FamOcc.Ordinary{c, Family.MapBox{Slots.DereferenceMap{x}}},
            e1, e2, enabled_unique(has_ref(ast, c), e1, e2))
    case Support.TargetKind{} Support.TargetKind{}:
      match spec1 spec2:
        case Support.PairD{hp1, ht1} Support.PairD{hp2, ht2}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +x1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, s1)
          +y1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d1)
          +x2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, s2)
          +y2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d2)
          +hp_id1: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, x1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, s1)}, Some{Lookup.source_id(ast, x1)}, hp1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, s1), Lookup.source_id(ast, x1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, x1), Support.class_id(s, s1),
                  CompileBinding.vertex_id(ast, att, q, s1))))
          +hp_id2: {Occurrence.parent(ast, c) == Some{Lookup.source_id(ast, x2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Occurrence.parent(ast, c),
              Some{Support.class_id(s, s2)}, Some{Lookup.source_id(ast, x2)}, hp2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, s2), Lookup.source_id(ast, x2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, x2), Support.class_id(s, s2),
                  CompileBinding.vertex_id(ast, att, q, s2))))
          +ht_id1: {Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))) == Some{Lookup.source_id(ast, y1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))),
              Some{Support.class_id(s, d1)}, Some{Lookup.source_id(ast, y1)}, ht1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d1), Lookup.source_id(ast, y1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y1), Support.class_id(s, d1),
                  CompileBinding.vertex_id(ast, att, q, d1))))
          +ht_id2: {Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))) == Some{Lookup.source_id(ast, y2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.target(Syntax.reference(Occurrence.declaration(ast, c))),
              Some{Support.class_id(s, d2)}, Some{Lookup.source_id(ast, y2)}, ht2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d2), Lookup.source_id(ast, y2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y2), Support.class_id(s, d2),
                  CompileBinding.vertex_id(ast, att, q, d2))))
          +ep1: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), x1,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, x1, hp_id1)))
          +ep2: Slots.Enabled(has_parent(ast, c)) =
            CompileBinding.enabled_for(has_parent(ast, c),
              CompileBinding.parent_present_of_some(Occurrence.At(ast),
                Family.parent(Occurrence.At(ast), CompileFamily.row_at(ast, c)), x2,
                CompileFamily.parent_id_to_eq(ast, rf, hnodup, c, x2, hp_id2)))
          +er1: Slots.Enabled(has_ref(ast, c)) =
            CompileBinding.enabled_for(has_ref(ast, c),
              CompileBinding.ref_flag_of_target(Occurrence.At(ast),
                Family.reference(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y1,
                CompileFamily.target_id_to_eq(ast, rf, hnodup, c, y1, ht_id1)))
          +er2: Slots.Enabled(has_ref(ast, c)) =
            CompileBinding.enabled_for(has_ref(ast, c),
              CompileBinding.ref_flag_of_target(Occurrence.At(ast),
                Family.reference(Occurrence.At(ast), CompileFamily.row_at(ast, c)), y2,
                CompileFamily.target_id_to_eq(ast, rf, hnodup, c, y2, ht_id2)))
          Equal.trans(RoleMapId(ast, rf),
            FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{ep1, er1}}},
            FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{ep2, er1}}},
            FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{ep2, er2}}},
            Equal.cong(Slots.Enabled(has_parent(ast, c)), RoleMapId(ast, rf),
              x => FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{x, er1}}},
              ep1, ep2, enabled_unique(has_parent(ast, c), ep1, ep2)),
            Equal.cong(Slots.Enabled(has_ref(ast, c)), RoleMapId(ast, rf),
              y => FamOcc.Ordinary{c, Family.MapBox{Slots.TargetMap{ep2, y}}},
              er1, er2, enabled_unique(has_ref(ast, c), er1, er2)))
    case Support.InclusionKind{} Support.InclusionKind{}:
      match spec1 spec2:
        case Support.PairD{hs1, hsup1} Support.PairD{hs2, hsup2}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +y1: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d1)
          +y2: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, d2)
          +hsup_id1: {Syntax.super(Occurrence.declaration(ast, c)) == Some{Lookup.source_id(ast, y1)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.super(Occurrence.declaration(ast, c)),
              Some{Support.class_id(s, d1)}, Some{Lookup.source_id(ast, y1)}, hsup1,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d1), Lookup.source_id(ast, y1),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y1), Support.class_id(s, d1),
                  CompileBinding.vertex_id(ast, att, q, d1))))
          +hsup_id2: {Syntax.super(Occurrence.declaration(ast, c)) == Some{Lookup.source_id(ast, y2)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.super(Occurrence.declaration(ast, c)),
              Some{Support.class_id(s, d2)}, Some{Lookup.source_id(ast, y2)}, hsup2,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, d2), Lookup.source_id(ast, y2),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y2), Support.class_id(s, d2),
                  CompileBinding.vertex_id(ast, att, q, d2))))
          +hs_eq1: Family.SuperAt(Occurrence.At(ast), CompileFamily.family_code(ast, rf), c, Some{y1}) =
            CompileFamily.super_id_to_eq(ast, rf, hnodup, c, y1, hsup_id1)
          +hs_eq2: Family.SuperAt(Occurrence.At(ast), CompileFamily.family_code(ast, rf), c, Some{y2}) =
            CompileFamily.super_id_to_eq(ast, rf, hnodup, c, y2, hsup_id2)
          Equal.cong(
            FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
            RoleMapId(ast, rf),
            sel => FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}},
            CompileBinding.head_selected_for(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c), y1, hs_eq1),
            CompileBinding.head_selected_for(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c), y2, hs_eq2),
            head_selected_same(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c), y1, y2, hs_eq1, hs_eq2))
    case Support.HeadKind{} Support.ParentKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.HeadKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.ParentKind{}, s2, d2, n2}, spec2), Support.HeadKind{}, Support.ParentKind{}, {==}, hk)
    case Support.HeadKind{} Support.DereferenceKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.HeadKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.DereferenceKind{}, s2, d2, n2}, spec2), Support.HeadKind{}, Support.DereferenceKind{}, {==}, hk)
    case Support.HeadKind{} Support.TargetKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.HeadKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.TargetKind{}, s2, d2, n2}, spec2), Support.HeadKind{}, Support.TargetKind{}, {==}, hk)
    case Support.HeadKind{} Support.InclusionKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.HeadKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.InclusionKind{}, s2, d2, n2}, spec2), Support.HeadKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.ParentKind{} Support.HeadKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.ParentKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.HeadKind{}, s2, d2, n2}, spec2), Support.ParentKind{}, Support.HeadKind{}, {==}, hk)
    case Support.ParentKind{} Support.DereferenceKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.ParentKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.DereferenceKind{}, s2, d2, n2}, spec2), Support.ParentKind{}, Support.DereferenceKind{}, {==}, hk)
    case Support.ParentKind{} Support.TargetKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.ParentKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.TargetKind{}, s2, d2, n2}, spec2), Support.ParentKind{}, Support.TargetKind{}, {==}, hk)
    case Support.ParentKind{} Support.InclusionKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.ParentKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.InclusionKind{}, s2, d2, n2}, spec2), Support.ParentKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.DereferenceKind{} Support.HeadKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.DereferenceKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.HeadKind{}, s2, d2, n2}, spec2), Support.DereferenceKind{}, Support.HeadKind{}, {==}, hk)
    case Support.DereferenceKind{} Support.ParentKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.DereferenceKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.ParentKind{}, s2, d2, n2}, spec2), Support.DereferenceKind{}, Support.ParentKind{}, {==}, hk)
    case Support.DereferenceKind{} Support.TargetKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.DereferenceKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.TargetKind{}, s2, d2, n2}, spec2), Support.DereferenceKind{}, Support.TargetKind{}, {==}, hk)
    case Support.DereferenceKind{} Support.InclusionKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.DereferenceKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.InclusionKind{}, s2, d2, n2}, spec2), Support.DereferenceKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.TargetKind{} Support.HeadKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.TargetKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.HeadKind{}, s2, d2, n2}, spec2), Support.TargetKind{}, Support.HeadKind{}, {==}, hk)
    case Support.TargetKind{} Support.ParentKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.TargetKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.ParentKind{}, s2, d2, n2}, spec2), Support.TargetKind{}, Support.ParentKind{}, {==}, hk)
    case Support.TargetKind{} Support.DereferenceKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.TargetKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.DereferenceKind{}, s2, d2, n2}, spec2), Support.TargetKind{}, Support.DereferenceKind{}, {==}, hk)
    case Support.TargetKind{} Support.InclusionKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.TargetKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.InclusionKind{}, s2, d2, n2}, spec2), Support.TargetKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.InclusionKind{} Support.HeadKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.InclusionKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.HeadKind{}, s2, d2, n2}, spec2), Support.InclusionKind{}, Support.HeadKind{}, {==}, hk)
    case Support.InclusionKind{} Support.ParentKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.InclusionKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.ParentKind{}, s2, d2, n2}, spec2), Support.InclusionKind{}, Support.ParentKind{}, {==}, hk)
    case Support.InclusionKind{} Support.DereferenceKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.InclusionKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.DereferenceKind{}, s2, d2, n2}, spec2), Support.InclusionKind{}, Support.DereferenceKind{}, {==}, hk)
    case Support.InclusionKind{} Support.TargetKind{}: map_kind_absurd_arrow_eq(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o1, Support.InclusionKind{}, s1, d1, n1}, spec1), CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{o2, Support.TargetKind{}, s2, d2, n2}, spec2), Support.InclusionKind{}, Support.TargetKind{}, {==}, hk)

def bound_arrow_same_ref(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +r1: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +r2: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +hk: {Support.ref_kind(Support.class_count(CompileBinding.support_at(ast, att, q)), r1) ==
          Support.ref_kind(Support.class_count(CompileBinding.support_at(ast, att, q)), r2) : Support.MapKind},
    +spec1: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c, r1),
    +spec2: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c, r2)) ->
    {CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, r1, spec1) ==
     CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, r2, spec2) : RoleMapId(ast, rf)}:
  match r1 r2:
    case Support.MapRef{o1, k1, s1, d1, n1} Support.MapRef{o2, k2, s2, d2, n2}:
      bound_arrow_same_fields(ast, rf, hnodup, att, q, c,
        o1, k1, s1, d1, n1, o2, k2, s2, d2, n2, hk, spec1, spec2)

def bound_arrow_same_ref_cast(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c1: Occurrence.At(ast), +c2: Occurrence.At(ast),
    hc: {c1 == c2 : Occurrence.At(ast)},
    +r1: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +r2: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +hk: {Support.ref_kind(Support.class_count(CompileBinding.support_at(ast, att, q)), r1) ==
          Support.ref_kind(Support.class_count(CompileBinding.support_at(ast, att, q)), r2) : Support.MapKind},
    +spec1: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c1, r1)) ->
    @+spec2: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c2, r2) ->
    {CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c1, r1, spec1) ==
     CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c2, r2, spec2) : RoleMapId(ast, rf)}:
  %hc : @+spec2: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), _, r2) ->
    {CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c1, r1, spec1) ==
     CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, _, r2, spec2) : RoleMapId(ast, rf)}
  spec2 => bound_arrow_same_ref(ast, rf, hnodup, att, q, c1, r1, r2, hk, spec1, spec2)

# Repeated occurrences resolve to the very same allocated map, independently
# of their display labels and occurrence positions.
# Mirrors Clafer.Compile.ConstraintMeaning.boundArrow_same_id.
# [proof->req~clafer-constraint-preservation~1]
def bound_arrow_same_id(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q)),
    +f: Support.Edge(CompileBinding.support_at(ast, att, q)),
    ho: {Support.map_owner(CompileBinding.support_at(ast, att, q), e) ==
         Support.map_owner(CompileBinding.support_at(ast, att, q), f) : Context.DeclId},
    hk: {Support.map_kind(CompileBinding.support_at(ast, att, q), e) ==
         Support.map_kind(CompileBinding.support_at(ast, att, q), f) : Support.MapKind}) ->
    {CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e) ==
     CompileBinding.bound_arrow(ast, rf, hnodup, att, q, f) : RoleMapId(ast, rf)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  bound_arrow_same_ref_cast(ast, rf, hnodup, att, q,
    CompileBinding.map_owner(ast, att, q, e),
    CompileBinding.map_owner(ast, att, q, f),
    map_owner_same_id(ast, hnodup, att, q, e, f, ho),
    Support.map_ref(s, e), Support.map_ref(s, f), hk,
    CompileBinding.map_spec(ast, hnodup, att, q, e))(
    CompileBinding.map_spec(ast, hnodup, att, q, f))

def vertex_integer_of_origin(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    io: SupportRes.IntOrigin<ast, Support.class_id(CompileBinding.support_at(ast, att, q), v)>) ->
    {Syntax.origin(Occurrence.declaration(ast, CompileBinding.vertex(ast, att, q, v))) ==
     Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}:
  match io:
    case SupportRes.IntOrigin{at_idx, id_eq, origin_eq}:
      +s: Support.Support = CompileBinding.support_at(ast, att, q)
      +c: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, v)
      +at_idx: Occurrence.At(ast) = at_idx
      +h_same: {c == at_idx : Occurrence.At(ast)} =
        Lookup.source_id_injective_cert(ast, hnodup, c, at_idx,
          Equal.trans(Context.DeclId, Lookup.source_id(ast, c), Support.class_id(s, v),
            Lookup.source_id(ast, at_idx),
            CompileBinding.vertex_id(ast, att, q, v),
            Equal.sym(Context.DeclId, Lookup.source_id(ast, at_idx), Support.class_id(s, v), id_eq)))
      Equal.trans(Syntax.Origin,
        Syntax.origin(Occurrence.declaration(ast, c)),
        Syntax.origin(Occurrence.declaration(ast, at_idx)),
        Syntax.Primitive{Syntax.IntDomain{}},
        Equal.cong(Occurrence.At(ast), Syntax.Origin,
          x => Syntax.origin(Occurrence.declaration(ast, x)), c, at_idx, h_same),
        origin_eq)

# A support occurrence's integer annotation resolves to an actual primitive
# declaration, rather than a class whose name happens to be `int`.
# Mirrors Clafer.Compile.ConstraintMeaning.vertex_integer.
# [proof->req~clafer-constraint-preservation~1]
def vertex_integer(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +h: {Support.is_integer(CompileBinding.support_at(ast, att, q), v) == True{} : Bool}) ->
    {Syntax.origin(Occurrence.declaration(ast, CompileBinding.vertex(ast, att, q, v))) ==
     Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  vertex_integer_of_origin(ast, hnodup, att, q, v,
    SupportRes.integer_resolved(ast, s, v, CompileBinding.resolved_at(ast, att, q), h))

def inclusion_of_clause(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    incs: InclusionClause(ast, rf, U, m),
    +a: RoleMapId(ast, rf),
    +c: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    hi: {a == FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}} : RoleMapId(ast, rf)}) ->
    EdgeInclusionAt(ast, rf, U, m, a):
  %Equal.sym(RoleMapId(ast, rf), a, FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}}, hi) :
    EdgeInclusionAt(ast, rf, U, m, _)
  incs(c, sel)

# [proof->req~clafer-constraint-preservation~1]
def inclusion_of_identity(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U),
    h: Admissible<ast, rf, U, r, m>,
    +a: RoleMapId(ast, rf),
    +c: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    hi: {a == FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}} : RoleMapId(ast, rf)}) ->
    EdgeInclusionAt(ast, rf, U, m, a):
  inclusion_of_clause(ast, rf, U, m, admissible_inclusions(ast, rf, U, r, m, h), a, c, sel, hi)

def inclusion_of_identity_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    h: Admissible<ast, rf, U, r, m>,
    +a: RoleMapId(ast, rf),
    +c: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, super_at(ast, c)),
    hi: {a == FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}} : RoleMapId(ast, rf)}) ->
    Binding.ArrowInclusion(U, ep_arrow_code(ast, rf, U, m, ep, a)):
  inclusion_of_identity(ast, rf, U, r, m, h, a, c, sel, hi,
    ep_arrow_code(ast, rf, U, m, ep, a), ep_arrow_eq(ast, rf, U, m, ep, a))

def links_of_identity_live(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +a1: RoleMapId(ast, rf), +a2: RoleMapId(ast, rf),
    +arr1: Arrow.Code<U>, +arr2: Arrow.Code<U>,
    h1: GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a1, arr1),
    h2: GraphEdgeAt(Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>, m, a2, arr2),
    he: {a1 == a2 : RoleMapId(ast, rf)}) ->
    Invariance.LinkEquivalence<U, arr1, arr2>:
  match m:
    case Graph.Code{mv, Fn.Code{me}}:
      Invariance.link_equiv_of_arrow_eq(U, arr1, arr2,
        Equal.trans(Arrow.Code<U>, arr1, me(a1), arr2,
          Equal.sym(Arrow.Code<U>, me(a1), arr1, h1),
          Equal.trans(Arrow.Code<U>, me(a1), me(a2), arr2,
            Equal.cong(RoleMapId(ast, rf), Arrow.Code<U>, me, a1, a2, he), h2)))

# Equality of allocated maps retains a bijection of original links and both
# ambient endpoints, even when support endpoint occurrences differ.
# Mirrors Clafer.Compile.ConstraintMeaning.links_of_identity.
# [proof->req~clafer-constraint-preservation~1]
def links_of_identity(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +ep: ModelEndpoints<ast, rf, U, m>,
    +a1: RoleMapId(ast, rf), +a2: RoleMapId(ast, rf),
    he: {a1 == a2 : RoleMapId(ast, rf)}) ->
    Invariance.LinkEquivalence<U,
      ep_arrow_code(ast, rf, U, m, ep, a1),
      ep_arrow_code(ast, rf, U, m, ep, a2)>:
  Invariance.link_equiv_of_arrow_eq(U,
    ep_arrow_code(ast, rf, U, m, ep, a1),
    ep_arrow_code(ast, rf, U, m, ep, a2),
    Equal.cong(RoleMapId(ast, rf), Arrow.Code<U>,
      a => ep_arrow_code(ast, rf, U, m, ep, a), a1, a2, he))

def transport_link_equiv(-U: Data, -q1: Arrow.Code<U>, -q2: Arrow.Code<U>,
    -r1: Arrow.Code<U>, -r2: Arrow.Code<U>,
    eq_q: {q1 == q2 : Arrow.Code<U>}, eq_r: {r1 == r2 : Arrow.Code<U>},
    leq: Invariance.LinkEquivalence<U, q1, r1>) ->
    Invariance.LinkEquivalence<U, q2, r2>:
  %eq_q : Invariance.LinkEquivalence<U, _, r2>
  %eq_r : Invariance.LinkEquivalence<U, q1, _>
  leq

def links_of_identity_model(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U),
    +a1: RoleMapId(ast, rf), +a2: RoleMapId(ast, rf),
    he: {a1 == a2 : RoleMapId(ast, rf)}) ->
    EdgeLinkEquiv(ast, rf, U, m, a1, a2):
  arr1 => arr2 => h1 => h2 =>
    links_of_identity_live(ast, rf, U, m, a1, a2, arr1, arr2, h1, h2, he)

# ============================================================================
# Section 5: Support Model Construction, Arity/Context Binding & Coherence
# ============================================================================

def cast_packet_edge(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s1: Vertex.Code<U>, +t1: Vertex.Code<U>,
    es: {s0 == s1 : Vertex.Code<U>}, et: {t0 == t1 : Vertex.Code<U>},
    pe: Packet.Edge<U, s0, t0>) -> Packet.Edge<U, s1, t1>:
  %es : Packet.Edge<U, _, t1>
  %et : Packet.Edge<U, s0, _>
  pe

def packet_edge_cast_eq(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s1: Vertex.Code<U>, +t1: Vertex.Code<U>,
    +es: {s0 == s1 : Vertex.Code<U>}, +et: {t0 == t1 : Vertex.Code<U>},
    +pe: Packet.Edge<U, s0, t0>) ->
    {Packet.edge(U, s1, t1, cast_packet_edge(U, s0, t0, s1, t1, es, et, pe)) ==
     Packet.edge(U, s0, t0, pe) : Arrow.Code<U>}:
  %hs@es : {Packet.edge(U, _, t1, cast_packet_edge(U, s0, t0, _, t1, hs, et, pe)) ==
            Packet.edge(U, s0, t0, pe) : Arrow.Code<U>}
  %ht@et : {Packet.edge(U, s0, _, cast_packet_edge(U, s0, t0, s0, _, {==}, ht, pe)) ==
            Packet.edge(U, s0, t0, pe) : Arrow.Code<U>}
  {==}

def arrow_to_packet_edge(-U: Data, +s1: Vertex.Code<U>, +t1: Vertex.Code<U>,
    +arr: Arrow.Code<U>,
    es: {Arrow.source(U, arr) == s1 : Vertex.Code<U>},
    et: {Arrow.target(U, arr) == t1 : Vertex.Code<U>}) ->
    Packet.Edge<U, s1, t1>:
  match arr:
    case Arrow.Code{s0, t0, H, I, q, k}:
      cast_packet_edge(U, s0, t0, s1, t1, es, et, Packet.Edge{H, I, q, k})

def arrow_to_packet_edge_eq(-U: Data, +s1: Vertex.Code<U>, +t1: Vertex.Code<U>,
    +arr: Arrow.Code<U>,
    +es: {Arrow.source(U, arr) == s1 : Vertex.Code<U>},
    +et: {Arrow.target(U, arr) == t1 : Vertex.Code<U>}) ->
    {Packet.edge(U, s1, t1, arrow_to_packet_edge(U, s1, t1, arr, es, et)) == arr : Arrow.Code<U>}:
  match arr:
    case Arrow.Code{s0, t0, H, I, q, k}:
      packet_edge_cast_eq(U, s0, t0, s1, t1, es, et, Packet.Edge{H, I, q, k})

def support_objects_vec(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +k: Nat, +vs: Finite.Vec(Support.Vertex(CompileBinding.support_at(ast, att, q)), k)) ->
    Finite.Vec(Vertex.Code<U>, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match vs:
        case Finite.Cell{v, vt}:
          Finite.Cell{
            ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, v)),
            support_objects_vec(ast, rf, att, U, m, ep, q, p, vt)
          }

def get_support_objects_vec(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +k: Nat, +vs: Finite.Vec(Support.Vertex(CompileBinding.support_at(ast, att, q)), k),
    +i: Index.At(k)) ->
    {Finite.get(Vertex.Code<U>, k, support_objects_vec(ast, rf, att, U, m, ep, q, k, vs), i) ==
     ep_vertex_code(ast, rf, U, m, ep,
       CompileBinding.vertex(ast, att, q,
         Finite.get(Support.Vertex(CompileBinding.support_at(ast, att, q)), k, vs, i))) :
     Vertex.Code<U>}:
  match k:
    case 0n:
      Index.absurd(
        {Finite.get(Vertex.Code<U>, 0n, support_objects_vec(ast, rf, att, U, m, ep, q, 0n, vs), i) ==
         ep_vertex_code(ast, rf, U, m, ep,
           CompileBinding.vertex(ast, att, q,
             Finite.get(Support.Vertex(CompileBinding.support_at(ast, att, q)), 0n, vs, i))) :
         Vertex.Code<U>}, i)
    case 1n+p:
      match vs:
        case Finite.Cell{v, vt}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}:
              get_support_objects_vec(ast, rf, att, U, m, ep, q, p, vt, j)

def support_objects(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Finite.Vec(Vertex.Code<U>, Support.class_count(CompileBinding.support_at(ast, att, q))):
  +n: Nat = Support.class_count(CompileBinding.support_at(ast, att, q))
  support_objects_vec(ast, rf, att, U, m, ep, q, n, Core.indices_vec(n))

def support_objects_at_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q))) ->
    {Binding.vec_obj(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
       support_objects(ast, rf, att, U, m, ep, q), v) ==
     ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, v)) : Vertex.Code<U>}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +n: Nat = Support.class_count(s)
  Equal.trans(Vertex.Code<U>,
    Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), v),
    ep_vertex_code(ast, rf, U, m, ep,
      CompileBinding.vertex(ast, att, q, Finite.get(Support.Vertex(s), n, Core.indices_vec(n), v))),
    ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, v)),
    get_support_objects_vec(ast, rf, att, U, m, ep, q, n, Core.indices_vec(n), v),
    Equal.cong(Support.Vertex(s), Vertex.Code<U>,
      w => ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, w)),
      Finite.get(Support.Vertex(s), n, Core.indices_vec(n), v), v,
      Core.get_indices_vec(n, v)))

def owner_of_mr(+ast: Traversal.AST, +s: Support.Support,
    +r: Support.MapRef<Support.class_count(s)>,
    +mr: SupportRes.MapRefResolved<ast, s, r>) -> Occurrence.At(ast):
  Lookup.find_or(Traversal.ast_entries(ast), Support.ref_owner(Support.class_count(s), r),
    SupportRes.known_at(ast, Support.ref_owner(Support.class_count(s), r),
      SupportRes.ref_owner_known(ast, s, r, mr)))

def owner_id_of_mr(+ast: Traversal.AST, +s: Support.Support,
    +r: Support.MapRef<Support.class_count(s)>,
    +mr: SupportRes.MapRefResolved<ast, s, r>) ->
    {Lookup.source_id(ast, owner_of_mr(ast, s, r, mr)) ==
     Support.ref_owner(Support.class_count(s), r) : Context.DeclId}:
  +kn: SupportRes.KnownAt<ast, Support.ref_owner(Support.class_count(s), r)> =
    SupportRes.ref_owner_known(ast, s, r, mr)
  Lookup.find_or_id(Traversal.ast_entries(ast), Support.ref_owner(Support.class_count(s), r),
    SupportRes.known_at(ast, Support.ref_owner(Support.class_count(s), r), kn),
    SupportRes.known_id_eq(ast, Support.ref_owner(Support.class_count(s), r), kn))

def spec_of_mr(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +s: Support.Support,
    +r: Support.MapRef<Support.class_count(s)>,
    +mr: SupportRes.MapRefResolved<ast, s, r>) ->
    SupportRes.KindEndpoints(ast, s, owner_of_mr(ast, s, r, mr), r):
  match mr:
    case SupportRes.MapRefResolved{at_idx, owner_eq, endpoints}:
      +at_idx: Occurrence.At(ast) = at_idx
      +owner_eq: {Lookup.source_id(ast, at_idx) == Support.ref_owner(Support.class_count(s), r) : Context.DeclId} = owner_eq
      +c: Occurrence.At(ast) = owner_of_mr(ast, s, r, SupportRes.MapRefResolved{at_idx, owner_eq, endpoints})
      +h_same_idx: {at_idx == c : Occurrence.At(ast)} =
        Lookup.source_id_injective_cert(ast, hnodup, at_idx, c,
          Equal.trans(Context.DeclId, Lookup.source_id(ast, at_idx),
            Support.ref_owner(Support.class_count(s), r), Lookup.source_id(ast, c),
            owner_eq,
            Equal.sym(Context.DeclId, Lookup.source_id(ast, c),
              Support.ref_owner(Support.class_count(s), r),
              owner_id_of_mr(ast, s, r, SupportRes.MapRefResolved{at_idx, owner_eq, endpoints}))))
      CompileBinding.transport_kind_endpoints(ast, s, at_idx, c, r, h_same_idx, endpoints)

def arrow_of_mr(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    RoleMapId(ast, rf):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q,
    owner_of_mr(ast, s, r, mr), r, spec_of_mr(ast, hnodup, s, r, mr))

def pair_fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (x, y): x

def pair_snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (x, y): y

def mr_endpoints_src(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    {role_source(ast, rf, arrow_of_mr(ast, rf, hnodup, att, q, r, mr)) ==
     CompileBinding.vertex(ast, att, q,
       Support.ref_source(Support.class_count(CompileBinding.support_at(ast, att, q)), r)) :
     Occurrence.At(ast)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +a: RoleMapId(ast, rf) = arrow_of_mr(ast, rf, hnodup, att, q, r, mr)
  pair_fst(
    {role_source(ast, rf, a) == CompileBinding.vertex(ast, att, q, Support.ref_source(Support.class_count(s), r)) : Occurrence.At(ast)},
    {role_target(ast, rf, a) == CompileBinding.vertex(ast, att, q, Support.ref_target(Support.class_count(s), r)) : Occurrence.At(ast)},
    CompileBinding.bound_arrow_for_ref_endpoints(ast, rf, hnodup, att, q,
      owner_of_mr(ast, s, r, mr), r, spec_of_mr(ast, hnodup, s, r, mr)))

def mr_endpoints_tgt(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    {role_target(ast, rf, arrow_of_mr(ast, rf, hnodup, att, q, r, mr)) ==
     CompileBinding.vertex(ast, att, q,
       Support.ref_target(Support.class_count(CompileBinding.support_at(ast, att, q)), r)) :
     Occurrence.At(ast)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +a: RoleMapId(ast, rf) = arrow_of_mr(ast, rf, hnodup, att, q, r, mr)
  pair_snd(
    {role_source(ast, rf, a) == CompileBinding.vertex(ast, att, q, Support.ref_source(Support.class_count(s), r)) : Occurrence.At(ast)},
    {role_target(ast, rf, a) == CompileBinding.vertex(ast, att, q, Support.ref_target(Support.class_count(s), r)) : Occurrence.At(ast)},
    CompileBinding.bound_arrow_for_ref_endpoints(ast, rf, hnodup, att, q,
      owner_of_mr(ast, s, r, mr), r, spec_of_mr(ast, hnodup, s, r, mr)))

def edge_entry_src_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    {Arrow.source(U, ep_arrow_code(ast, rf, U, m, ep, arrow_of_mr(ast, rf, hnodup, att, q, r, mr))) ==
     Binding.vec_obj(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
       support_objects(ast, rf, att, U, m, ep, q),
       Support.ref_source(Support.class_count(CompileBinding.support_at(ast, att, q)), r)) :
     Vertex.Code<U>}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +n: Nat = Support.class_count(s)
  +a: RoleMapId(ast, rf) = arrow_of_mr(ast, rf, hnodup, att, q, r, mr)
  +src_v: Support.Vertex(s) = Support.ref_source(n, r)
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U, ep_arrow_code(ast, rf, U, m, ep, a)),
    ep_vertex_code(ast, rf, U, m, ep, role_source(ast, rf, a)),
    Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), src_v),
    ep_arrow_source_eq(ast, rf, U, m, ep, a),
    Equal.trans(Vertex.Code<U>,
      ep_vertex_code(ast, rf, U, m, ep, role_source(ast, rf, a)),
      ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, src_v)),
      Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), src_v),
      Equal.cong(Occurrence.At(ast), Vertex.Code<U>,
        c => ep_vertex_code(ast, rf, U, m, ep, c),
        role_source(ast, rf, a), CompileBinding.vertex(ast, att, q, src_v),
        mr_endpoints_src(ast, rf, hnodup, att, q, r, mr)),
      Equal.sym(Vertex.Code<U>,
        Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), src_v),
        ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, src_v)),
        support_objects_at_eq(ast, rf, att, U, m, ep, q, src_v))))

def edge_entry_tgt_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    {Arrow.target(U, ep_arrow_code(ast, rf, U, m, ep, arrow_of_mr(ast, rf, hnodup, att, q, r, mr))) ==
     Binding.vec_obj(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
       support_objects(ast, rf, att, U, m, ep, q),
       Support.ref_target(Support.class_count(CompileBinding.support_at(ast, att, q)), r)) :
     Vertex.Code<U>}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +n: Nat = Support.class_count(s)
  +a: RoleMapId(ast, rf) = arrow_of_mr(ast, rf, hnodup, att, q, r, mr)
  +dst_v: Support.Vertex(s) = Support.ref_target(n, r)
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U, ep_arrow_code(ast, rf, U, m, ep, a)),
    ep_vertex_code(ast, rf, U, m, ep, role_target(ast, rf, a)),
    Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), dst_v),
    ep_arrow_target_eq(ast, rf, U, m, ep, a),
    Equal.trans(Vertex.Code<U>,
      ep_vertex_code(ast, rf, U, m, ep, role_target(ast, rf, a)),
      ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, dst_v)),
      Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), dst_v),
      Equal.cong(Occurrence.At(ast), Vertex.Code<U>,
        c => ep_vertex_code(ast, rf, U, m, ep, c),
        role_target(ast, rf, a), CompileBinding.vertex(ast, att, q, dst_v),
        mr_endpoints_tgt(ast, rf, hnodup, att, q, r, mr)),
      Equal.sym(Vertex.Code<U>,
        Binding.vec_obj(U, n, support_objects(ast, rf, att, U, m, ep, q), dst_v),
        ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, dst_v)),
        support_objects_at_eq(ast, rf, att, U, m, ep, q, dst_v))))

def edge_of_mr(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +mr: SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>) ->
    Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
      support_objects(ast, rf, att, U, m, ep, q), r):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +n: Nat = Support.class_count(s)
  +objs: Finite.Vec(Vertex.Code<U>, n) = support_objects(ast, rf, att, U, m, ep, q)
  arrow_to_packet_edge(U,
    Binding.vec_obj(U, n, objs, Support.ref_source(n, r)),
    Binding.vec_obj(U, n, objs, Support.ref_target(n, r)),
    ep_arrow_code(ast, rf, U, m, ep, arrow_of_mr(ast, rf, hnodup, att, q, r, mr)),
    edge_entry_src_eq(ast, rf, hnodup, att, U, m, ep, q, r, mr),
    edge_entry_tgt_eq(ast, rf, hnodup, att, U, m, ep, q, r, mr))

def build_support_edges(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +ms: List<&2, Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>>,
    +mrs: Support.AllD(
            Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
            r => SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>,
            ms)) ->
    Support.AllD(
      Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
      r => Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
             support_objects(ast, rf, att, U, m, ep, q), r),
      ms):
  match ms:
    case []: Unit{}
    case r <> rest:
      match mrs:
        case Support.PairD{mr, tl}:
          Support.PairD{
            edge_of_mr(ast, rf, hnodup, att, U, m, ep, q, r, mr),
            build_support_edges(ast, rf, hnodup, att, U, m, ep, q, rest, tl)
          }

def get_build_support_edges(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +ms: List<&2, Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>>,
    +mrs: Support.AllD(
            Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
            r => SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>,
            ms),
    +e: Lists.At(Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, ms)) ->
    {Support.all_d_at(
       Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, ms,
       r => Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
              support_objects(ast, rf, att, U, m, ep, q), r),
       e, build_support_edges(ast, rf, hnodup, att, U, m, ep, q, ms, mrs)) ==
     edge_of_mr(ast, rf, hnodup, att, U, m, ep, q,
       Lists.get(Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, ms, e),
       Support.all_d_at(
         Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, ms,
         r => SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>, e, mrs)) :
     Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
       support_objects(ast, rf, att, U, m, ep, q),
       Lists.get(Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, ms, e))}:
  match ms:
    case []:
      Index.absurd(
        {Support.all_d_at(
           Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, [],
           r => Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
                  support_objects(ast, rf, att, U, m, ep, q), r),
           e, build_support_edges(ast, rf, hnodup, att, U, m, ep, q, [], mrs)) ==
         edge_of_mr(ast, rf, hnodup, att, U, m, ep, q,
           Lists.get(Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, [], e),
           Support.all_d_at(
             Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, [],
             r => SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>, e, mrs)) :
         Binding.EdgeEntry(U, Support.class_count(CompileBinding.support_at(ast, att, q)),
           support_objects(ast, rf, att, U, m, ep, q),
           Lists.get(Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>, [], e))}, e)
    case r <> rest:
      match mrs:
        case Support.PairD{mr, tl}:
          match e:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}:
              get_build_support_edges(ast, rf, hnodup, att, U, m, ep, q, rest, tl, j)

def resolved_maps(+ast: Traversal.AST, +s: Support.Support,
    res: SupportRes.Resolved<ast, s>) ->
    Support.AllD(Support.MapRef<Support.class_count(s)>,
      r => SupportRes.MapRefResolved<ast, s, r>, Support.maps(s)):
  match res:
    case SupportRes.Resolved{cs, ms, ints}: ms

# Pure copyable Binding.ModelCode for a constraint support q, extracted from any
# role-graph model `m` with copyable `ModelEndpoints`.
# [impl->req~clafer-constraint-preservation~1]
def support_model_code(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Binding.ModelCode<CompileBinding.support_at(ast, att, q), U>:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  Binding.ModelCode{
    support_objects(ast, rf, att, U, m, ep, q),
    build_support_edges(ast, rf, hnodup, att, U, m, ep, q,
      Support.maps(s), resolved_maps(ast, s, CompileBinding.resolved_at(ast, att, q)))
  }

def support_obj_eq_ep(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q))) ->
    {Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
       support_model_code(ast, rf, hnodup, att, U, m, ep, q), v) ==
     ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, v)) : Vertex.Code<U>}:
  support_objects_at_eq(ast, rf, att, U, m, ep, q, v)

def support_obj_eq_m(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q))) ->
    VertexEqAt(ast, rf, U, m, CompileBinding.vertex(ast, att, q, v),
      Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q), v)):
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      +m0: RoleModelCode(ast, rf, U) = Graph.Code{Fn.Code{mv}, Fn.Code{me}}
      +c: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, v)
      Equal.trans(Vertex.Code<U>,
        Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m0, ep, q), v),
        ep_vertex_code(ast, rf, U, m0, ep, c),
        mv(c),
        support_obj_eq_ep(ast, rf, hnodup, att, U, m0, ep, q, v),
        Equal.sym(Vertex.Code<U>, mv(c), ep_vertex_code(ast, rf, U, m0, ep, c),
          ep_vertex_eq(ast, rf, U, m0, ep, c)))

def arrow_of_mr_at_eq(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q))) ->
    {arrow_of_mr(ast, rf, hnodup, att, q,
       Support.map_ref(CompileBinding.support_at(ast, att, q), e),
       Support.all_d_at(
         Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
         Support.maps(CompileBinding.support_at(ast, att, q)),
         r => SupportRes.MapRefResolved<ast, CompileBinding.support_at(ast, att, q), r>,
         e, resolved_maps(ast, CompileBinding.support_at(ast, att, q),
              CompileBinding.resolved_at(ast, att, q)))) ==
     CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e) : RoleMapId(ast, rf)}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +r: Support.MapRef<Support.class_count(s)> = Support.map_ref(s, e)
  +mr: SupportRes.MapRefResolved<ast, s, r> =
    Support.all_d_at(Support.MapRef<Support.class_count(s)>, Support.maps(s),
      x => SupportRes.MapRefResolved<ast, s, x>, e,
      resolved_maps(ast, s, CompileBinding.resolved_at(ast, att, q)))
  +hown: {owner_of_mr(ast, s, r, mr) == CompileBinding.map_owner(ast, att, q, e) : Occurrence.At(ast)} =
    Lookup.source_id_injective_cert(ast, hnodup,
      owner_of_mr(ast, s, r, mr), CompileBinding.map_owner(ast, att, q, e),
      Equal.trans(Context.DeclId,
        Lookup.source_id(ast, owner_of_mr(ast, s, r, mr)),
        Support.ref_owner(Support.class_count(s), r),
        Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, e)),
        owner_id_of_mr(ast, s, r, mr),
        Equal.sym(Context.DeclId,
          Lookup.source_id(ast, CompileBinding.map_owner(ast, att, q, e)),
          Support.map_owner(s, e),
          CompileBinding.map_owner_id(ast, att, q, e))))
  bound_arrow_same_ref_cast(ast, rf, hnodup, att, q,
    owner_of_mr(ast, s, r, mr), CompileBinding.map_owner(ast, att, q, e),
    hown, r, r, {==}, spec_of_mr(ast, hnodup, s, r, mr))(
    CompileBinding.map_spec(ast, hnodup, att, q, e))

def support_arrow_eq_ep(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q))) ->
    {Binding.arrow_at(CompileBinding.support_at(ast, att, q), U,
       support_model_code(ast, rf, hnodup, att, U, m, ep, q), e) ==
     ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)) :
     Arrow.Code<U>}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +n: Nat = Support.class_count(s)
  +objs: Finite.Vec(Vertex.Code<U>, n) = support_objects(ast, rf, att, U, m, ep, q)
  +r: Support.MapRef<n> = Support.map_ref(s, e)
  +mrs: Support.AllD(Support.MapRef<n>, x => SupportRes.MapRefResolved<ast, s, x>, Support.maps(s)) =
    resolved_maps(ast, s, CompileBinding.resolved_at(ast, att, q))
  +mr: SupportRes.MapRefResolved<ast, s, r> =
    Support.all_d_at(Support.MapRef<n>, Support.maps(s), x => SupportRes.MapRefResolved<ast, s, x>, e, mrs)
  +sv: Vertex.Code<U> = Binding.vec_obj(U, n, objs, Support.ref_source(n, r))
  +tv: Vertex.Code<U> = Binding.vec_obj(U, n, objs, Support.ref_target(n, r))
  Equal.trans(Arrow.Code<U>,
    Binding.arrow_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), e),
    Packet.edge(U, sv, tv, edge_of_mr(ast, rf, hnodup, att, U, m, ep, q, r, mr)),
    ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)),
    Equal.cong(Binding.EdgeEntry(U, n, objs, r), Arrow.Code<U>,
      pe => Packet.edge(U, sv, tv, pe),
      Binding.edge_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), e),
      edge_of_mr(ast, rf, hnodup, att, U, m, ep, q, r, mr),
      get_build_support_edges(ast, rf, hnodup, att, U, m, ep, q, Support.maps(s), mrs, e)),
    Equal.trans(Arrow.Code<U>,
      Packet.edge(U, sv, tv, edge_of_mr(ast, rf, hnodup, att, U, m, ep, q, r, mr)),
      ep_arrow_code(ast, rf, U, m, ep, arrow_of_mr(ast, rf, hnodup, att, q, r, mr)),
      ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)),
      arrow_to_packet_edge_eq(U, sv, tv,
        ep_arrow_code(ast, rf, U, m, ep, arrow_of_mr(ast, rf, hnodup, att, q, r, mr)),
        edge_entry_src_eq(ast, rf, hnodup, att, U, m, ep, q, r, mr),
        edge_entry_tgt_eq(ast, rf, hnodup, att, U, m, ep, q, r, mr)),
      Equal.cong(RoleMapId(ast, rf), Arrow.Code<U>,
        a => ep_arrow_code(ast, rf, U, m, ep, a),
        arrow_of_mr(ast, rf, hnodup, att, q, r, mr),
        CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e),
        arrow_of_mr_at_eq(ast, rf, hnodup, att, q, e))))

def support_arrow_eq_m(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q))) ->
    EdgeEqAt(ast, rf, U, m, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e),
      Binding.arrow_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q), e)):
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      +m0: RoleModelCode(ast, rf, U) = Graph.Code{Fn.Code{mv}, Fn.Code{me}}
      +a: RoleMapId(ast, rf) = CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)
      Equal.trans(Arrow.Code<U>,
        Binding.arrow_at(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m0, ep, q), e),
        ep_arrow_code(ast, rf, U, m0, ep, a),
        me(a),
        support_arrow_eq_ep(ast, rf, hnodup, att, U, m0, ep, q, e),
        Equal.sym(Arrow.Code<U>, me(a), ep_arrow_code(ast, rf, U, m0, ep, a),
          ep_arrow_eq(ast, rf, U, m0, ep, a)))

# Arity binding is equality of the entire graph map, not its bag of arrows.
# Mirrors Clafer.Compile.ConstraintMeaning.arity_binding.
# [proof->req~clafer-constraint-preservation~1]
def arity_binding_same(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Graph.Same(
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Vertex.Code<U>, Arrow.Code<U>,
      Binding.to_graph_code(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q)),
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q), m)):
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      +m0: RoleModelCode(ast, rf, U) = Graph.Code{Fn.Code{mv}, Fn.Code{me}}
      (v => support_obj_eq_m(ast, rf, hnodup, att, U, m0, ep, q, v),
       e => support_arrow_eq_m(ast, rf, hnodup, att, U, m0, ep, q, e))

def arity_binding_copies(+k: Nat, +ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Invariance.Copies(
      Graph.Same(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Vertex.Code<U>, Arrow.Code<U>,
        Binding.to_graph_code(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m, ep, q)),
        Graph.compose(
          Support.Vertex(CompileBinding.support_at(ast, att, q)),
          Support.Edge(CompileBinding.support_at(ast, att, q)),
          Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
          CompileBinding.binding_code(ast, rf, hnodup, att, q), m)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      (arity_binding_same(ast, rf, hnodup, att, U, m, ep, q),
       arity_binding_copies(p, ast, rf, hnodup, att, U, m, ep, q))

# Pure copyable pointwise equality between Binding.to_graph_code(support_model_code)
# and Graph.compose(CompileBinding.binding_code, m).
# [proof->req~clafer-constraint-preservation~1]
def arity_binding(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Predicate.GraphPointwiseEq(CompileBinding.support_at(ast, att, q), U,
      Binding.to_graph_code(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q)),
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q), m)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  Predicate.graph_pointwise_eq_of_copies(s, U,
    Binding.to_graph_code(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q)),
    Graph.compose(Support.Vertex(s), Support.Edge(s), Occurrence.At(ast), RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m),
    arity_binding_copies(Nat.add(Support.class_count(s), Support.map_count(s)),
      ast, rf, hnodup, att, U, m, ep, q))

# Context binding at the constraint's owning class (both live endpoint and graph map).
# Mirrors Clafer.Compile.ConstraintMeaning.context_binding.
# [proof->req~clafer-constraint-preservation~1]
def context_binding_live(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    ctx_resolved: {Context.constraint_context(CompileInput.boundary(ast, q)) ==
      Lookup.source_id(ast, CompileInput.constraint_owner(ast, q)) : Context.DeclId}) ->
    {Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
       support_model_code(ast, rf, hnodup, att, U, m, ep, q),
       Support.context(CompileBinding.support_at(ast, att, q))) ==
     ep_vertex_code(ast, rf, U, m, ep, CompileInput.constraint_owner(ast, q)) : Vertex.Code<U>}:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  Equal.trans(Vertex.Code<U>,
    Binding.obj_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), Support.context(s)),
    ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, Support.context(s))),
    ep_vertex_code(ast, rf, U, m, ep, CompileInput.constraint_owner(ast, q)),
    support_obj_eq_ep(ast, rf, hnodup, att, U, m, ep, q, Support.context(s)),
    Equal.cong(Occurrence.At(ast), Vertex.Code<U>,
      c => ep_vertex_code(ast, rf, U, m, ep, c),
      CompileBinding.vertex(ast, att, q, Support.context(s)),
      CompileInput.constraint_owner(ast, q),
      CompileBinding.binding_context(ast, hnodup, att, q, ctx_resolved)))

# [proof->req~clafer-constraint-preservation~1]
def context_binding(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    ctx_resolved: {Context.constraint_context(CompileInput.boundary(ast, q)) ==
      Lookup.source_id(ast, CompileInput.constraint_owner(ast, q)) : Context.DeclId}) ->
    VertexEqAt(ast, rf, U, m, CompileInput.constraint_owner(ast, q),
      Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q),
        Support.context(CompileBinding.support_at(ast, att, q)))):
  match m:
    case Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      +m0: RoleModelCode(ast, rf, U) = Graph.Code{Fn.Code{mv}, Fn.Code{me}}
      +own: Occurrence.At(ast) = CompileInput.constraint_owner(ast, q)
      Equal.trans(Vertex.Code<U>,
        Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m0, ep, q),
          Support.context(CompileBinding.support_at(ast, att, q))),
        ep_vertex_code(ast, rf, U, m0, ep, own),
        mv(own),
        context_binding_live(ast, rf, hnodup, att, U, m0, ep, q, ctx_resolved),
        Equal.sym(Vertex.Code<U>, mv(own), ep_vertex_code(ast, rf, U, m0, ep, own),
          ep_vertex_eq(ast, rf, U, m0, ep, own)))

# Certified Binding.IntegerBinding construction for support_model_code.
def shift_copies_fn(-p: Nat, -P: Index.At(1n+p) -> Type, +k: Nat,
    cs: Invariance.Copies(@+i: Index.At(1n+p) -> P(i), k)) ->
    Invariance.Copies(@+j: Index.At(p) -> P(Index.NextIndex{j}), k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match cs:
        case (f, rest):
          (j => f(Index.NextIndex{j}), shift_copies_fn(p, P, r, rest))

def all_t_of_copies(+n: Nat, -P: Index.At(n) -> Type,
    cs: Invariance.Copies(@+i: Index.At(n) -> P(i), n)) ->
    Binding.AllT(n, P):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (f, rest):
          (f(Index.ZeroIndex{}),
           all_t_of_copies(p, j => P(Index.NextIndex{j}), shift_copies_fn(p, P, p, rest)))

type InclusionWitness<-ast: Traversal.AST, -rf: Occurrence.At(ast), -a: RoleMapId(ast, rf)> is Data:
  InclusionWitness{
    +owner: Occurrence.At(ast),
    +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), owner, super_at(ast, owner)),
    +eq: {a == FamOcc.Inclusion{owner, FamOcc.SelectedBox{sel}} : RoleMapId(ast, rf)}
  }

def map_kind_absurd_incl_wit(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    -a: RoleMapId(ast, rf), +k1: Support.MapKind, +k2: Support.MapKind,
    neq: {map_kind_eq_bool(k1, k2) == False{} : Bool},
    eq: {k1 == k2 : Support.MapKind}) -> InclusionWitness<ast, rf, a>:
  map_kind_absurd(InclusionWitness<ast, rf, a>, k1, k2, neq, eq)

def bound_arrow_is_inclusion_fields(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +owner: Context.DeclId, +kind: Support.MapKind,
    +src: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +dst: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +nm: Name.Name,
    +spec: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c,
             Support.MapRef{owner, kind, src, dst, nm}),
    +hk: {kind == Support.InclusionKind{} : Support.MapKind}) ->
    InclusionWitness<ast, rf,
      CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c,
        Support.MapRef{owner, kind, src, dst, nm}, spec)>:
  match kind:
    case Support.HeadKind{}: map_kind_absurd_incl_wit(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{owner, Support.HeadKind{}, src, dst, nm}, spec), Support.HeadKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.ParentKind{}: map_kind_absurd_incl_wit(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{owner, Support.ParentKind{}, src, dst, nm}, spec), Support.ParentKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.DereferenceKind{}: map_kind_absurd_incl_wit(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{owner, Support.DereferenceKind{}, src, dst, nm}, spec), Support.DereferenceKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.TargetKind{}: map_kind_absurd_incl_wit(ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, Support.MapRef{owner, Support.TargetKind{}, src, dst, nm}, spec), Support.TargetKind{}, Support.InclusionKind{}, {==}, hk)
    case Support.InclusionKind{}:
      match spec:
        case Support.PairD{hs_raw, hsup_raw}:
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          +y: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, dst)
          +hsup_id: {Syntax.super(Occurrence.declaration(ast, c)) == Some{Lookup.source_id(ast, y)} : Maybe<&2, Context.DeclId>} =
            Equal.trans(Maybe<&2, Context.DeclId>, Syntax.super(Occurrence.declaration(ast, c)),
              Some{Support.class_id(s, dst)}, Some{Lookup.source_id(ast, y)}, hsup_raw,
              Equal.cong(Context.DeclId, Maybe<&2, Context.DeclId>, z => Some{z},
                Support.class_id(s, dst), Lookup.source_id(ast, y),
                Equal.sym(Context.DeclId, Lookup.source_id(ast, y), Support.class_id(s, dst),
                  CompileBinding.vertex_id(ast, att, q, dst))))
          +hsup: Family.SuperAt(Occurrence.At(ast), CompileFamily.family_code(ast, rf), c, Some{y}) =
            CompileFamily.super_id_to_eq(ast, rf, hnodup, c, y, hsup_id)
          InclusionWitness{
            c,
            CompileBinding.head_selected_for(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c,
              super_at(ast, c), y, hsup),
            {==}
          }

def bound_arrow_is_inclusion_ref(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +r: Support.MapRef<Support.class_count(CompileBinding.support_at(ast, att, q))>,
    +spec: SupportRes.KindEndpoints(ast, CompileBinding.support_at(ast, att, q), c, r),
    +hk: {Support.ref_kind(Support.class_count(CompileBinding.support_at(ast, att, q)), r) ==
          Support.InclusionKind{} : Support.MapKind}) ->
    InclusionWitness<ast, rf, CompileBinding.bound_arrow_for_ref(ast, rf, hnodup, att, q, c, r, spec)>:
  match r:
    case Support.MapRef{owner, kind, src, dst, nm}:
      bound_arrow_is_inclusion_fields(ast, rf, hnodup, att, q, c, owner, kind, src, dst, nm, spec, hk)

def bound_arrow_is_inclusion(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q)),
    +hk: {Support.map_kind(CompileBinding.support_at(ast, att, q), e) == Support.InclusionKind{} : Support.MapKind}) ->
    InclusionWitness<ast, rf, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)>:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  bound_arrow_is_inclusion_ref(ast, rf, hnodup, att, q,
    CompileBinding.map_owner(ast, att, q, e),
    Support.map_ref(s, e),
    CompileBinding.map_spec(ast, hnodup, att, q, e), hk)

def support_vertex_valid_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    vv: VertexValidClause(ast, rf, U, m),
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q))) ->
    Vertex.Valid(U,
      Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q), v)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +c: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, v)
  +obj: Vertex.Code<U> = Binding.obj_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), v)
  vv(c, obj, vertex_eq_to_graph(ast, rf, U, m, c, obj, support_obj_eq_m(ast, rf, hnodup, att, U, m, ep, q, v)))

def support_arrow_valid_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    av: ArrowValidClause(ast, rf, U, m),
    +e: Support.Edge(CompileBinding.support_at(ast, att, q))) ->
    Arrow.Valid(U,
      Binding.arrow_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q), e)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +a: RoleMapId(ast, rf) = CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)
  +arr: Arrow.Code<U> = Binding.arrow_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), e)
  av(a, arr, edge_eq_to_graph(ast, rf, U, m, a, arr, support_arrow_eq_m(ast, rf, hnodup, att, U, m, ep, q, e)))

def support_inclusion_from_wit(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q)),
    incs: InclusionClause(ast, rf, U, m),
    wit: InclusionWitness<ast, rf, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)>) ->
    Binding.EdgeInclusion(U,
      Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q),
        Support.map_source(CompileBinding.support_at(ast, att, q), e)),
      Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q),
        Support.map_target(CompileBinding.support_at(ast, att, q), e)),
      Binding.edge_at(CompileBinding.support_at(ast, att, q), U,
        support_model_code(ast, rf, hnodup, att, U, m, ep, q), e)):
  match wit:
    case InclusionWitness{c, sel, heq}:
      +s: Support.Support = CompileBinding.support_at(ast, att, q)
      +sm: Binding.ModelCode<s, U> = support_model_code(ast, rf, hnodup, att, U, m, ep, q)
      +a: RoleMapId(ast, rf) = CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)
      +arr: Arrow.Code<U> = Binding.arrow_at(s, U, sm, e)
      Binding.arrow_to_edge_inclusion(U,
        Binding.obj_at(s, U, sm, Support.map_source(s, e)),
        Binding.obj_at(s, U, sm, Support.map_target(s, e)),
        Binding.edge_at(s, U, sm, e),
        inclusion_of_clause(ast, rf, U, m, incs, a, c, sel, heq, arr,
          edge_eq_to_graph(ast, rf, U, m, a, arr, support_arrow_eq_m(ast, rf, hnodup, att, U, m, ep, q, e))))

def support_inclusion_by_kind(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(CompileBinding.support_at(ast, att, q)),
    +kind: Support.MapKind,
    +hk: {Support.map_kind(CompileBinding.support_at(ast, att, q), e) == kind : Support.MapKind},
    incs: InclusionClause(ast, rf, U, m)) ->
    Binding.MapInclusionKind(CompileBinding.support_at(ast, att, q), U,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q), e, kind):
  match kind:
    case Support.InclusionKind{}:
      support_inclusion_from_wit(ast, rf, hnodup, att, U, m, ep, q, e, incs,
        bound_arrow_is_inclusion(ast, rf, hnodup, att, q, e, hk))
    case Support.HeadKind{}: Unit{}
    case Support.ParentKind{}: Unit{}
    case Support.DereferenceKind{}: Unit{}
    case Support.TargetKind{}: Unit{}

def support_inclusion_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    incs: InclusionClause(ast, rf, U, m),
    +e: Support.Edge(CompileBinding.support_at(ast, att, q))) ->
    Binding.MapInclusion(CompileBinding.support_at(ast, att, q), U,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q), e):
  support_inclusion_by_kind(ast, rf, hnodup, att, U, m, ep, q, e,
    Support.map_kind(CompileBinding.support_at(ast, att, q), e), {==}, incs)

def support_integer_by_flag(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q)),
    +flag: Bool,
    +hf: {Support.is_integer(CompileBinding.support_at(ast, att, q), v) == flag : Bool},
    ints: IntegerClause(ast, rf, U, r, m)) ->
    Binding.IntegerDomainFlag(CompileBinding.support_at(ast, att, q), U, r,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q), v, flag):
  match flag:
    case False{}: Unit{}
    case True{}:
      +s: Support.Support = CompileBinding.support_at(ast, att, q)
      +c: Occurrence.At(ast) = CompileBinding.vertex(ast, att, q, v)
      +obj: Vertex.Code<U> = Binding.obj_at(s, U, support_model_code(ast, rf, hnodup, att, U, m, ep, q), v)
      ints(c, vertex_integer(ast, hnodup, att, q, v, hf), obj,
        vertex_eq_to_graph(ast, rf, U, m, c, obj, support_obj_eq_m(ast, rf, hnodup, att, U, m, ep, q, v)))

def support_integer_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    ints: IntegerClause(ast, rf, U, r, m),
    +v: Support.Vertex(CompileBinding.support_at(ast, att, q))) ->
    Binding.IntegerDomainAt(CompileBinding.support_at(ast, att, q), U, r,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q), v):
  support_integer_by_flag(ast, rf, hnodup, att, U, r, m, ep, q, v,
    Support.is_integer(CompileBinding.support_at(ast, att, q), v), {==}, ints)

def map_vertex_valid_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>, +k: Nat,
    cs: Invariance.Copies(VertexValidClause(ast, rf, U, m), k)) ->
    Invariance.Copies(
      @+v: Support.Vertex(CompileBinding.support_at(ast, att, q)) ->
        Vertex.Valid(U, Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m, ep, q), v)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (v => support_vertex_valid_at(ast, rf, hnodup, att, U, m, ep, q, hd, v),
           map_vertex_valid_copies(ast, rf, hnodup, att, U, m, ep, q, p, tl))

def map_arrow_valid_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>, +k: Nat,
    cs: Invariance.Copies(ArrowValidClause(ast, rf, U, m), k)) ->
    Invariance.Copies(
      @+e: Support.Edge(CompileBinding.support_at(ast, att, q)) ->
        Arrow.Valid(U, Binding.arrow_at(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m, ep, q), e)), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (e => support_arrow_valid_at(ast, rf, hnodup, att, U, m, ep, q, hd, e),
           map_arrow_valid_copies(ast, rf, hnodup, att, U, m, ep, q, p, tl))

def map_inclusion_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>, +k: Nat,
    cs: Invariance.Copies(InclusionClause(ast, rf, U, m), k)) ->
    Invariance.Copies(
      @+e: Support.Edge(CompileBinding.support_at(ast, att, q)) ->
        Binding.MapInclusion(CompileBinding.support_at(ast, att, q), U,
          support_model_code(ast, rf, hnodup, att, U, m, ep, q), e), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (e => support_inclusion_at(ast, rf, hnodup, att, U, m, ep, q, hd, e),
           map_inclusion_copies(ast, rf, hnodup, att, U, m, ep, q, p, tl))

def map_integer_copies(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>, +k: Nat,
    cs: Invariance.Copies(IntegerClause(ast, rf, U, r, m), k)) ->
    Invariance.Copies(
      @+v: Support.Vertex(CompileBinding.support_at(ast, att, q)) ->
        Binding.IntegerDomainAt(CompileBinding.support_at(ast, att, q), U, r,
          support_model_code(ast, rf, hnodup, att, U, m, ep, q), v), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (hd, tl):
          (v => support_integer_at(ast, rf, hnodup, att, U, r, m, ep, q, hd, v),
           map_integer_copies(ast, rf, hnodup, att, U, r, m, ep, q, p, tl))

def support_same_id(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Binding.SameId(CompileBinding.support_at(ast, att, q), U,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +sm: Binding.ModelCode<s, U> = support_model_code(ast, rf, hnodup, att, U, m, ep, q)
  x => y => hv =>
    Invariance.same_extent_of_vertex_eq(U,
      Binding.obj_at(s, U, sm, x), Binding.obj_at(s, U, sm, y),
      Equal.trans(Vertex.Code<U>,
        Binding.obj_at(s, U, sm, x),
        ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, x)),
        Binding.obj_at(s, U, sm, y),
        support_obj_eq_ep(ast, rf, hnodup, att, U, m, ep, q, x),
        Equal.trans(Vertex.Code<U>,
          ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, x)),
          ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, y)),
          Binding.obj_at(s, U, sm, y),
          Equal.cong(Occurrence.At(ast), Vertex.Code<U>,
            c => ep_vertex_code(ast, rf, U, m, ep, c),
            CompileBinding.vertex(ast, att, q, x),
            CompileBinding.vertex(ast, att, q, y),
            vertex_same_id(ast, hnodup, att, q, x, y, hv)),
          Equal.sym(Vertex.Code<U>,
            Binding.obj_at(s, U, sm, y),
            ep_vertex_code(ast, rf, U, m, ep, CompileBinding.vertex(ast, att, q, y)),
            support_obj_eq_ep(ast, rf, hnodup, att, U, m, ep, q, y)))))

# Explicit finite-copy supply form of support_model_binding.
# [impl->req~clafer-constraint-preservation~1]
def support_model_binding_supply(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    vvs: Invariance.Copies(VertexValidClause(ast, rf, U, m),
           Support.class_count(CompileBinding.support_at(ast, att, q))),
    avs: Invariance.Copies(ArrowValidClause(ast, rf, U, m),
           Support.map_count(CompileBinding.support_at(ast, att, q))),
    incs: Invariance.Copies(InclusionClause(ast, rf, U, m),
            Support.map_count(CompileBinding.support_at(ast, att, q))),
    ints: Invariance.Copies(IntegerClause(ast, rf, U, r, m),
            Support.class_count(CompileBinding.support_at(ast, att, q)))) ->
    Binding.IntegerBinding<CompileBinding.support_at(ast, att, q), U, r,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q)>:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +sm: Binding.ModelCode<s, U> = support_model_code(ast, rf, hnodup, att, U, m, ep, q)
  Binding.IntegerBinding{
    rv,
    (all_t_of_copies(Support.class_count(s),
       v => Vertex.Valid(U, Binding.obj_at(s, U, sm, v)),
       map_vertex_valid_copies(ast, rf, hnodup, att, U, m, ep, q, Support.class_count(s), vvs)),
     all_t_of_copies(Support.map_count(s),
       e => Arrow.Valid(U, Binding.arrow_at(s, U, sm, e)),
       map_arrow_valid_copies(ast, rf, hnodup, att, U, m, ep, q, Support.map_count(s), avs))),
    support_same_id(ast, rf, hnodup, att, U, m, ep, q),
    all_t_of_copies(Support.map_count(s),
      e => Binding.MapInclusion(s, U, sm, e),
      map_inclusion_copies(ast, rf, hnodup, att, U, m, ep, q, Support.map_count(s), incs)),
    all_t_of_copies(Support.class_count(s),
      v => Binding.IntegerDomainAt(s, U, r, sm, v),
      map_integer_copies(ast, rf, hnodup, att, U, r, m, ep, q, Support.class_count(s), ints))
  }

def project_vertices_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(ModelAdmitted<ast, rf, U, m>, k)) ->
    Invariance.Copies(VertexValidClause(ast, rf, U, m), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (ModelAdmitted{vv, av}, tl):
          (vv, project_vertices_valid(ast, rf, U, m, p, tl))

def project_arrows_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(ModelAdmitted<ast, rf, U, m>, k)) ->
    Invariance.Copies(ArrowValidClause(ast, rf, U, m), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (ModelAdmitted{vv, av}, tl):
          (av, project_arrows_valid(ast, rf, U, m, p, tl))

def project_inclusions(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(Admissible<ast, rf, U, r, m>, k)) ->
    Invariance.Copies(InclusionClause(ast, rf, U, m), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (Admissible{inc, intc}, tl):
          (inc, project_inclusions(ast, rf, U, r, m, p, tl))

def project_integers(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +r: R.Code<U>, +m: RoleModelCode(ast, rf, U), +k: Nat,
    cs: Invariance.Copies(Admissible<ast, rf, U, r, m>, k)) ->
    Invariance.Copies(IntegerClause(ast, rf, U, r, m), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case (Admissible{inc, intc}, tl):
          (intc, project_integers(ast, rf, U, r, m, p, tl))

def support_model_binding_split(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    adm_split: Invariance.Copies(Admissible<ast, rf, U, r, m>,
                 Support.map_count(CompileBinding.support_at(ast, att, q))) &
               Invariance.Copies(Admissible<ast, rf, U, r, m>,
                 Support.class_count(CompileBinding.support_at(ast, att, q))),
    mod_split: Invariance.Copies(ModelAdmitted<ast, rf, U, m>,
                 Support.class_count(CompileBinding.support_at(ast, att, q))) &
               Invariance.Copies(ModelAdmitted<ast, rf, U, m>,
                 Support.map_count(CompileBinding.support_at(ast, att, q)))) ->
    Binding.IntegerBinding<CompileBinding.support_at(ast, att, q), U, r,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q)>:
  match adm_split:
    case (adm_e, adm_v):
      match mod_split:
        case (mod_v, mod_e):
          +s: Support.Support = CompileBinding.support_at(ast, att, q)
          support_model_binding_supply(ast, rf, hnodup, att, U, r, m, ep, q, rv,
            project_vertices_valid(ast, rf, U, m, Support.class_count(s), mod_v),
            project_arrows_valid(ast, rf, U, m, Support.map_count(s), mod_e),
            project_inclusions(ast, rf, U, r, m, Support.map_count(s), adm_e),
            project_integers(ast, rf, U, r, m, Support.class_count(s), adm_v))

# Certified IntegerBinding for any constraint q from AdmissibleOracle and ModelAdmittedOracle.
# Mirrors Clafer.Compile.ConstraintMeaning.supportModel.
# [impl->req~clafer-constraint-preservation~1]
def support_model_binding(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data, +r: R.Code<U>,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    adm_o: AdmissibleOracle(ast, rf, U, r, m),
    mod_o: ModelAdmittedOracle(ast, rf, U, m)) ->
    Binding.IntegerBinding<CompileBinding.support_at(ast, att, q), U, r,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q)>:
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  support_model_binding_split(ast, rf, hnodup, att, U, r, m, ep, q, rv,
    Invariance.split_copies(Admissible<ast, rf, U, r, m>,
      Support.map_count(s), Support.class_count(s),
      adm_o(Nat.add(Support.map_count(s), Support.class_count(s)))),
    Invariance.split_copies(ModelAdmitted<ast, rf, U, m>,
      Support.class_count(s), Support.map_count(s),
      mod_o(Nat.add(Support.class_count(s), Support.map_count(s)))))

# Repeated support map occurrences with the same resolved owner and kind agree
# on their ambient links via bound_arrow_same_id and links_of_identity.
# Mirrors Clafer.Compile.ConstraintMeaning.support_coherent.
# [proof->req~clafer-constraint-preservation~1]
def support_coherent(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -U: Data,
    +m: RoleModelCode(ast, rf, U), +ep: ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>) ->
    Invariance.Coherent(CompileBinding.support_at(ast, att, q), U,
      support_model_code(ast, rf, hnodup, att, U, m, ep, q)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +sm: Binding.ModelCode<s, U> = support_model_code(ast, rf, hnodup, att, U, m, ep, q)
  e => f => ho => hk =>
    transport_link_equiv(U,
      ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)),
      Binding.arrow_at(s, U, sm, e),
      ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, f)),
      Binding.arrow_at(s, U, sm, f),
      Equal.sym(Arrow.Code<U>,
        Binding.arrow_at(s, U, sm, e),
        ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e)),
        support_arrow_eq_ep(ast, rf, hnodup, att, U, m, ep, q, e)),
      Equal.sym(Arrow.Code<U>,
        Binding.arrow_at(s, U, sm, f),
        ep_arrow_code(ast, rf, U, m, ep, CompileBinding.bound_arrow(ast, rf, hnodup, att, q, f)),
        support_arrow_eq_ep(ast, rf, hnodup, att, U, m, ep, q, f)),
      links_of_identity(ast, rf, U, m, ep,
        CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e),
        CompileBinding.bound_arrow(ast, rf, hnodup, att, q, f),
        bound_arrow_same_id(ast, rf, hnodup, att, q, e, f, ho, hk)))
