import Base
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../syntax/Context.bend as Context
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/integer/Singleton.bend as Singleton
import ../../FormalCD/integer/Result.bend as Result
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw

# SoSyM D.3–D.4 and Appendix 6 (PDF p.34): semantic support bindings with
# integer realizations, widening subset preservation, and singleton extraction.

# Finite affine product over bounded indices so distinct vertices or maps
# can be destructured independently without affine collision.
def AllT(n: Nat, -P: Index.At(n) -> Type) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: P(Index.ZeroIndex{}) & AllT(p, i => P(Index.NextIndex{i}))

def all_t_at(+n: Nat, -P: Index.At(n) -> Type, tab: AllT(n, P), +i: Index.At(n)) -> P(i):
  match n:
    case 0n: Index.absurd(P(i), i)
    case 1n+p:
      match tab:
        case (hd, tl):
          match i:
            case Index.ZeroIndex{}: hd
            case Index.NextIndex{j}: all_t_at(p, k => P(Index.NextIndex{k}), tl, j)

def split_t_step(+q: Nat, -P: Index.At(2n+q) -> Type, -pivot: Index.At(1n+q),
    hd: P(Index.ZeroIndex{}),
    rec: P(Index.NextIndex{pivot}) & AllT(q, j => P(Index.NextIndex{Finite.skip(q, pivot, j)}))) ->
    P(Index.NextIndex{pivot}) & AllT(1n+q, j => P(Finite.skip(1n+q, Index.NextIndex{pivot}, j))):
  match rec:
    case (chosen, rest): (chosen, (hd, rest))

def split_t_at(+p: Nat, -P: Index.At(1n+p) -> Type, tab: AllT(1n+p, P), +pivot: Index.At(1n+p)) ->
    P(pivot) & AllT(p, j => P(Finite.skip(p, pivot, j))):
  match p:
    case 0n:
      match tab:
        case (hd, tl):
          match pivot:
            case Index.ZeroIndex{}: (hd, Unit{})
            case Index.NextIndex{bad}: Index.absurd(P(pivot) & Unit, bad)
    case 1n+q:
      match tab:
        case (hd, tl):
          match pivot:
            case Index.ZeroIndex{}: (hd, tl)
            case Index.NextIndex{sub_piv}:
              split_t_step(q, P, sub_piv, hd, split_t_at(q, k => P(Index.NextIndex{k}), tl, sub_piv))

# Pure copyable model presentation over a finite constraint support graph.
def vec_obj(-U: Data, +n: Nat, +objs: Finite.Vec(Vertex.Code<U>, n), v: Index.At(n)) -> Vertex.Code<U>:
  Finite.get(Vertex.Code<U>, n, objs, v)

def EdgeEntry(-U: Data, +n: Nat, +objs: Finite.Vec(Vertex.Code<U>, n), +r: Support.MapRef<n>) -> Data:
  Packet.Edge<U,
    vec_obj(U, n, objs, Support.ref_source(n, r)),
    vec_obj(U, n, objs, Support.ref_target(n, r))>

# [impl->req~clafer-integer-extraction~1]
type ModelCode<+s: Support.Support, -U: Data> is Data:
  ModelCode{
    +objects: Finite.Vec(Vertex.Code<U>, Support.class_count(s)),
    +edges: Support.AllD(
      Support.MapRef<Support.class_count(s)>,
      r => EdgeEntry(U, Support.class_count(s), objects, r),
      Support.maps(s))
  }

def objects(+s: Support.Support, -U: Data, m: ModelCode<s, U>) ->
    Finite.Vec(Vertex.Code<U>, Support.class_count(s)):
  match m:
    case ModelCode{objs, eds}: objs

def edges(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) ->
    Support.AllD(
      Support.MapRef<Support.class_count(s)>,
      r => EdgeEntry(U, Support.class_count(s), objects(s, U, m), r),
      Support.maps(s)):
  match m:
    case ModelCode{objs, eds}: eds

def obj_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, v: Support.Vertex(s)) -> Vertex.Code<U>:
  Finite.get(Vertex.Code<U>, Support.class_count(s), objects(s, U, m), v)

def edge_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s)) ->
    Packet.Edge<U,
      obj_at(s, U, m, Support.map_source(s, e)),
      obj_at(s, U, m, Support.map_target(s, e))>:
  match m:
    case ModelCode{objs, eds}:
      Support.all_d_at(
        Support.MapRef<Support.class_count(s)>,
        Support.maps(s),
        r => EdgeEntry(U, Support.class_count(s), objs, r),
        e,
        eds)

def arrow_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s)) -> Arrow.Code<U>:
  Packet.edge(U,
    obj_at(s, U, m, Support.map_source(s, e)),
    obj_at(s, U, m, Support.map_target(s, e)),
    edge_at(s, U, m, e))

def packet_edge_source(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>) ->
    {Arrow.source(U, Packet.edge(U, sv, tv, pe)) == sv : Vertex.Code<U>}:
  match pe:
    case Packet.Edge{H, I, q, k}: {==}

def packet_edge_target(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>) ->
    {Arrow.target(U, Packet.edge(U, sv, tv, pe)) == tv : Vertex.Code<U>}:
  match pe:
    case Packet.Edge{H, I, q, k}: {==}

def arrow_source_eq(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s)) ->
    {Arrow.source(U, arrow_at(s, U, m, e)) == obj_at(s, U, m, Support.map_source(s, e)) : Vertex.Code<U>}:
  packet_edge_source(U,
    obj_at(s, U, m, Support.map_source(s, e)),
    obj_at(s, U, m, Support.map_target(s, e)),
    edge_at(s, U, m, e))

def arrow_target_eq(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s)) ->
    {Arrow.target(U, arrow_at(s, U, m, e)) == obj_at(s, U, m, Support.map_target(s, e)) : Vertex.Code<U>}:
  packet_edge_target(U,
    obj_at(s, U, m, Support.map_source(s, e)),
    obj_at(s, U, m, Support.map_target(s, e)),
    edge_at(s, U, m, e))

def to_graph_code(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) ->
    Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>>:
  Graph.Code{Fn.Code{v => obj_at(s, U, m, v)}, Fn.Code{e => arrow_at(s, U, m, e)}}

# [proof->req~clafer-integer-extraction~1]
def graph_valid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) ->
    Graph.Valid(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
      Support.shape(s), AmbientBinding.shape(U), to_graph_code(s, U, m)):
  (v => (obj_at(s, U, m, v), {==}),
   e => (arrow_at(s, U, m, e), ({==}, (arrow_source_eq(s, U, m, e), arrow_target_eq(s, U, m, e)))))

# Semantic admission and binding obligations over a support ModelCode.
def VerticesValid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  AllT(Support.class_count(s), v => Vertex.Valid(U, obj_at(s, U, m, v)))

def ArrowsValid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  AllT(Support.map_count(s), e => Arrow.Valid(U, arrow_at(s, U, m, e)))

def Admitted(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  VerticesValid(s, U, m) & ArrowsValid(s, U, m)

def vertex_valid_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    vs: VerticesValid(s, U, m), +v: Support.Vertex(s)) -> Vertex.Valid(U, obj_at(s, U, m, v)):
  all_t_at(Support.class_count(s), w => Vertex.Valid(U, obj_at(s, U, m, w)), vs, v)

def arrow_valid_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    es: ArrowsValid(s, U, m), +e: Support.Edge(s)) -> Arrow.Valid(U, arrow_at(s, U, m, e)):
  all_t_at(Support.map_count(s), a => Arrow.Valid(U, arrow_at(s, U, m, a)), es, e)

def admitted_vertex_valid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    adm: Admitted(s, U, m), +v: Support.Vertex(s)) -> Vertex.Valid(U, obj_at(s, U, m, v)):
  match adm:
    case (vs, es): vertex_valid_at(s, U, m, vs, v)

def admitted_arrow_valid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    adm: Admitted(s, U, m), +e: Support.Edge(s)) -> Arrow.Valid(U, arrow_at(s, U, m, e)):
  match adm:
    case (vs, es): arrow_valid_at(s, U, m, es, e)

def to_ambient_admission(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    adm: Admitted(s, U, m)) ->
    AmbientBinding.Admission(U, Support.Vertex(s), Support.Edge(s), to_graph_code(s, U, m)):
  match adm:
    case (vs, es):
      (v => (obj_at(s, U, m, v), ({==}, vertex_valid_at(s, U, m, vs, v))),
       e => (arrow_at(s, U, m, e), ({==}, arrow_valid_at(s, U, m, es, e))))

# [proof->req~clafer-integer-extraction~1]
def to_ambient_valid(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    adm: Admitted(s, U, m)) ->
    AmbientBinding.Valid(U, Support.Vertex(s), Support.Edge(s), Support.shape(s), to_graph_code(s, U, m)):
  (graph_valid(s, U, m), to_ambient_admission(s, U, m, adm))

# [proof->req~clafer-integer-extraction~1]
def to_ambient(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    adm: Admitted(s, U, m)) ->
    AmbientBinding.Binding<U, Support.Vertex(s), Support.Edge(s), Support.shape(s)>:
  AmbientBinding.Binding{to_graph_code(s, U, m), to_ambient_valid(s, U, m, adm)}

def SameId(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  @+x: Support.Vertex(s) -> @+y: Support.Vertex(s) ->
    {Support.class_id(s, x) == Support.class_id(s, y) : Context.DeclId} ->
    Vertex.SameExtent(U, obj_at(s, U, m, x), obj_at(s, U, m, y))

def EdgeInclusion(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>) -> Type:
  match pe:
    case Packet.Edge{H, I, q, k}:
      Inclusion.Inclusion(U,
        Vertex.Carrier(U, sv),
        Vertex.Carrier(U, tv),
        Vertex.Box<H>,
        Vertex.Box<I>,
        Arrow.wrap_span(Vertex.Carrier(U, sv), Vertex.Carrier(U, tv), H, q),
        Arrow.wrap_key(H, I, k),
        Vertex.embedding(U, sv),
        Vertex.embedding(U, tv))

def ArrowInclusion(-U: Data, +a: Arrow.Code<U>) -> Type:
  Inclusion.Inclusion(U,
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.Identity(U, a),
    Arrow.span(U, a),
    Arrow.key(U, a),
    Vertex.embedding(U, Arrow.source(U, a)),
    Vertex.embedding(U, Arrow.target(U, a)))

def edge_to_arrow_inclusion(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>,
    incl: EdgeInclusion(U, sv, tv, pe)) -> ArrowInclusion(U, Packet.edge(U, sv, tv, pe)):
  match pe:
    case Packet.Edge{H, I, q, k}: incl

def arrow_to_edge_inclusion(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>,
    incl: ArrowInclusion(U, Packet.edge(U, sv, tv, pe))) -> EdgeInclusion(U, sv, tv, pe):
  match pe:
    case Packet.Edge{H, I, q, k}: incl

def MapInclusionKind(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    +e: Support.Edge(s), kind: Support.MapKind) -> Type:
  match kind:
    case Support.InclusionKind{}:
      EdgeInclusion(U,
        obj_at(s, U, m, Support.map_source(s, e)),
        obj_at(s, U, m, Support.map_target(s, e)),
        edge_at(s, U, m, e))
    case _: Unit

def MapInclusion(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s)) -> Type:
  MapInclusionKind(s, U, m, e, Support.map_kind(s, e))

def Inclusions(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  AllT(Support.map_count(s), e => MapInclusion(s, U, m, e))

def extract_map_inclusion(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +e: Support.Edge(s),
    is_incl: {Support.map_kind(s, e) == Support.InclusionKind{} : Support.MapKind},
    mi: MapInclusion(s, U, m, e)) ->
    EdgeInclusion(U,
      obj_at(s, U, m, Support.map_source(s, e)),
      obj_at(s, U, m, Support.map_target(s, e)),
      edge_at(s, U, m, e)):
  %is_incl : MapInclusionKind(s, U, m, e, _)
  mi

def inclusion_at(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    incs: Inclusions(s, U, m), +e: Support.Edge(s),
    is_incl: {Support.map_kind(s, e) == Support.InclusionKind{} : Support.MapKind}) ->
    EdgeInclusion(U,
      obj_at(s, U, m, Support.map_source(s, e)),
      obj_at(s, U, m, Support.map_target(s, e)),
      edge_at(s, U, m, e)):
  extract_map_inclusion(s, U, m, e, is_incl,
    all_t_at(Support.map_count(s), a => MapInclusion(s, U, m, a), incs, e))

def IntegerDomainFlag(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    +v: Support.Vertex(s), flag: Bool) -> Type:
  match flag:
    case False{}: Unit
    case True{}: Vertex.SameExtent(U, obj_at(s, U, m, v), R.domain(U, r))

def IntegerDomainAt(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    +v: Support.Vertex(s)) -> Type:
  IntegerDomainFlag(s, U, r, m, v, Support.is_integer(s, v))

def IntegerDomains(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>) -> Type:
  AllT(Support.class_count(s), v => IntegerDomainAt(s, U, r, m, v))

def extract_integer_domain(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    +v: Support.Vertex(s), hint: {Support.is_integer(s, v) == True{} : Bool},
    dom: IntegerDomainAt(s, U, r, m, v)) ->
    Vertex.SameExtent(U, obj_at(s, U, m, v), R.domain(U, r)):
  %hint : IntegerDomainFlag(s, U, r, m, v, _)
  dom

def integer_domain_at(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    doms: IntegerDomains(s, U, r, m), +v: Support.Vertex(s),
    hint: {Support.is_integer(s, v) == True{} : Bool}) ->
    Vertex.SameExtent(U, obj_at(s, U, m, v), R.domain(U, r)):
  extract_integer_domain(s, U, r, m, v, hint,
    all_t_at(Support.class_count(s), w => IntegerDomainAt(s, U, r, m, w), doms, v))

# A semantic support binding preserves resolved identities and actual
# inheritance inclusions. Only vertices explicitly marked integer receive
# the integer realization domain.
# [impl->req~clafer-integer-extraction~1]
type IntegerBinding<+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>> is Type:
  IntegerBinding{
    realization_valid: R.Valid(U, r),
    admitted: Admitted(s, U, m),
    same_id: SameId(s, U, m),
    inclusions: Inclusions(s, U, m),
    integer_domains: IntegerDomains(s, U, r, m)
  }

def with_binding(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>, -Res: Type,
    b: IntegerBinding<s, U, r, m>,
    k: R.Valid(U, r) -> Admitted(s, U, m) -> SameId(s, U, m) ->
       Inclusions(s, U, m) -> IntegerDomains(s, U, r, m) -> Res) -> Res:
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}:
      k(rv, adm, sid, incs, doms)

def binding_realization(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> R.Valid(U, r):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: rv

def binding_admitted(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> Admitted(s, U, m):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: adm

def binding_to_ambient_valid(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) ->
    AmbientBinding.Valid(U, Support.Vertex(s), Support.Edge(s), Support.shape(s), to_graph_code(s, U, m)):
  to_ambient_valid(s, U, m, binding_admitted(s, U, r, m, b))

def binding_to_ambient(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) ->
    AmbientBinding.Binding<U, Support.Vertex(s), Support.Edge(s), Support.shape(s)>:
  to_ambient(s, U, m, binding_admitted(s, U, r, m, b))

def binding_vertex_valid(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>, +v: Support.Vertex(s)) -> Vertex.Valid(U, obj_at(s, U, m, v)):
  admitted_vertex_valid(s, U, m, binding_admitted(s, U, r, m, b), v)

def binding_arrow_valid(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>, +e: Support.Edge(s)) -> Arrow.Valid(U, arrow_at(s, U, m, e)):
  admitted_arrow_valid(s, U, m, binding_admitted(s, U, r, m, b), e)

def binding_same_id(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> SameId(s, U, m):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: sid

def binding_inclusions(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> Inclusions(s, U, m):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: incs

def binding_inclusion_at(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>, +e: Support.Edge(s),
    is_incl: {Support.map_kind(s, e) == Support.InclusionKind{} : Support.MapKind}) ->
    EdgeInclusion(U,
      obj_at(s, U, m, Support.map_source(s, e)),
      obj_at(s, U, m, Support.map_target(s, e)),
      edge_at(s, U, m, e)):
  inclusion_at(s, U, m, binding_inclusions(s, U, r, m, b), e, is_incl)

def binding_integer_domains(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> IntegerDomains(s, U, r, m):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: doms

def binding_integer_domain_at(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>, +v: Support.Vertex(s),
    hint: {Support.is_integer(s, v) == True{} : Bool}) ->
    Vertex.SameExtent(U, obj_at(s, U, m, v), R.domain(U, r)):
  integer_domain_at(s, U, r, m, binding_integer_domains(s, U, r, m, b), v, hint)

# Widening preserves ambient object containment (Clafer.Constraints.IntegerBinding.widen_subset).
def same_extent_left(-U: Data, +v: Vertex.Code<U>, +w: Vertex.Code<U>,
    se: Vertex.SameExtent(U, v, w)) -> Vertex.Subset(U, v, w):
  match se:
    case (forth, back): forth

def same_extent_right(-U: Data, +v: Vertex.Code<U>, +w: Vertex.Code<U>,
    se: Vertex.SameExtent(U, v, w)) -> Vertex.Subset(U, w, v):
  match se:
    case (forth, back): back

def flip_lift(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, -a: Vertex.Carrier(U, sv),
    res: &b: Vertex.Carrier(U, tv) ->
      Ambient.Equal(Vertex.Carrier(U, tv), Vertex.Carrier(U, sv), U,
        Vertex.embedding(U, tv), Vertex.embedding(U, sv), b, a)) ->
    Vertex.LiftAt(U, sv, tv, a):
  match res:
    case (b, eq): (b, Vertex.equal_sym(U, tv, sv, b, a, eq))

def flip_subset(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>,
    sub: Inclusion.Subset(U, Vertex.Carrier(U, sv), Vertex.Carrier(U, tv),
      Vertex.embedding(U, sv), Vertex.embedding(U, tv))) ->
    Vertex.Subset(U, sv, tv):
  a => flip_lift(U, sv, tv, a, sub(a))

def raw_inclusion_subset(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U, sv), Vertex.Carrier(U, tv), H>, +k: Fn.Code<H, I>,
    incl: Inclusion.Inclusion(U, Vertex.Carrier(U, sv), Vertex.Carrier(U, tv), H, I, q, k,
      Vertex.embedding(U, sv), Vertex.embedding(U, tv))) ->
    Vertex.Subset(U, sv, tv):
  flip_subset(U, sv, tv,
    Inclusion.subset(U, Vertex.Carrier(U, sv), Vertex.Carrier(U, tv), H, I, q, k,
      Vertex.embedding(U, sv), Vertex.embedding(U, tv), incl))

def inclusion_subset(-U: Data, +sv: Vertex.Code<U>, +tv: Vertex.Code<U>, +pe: Packet.Edge<U, sv, tv>,
    incl: EdgeInclusion(U, sv, tv, pe)) -> Vertex.Subset(U, sv, tv):
  match pe:
    case Packet.Edge{H, I, q, k}:
      raw_inclusion_subset(U, sv, tv, Vertex.Box<H>, Vertex.Box<I>,
        Arrow.wrap_span(Vertex.Carrier(U, sv), Vertex.Carrier(U, tv), H, q),
        Arrow.wrap_key(H, I, k),
        incl)

def widen_same_subset(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    same: {Support.class_id(s, x) == Support.class_id(s, y) : Context.DeclId},
    sid: SameId(s, U, m)) ->
    Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)):
  same_extent_left(U, obj_at(s, U, m, x), obj_at(s, U, m, y), sid(x, y, same))

def widen_inclusion_subset(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +e: Support.Edge(s),
    src_eq: {Support.map_source(s, e) == x : Support.Vertex(s)},
    dst_eq: {Support.map_target(s, e) == y : Support.Vertex(s)},
    incl: EdgeInclusion(U,
      obj_at(s, U, m, Support.map_source(s, e)),
      obj_at(s, U, m, Support.map_target(s, e)),
      edge_at(s, U, m, e))) ->
    Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)):
  %src_eq : Vertex.Subset(U, obj_at(s, U, m, _), obj_at(s, U, m, y))
  %dst_eq : Vertex.Subset(U, obj_at(s, U, m, Support.map_source(s, e)), obj_at(s, U, m, _))
  inclusion_subset(U,
    obj_at(s, U, m, Support.map_source(s, e)),
    obj_at(s, U, m, Support.map_target(s, e)),
    edge_at(s, U, m, e),
    incl)

def widen_steps(+s: Support.Support, -x: Support.Vertex(s), -y: Support.Vertex(s),
    w: Widen.Widen<s, x, y>) -> Nat:
  match w:
    case Widen.SameWiden{same}: 1n
    case Widen.InclusionWiden{edge, is_incl, src_eq, dst_eq}: 1n
    case Widen.TransWiden{mid, left, right}:
      Nat.add(widen_steps(s, x, mid, left), widen_steps(s, mid, y, right))

def WidenStep(+s: Support.Support, -U: Data, +m: ModelCode<s, U>) -> Type:
  SameId(s, U, m) & Inclusions(s, U, m)

def WidenSupply(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: WidenStep(s, U, m) & WidenSupply(s, U, m, p)

def binding_widen_step(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> WidenStep(s, U, m):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}: (sid, incs)

def binding_widen_supply_one(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>) -> WidenSupply(s, U, m, 1n):
  (binding_widen_step(s, U, r, m, b), Unit{})

def prepend_widen_split(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, -p: Nat, -b: Nat,
    head: WidenStep(s, U, m),
    pair: WidenSupply(s, U, m, p) & WidenSupply(s, U, m, b)) ->
    WidenSupply(s, U, m, 1n+p) & WidenSupply(s, U, m, b):
  match pair:
    case (left, right): ((head, left), right)

def split_widen_supply(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +a: Nat, +b: Nat,
    supply: WidenSupply(s, U, m, Nat.add(a, b))) ->
    WidenSupply(s, U, m, a) & WidenSupply(s, U, m, b):
  match a:
    case 0n: (Unit{}, supply)
    case 1n+p:
      match supply:
        case (head, rest):
          prepend_widen_split(s, U, m, p, b, head, split_widen_supply(s, U, m, p, b, rest))

def compose_widen_split(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    +x: Support.Vertex(s), +mid: Support.Vertex(s), +y: Support.Vertex(s),
    -nl: Nat, -nr: Nat,
    run_left: WidenSupply(s, U, m, nl) -> Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, mid)),
    run_right: WidenSupply(s, U, m, nr) -> Vertex.Subset(U, obj_at(s, U, m, mid), obj_at(s, U, m, y)),
    split: WidenSupply(s, U, m, nl) & WidenSupply(s, U, m, nr)) ->
    Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)):
  match split:
    case (lsup, rsup):
      Vertex.subset_trans(U, obj_at(s, U, m, x), obj_at(s, U, m, mid), obj_at(s, U, m, y),
        run_left(lsup), run_right(rsup))

def widen_subset_bounded(+s: Support.Support, -U: Data, +m: ModelCode<s, U>, +bound: Nat,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +w: Widen.Widen<s, x, y>,
    +fits: Order.LE(Widen.widen_depth(s, x, y, w), bound),
    supply: WidenSupply(s, U, m, widen_steps(s, x, y, w))) ->
    Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)):
  match bound:
    case 0n:
      match w:
        case Widen.SameWiden{same}:
          match supply:
            case ((sid, incs), rest):
              widen_same_subset(s, U, m, x, y, same, sid)
        case Widen.InclusionWiden{edge, is_incl, src_eq, dst_eq}:
          match supply:
            case ((sid, incs), rest):
              widen_inclusion_subset(s, U, m, x, y, edge, src_eq, dst_eq,
                inclusion_at(s, U, m, incs, edge, is_incl))
        case Widen.TransWiden{mid, left, right}:
          Index.absurd(Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)), fits)
    case 1n+n:
      match w:
        case Widen.SameWiden{same}:
          match supply:
            case ((sid, incs), rest):
              widen_same_subset(s, U, m, x, y, same, sid)
        case Widen.InclusionWiden{edge, is_incl, src_eq, dst_eq}:
          match supply:
            case ((sid, incs), rest):
              widen_inclusion_subset(s, U, m, x, y, edge, src_eq, dst_eq,
                inclusion_at(s, U, m, incs, edge, is_incl))
        case Widen.TransWiden{mid, left, right}:
          compose_widen_split(s, U, m, x, mid, y,
            widen_steps(s, x, mid, left), widen_steps(s, mid, y, right),
            lsup => widen_subset_bounded(s, U, m, n, x, mid, left,
              Natural.trans(
                Widen.widen_depth(s, x, mid, left),
                Nat.add(Widen.widen_depth(s, x, mid, left), Widen.widen_depth(s, mid, y, right)),
                n,
                Widen.le_add_left(Widen.widen_depth(s, x, mid, left), Widen.widen_depth(s, mid, y, right)),
                fits),
              lsup),
            rsup => widen_subset_bounded(s, U, m, n, mid, y, right,
              Natural.trans(
                Widen.widen_depth(s, mid, y, right),
                Nat.add(Widen.widen_depth(s, x, mid, left), Widen.widen_depth(s, mid, y, right)),
                n,
                Widen.le_add_right(Widen.widen_depth(s, x, mid, left), Widen.widen_depth(s, mid, y, right)),
                fits),
              rsup),
            split_widen_supply(s, U, m,
              widen_steps(s, x, mid, left), widen_steps(s, mid, y, right), supply))

# [proof->req~clafer-integer-extraction~1]
def widen_subset(+s: Support.Support, -U: Data, +m: ModelCode<s, U>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +w: Widen.Widen<s, x, y>,
    supply: WidenSupply(s, U, m, widen_steps(s, x, y, w))) ->
    Vertex.Subset(U, obj_at(s, U, m, x), obj_at(s, U, m, y)):
  +d: Nat = Widen.widen_depth(s, x, y, w)
  widen_subset_bounded(s, U, m, d, x, y, w, Order.refl(d), supply)

# Typed integer collection supplies the domain hypothesis, not uniqueness
# (Clafer.Constraints.IntegerBinding.singleton_defined).
def carrier_contains_step(-U: Data, +v: Vertex.Code<U>, +x: Vertex.Carrier(U, v),
    realized: Fn.RealizationAt(Vertex.Carrier(U, v), U, Vertex.embedding(U, v), x)) ->
    &u: U -> Vertex.Contains(U, v, u):
  match v:
    case Vertex.Code{A, Fn.Code{e}}:
      match realized:
        case (+u, eq):
          (u, (x, Equal.sym(U, u, e(Vertex.unbox(A, x)), eq)))

def carrier_contains(-U: Data, +v: Vertex.Code<U>, valid: Vertex.Valid(U, v), +x: Vertex.Carrier(U, v)) ->
    &u: U -> Vertex.Contains(U, v, u):
  match valid:
    case (live, inj):
      carrier_contains_step(U, v, x, live(x))

def contains_in_domain(-U: Data, +r: R.Code<U>, +obj: Vertex.Code<U>,
    dom: Vertex.SameExtent(U, obj, R.domain(U, r)),
    +x: U, hx: Vertex.Contains(U, obj, x)) -> R.InDomain(U, r, x):
  match dom:
    case (forth, back):
      R.member_forward(U, r, x, Vertex.contains_forward(U, obj, R.domain(U, r), x, forth, hx))

def decode_from_in_domain(-U: Data, +r: R.Code<U>, inv: R.Inverse(U, r), +x: U,
    member: R.InDomain(U, r, x)) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n})):
  match r:
    case R.Code{Fn.Code{encode}, Fn.Code{decode}}:
      match member:
        case (k, at_k):
          +k: Z.Integer = k
          +eq_k: {x == encode(k) : U} = at_k
          (k,
           (Equal.trans(Z.Integer, k, decode(encode(k)), decode(x),
              Equal.sym(Z.Integer, decode(encode(k)), k, inv(k)),
              Equal.cong(U, Z.Integer, decode, encode(k), x, Equal.sym(U, x, encode(k), eq_k))),
            (Singleton.single_same(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, k, x, eq_k),
             Singleton.single_same(U, R.Code{Fn.Code{encode}, Fn.Code{decode}}, k, x, eq_k))))

def domain_singleton_defined(-U: Data, +r: R.Code<U>, rv: R.Valid(U, r),
    +obj: Vertex.Code<U>, dom: Vertex.SameExtent(U, obj, R.domain(U, r)),
    +x: U, hx: Vertex.Contains(U, obj, x)) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n})):
  match rv:
    case (emb, (dec_live, inv)):
      decode_from_in_domain(U, r, inv, x, contains_in_domain(U, r, obj, dom, x, hx))

# [proof->req~clafer-integer-extraction~1]
def singleton_defined(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    rv: R.Valid(U, r), +v: Support.Vertex(s), hint: {Support.is_integer(s, v) == True{} : Bool},
    dom: Vertex.SameExtent(U, obj_at(s, U, m, v), R.domain(U, r)),
    +x: U, hx: Vertex.Contains(U, obj_at(s, U, m, v), x)) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n})):
  domain_singleton_defined(U, r, rv, obj_at(s, U, m, v), dom, x, hx)

# [proof->req~clafer-integer-extraction~1]
def binding_singleton_defined(+s: Support.Support, -U: Data, +r: R.Code<U>, +m: ModelCode<s, U>,
    b: IntegerBinding<s, U, r, m>,
    +v: Support.Vertex(s), hint: {Support.is_integer(s, v) == True{} : Bool},
    +x: U, hx: Vertex.Contains(U, obj_at(s, U, m, v), x)) ->
    &n: Z.Integer -> (Fn.At(U, Z.Integer, R.decoding(U, r), x, n) &
      Result.Valid(U, r, Singleton.singleton(U, x), Some{n})):
  match b:
    case IntegerBinding{rv, adm, sid, incs, doms}:
      domain_singleton_defined(U, r, rv, obj_at(s, U, m, v),
        integer_domain_at(s, U, r, m, doms, v, hint), x, hx)
