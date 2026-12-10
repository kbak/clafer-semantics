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
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../syntax/Natural.bend as Natural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw

# SoSyM Appendix 4 D.2-D.4 and Appendix 2 B.1: observable support and
# environment invariance, link equivalence across repeated map identities,
# coherent resolved model bindings, model/environment congruence for arbitrary
# typed constraint expressions, and widening path irrelevance.
# Mirrors Clafer/Constraints/DenotationInvariance.lean.

# ============================================================================
# 1. LinkEquivalence and ambient-relation reduction invariance
# ============================================================================

# Ambient source and target maps composed through an arrow's endpoint embeddings.
def arrow_source_ambient(-U: Data, +a: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U, a), U>:
  Fn.compose(
    Arrow.Head(U, a),
    Vertex.Carrier(U, Arrow.source(U, a)),
    U,
    Raw.source(
      Vertex.Carrier(U, Arrow.source(U, a)),
      Vertex.Carrier(U, Arrow.target(U, a)),
      Arrow.Head(U, a),
      Arrow.span(U, a)),
    Vertex.embedding(U, Arrow.source(U, a)))

def arrow_target_ambient(-U: Data, +a: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U, a), U>:
  Fn.compose(
    Arrow.Head(U, a),
    Vertex.Carrier(U, Arrow.target(U, a)),
    U,
    Raw.target(
      Vertex.Carrier(U, Arrow.source(U, a)),
      Vertex.Carrier(U, Arrow.target(U, a)),
      Arrow.Head(U, a),
      Arrow.span(U, a)),
    Vertex.embedding(U, Arrow.target(U, a)))

# Live endpoint totality of an ambient arrow's underlying span.
def SpanValid(-U: Data, +a: Arrow.Code<U>) -> Type:
  Raw.Valid(
    Vertex.Carrier(U, Arrow.source(U, a)),
    Vertex.Carrier(U, Arrow.target(U, a)),
    Arrow.Head(U, a),
    Arrow.span(U, a))

def span_valid_of_arrow(-U: Data, +a: Arrow.Code<U>, valid: Arrow.Valid(U, a)) -> SpanValid(U, a):
  match valid:
    case (vs, (rv, kr)): rv

# Pointwise link image with roundtrip identity and ambient endpoint preservation
# across possibly distinct subtype endpoints in the same ambient universe U.
def LinkPoint(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    f: Fn.Code<Arrow.Head(U, q), Arrow.Head(U, r)>,
    g: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, q)>,
    -h: Arrow.Head(U, q)) -> Type:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      &k: Arrow.Head(U, r) ->
        ({k == ff(h) : Arrow.Head(U, r)} &
         ({gg(k) == h : Arrow.Head(U, q)} &
          (Ambient.Equal(Arrow.Head(U, r), Arrow.Head(U, q), U,
             arrow_source_ambient(U, r), arrow_source_ambient(U, q), k, h) &
           Ambient.Equal(Arrow.Head(U, r), Arrow.Head(U, q), U,
             arrow_target_ambient(U, r), arrow_target_ambient(U, q), k, h))))

# Equality of resolved map identity preserves the original link occurrences,
# including their ambient endpoints, even across repeated support vertices.
# [impl->req~clafer-constraint-semantic-laws~1]
type LinkEquivalence<-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>> is Type:
  LinkEquivalence{
    +to_fn: Fn.Code<Arrow.Head(U, q), Arrow.Head(U, r)>,
    +from_fn: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, q)>,
    forth: @+h: Arrow.Head(U, q) -> LinkPoint(U, q, r, to_fn, from_fn, h),
    back: @+k: Arrow.Head(U, r) -> LinkPoint(U, r, q, from_fn, to_fn, k)
  }

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_refl(-U: Data, +q: Arrow.Code<U>) -> LinkEquivalence<U, q, q>:
  LinkEquivalence{
    Fn.identity(Arrow.Head(U, q)),
    Fn.identity(Arrow.Head(U, q)),
    h => (h, ({==}, ({==},
      (Vertex.code_refl(Arrow.Head(U, q), U, arrow_source_ambient(U, q), h),
       Vertex.code_refl(Arrow.Head(U, q), U, arrow_target_ambient(U, q), h))))),
    h => (h, ({==}, ({==},
      (Vertex.code_refl(Arrow.Head(U, q), U, arrow_source_ambient(U, q), h),
       Vertex.code_refl(Arrow.Head(U, q), U, arrow_target_ambient(U, q), h)))))}

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_sym(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    e: LinkEquivalence<U, q, r>) -> LinkEquivalence<U, r, q>:
  match e:
    case LinkEquivalence{f, g, forth, back}:
      LinkEquivalence{g, f, back, forth}

def link_trans_finish(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>, +s: Arrow.Code<U>,
    -ff: Arrow.Head(U, q) -> Arrow.Head(U, r),
    -ffi: Arrow.Head(U, r) -> Arrow.Head(U, q),
    -gg: Arrow.Head(U, r) -> Arrow.Head(U, s),
    -ggi: Arrow.Head(U, s) -> Arrow.Head(U, r),
    -x: Arrow.Head(U, q), -y: Arrow.Head(U, r),
    hy: {y == ff(x) : Arrow.Head(U, r)},
    iy: {ffi(y) == x : Arrow.Head(U, q)},
    sy: Ambient.Equal(Arrow.Head(U, r), Arrow.Head(U, q), U,
          arrow_source_ambient(U, r), arrow_source_ambient(U, q), y, x),
    ty: Ambient.Equal(Arrow.Head(U, r), Arrow.Head(U, q), U,
          arrow_target_ambient(U, r), arrow_target_ambient(U, q), y, x),
    next_pt: LinkPoint(U, r, s, Fn.Code{gg}, Fn.Code{ggi}, y)) ->
    LinkPoint(U, q, s, Fn.Code{a => gg(ff(a))}, Fn.Code{c => ffi(ggi(c))}, x):
  match next_pt:
    case (z, (hz, (iz, (sz, tz)))):
      (z,
       (Equal.trans(Arrow.Head(U, s), z, gg(y), gg(ff(x)), hz,
          Equal.cong(Arrow.Head(U, r), Arrow.Head(U, s), gg, y, ff(x), hy)),
        (Equal.trans(Arrow.Head(U, q), ffi(ggi(z)), ffi(y), x,
           Equal.cong(Arrow.Head(U, r), Arrow.Head(U, q), ffi, ggi(z), y, iz), iy),
         (Vertex.code_trans(Arrow.Head(U, s), Arrow.Head(U, r), Arrow.Head(U, q), U,
            arrow_source_ambient(U, s), arrow_source_ambient(U, r), arrow_source_ambient(U, q),
            z, y, x, sz, sy),
          Vertex.code_trans(Arrow.Head(U, s), Arrow.Head(U, r), Arrow.Head(U, q), U,
            arrow_target_ambient(U, s), arrow_target_ambient(U, r), arrow_target_ambient(U, q),
            z, y, x, tz, ty)))))

def link_trans_step(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>, +s: Arrow.Code<U>,
    +f: Fn.Code<Arrow.Head(U, q), Arrow.Head(U, r)>,
    +fi: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, q)>,
    +g: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, s)>,
    +gi: Fn.Code<Arrow.Head(U, s), Arrow.Head(U, r)>,
    -x: Arrow.Head(U, q),
    pt: LinkPoint(U, q, r, f, fi, x),
    next: @+y: Arrow.Head(U, r) -> LinkPoint(U, r, s, g, gi, y)) ->
    LinkPoint(U, q, s,
      Fn.compose(Arrow.Head(U, q), Arrow.Head(U, r), Arrow.Head(U, s), f, g),
      Fn.compose(Arrow.Head(U, s), Arrow.Head(U, r), Arrow.Head(U, q), gi, fi), x):
  match f fi g gi:
    case Fn.Code{ff} Fn.Code{ffi} Fn.Code{gg} Fn.Code{ggi}:
      match pt:
        case (+y, (hy, (iy, (sy, ty)))):
          link_trans_finish(U, q, r, s, ff, ffi, gg, ggi, x, y, hy, iy, sy, ty, next(y))

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_trans(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>, +s: Arrow.Code<U>,
    e1: LinkEquivalence<U, q, r>, e2: LinkEquivalence<U, r, s>) -> LinkEquivalence<U, q, s>:
  match e1 e2:
    case LinkEquivalence{f, fi, ef, eb} LinkEquivalence{g, gi, hf, hb}:
      LinkEquivalence{
        Fn.compose(Arrow.Head(U, q), Arrow.Head(U, r), Arrow.Head(U, s), f, g),
        Fn.compose(Arrow.Head(U, s), Arrow.Head(U, r), Arrow.Head(U, q), gi, fi),
        x => link_trans_step(U, q, r, s, f, fi, g, gi, x, ef(x), hf),
        z => link_trans_step(U, s, r, q, gi, g, fi, f, z, hb(z), eb)}

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_of_arrow_eq(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    eq: {q == r : Arrow.Code<U>}) -> LinkEquivalence<U, q, r>:
  %eq : LinkEquivalence<U, q, _>
  link_equiv_refl(U, q)

# Ambient relation reduction under LinkEquivalence (Clafer.Constraints.LinkEquivalence.reduction).
def link_red_build(-U: Data,
    -Aq: Data, -Bq: Data, -Hq: Data,
    -Cr: Data, -Dr: Data, -Hr: Data,
    -qs: Hq -> Aq, -qt: Hq -> Bq,
    -rs: Hr -> Cr, -rt: Hr -> Dr,
    -eaq: Aq -> U, -ebq: Bq -> U,
    -ecr: Cr -> U, -edr: Dr -> U,
    -x: U, -y: U,
    -h: Hq, -a: Aq, -b: Bq, +k: Hr,
    hs: {qs(h) == a : Aq}, ht: {qt(h) == b : Bq},
    from_eq: {eaq(a) == x : U}, to_eq: {ebq(b) == y : U},
    pres_src: {ecr(rs(k)) == eaq(qs(h)) : U},
    pres_tgt: {edr(rt(k)) == ebq(qt(h)) : U},
    c_real: &c: Cr -> {c == rs(k) : Cr},
    d_real: &d: Dr -> {d == rt(k) : Dr}) ->
    Image.Traversal<U, Cr, Dr, Hr, Raw.Code{Fn.Code{rs}, Fn.Code{rt}}, Fn.Code{ecr}, Fn.Code{edr}, x, y>:
  match c_real:
    case (+c, c_eq):
      match d_real:
        case (+d, d_eq):
          +c_eq: {c == rs(k) : Cr} = c_eq
          +d_eq: {d == rt(k) : Dr} = d_eq
          Image.Traversal{
            k, c, d,
            Equal.sym(Cr, c, rs(k), c_eq),
            Equal.sym(Dr, d, rt(k), d_eq),
            Equal.trans(U, ecr(c), ecr(rs(k)), x,
              Equal.cong(Cr, U, ecr, c, rs(k), c_eq),
              Equal.trans(U, ecr(rs(k)), eaq(qs(h)), x, pres_src,
                Equal.trans(U, eaq(qs(h)), eaq(a), x,
                  Equal.cong(Aq, U, eaq, qs(h), a, hs), from_eq))),
            Equal.trans(U, edr(d), edr(rt(k)), y,
              Equal.cong(Dr, U, edr, d, rt(k), d_eq),
              Equal.trans(U, edr(rt(k)), ebq(qt(h)), y, pres_tgt,
                Equal.trans(U, ebq(qt(h)), ebq(b), y,
                  Equal.cong(Bq, U, ebq, qt(h), b, ht), to_eq)))}

def link_red_with_point(-U: Data,
    -Aq: Data, -Bq: Data, -Hq: Data,
    -Cr: Data, -Dr: Data, -Hr: Data,
    +sq: Raw.Code<Aq, Bq, Hq>, +sr: Raw.Code<Cr, Dr, Hr>,
    +eaq: Fn.Code<Aq, U>, +ebq: Fn.Code<Bq, U>,
    +ecr: Fn.Code<Cr, U>, +edr: Fn.Code<Dr, U>,
    vr: Raw.Valid(Cr, Dr, Hr, sr),
    -x: U, -y: U,
    -h: Hq, -a: Aq, -b: Bq, +k: Hr,
    hs: Ends.EqAt(Hq, Aq, Aq, Raw.source(Aq, Bq, Hq, sq), Fn.identity(Aq), h, a),
    ht: Ends.EqAt(Hq, Bq, Bq, Raw.target(Aq, Bq, Hq, sq), Fn.identity(Bq), h, b),
    from_eq: Ambient.Equal(Aq, U, U, eaq, Fn.identity(U), a, x),
    to_eq: Ambient.Equal(Bq, U, U, ebq, Fn.identity(U), b, y),
    pres_src: Ambient.Equal(Hr, Hq, U,
      Fn.compose(Hr, Cr, U, Raw.source(Cr, Dr, Hr, sr), ecr),
      Fn.compose(Hq, Aq, U, Raw.source(Aq, Bq, Hq, sq), eaq), k, h),
    pres_tgt: Ambient.Equal(Hr, Hq, U,
      Fn.compose(Hr, Dr, U, Raw.target(Cr, Dr, Hr, sr), edr),
      Fn.compose(Hq, Bq, U, Raw.target(Aq, Bq, Hq, sq), ebq), k, h)) ->
    Image.Traversal<U, Cr, Dr, Hr, sr, ecr, edr, x, y>:
  match sq sr eaq ebq ecr edr:
    case Raw.Code{Fn.Code{qs}, Fn.Code{qt}} Raw.Code{Fn.Code{rs}, Fn.Code{rt}} Fn.Code{ea} Fn.Code{eb} Fn.Code{ec} Fn.Code{ed}:
      match vr:
        case (rs_live, rt_live):
          link_red_build(U, Aq, Bq, Hq, Cr, Dr, Hr, qs, qt, rs, rt, ea, eb, ec, ed,
            x, y, h, a, b, k, hs, ht, from_eq, to_eq, pres_src, pres_tgt,
            rs_live(k), rt_live(k))

def link_red_point(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    +f: Fn.Code<Arrow.Head(U, q), Arrow.Head(U, r)>,
    +g: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, q)>,
    vr: SpanValid(U, r),
    -x: U, -y: U,
    -h: Arrow.Head(U, q),
    -a: Vertex.Carrier(U, Arrow.source(U, q)),
    -b: Vertex.Carrier(U, Arrow.target(U, q)),
    hs: Ends.EqAt(Arrow.Head(U, q), Vertex.Carrier(U, Arrow.source(U, q)), Vertex.Carrier(U, Arrow.source(U, q)),
          Raw.source(Vertex.Carrier(U, Arrow.source(U, q)), Vertex.Carrier(U, Arrow.target(U, q)),
            Arrow.Head(U, q), Arrow.span(U, q)),
          Fn.identity(Vertex.Carrier(U, Arrow.source(U, q))), h, a),
    ht: Ends.EqAt(Arrow.Head(U, q), Vertex.Carrier(U, Arrow.target(U, q)), Vertex.Carrier(U, Arrow.target(U, q)),
          Raw.target(Vertex.Carrier(U, Arrow.source(U, q)), Vertex.Carrier(U, Arrow.target(U, q)),
            Arrow.Head(U, q), Arrow.span(U, q)),
          Fn.identity(Vertex.Carrier(U, Arrow.target(U, q))), h, b),
    from_eq: Ambient.Equal(Vertex.Carrier(U, Arrow.source(U, q)), U, U,
               Vertex.embedding(U, Arrow.source(U, q)), Fn.identity(U), a, x),
    to_eq: Ambient.Equal(Vertex.Carrier(U, Arrow.target(U, q)), U, U,
             Vertex.embedding(U, Arrow.target(U, q)), Fn.identity(U), b, y),
    pt: LinkPoint(U, q, r, f, g, h)) ->
    Collection.AmbientRel(U, r, x, y):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      match pt:
        case (+k, (hk, (ik, (ps, pt_eq)))):
          link_red_with_point(U,
            Vertex.Carrier(U, Arrow.source(U, q)),
            Vertex.Carrier(U, Arrow.target(U, q)),
            Arrow.Head(U, q),
            Vertex.Carrier(U, Arrow.source(U, r)),
            Vertex.Carrier(U, Arrow.target(U, r)),
            Arrow.Head(U, r),
            Arrow.span(U, q), Arrow.span(U, r),
            Vertex.embedding(U, Arrow.source(U, q)),
            Vertex.embedding(U, Arrow.target(U, q)),
            Vertex.embedding(U, Arrow.source(U, r)),
            Vertex.embedding(U, Arrow.target(U, r)),
            vr, x, y, h, a, b, k, hs, ht, from_eq, to_eq, ps, pt_eq)

def link_red_forth(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    +f: Fn.Code<Arrow.Head(U, q), Arrow.Head(U, r)>,
    +g: Fn.Code<Arrow.Head(U, r), Arrow.Head(U, q)>,
    vr: SpanValid(U, r),
    forth: @+h: Arrow.Head(U, q) -> LinkPoint(U, q, r, f, g, h),
    -x: U, -y: U,
    path: Collection.AmbientRel(U, q, x, y)) -> Collection.AmbientRel(U, r, x, y):
  match path:
    case Image.Traversal{+h, a, b, hs, ht, from_eq, to_eq}:
      link_red_point(U, q, r, f, g, vr, x, y, h, a, b, hs, ht, from_eq, to_eq, forth(h))

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_reduction_to(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vr: SpanValid(U, r), e: LinkEquivalence<U, q, r>,
    -x: U, -y: U, path: Collection.AmbientRel(U, q, x, y)) ->
    Collection.AmbientRel(U, r, x, y):
  match e:
    case LinkEquivalence{f, g, forth, back}:
      link_red_forth(U, q, r, f, g, vr, forth, x, y, path)

# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_reduction_of(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vq: SpanValid(U, q), e: LinkEquivalence<U, q, r>,
    -x: U, -y: U, path: Collection.AmbientRel(U, r, x, y)) ->
    Collection.AmbientRel(U, q, x, y):
  match e:
    case LinkEquivalence{f, g, forth, back}:
      link_red_forth(U, r, q, g, f, vq, back, x, y, path)

# Single-copy bidirectional ambient relation equivalence from one LinkEquivalence.
# [proof->req~clafer-constraint-semantic-laws~1]
def link_equiv_same_rel(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vq: SpanValid(U, q), vr: SpanValid(U, r), e: LinkEquivalence<U, q, r>) ->
    Collection.SameRelSet(U, Collection.AmbientRel(U, q), Collection.AmbientRel(U, r)):
  match e:
    case LinkEquivalence{f, g, forth, back}:
      (x => y => path => link_red_forth(U, q, r, f, g, vr, forth, x, y, path),
       x => y => path => link_red_forth(U, r, q, g, f, vq, back, x, y, path))

def link_equiv_reduction_to_valid(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vr: Arrow.Valid(U, r), e: LinkEquivalence<U, q, r>,
    -x: U, -y: U, path: Collection.AmbientRel(U, q, x, y)) ->
    Collection.AmbientRel(U, r, x, y):
  link_equiv_reduction_to(U, q, r, span_valid_of_arrow(U, r, vr), e, x, y, path)

def link_equiv_reduction_of_valid(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vq: Arrow.Valid(U, q), e: LinkEquivalence<U, q, r>,
    -x: U, -y: U, path: Collection.AmbientRel(U, r, x, y)) ->
    Collection.AmbientRel(U, q, x, y):
  link_equiv_reduction_of(U, q, r, span_valid_of_arrow(U, q, vq), e, x, y, path)

def link_equiv_same_rel_valid(-U: Data, +q: Arrow.Code<U>, +r: Arrow.Code<U>,
    vq: Arrow.Valid(U, q), vr: Arrow.Valid(U, r), e: LinkEquivalence<U, q, r>) ->
    Collection.SameRelSet(U, Collection.AmbientRel(U, q), Collection.AmbientRel(U, r)):
  link_equiv_same_rel(U, q, r, span_valid_of_arrow(U, q, vq), span_valid_of_arrow(U, r, vr), e)

# ============================================================================
# 2. Coherent bindings and repeated-map denotation invariance
# ============================================================================

# Raw graph bindings become resolved model environments only when repeated
# map identities agree on original links as well as classes. Names remain irrelevant.
# [impl->req~clafer-constraint-environments~1]
def Coherent(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) -> Type:
  @+e: Support.Edge(s) -> @+f: Support.Edge(s) ->
    {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId} ->
    {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind} ->
    LinkEquivalence<U, Binding.arrow_at(s, U, m, e), Binding.arrow_at(s, U, m, f)>

# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_map_denotation_to(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    coh: Coherent(s, U, m),
    +e: Support.Edge(s), +f: Support.Edge(s),
    vf: SpanValid(U, Binding.arrow_at(s, U, m, f)),
    ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId},
    hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind},
    -x: U, -y: U,
    h: Denotation.eval_rel(U, s, m, ctx, env,
         Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y)) ->
    Denotation.eval_rel(U, s, m, ctx, env,
      Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y):
  link_equiv_reduction_to(U, Binding.arrow_at(s, U, m, e), Binding.arrow_at(s, U, m, f),
    vf, coh(e, f, ho, hk), x, y, h)

# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_map_denotation_of(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    coh: Coherent(s, U, m),
    +e: Support.Edge(s), +f: Support.Edge(s),
    ve: SpanValid(U, Binding.arrow_at(s, U, m, e)),
    ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId},
    hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind},
    -x: U, -y: U,
    h: Denotation.eval_rel(U, s, m, ctx, env,
         Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y)) ->
    Denotation.eval_rel(U, s, m, ctx, env,
      Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y):
  link_equiv_reduction_of(U, Binding.arrow_at(s, U, m, e), Binding.arrow_at(s, U, m, f),
    ve, coh(e, f, ho, hk), x, y, h)

# [proof->req~clafer-constraint-semantic-laws~1]
def repeated_map_same_rel(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    coh: Coherent(s, U, m),
    +e: Support.Edge(s), +f: Support.Edge(s),
    ve: SpanValid(U, Binding.arrow_at(s, U, m, e)),
    vf: SpanValid(U, Binding.arrow_at(s, U, m, f)),
    ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId},
    hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind}) ->
    Collection.SameRelSet(U,
      x => y => Denotation.eval_rel(U, s, m, ctx, env,
        Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y),
      x => y => Denotation.eval_rel(U, s, m, ctx, env,
        Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y)):
  link_equiv_same_rel(U, Binding.arrow_at(s, U, m, e), Binding.arrow_at(s, U, m, f),
    ve, vf, coh(e, f, ho, hk))

def repeated_map_denotation_to_binding(+s: Support.Support, -U: Data,
    +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    b: Binding.IntegerBinding<s, U, r, m>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    coh: Coherent(s, U, m),
    +e: Support.Edge(s), +f: Support.Edge(s),
    ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId},
    hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind},
    -x: U, -y: U,
    h: Denotation.eval_rel(U, s, m, ctx, env,
         Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y)) ->
    Denotation.eval_rel(U, s, m, ctx, env,
      Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y):
  repeated_map_denotation_to(s, U, m, ctx, env, coh, e, f,
    span_valid_of_arrow(U, Binding.arrow_at(s, U, m, f), Binding.binding_arrow_valid(s, U, r, m, b, f)),
    ho, hk, x, y, h)

def repeated_map_denotation_of_binding(+s: Support.Support, -U: Data,
    +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    b: Binding.IntegerBinding<s, U, r, m>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    coh: Coherent(s, U, m),
    +e: Support.Edge(s), +f: Support.Edge(s),
    ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId},
    hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind},
    -x: U, -y: U,
    h: Denotation.eval_rel(U, s, m, ctx, env,
         Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y)) ->
    Denotation.eval_rel(U, s, m, ctx, env,
      Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y):
  repeated_map_denotation_of(s, U, m, ctx, env, coh, e, f,
    span_valid_of_arrow(U, Binding.arrow_at(s, U, m, e), Binding.binding_arrow_valid(s, U, r, m, b, e)),
    ho, hk, x, y, h)

# ============================================================================
# 3. Affine copy infrastructure and model agreement
# ============================================================================

# Exact finite tuple of n independent affine resources of type A.
def Copies(-A: Type, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: A & Copies(A, p)

def prepend_copies_split(-A: Type, -p: Nat, -b: Nat,
    hd: A, pair: Copies(A, p) & Copies(A, b)) -> Copies(A, 1n+p) & Copies(A, b):
  match pair:
    case (left, right): ((hd, left), right)

def split_copies(-A: Type, +a: Nat, +b: Nat, sup: Copies(A, Nat.add(a, b))) ->
    Copies(A, a) & Copies(A, b):
  match a:
    case 0n: (Unit{}, sup)
    case 1n+p:
      match sup:
        case (hd, rest):
          prepend_copies_split(A, p, b, hd, split_copies(A, p, b, rest))

def zip_apply_copies(-A: Type, -B: Type, +n: Nat, fs: Copies(A -> B, n), xs: Copies(A, n)) -> Copies(B, n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match fs:
        case (f, ft):
          match xs:
            case (hd, tl): (f(hd), zip_apply_copies(A, B, p, ft, tl))

# Pure copyable pointwise equality between two length-n vectors of Data elements.
def VecEq(-A: Data, +n: Nat, +xs: Finite.Vec(A, n), +ys: Finite.Vec(A, n)) -> Data:
  match n:
    case 0n: Unit
    case 1n+p:
      match xs ys:
        case Finite.Cell{x, xt} Finite.Cell{y, yt}:
          Finite.Cell<{x == y : A}, VecEq(A, p, xt, yt)>

def vec_eq_refl(-A: Data, +n: Nat, +xs: Finite.Vec(A, n)) -> VecEq(A, n, xs, xs):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{x, xt}: Finite.Cell{{==}, vec_eq_refl(A, p, xt)}

def vec_eq_get(-A: Data, +n: Nat, +xs: Finite.Vec(A, n), +ys: Finite.Vec(A, n),
    +eqs: VecEq(A, n, xs, ys), +i: Index.At(n)) ->
    {Finite.get(A, n, xs, i) == Finite.get(A, n, ys, i) : A}:
  match n:
    case 0n:
      Index.absurd({Finite.get(A, 0n, xs, i) == Finite.get(A, 0n, ys, i) : A}, i)
    case 1n+p:
      match xs ys eqs:
        case Finite.Cell{x, xt} Finite.Cell{y, yt} Finite.Cell{eq_hd, eq_tl}:
          match i:
            case Index.ZeroIndex{}: eq_hd
            case Index.NextIndex{j}: vec_eq_get(A, p, xt, yt, eq_tl, j)

def shift_vec_eq_copies(-A: Data, +p: Nat, +x: A, +xt: Finite.Vec(A, p),
    +y: A, +yt: Finite.Vec(A, p), +k: Nat,
    cs: Copies(@+i: Index.At(1n+p) ->
          {Finite.get(A, 1n+p, Finite.Cell{x, xt}, i) ==
           Finite.get(A, 1n+p, Finite.Cell{y, yt}, i) : A}, k)) ->
    Copies(@+j: Index.At(p) -> {Finite.get(A, p, xt, j) == Finite.get(A, p, yt, j) : A}, k):
  match k:
    case 0n: Unit{}
    case 1n+r:
      match cs:
        case (f, rest): (j => f(Index.NextIndex{j}), shift_vec_eq_copies(A, p, x, xt, y, yt, r, rest))

def vec_eq_of_copies(-A: Data, +n: Nat, +xs: Finite.Vec(A, n), +ys: Finite.Vec(A, n),
    cs: Copies(@+i: Index.At(n) -> {Finite.get(A, n, xs, i) == Finite.get(A, n, ys, i) : A}, n)) ->
    VecEq(A, n, xs, ys):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x, xt} Finite.Cell{y, yt}:
          match cs:
            case (f_hd, rest):
              Finite.Cell{
                f_hd(Index.ZeroIndex{}),
                vec_eq_of_copies(A, p, xt, yt, shift_vec_eq_copies(A, p, x, xt, y, yt, p, rest))}

def arrow_vec_of(-U: Data, +n: Nat, +objs: Finite.Vec(Vertex.Code<U>, n),
    +ms: List<&2, Support.MapRef<n>>,
    eds: Support.AllD(Support.MapRef<n>, r => Binding.EdgeEntry(U, n, objs, r), ms)) ->
    Finite.Vec(Arrow.Code<U>, List.length(&2, Support.MapRef<n>, ms)):
  match ms:
    case []: Unit{}
    case r <> rest:
      match eds:
        case Support.PairD{pe, tl}:
          Finite.Cell{
            Packet.edge(U,
              Binding.vec_obj(U, n, objs, Support.ref_source(n, r)),
              Binding.vec_obj(U, n, objs, Support.ref_target(n, r)),
              pe),
            arrow_vec_of(U, n, objs, rest, tl)}

def arrow_vec(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) ->
    Finite.Vec(Arrow.Code<U>, Support.map_count(s)):
  match m:
    case Binding.ModelCode{objs, eds}:
      arrow_vec_of(U, Support.class_count(s), objs, Support.maps(s), eds)

def get_arrow_vec_of(-U: Data, +n: Nat, +objs: Finite.Vec(Vertex.Code<U>, n),
    +ms: List<&2, Support.MapRef<n>>,
    +eds: Support.AllD(Support.MapRef<n>, r => Binding.EdgeEntry(U, n, objs, r), ms),
    +e: Index.At(List.length(&2, Support.MapRef<n>, ms))) ->
    {Finite.get(Arrow.Code<U>, List.length(&2, Support.MapRef<n>, ms),
       arrow_vec_of(U, n, objs, ms, eds), e) ==
     Packet.edge(U,
       Binding.vec_obj(U, n, objs, Support.ref_source(n,
         Lists.get(Support.MapRef<n>, ms, e))),
       Binding.vec_obj(U, n, objs, Support.ref_target(n,
         Lists.get(Support.MapRef<n>, ms, e))),
       Support.all_d_at(Support.MapRef<n>, ms, r => Binding.EdgeEntry(U, n, objs, r), e, eds)) :
     Arrow.Code<U>}:
  match ms:
    case []:
      Index.absurd(
        {Finite.get(Arrow.Code<U>, 0n, arrow_vec_of(U, n, objs, [], eds), e) ==
         Packet.edge(U,
           Binding.vec_obj(U, n, objs, Support.ref_source(n, Lists.get(Support.MapRef<n>, [], e))),
           Binding.vec_obj(U, n, objs, Support.ref_target(n, Lists.get(Support.MapRef<n>, [], e))),
           Support.all_d_at(Support.MapRef<n>, [], r => Binding.EdgeEntry(U, n, objs, r), e, eds)) :
         Arrow.Code<U>}, e)
    case r <> rest:
      match eds:
        case Support.PairD{pe, tl}:
          match e:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_arrow_vec_of(U, n, objs, rest, tl, j)

def get_arrow_vec(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>,
    +e: Support.Edge(s)) ->
    {Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m), e) ==
     Binding.arrow_at(s, U, m, e) : Arrow.Code<U>}:
  match m:
    case Binding.ModelCode{objs, eds}:
      get_arrow_vec_of(U, Support.class_count(s), objs, Support.maps(s), eds, e)

# Extensional agreement of two models on every support class extent and ambient span relation.
# [impl->req~clafer-constraint-denotation~1]
def ModelsAgree(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>) -> Type:
  (@+v: Support.Vertex(s) ->
     Vertex.SameExtent(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v))) &
  (@+e: Support.Edge(s) ->
     Collection.SameRelSet(U,
       Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, e)),
       Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, e))))

# Single-invocation oracle supplying any requested finite number of ModelsAgree copies.
# [impl->req~clafer-constraint-denotation~1]
def ModelsAgreeOracle(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>) -> Type:
  @+n: Nat -> Copies(ModelsAgree(s, U, m1, m2), n)

# Budgeted supply of ModelsAgreeOracle copies sized by denote_agree_oracles.
# [impl->req~clafer-constraint-denotation~1]
def ModelsAgreeSupply(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>, k: Nat) -> Type:
  Copies(ModelsAgreeOracle(s, U, m1, m2), k)

def models_agree_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) ->
    ModelsAgree(s, U, m, m):
  (v => Vertex.refl(U, Binding.obj_at(s, U, m, v)),
   e => Collection.same_rel_refl(U, Collection.AmbientRel(U, Binding.arrow_at(s, U, m, e))))

def models_agree_sym(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    ag: ModelsAgree(s, U, m1, m2)) -> ModelsAgree(s, U, m2, m1):
  match ag:
    case (vo, er):
      (v => Vertex.symm(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v), vo(v)),
       e => Collection.same_rel_sym(U,
              Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, e)),
              Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, e)), er(e)))

def models_agree_trans(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>, +m3: Binding.ModelCode<s, U>,
    a12: ModelsAgree(s, U, m1, m2), a23: ModelsAgree(s, U, m2, m3)) ->
    ModelsAgree(s, U, m1, m3):
  match a12:
    case (v12, e12):
      match a23:
        case (v23, e23):
          (v => Vertex.trans(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v),
                  Binding.obj_at(s, U, m3, v), v12(v), v23(v)),
           e => Collection.same_rel_trans(U,
                  Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, e)),
                  Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, e)),
                  Collection.AmbientRel(U, Binding.arrow_at(s, U, m3, e)),
                  e12(e), e23(e)))

def same_extent_of_vertex_eq(-U: Data, +v1: Vertex.Code<U>, +v2: Vertex.Code<U>,
    eq: {v1 == v2 : Vertex.Code<U>}) -> Vertex.SameExtent(U, v1, v2):
  %eq : Vertex.SameExtent(U, v1, _)
  Vertex.refl(U, v1)

def same_rel_of_arrow_eq(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    eq: {a1 == a2 : Arrow.Code<U>}) ->
    Collection.SameRelSet(U, Collection.AmbientRel(U, a1), Collection.AmbientRel(U, a2)):
  %eq : Collection.SameRelSet(U, Collection.AmbientRel(U, a1), Collection.AmbientRel(U, _))
  Collection.same_rel_refl(U, Collection.AmbientRel(U, a1))

def models_agree_of_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    eq: {m1 == m2 : Binding.ModelCode<s, U>}) -> ModelsAgree(s, U, m1, m2):
  %eq : ModelsAgree(s, U, m1, _)
  models_agree_refl(s, U, m1)

# Bridge from DPGraph Graph.Same on ModelCode graph presentations to ModelsAgree.
def models_agree_of_graph_same(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    gs: Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
          Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2))) ->
    ModelsAgree(s, U, m1, m2):
  match gs:
    case (fv, fe):
      (v => same_extent_of_vertex_eq(U, Binding.obj_at(s, U, m1, v), Binding.obj_at(s, U, m2, v), fv(v)),
       e => same_rel_of_arrow_eq(U, Binding.arrow_at(s, U, m1, e), Binding.arrow_at(s, U, m2, e), fe(e)))

def copies_agree_of_graph_same(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>, +n: Nat,
    gs: Copies(
          Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
            Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)), n)) ->
    Copies(ModelsAgree(s, U, m1, m2), n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      match gs:
        case (hd, tl):
          (models_agree_of_graph_same(s, U, m1, m2, hd),
           copies_agree_of_graph_same(s, U, m1, m2, p, tl))

def models_agree_oracle_of_graph_same_oracle(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    gso: @+n: Nat -> Copies(
           Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
             Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)), n)) ->
    ModelsAgreeOracle(s, U, m1, m2):
  n => copies_agree_of_graph_same(s, U, m1, m2, n, gso(n))

# Pure copyable Data table of pointwise descriptor equalities on a finite support.
def ObjEqAt(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +v: Support.Vertex(s)) -> Data:
  {Binding.obj_at(s, U, m1, v) == Binding.obj_at(s, U, m2, v) : Vertex.Code<U>}

def ArrowEqAt(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +e: Support.Edge(s)) -> Data:
  {Binding.arrow_at(s, U, m1, e) == Binding.arrow_at(s, U, m2, e) : Arrow.Code<U>}

def ModelPointwiseEq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>) -> Data:
  Support.PairD<
    VecEq(Vertex.Code<U>, Support.class_count(s),
      Binding.objects(s, U, m1), Binding.objects(s, U, m2)),
    VecEq(Arrow.Code<U>, Support.map_count(s),
      arrow_vec(s, U, m1), arrow_vec(s, U, m2))>

def model_pointwise_eq_refl(+s: Support.Support, -U: Data, +m: Binding.ModelCode<s, U>) ->
    ModelPointwiseEq(s, U, m, m):
  Support.PairD{
    vec_eq_refl(Vertex.Code<U>, Support.class_count(s), Binding.objects(s, U, m)),
    vec_eq_refl(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m))}

def model_pointwise_eq_of_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    eq: {m1 == m2 : Binding.ModelCode<s, U>}) -> ModelPointwiseEq(s, U, m1, m2):
  %eq : ModelPointwiseEq(s, U, m1, _)
  model_pointwise_eq_refl(s, U, m1)

def graph_same_fst(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    gs: Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
          Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2))) ->
    @+v: Support.Vertex(s) ->
      {Finite.get(Vertex.Code<U>, Support.class_count(s), Binding.objects(s, U, m1), v) ==
       Finite.get(Vertex.Code<U>, Support.class_count(s), Binding.objects(s, U, m2), v) : Vertex.Code<U>}:
  match gs:
    case (fv, fe): fv

def graph_same_snd_vec(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    gs: Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
          Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2))) ->
    @+e: Support.Edge(s) ->
      {Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e) ==
       Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e) : Arrow.Code<U>}:
  match gs:
    case (fv, fe):
      e => Equal.trans(Arrow.Code<U>,
        Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e),
        Binding.arrow_at(s, U, m1, e),
        Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e),
        get_arrow_vec(s, U, m1, e),
        Equal.trans(Arrow.Code<U>,
          Binding.arrow_at(s, U, m1, e),
          Binding.arrow_at(s, U, m2, e),
          Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e),
          fe(e),
          Equal.sym(Arrow.Code<U>,
            Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e),
            Binding.arrow_at(s, U, m2, e),
            get_arrow_vec(s, U, m2, e))))

def copies_graph_same_fst(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>, +k: Nat,
    gs: Copies(
          Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
            Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)), k)) ->
    Copies(@+v: Support.Vertex(s) ->
      {Finite.get(Vertex.Code<U>, Support.class_count(s), Binding.objects(s, U, m1), v) ==
       Finite.get(Vertex.Code<U>, Support.class_count(s), Binding.objects(s, U, m2), v) : Vertex.Code<U>}, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match gs:
        case (hd, tl):
          (graph_same_fst(s, U, m1, m2, hd), copies_graph_same_fst(s, U, m1, m2, p, tl))

def copies_graph_same_snd(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>, +k: Nat,
    gs: Copies(
          Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
            Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)), k)) ->
    Copies(@+e: Support.Edge(s) ->
      {Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e) ==
       Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e) : Arrow.Code<U>}, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match gs:
        case (hd, tl):
          (graph_same_snd_vec(s, U, m1, m2, hd), copies_graph_same_snd(s, U, m1, m2, p, tl))

def model_pointwise_eq_of_graph_same_split(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    pair: Copies(
            Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
              Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)),
            Support.class_count(s)) &
          Copies(
            Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
              Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)),
            Support.map_count(s))) ->
    ModelPointwiseEq(s, U, m1, m2):
  match pair:
    case (gv, ge):
      Support.PairD{
        vec_eq_of_copies(Vertex.Code<U>, Support.class_count(s),
          Binding.objects(s, U, m1), Binding.objects(s, U, m2),
          copies_graph_same_fst(s, U, m1, m2, Support.class_count(s), gv)),
        vec_eq_of_copies(Arrow.Code<U>, Support.map_count(s),
          arrow_vec(s, U, m1), arrow_vec(s, U, m2),
          copies_graph_same_snd(s, U, m1, m2, Support.map_count(s), ge))}

def model_pointwise_eq_of_graph_same(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    gs: Copies(
          Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
            Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)),
          Nat.add(Support.class_count(s), Support.map_count(s)))) ->
    ModelPointwiseEq(s, U, m1, m2):
  model_pointwise_eq_of_graph_same_split(s, U, m1, m2,
    split_copies(
      Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
        Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)),
      Support.class_count(s), Support.map_count(s), gs))

def graph_same_of_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: ModelPointwiseEq(s, U, m1, m2)) ->
    Graph.Same(Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>,
      Binding.to_graph_code(s, U, m1), Binding.to_graph_code(s, U, m2)):
  match pw:
    case Support.PairD{veqs, eeqs}:
      (v => vec_eq_get(Vertex.Code<U>, Support.class_count(s),
              Binding.objects(s, U, m1), Binding.objects(s, U, m2), veqs, v),
       e => Equal.trans(Arrow.Code<U>,
              Binding.arrow_at(s, U, m1, e),
              Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e),
              Binding.arrow_at(s, U, m2, e),
              Equal.sym(Arrow.Code<U>,
                Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e),
                Binding.arrow_at(s, U, m1, e),
                get_arrow_vec(s, U, m1, e)),
              Equal.trans(Arrow.Code<U>,
                Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m1), e),
                Finite.get(Arrow.Code<U>, Support.map_count(s), arrow_vec(s, U, m2), e),
                Binding.arrow_at(s, U, m2, e),
                vec_eq_get(Arrow.Code<U>, Support.map_count(s),
                  arrow_vec(s, U, m1), arrow_vec(s, U, m2), eeqs, e),
                get_arrow_vec(s, U, m2, e))))

def models_agree_of_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: ModelPointwiseEq(s, U, m1, m2)) -> ModelsAgree(s, U, m1, m2):
  models_agree_of_graph_same(s, U, m1, m2, graph_same_of_pointwise_eq(s, U, m1, m2, pw))

def copies_of_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: ModelPointwiseEq(s, U, m1, m2), +n: Nat) -> Copies(ModelsAgree(s, U, m1, m2), n):
  match n:
    case 0n: Unit{}
    case 1n+p:
      (models_agree_of_pointwise_eq(s, U, m1, m2, pw),
       copies_of_pointwise_eq(s, U, m1, m2, pw, p))

def models_agree_oracle_of_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +pw: ModelPointwiseEq(s, U, m1, m2)) -> ModelsAgreeOracle(s, U, m1, m2):
  n => copies_of_pointwise_eq(s, U, m1, m2, pw, n)

def models_agree_supply_of_pointwise_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +k: Nat, +pw: ModelPointwiseEq(s, U, m1, m2)) -> ModelsAgreeSupply(s, U, m1, m2, k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      (models_agree_oracle_of_pointwise_eq(s, U, m1, m2, pw),
       models_agree_supply_of_pointwise_eq(s, U, m1, m2, p, pw))

def models_agree_supply_of_eq(+s: Support.Support, -U: Data,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +k: Nat, +eq: {m1 == m2 : Binding.ModelCode<s, U>}) -> ModelsAgreeSupply(s, U, m1, m2, k):
  models_agree_supply_of_pointwise_eq(s, U, m1, m2, k, model_pointwise_eq_of_eq(s, U, m1, m2, eq))

# ============================================================================
# 4. Collection expression congruence (single-element and batched)
# ============================================================================

# Exact count of ModelsAgree copies consumed by single-element collection congruence.
def coll_agree_cost(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>) -> Nat:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: 0n
    case Expr.IntegerExpr{value, ty_eq}: 0n
    case Expr.EmptyExpr{shape, ty_eq}: 0n
    case Expr.ThisExpr{ty_eq}: 0n
    case Expr.ExtentExpr{vertex, ty_eq}: 1n
    case Expr.VarExpr{vertex, occ, ty_eq}: 0n
    case Expr.MapExpr{edge, ty_eq}: 1n
    case Expr.AndExpr{left, right, ty_eq}: 0n
    case Expr.NotExpr{arg, ty_eq}: 0n
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}: 0n
    case Expr.LessExpr{left, right, ty_eq}: 0n
    case Expr.ArithmeticExpr{op, left, right, ty_eq}: 0n
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}: 0n
    case Expr.CardinalityExpr{shape, arg, ty_eq}: 0n
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
      Nat.add(
        coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, left),
        coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, right))
    case Expr.SubsetExpr{shape, left, right, ty_eq}: 0n
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
      Nat.add(
        coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
        coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel))
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
      Nat.add(
        coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
        coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right))
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
      coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, arg)
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
      coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, arg)
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}: 0n

def coll_raw_same_to_coll_same(-U: Data, +s: Support.Support, +k: Scope.Collection<s>,
    -P: Denotation.CollElem<U> -> Type, -Q: Denotation.CollElem<U> -> Type,
    same: Collection.SameObjSet(Denotation.CollElem<U>, P, Q)) ->
    Denotation.CollSame(U, s, k,
      elem => P(Denotation.embed_elem(U, s, k, elem)),
      elem => Q(Denotation.embed_elem(U, s, k, elem))):
  match same:
    case (fwd, bwd):
      (elem => h => fwd(Denotation.embed_elem(U, s, k, elem), h),
       elem => h => bwd(Denotation.embed_elem(U, s, k, elem), h))

def coll_raw_same_to_obj_same(-U: Data,
    -P: Denotation.CollElem<U> -> Type, -Q: Denotation.CollElem<U> -> Type,
    same: Collection.SameObjSet(Denotation.CollElem<U>, P, Q)) ->
    Collection.SameObjSet(U, u => P(Denotation.ObjElem{u}), u => Q(Denotation.ObjElem{u})):
  match same:
    case (fwd, bwd):
      (u => h => fwd(Denotation.ObjElem{u}, h),
       u => h => bwd(Denotation.ObjElem{u}, h))

def coll_raw_same_to_rel_same(-U: Data,
    -P: Denotation.CollElem<U> -> Type, -Q: Denotation.CollElem<U> -> Type,
    same: Collection.SameObjSet(Denotation.CollElem<U>, P, Q)) ->
    Collection.SameRelSet(U,
      a => b => P(Denotation.RelElem{Pair.LinkPair{a, b}}),
      a => b => Q(Denotation.RelElem{Pair.LinkPair{a, b}})):
  match same:
    case (fwd, bwd):
      (a => b => h => fwd(Denotation.RelElem{Pair.LinkPair{a, b}}, h),
       a => b => h => bwd(Denotation.RelElem{Pair.LinkPair{a, b}}, h))

def this_elem_id(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{Support.context(s)}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ThisExpr{ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ThisExpr{ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{u}: h
    case Denotation.RelElem{p}: h

def var_elem_id(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +vertex: Support.Vertex(s), +occ: Scope.Var<s, ctx, vertex>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.VarExpr{vertex, occ, ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.VarExpr{vertex, occ, ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{u}: h
    case Denotation.RelElem{p}: h

def extent_elem_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +vertex: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    sub: Vertex.Subset(U, Binding.obj_at(s, U, m1, vertex), Binding.obj_at(s, U, m2, vertex)),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ExtentExpr{vertex, ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ExtentExpr{vertex, ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{u}:
      Vertex.contains_forward(U, Binding.obj_at(s, U, m1, vertex), Binding.obj_at(s, U, m2, vertex), u, sub, h)
    case Denotation.RelElem{p}: h

def extent_elem_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +vertex: Support.Vertex(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{vertex}} : Scope.Ty<s>},
    se: Vertex.SameExtent(U, Binding.obj_at(s, U, m1, vertex), Binding.obj_at(s, U, m2, vertex))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ExtentExpr{vertex, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ExtentExpr{vertex, ty_eq}, elem)):
  match se:
    case (s12, s21):
      (elem => h => extent_elem_step(U, s, m1, m2, ctx, env, ty, vertex, ty_eq, s12, elem, h),
       elem => h => extent_elem_step(U, s, m2, m1, ctx, env, ty, vertex, ty_eq, s21, elem, h))

def map_elem_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +edge: Support.Edge(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}} : Scope.Ty<s>},
    sub: Collection.SubsetRel(U,
           Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
           Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge))),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.MapExpr{edge, ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.MapExpr{edge, ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{u}: h
    case Denotation.RelElem{p}:
      Collection.subset_rel_pair_at(U,
        Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
        Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)),
        sub, p, h)

def map_elem_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +edge: Support.Edge(s),
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{Support.map_source(s, edge), Support.map_target(s, edge)}} : Scope.Ty<s>},
    sr: Collection.SameRelSet(U,
          Collection.AmbientRel(U, Binding.arrow_at(s, U, m1, edge)),
          Collection.AmbientRel(U, Binding.arrow_at(s, U, m2, edge)))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.MapExpr{edge, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.MapExpr{edge, ty_eq}, elem)):
  match sr:
    case (fwd, bwd):
      (elem => h => map_elem_step(U, s, m1, m2, ctx, env, ty, edge, ty_eq, fwd, elem, h),
       elem => h => map_elem_step(U, s, m2, m1, ctx, env, ty, edge, ty_eq, bwd, elem, h))

def image_elem_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    sub: Collection.SubsetObj(U,
           Collection.RelImage(U,
             x => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
             a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}})),
           Collection.RelImage(U,
             x => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
             a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}}))),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{y}: sub(y, h)
    case Denotation.RelElem{p}: h

def image_elem_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    same: Collection.SameObjSet(U,
            Collection.RelImage(U,
              x => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
              a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}})),
            Collection.RelImage(U,
              x => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
              a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}})))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem)):
  match same:
    case (fwd, bwd):
      (elem => h => image_elem_step(U, s, m1, m2, ctx, env, ty, src, dst, base, rel, ty_eq, fwd, elem, h),
       elem => h => image_elem_step(U, s, m2, m1, ctx, env, ty, src, dst, base, rel, ty_eq, bwd, elem, h))

def join_elem_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    sub: Collection.SubsetRel(U,
           Collection.RelJoin(U,
             a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
             b => c => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})),
           Collection.RelJoin(U,
             a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
             b => c => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}}))),
    +elem: Denotation.CollElem<U>,
    h: Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem)) ->
    Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem):
  match elem:
    case Denotation.ObjElem{u}: h
    case Denotation.RelElem{p}:
      Collection.subset_rel_pair_at(U,
        Collection.RelJoin(U,
          a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
          b => c => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})),
        Collection.RelJoin(U,
          a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
          b => c => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})),
        sub, p, h)

def join_elem_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    same: Collection.SameRelSet(U,
            Collection.RelJoin(U,
              a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
              b => c => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})),
            Collection.RelJoin(U,
              a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
              b => c => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}})))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem)):
  match same:
    case (fwd, bwd):
      (elem => h => join_elem_step(U, s, m1, m2, ctx, env, ty, x, y, z, left, right, ty_eq, fwd, elem, h),
       elem => h => join_elem_step(U, s, m2, m1, ctx, env, ty, x, y, z, left, right, ty_eq, bwd, elem, h))

def congr_set_op_split(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +op: Expr.SetOp, +shape: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{shape}>,
    run_left: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, left)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, left, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, left, elem)),
    run_right: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, right)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, right, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, right, elem)),
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, right))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Collection.OpObj(Denotation.CollElem<U>, op,
        z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, left, z),
        z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, right, z), elem),
      elem => Collection.OpObj(Denotation.CollElem<U>, op,
        z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, left, z),
        z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, right, z), elem)):
  match split:
    case (sup_l, sup_r):
      Collection.op_obj_congr(Denotation.CollElem<U>, op,
        z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, left, z),
        z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, left, z),
        z => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{shape}, right, z),
        z => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{shape}, right, z),
        run_left(sup_l), run_right(sup_r))

def congr_image_split(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +src: Support.Vertex(s), +dst: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{src}}>,
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Objects{dst}} : Scope.Ty<s>},
    run_base: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, elem)),
    run_rel: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, elem)),
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.ImageExpr{src, dst, base, rel, ty_eq}, elem)):
  match split:
    case (sup_b, sup_r):
      image_elem_same(U, s, m1, m2, ctx, env, ty, src, dst, base, rel, ty_eq,
        Collection.rel_image_congr(U,
          x => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
          x => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, Denotation.ObjElem{x}),
          a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}}),
          a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, Denotation.RelElem{Pair.LinkPair{a, b}}),
          coll_raw_same_to_obj_same(U,
            elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, elem),
            elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Objects{src}}, base, elem),
            run_base(sup_b)),
          coll_raw_same_to_rel_same(U,
            elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, elem),
            elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{src, dst}}, rel, elem),
            run_rel(sup_r))))

def congr_join_split(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>,
    +ty_eq: {ty == Scope.CollectionTy{Scope.Relation{x, z}} : Scope.Ty<s>},
    run_left: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, elem)),
    run_right: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)) ->
      Collection.SameObjSet(Denotation.CollElem<U>,
        elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, elem),
        elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, elem)),
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, Expr.JoinExpr{x, y, z, left, right, ty_eq}, elem)):
  match split:
    case (sup_l, sup_r):
      join_elem_same(U, s, m1, m2, ctx, env, ty, x, y, z, left, right, ty_eq,
        Collection.rel_join_congr(U,
          a => b => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
          a => b => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, Denotation.RelElem{Pair.LinkPair{a, b}}),
          b => c => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}}),
          b => c => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, Denotation.RelElem{Pair.LinkPair{b, c}}),
          coll_raw_same_to_rel_same(U,
            elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, elem),
            elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{x, y}}, left, elem),
            run_left(sup_l)),
          coll_raw_same_to_rel_same(U,
            elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, elem),
            elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{Scope.Relation{y, z}}, right, elem),
            run_right(sup_r))))

def eval_coll_raw_congr_bounded(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +bound: Nat, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, ty, e))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, e, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, e, elem)):
  match bound:
    case 0n:
      Index.absurd(
        Collection.SameObjSet(Denotation.CollElem<U>,
          elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, e, elem),
          elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, e, elem)),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.IntegerExpr{value, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.EmptyExpr{shape, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.ThisExpr{ty_eq}:
          (elem => h => this_elem_id(U, s, m1, m2, ctx, env, ty, ty_eq, elem, h),
           elem => h => this_elem_id(U, s, m2, m1, ctx, env, ty, ty_eq, elem, h))
        case Expr.ExtentExpr{vertex, ty_eq}:
          match sup:
            case ((objs_same, rels_same), rest):
              extent_elem_same(U, s, m1, m2, ctx, env, ty, vertex, ty_eq, objs_same(vertex))
        case Expr.VarExpr{vertex, occ, ty_eq}:
          (elem => h => var_elem_id(U, s, m1, m2, ctx, env, ty, vertex, occ, ty_eq, elem, h),
           elem => h => var_elem_id(U, s, m2, m1, ctx, env, ty, vertex, occ, ty_eq, elem, h))
        case Expr.MapExpr{edge, ty_eq}:
          match sup:
            case ((objs_same, rels_same), rest):
              map_elem_same(U, s, m1, m2, ctx, env, ty, edge, ty_eq, rels_same(edge))
        case Expr.AndExpr{left, right, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.NotExpr{arg, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.LessExpr{left, right, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          congr_set_op_split(U, s, m1, m2, ctx, env, op, shape, left, right,
            sup_l => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{shape}, left,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                Nat.add(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                fits),
              sup_l),
            sup_r => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{shape}, right,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right),
                Nat.add(Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{shape}, right)),
                fits),
              sup_r),
            split_copies(ModelsAgree(s, U, m1, m2),
              coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, left),
              coll_agree_cost(s, ctx, Scope.CollectionTy{shape}, right),
              sup))
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          congr_image_split(U, s, m1, m2, ctx, env, ty, src, dst, base, rel, ty_eq,
            sup_b => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{Scope.Objects{src}}, base,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                Nat.add(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                fits),
              sup_b),
            sup_r => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{Scope.Relation{src, dst}}, rel,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel),
                Nat.add(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel)),
                fits),
              sup_r),
            split_copies(ModelsAgree(s, U, m1, m2),
              coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{src}}, base),
              coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{src, dst}}, rel),
              sup))
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          congr_join_split(U, s, m1, m2, ctx, env, ty, x, y, z, left, right, ty_eq,
            sup_l => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{Scope.Relation{x, y}}, left,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                Nat.add(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                fits),
              sup_l),
            sup_r => eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
              Scope.CollectionTy{Scope.Relation{y, z}}, right,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right),
                Nat.add(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
                  Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right)),
                fits),
              sup_r),
            split_copies(ModelsAgree(s, U, m1, m2),
              coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, left),
              coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}, right),
              sup))
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
            Scope.CollectionTy{Scope.Objects{src}}, arg, fits, sup)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, n,
            Scope.CollectionTy{Scope.Relation{x, y}}, arg, fits, sup)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          Collection.same_obj_refl(Denotation.CollElem<U>, elem => Empty)

# [proof->req~clafer-constraint-denotation~1]
def eval_coll_raw_congr(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, ty, e))) ->
    Collection.SameObjSet(Denotation.CollElem<U>,
      elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, ty, e, elem),
      elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, ty, e, elem)):
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  eval_coll_raw_congr_bounded(U, s, m1, m2, ctx, env, sz, ty, e, Order.refl(sz), sup)

# [proof->req~clafer-constraint-denotation~1]
def eval_coll_congr_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e))) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  coll_raw_same_to_coll_same(U, s, k,
    elem => Denotation.eval_coll_raw(U, s, m1, ctx, env, Scope.CollectionTy{k}, e, elem),
    elem => Denotation.eval_coll_raw(U, s, m2, ctx, env, Scope.CollectionTy{k}, e, elem),
    eval_coll_raw_congr(U, s, m1, m2, ctx, env, Scope.CollectionTy{k}, e, sup))

# [proof->req~clafer-constraint-denotation~1]
def eval_coll_congr_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem):
  Collection.same_obj_to_subset_left(
    Denotation.CollCarrier(U, s, k),
    z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z),
    z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z),
    eval_coll_congr_same(U, s, m1, m2, ctx, env, k, e, sup),
    elem, h)

# [proof->req~clafer-constraint-denotation~1]
def eval_coll_congr_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)),
    +elem: Denotation.CollCarrier(U, s, k),
    h: Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)) ->
    Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem):
  Collection.same_obj_to_subset_right(
    Denotation.CollCarrier(U, s, k),
    z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z),
    z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z),
    eval_coll_congr_same(U, s, m1, m2, ctx, env, k, e, sup),
    elem, h)

def eval_obj_congr_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{x}}, e))) ->
    Collection.SameObjSet(U,
      u => Denotation.eval_obj(U, s, m1, ctx, env, x, e, u),
      u => Denotation.eval_obj(U, s, m2, ctx, env, x, e, u)):
  eval_coll_congr_same(U, s, m1, m2, ctx, env, Scope.Objects{x}, e, sup)

def eval_rel_congr_same(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    sup: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, e))) ->
    Collection.SameRelSet(U,
      a => b => Denotation.eval_rel(U, s, m1, ctx, env, x, y, e, a, b),
      a => b => Denotation.eval_rel(U, s, m2, ctx, env, x, y, e, a, b)):
  Denotation.coll_same_rel_to(U, s, x, y,
    p => Denotation.eval_coll(U, s, m1, ctx, env, Scope.Relation{x, y}, e, p),
    p => Denotation.eval_coll(U, s, m2, ctx, env, Scope.Relation{x, y}, e, p),
    eval_coll_congr_same(U, s, m1, m2, ctx, env, Scope.Relation{x, y}, e, sup))

# Batched collection congruence for CardinalityExpr transport.
def vec_coll_congr_to_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +p: Nat, +hd: Denotation.CollCarrier(U, s, k), +tl: Finite.Vec(Denotation.CollCarrier(U, s, k), p),
    h_hd: Denotation.eval_coll(U, s, m1, ctx, env, k, e, hd),
    h_tl: Collection.VecAll(Denotation.CollCarrier(U, s, k),
            z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), p, tl),
    run_tl: Copies(ModelsAgree(s, U, m1, m2), Nat.mul(p, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e))) ->
      Collection.VecAll(Denotation.CollCarrier(U, s, k),
        z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), p, tl) ->
      Collection.VecAll(Denotation.CollCarrier(U, s, k),
        z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), p, tl),
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)) &
           Copies(ModelsAgree(s, U, m1, m2), Nat.mul(p, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)))) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), 1n+p, Finite.Cell{hd, tl}):
  match split:
    case (sup_hd, sup_tl):
      (eval_coll_congr_to(U, s, m1, m2, ctx, env, k, e, sup_hd, hd, h_hd),
       run_tl(sup_tl, h_tl))

def vec_coll_congr_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    all: Collection.VecAll(Denotation.CollCarrier(U, s, k),
           z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), len, xs),
    sup: Copies(ModelsAgree(s, U, m1, m2), Nat.mul(len, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)))) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), len, xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (h_hd, h_tl):
              +c: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)
              vec_coll_congr_to_step(U, s, m1, m2, ctx, env, k, e, p, hd, tl, h_hd, h_tl,
                sup_tl => ps_tl => vec_coll_congr_to(U, s, m1, m2, ctx, env, k, e, p, tl, ps_tl, sup_tl),
                split_copies(ModelsAgree(s, U, m1, m2), c, Nat.mul(p, c), sup))

def vec_coll_congr_of_step(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +p: Nat, +hd: Denotation.CollCarrier(U, s, k), +tl: Finite.Vec(Denotation.CollCarrier(U, s, k), p),
    h_hd: Denotation.eval_coll(U, s, m2, ctx, env, k, e, hd),
    h_tl: Collection.VecAll(Denotation.CollCarrier(U, s, k),
            z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), p, tl),
    run_tl: Copies(ModelsAgree(s, U, m1, m2), Nat.mul(p, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e))) ->
      Collection.VecAll(Denotation.CollCarrier(U, s, k),
        z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), p, tl) ->
      Collection.VecAll(Denotation.CollCarrier(U, s, k),
        z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), p, tl),
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)) &
           Copies(ModelsAgree(s, U, m1, m2), Nat.mul(p, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)))) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), 1n+p, Finite.Cell{hd, tl}):
  match split:
    case (sup_hd, sup_tl):
      (eval_coll_congr_of(U, s, m1, m2, ctx, env, k, e, sup_hd, hd, h_hd),
       run_tl(sup_tl, h_tl))

def vec_coll_congr_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +len: Nat, +xs: Finite.Vec(Denotation.CollCarrier(U, s, k), len),
    all: Collection.VecAll(Denotation.CollCarrier(U, s, k),
           z => Denotation.eval_coll(U, s, m2, ctx, env, k, e, z), len, xs),
    sup: Copies(ModelsAgree(s, U, m1, m2), Nat.mul(len, coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)))) ->
    Collection.VecAll(Denotation.CollCarrier(U, s, k),
      z => Denotation.eval_coll(U, s, m1, ctx, env, k, e, z), len, xs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{hd, tl}:
          match all:
            case (h_hd, h_tl):
              +c: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)
              vec_coll_congr_of_step(U, s, m1, m2, ctx, env, k, e, p, hd, tl, h_hd, h_tl,
                sup_tl => ps_tl => vec_coll_congr_of(U, s, m1, m2, ctx, env, k, e, p, tl, ps_tl, sup_tl),
                split_copies(ModelsAgree(s, U, m1, m2), c, Nat.mul(p, c), sup))

# [proof->req~clafer-constraint-denotation~1]
def eval_coll_congr_batch(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    orc_fwd: ModelsAgreeOracle(s, U, m1, m2),
    orc_bwd: ModelsAgreeOracle(s, U, m1, m2)) ->
    Collection.BatchSame(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m1, ctx, env, k, e, elem),
      elem => Denotation.eval_coll(U, s, m2, ctx, env, k, e, elem)):
  +c: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, e)
  (len => xs => ps => vec_coll_congr_to(U, s, m1, m2, ctx, env, k, e, len, xs, ps, orc_fwd(Nat.mul(len, c))),
   len => xs => ps => vec_coll_congr_of(U, s, m1, m2, ctx, env, k, e, len, xs, ps, orc_bwd(Nat.mul(len, c))))

# ============================================================================
# 5. Full expression denotation congruence (denote_congr_to / denote_congr_of)
# ============================================================================

# Exact number of ModelsAgreeOracle copies needed for full expression congruence.
def denote_agree_oracles(+s: Support.Support, -ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    e: Expr.Expr<s, ctx, ty>) -> Nat:
  match e:
    case Expr.BooleanExpr{value, ty_eq}: 0n
    case Expr.IntegerExpr{value, ty_eq}: 0n
    case Expr.EmptyExpr{shape, ty_eq}: 0n
    case Expr.ThisExpr{ty_eq}: 0n
    case Expr.ExtentExpr{vertex, ty_eq}: 0n
    case Expr.VarExpr{vertex, occ, ty_eq}: 0n
    case Expr.MapExpr{edge, ty_eq}: 0n
    case Expr.AndExpr{left, right, ty_eq}:
      Nat.add(
        denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left),
        denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right))
    case Expr.NotExpr{arg, ty_eq}:
      denote_agree_oracles(s, ctx, Scope.BooleanTy{}, arg)
    case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
      match arg_ty:
        case Scope.BooleanTy{}:
          Nat.add(
            denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left),
            denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right))
        case Scope.IntegerTy{}:
          Nat.add(
            denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
            denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))
        case Scope.CollectionTy{k}:
          2n
    case Expr.LessExpr{left, right, ty_eq}:
      Nat.add(
        denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
        denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))
    case Expr.ArithmeticExpr{op, left, right, ty_eq}:
      Nat.add(
        denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
        denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))
    case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
      2n
    case Expr.CardinalityExpr{shape, arg, ty_eq}:
      4n
    case Expr.SetOpExpr{op, shape, left, right, ty_eq}: 0n
    case Expr.SubsetExpr{shape, left, right, ty_eq}:
      2n
    case Expr.ImageExpr{src, dst, base, rel, ty_eq}: 0n
    case Expr.JoinExpr{x, y, z, left, right, ty_eq}: 0n
    case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}: 0n
    case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}: 0n
    case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
      Nat.add(2n,
        Nat.add(
          denote_agree_oracles(s, binder <> ctx, Scope.BooleanTy{}, body),
          denote_agree_oracles(s, binder <> ctx, Scope.BooleanTy{}, body)))

# Bidirectional raw denotation equivalence uniformly across all environments and outcomes.
def RawDenoteEquiv(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>) -> Type:
  (@+env: Env.Environment<U, s, ctx> -> @+out: Denotation.RawOutcome ->
     Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, e, out) ->
     Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, e, out)) &
  (@+env: Env.Environment<U, s, ctx> -> @+out: Denotation.RawOutcome ->
     Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, e, out) ->
     Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, e, out))

def raw_bool_lit_id(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +value: Bool, +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.BooleanExpr{value, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.BooleanExpr{value, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_int_lit_id(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +value: Z.Integer, +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.IntegerExpr{value, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.IntegerExpr{value, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_not_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +arg: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    imp: @+o: Maybe<&2, Bool> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{o}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{o}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.NotExpr{arg, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.NotExpr{arg, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}:
      Denotation.lift1_congr(Bool, Bool, Arith.bnot,
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, arg, Denotation.BoolOut{oa}),
        imp, ob, h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_and_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    imp_l: @+oa: Maybe<&2, Bool> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
    imp_r: @+ob: Maybe<&2, Bool> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.AndExpr{left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.AndExpr{left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{oc}:
      Denotation.lift2_congr(Bool, Bool, Bool, Arith.band,
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
        ob => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
        ob => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
        imp_l, imp_r, oc, h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_less_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    imp_l: @+oa: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
    imp_r: @+ob: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.LessExpr{left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.LessExpr{left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{oc}:
      Denotation.lift2_congr(Z.Integer, Z.Integer, Bool, Arith.lt_bool,
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        ob => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        ob => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        imp_l, imp_r, oc, h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_arith_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +op: Expr.Arithmetic,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    imp_l: @+oa: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
    imp_r: @+ob: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.ArithmeticExpr{op, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.ArithmeticExpr{op, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}:
      Denotation.lift2_congr(Z.Integer, Z.Integer, Z.Integer, a => b => Arith.apply_arith(op, a, b),
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        ob => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        ob => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        imp_l, imp_r, oi, h)
    case Denotation.CollOut{}: h

def raw_eq_bool_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    imp_l: @+oa: Maybe<&2, Bool> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
    imp_r: @+ob: Maybe<&2, Bool> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.EqualExpr{Scope.BooleanTy{}, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.EqualExpr{Scope.BooleanTy{}, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{oc}:
      Denotation.lift2_congr(Bool, Bool, Bool, Arith.biff,
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, left, Denotation.BoolOut{oa}),
        ob => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
        ob => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.BooleanTy{}, right, Denotation.BoolOut{ob}),
        imp_l, imp_r, oc, h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def raw_eq_int_step(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    imp_l: @+oa: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
    imp_r: @+ob: Maybe<&2, Z.Integer> ->
      Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}) ->
      Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.EqualExpr{Scope.IntegerTy{}, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.EqualExpr{Scope.IntegerTy{}, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{oc}:
      Denotation.lift2_congr(Z.Integer, Z.Integer, Bool, Arith.eq_bool,
        oa => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        oa => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, left, Denotation.IntOut{oa}),
        ob => Denotation.DenotesRaw(U, s, r, m1, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        ob => Denotation.DenotesRaw(U, s, r, m2, ctx, env, Scope.IntegerTy{}, right, Denotation.IntOut{ob}),
        imp_l, imp_r, oc, h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def congr_not_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +arg: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    eq_arg: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, arg)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.NotExpr{arg, ty_eq}):
  match eq_arg:
    case (fwd, bwd):
      (env => out => h => raw_not_step(U, s, r, m1, m2, ctx, env, ty, arg, ty_eq,
         oa => fwd(env, Denotation.BoolOut{oa}), out, h),
       env => out => h => raw_not_step(U, s, r, m2, m1, ctx, env, ty, arg, ty_eq,
         oa => bwd(env, Denotation.BoolOut{oa}), out, h))

def congr_and_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    eq_l: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, left),
    eq_r: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, right)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.AndExpr{left, right, ty_eq}):
  match eq_l:
    case (lf, lb):
      match eq_r:
        case (rf, rb):
          (env => out => h => raw_and_step(U, s, r, m1, m2, ctx, env, ty, left, right, ty_eq,
             oa => lf(env, Denotation.BoolOut{oa}), ob => rf(env, Denotation.BoolOut{ob}), out, h),
           env => out => h => raw_and_step(U, s, r, m2, m1, ctx, env, ty, left, right, ty_eq,
             oa => lb(env, Denotation.BoolOut{oa}), ob => rb(env, Denotation.BoolOut{ob}), out, h))

def congr_and_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    run_l: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, left),
    run_r: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, right),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.AndExpr{left, right, ty_eq}):
  match split:
    case (sl, sr): congr_and_combine(U, s, r, m1, m2, ctx, ty, left, right, ty_eq, run_l(sl), run_r(sr))

def congr_less_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    eq_l: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    eq_r: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.LessExpr{left, right, ty_eq}):
  match eq_l:
    case (lf, lb):
      match eq_r:
        case (rf, rb):
          (env => out => h => raw_less_step(U, s, r, m1, m2, ctx, env, ty, left, right, ty_eq,
             oa => lf(env, Denotation.IntOut{oa}), ob => rf(env, Denotation.IntOut{ob}), out, h),
           env => out => h => raw_less_step(U, s, r, m2, m1, ctx, env, ty, left, right, ty_eq,
             oa => lb(env, Denotation.IntOut{oa}), ob => rb(env, Denotation.IntOut{ob}), out, h))

def congr_less_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    run_l: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    run_r: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.LessExpr{left, right, ty_eq}):
  match split:
    case (sl, sr): congr_less_combine(U, s, r, m1, m2, ctx, ty, left, right, ty_eq, run_l(sl), run_r(sr))

def congr_arith_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +op: Expr.Arithmetic,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    eq_l: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    eq_r: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.ArithmeticExpr{op, left, right, ty_eq}):
  match eq_l:
    case (lf, lb):
      match eq_r:
        case (rf, rb):
          (env => out => h => raw_arith_step(U, s, r, m1, m2, ctx, env, ty, op, left, right, ty_eq,
             oa => lf(env, Denotation.IntOut{oa}), ob => rf(env, Denotation.IntOut{ob}), out, h),
           env => out => h => raw_arith_step(U, s, r, m2, m1, ctx, env, ty, op, left, right, ty_eq,
             oa => lb(env, Denotation.IntOut{oa}), ob => rb(env, Denotation.IntOut{ob}), out, h))

def congr_arith_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +op: Expr.Arithmetic,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    run_l: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    run_r: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.ArithmeticExpr{op, left, right, ty_eq}):
  match split:
    case (sl, sr): congr_arith_combine(U, s, r, m1, m2, ctx, ty, op, left, right, ty_eq, run_l(sl), run_r(sr))

# EqualExpr helpers (BooleanTy, IntegerTy, CollectionTy).
def congr_eq_bool_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    eq_l: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, left),
    eq_r: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, right)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.EqualExpr{Scope.BooleanTy{}, left, right, ty_eq}):
  match eq_l:
    case (lf, lb):
      match eq_r:
        case (rf, rb):
          (env => out => h => raw_eq_bool_step(U, s, r, m1, m2, ctx, env, ty, left, right, ty_eq,
             oa => lf(env, Denotation.BoolOut{oa}), ob => rf(env, Denotation.BoolOut{ob}), out, h),
           env => out => h => raw_eq_bool_step(U, s, r, m2, m1, ctx, env, ty, left, right, ty_eq,
             oa => lb(env, Denotation.BoolOut{oa}), ob => rb(env, Denotation.BoolOut{ob}), out, h))

def congr_eq_bool_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +right: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    run_l: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, left),
    run_r: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.BooleanTy{}, right),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.EqualExpr{Scope.BooleanTy{}, left, right, ty_eq}):
  match split:
    case (sl, sr): congr_eq_bool_combine(U, s, r, m1, m2, ctx, ty, left, right, ty_eq, run_l(sl), run_r(sr))

def congr_eq_int_combine(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    eq_l: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    eq_r: RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right)) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.EqualExpr{Scope.IntegerTy{}, left, right, ty_eq}):
  match eq_l:
    case (lf, lb):
      match eq_r:
        case (rf, rb):
          (env => out => h => raw_eq_int_step(U, s, r, m1, m2, ctx, env, ty, left, right, ty_eq,
             oa => lf(env, Denotation.IntOut{oa}), ob => rf(env, Denotation.IntOut{ob}), out, h),
           env => out => h => raw_eq_int_step(U, s, r, m2, m1, ctx, env, ty, left, right, ty_eq,
             oa => lb(env, Denotation.IntOut{oa}), ob => rb(env, Denotation.IntOut{ob}), out, h))

def congr_eq_int_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +left: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +right: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    run_l: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, left),
    run_r: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right)) ->
      RawDenoteEquiv(U, s, r, m1, m2, ctx, Scope.IntegerTy{}, right),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.EqualExpr{Scope.IntegerTy{}, left, right, ty_eq}):
  match split:
    case (sl, sr): congr_eq_int_combine(U, s, r, m1, m2, ctx, ty, left, right, ty_eq, run_l(sl), run_r(sr))

def same_obj_bridge(-A: Data, -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    eq1: Collection.SameObjSet(A, L1, R1)) -> Collection.SameObjSet(A, L2, R2):
  Collection.same_obj_trans(A, L2, L1, R2,
    Collection.same_obj_sym(A, L1, L2, hl),
    Collection.same_obj_trans(A, L1, R1, R2, eq1, hr))

def eq_coll_step_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    pair1: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    pair2: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob):
  match pair1:
    case (sl1, sr1):
      match pair2:
        case (sl2, sr2):
          Denotation.bool_of_pred_iff(
            Denotation.CollSame(U, s, k,
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)),
            Denotation.CollSame(U, s, k,
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)),
            eq1 => same_obj_bridge(Denotation.CollCarrier(U, s, k),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
              eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl1),
              eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr1), eq1),
            eq2 => same_obj_bridge(Denotation.CollCarrier(U, s, k),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
              Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
                x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
                x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
                eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl2)),
              Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
                x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
                x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
                eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr2)), eq2),
            ob, h)

def eq_coll_step_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    pair1: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    pair2: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob):
  match pair1:
    case (sl1, sr1):
      match pair2:
        case (sl2, sr2):
          Denotation.bool_of_pred_iff(
            Denotation.CollSame(U, s, k,
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)),
            Denotation.CollSame(U, s, k,
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)),
            eq2 => same_obj_bridge(Denotation.CollCarrier(U, s, k),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
              Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
                x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
                x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
                eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl1)),
              Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
                x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
                x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
                eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr1)), eq2),
            eq1 => same_obj_bridge(Denotation.CollCarrier(U, s, k),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
              x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
              x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
              eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl2),
              eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr2), eq1),
            ob, h)

def eq_coll_split_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    split: Copies(ModelsAgree(s, U, m1, m2),
             Nat.add(coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left),
               coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right))) &
           Copies(ModelsAgree(s, U, m1, m2),
             Nat.add(coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left),
               coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right))),
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob):
  match split:
    case (s1, s2):
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      eq_coll_step_to(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, s1),
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, s2), h)

def eq_coll_split_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    split: Copies(ModelsAgree(s, U, m1, m2),
             Nat.add(coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left),
               coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right))) &
           Copies(ModelsAgree(s, U, m1, m2),
             Nat.add(coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left),
               coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right))),
    h: Denotation.BoolOfPred(
         Denotation.CollSame(U, s, k,
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSame(U, s, k,
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob):
  match split:
    case (s1, s2):
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      eq_coll_step_of(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, s1),
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, s2), h)

def eq_coll_fwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty,
         Expr.EqualExpr{Scope.CollectionTy{k}, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty,
      Expr.EqualExpr{Scope.CollectionTy{k}, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}:
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      +c_lr: Nat = Nat.add(cl, cr)
      eq_coll_split_to(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), c_lr, c_lr, orc(Nat.add(c_lr, c_lr))), h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def eq_coll_bwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty,
         Expr.EqualExpr{Scope.CollectionTy{k}, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty,
      Expr.EqualExpr{Scope.CollectionTy{k}, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}:
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      +c_lr: Nat = Nat.add(cl, cr)
      eq_coll_split_of(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), c_lr, c_lr, orc(Nat.add(c_lr, c_lr))), h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

# SubsetExpr helpers.
def subset_bool_bridge(-A: Data, -L1: A -> Type, -L2: A -> Type, -R1: A -> Type, -R2: A -> Type,
    hl: Collection.SameObjSet(A, L1, L2), hr: Collection.SameObjSet(A, R1, R2),
    +ob: Maybe<&2, Bool>,
    h: Denotation.BoolOfPred(Collection.SubsetObj(A, L1, R1), ob)) ->
    Denotation.BoolOfPred(Collection.SubsetObj(A, L2, R2), ob):
  match hl:
    case (l12, l21):
      match hr:
        case (r12, r21):
          Denotation.bool_of_pred_iff(
            Collection.SubsetObj(A, L1, R1),
            Collection.SubsetObj(A, L2, R2),
            sub1 => Collection.subset_obj_trans(A, L2, L1, R2, l21,
              Collection.subset_obj_trans(A, L1, R1, R2, sub1, r12)),
            sub2 => Collection.subset_obj_trans(A, L1, L2, R1, l12,
              Collection.subset_obj_trans(A, L2, R2, R1, sub2, r21)),
            ob, h)

def subset_split_to(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    h: Denotation.BoolOfPred(
         Denotation.CollSub(U, s, k,
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSub(U, s, k,
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob):
  match split:
    case (sl, sr):
      subset_bool_bridge(Denotation.CollCarrier(U, s, k),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
        eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl),
        eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr),
        ob, h)

def subset_split_of(-U: Data, +s: Support.Support,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ob: Maybe<&2, Bool>,
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)),
    h: Denotation.BoolOfPred(
         Denotation.CollSub(U, s, k,
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
           x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x)), ob)) ->
    Denotation.BoolOfPred(
      Denotation.CollSub(U, s, k,
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x)), ob):
  match split:
    case (sl, sr):
      subset_bool_bridge(Denotation.CollCarrier(U, s, k),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
        x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
        x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
        Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
          x => Denotation.eval_coll(U, s, m1, ctx, env, k, left, x),
          x => Denotation.eval_coll(U, s, m2, ctx, env, k, left, x),
          eval_coll_congr_same(U, s, m1, m2, ctx, env, k, left, sl)),
        Collection.same_obj_sym(Denotation.CollCarrier(U, s, k),
          x => Denotation.eval_coll(U, s, m1, ctx, env, k, right, x),
          x => Denotation.eval_coll(U, s, m2, ctx, env, k, right, x),
          eval_coll_congr_same(U, s, m1, m2, ctx, env, k, right, sr)),
        ob, h)

def subset_fwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.SubsetExpr{k, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.SubsetExpr{k, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}:
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      subset_split_to(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, orc(Nat.add(cl, cr))), h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

def subset_bwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +left: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +right: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.SubsetExpr{k, left, right, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.SubsetExpr{k, left, right, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}:
      +cl: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, left)
      +cr: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{k}, right)
      subset_split_of(U, s, m1, m2, ctx, env, k, left, right, ob,
        split_copies(ModelsAgree(s, U, m1, m2), cl, cr, orc(Nat.add(cl, cr))), h)
    case Denotation.IntOut{oi}: h
    case Denotation.CollOut{}: h

# IntegerOfExpr helpers.
def integer_of_split_to(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +oi: Maybe<&2, Z.Integer>,
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)),
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u), oi):
  match split:
    case (s1, s2):
      Denotation.pred_result_transport(U, r,
        u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u),
        u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u),
        eval_obj_congr_same(U, s, m1, m2, ctx, env, v, arg, s1),
        eval_obj_congr_same(U, s, m1, m2, ctx, env, v, arg, s2),
        oi, h)

def integer_of_split_of(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +oi: Maybe<&2, Z.Integer>,
    split: Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)) &
           Copies(ModelsAgree(s, U, m1, m2), coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)),
    h: Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u), oi)) ->
    Navigation.PredResult(U, r, u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u), oi):
  match split:
    case (s1, s2):
      Denotation.pred_result_transport(U, r,
        u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u),
        u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u),
        Collection.same_obj_sym(U,
          u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u),
          u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u),
          eval_obj_congr_same(U, s, m1, m2, ctx, env, v, arg, s1)),
        Collection.same_obj_sym(U,
          u => Denotation.eval_obj(U, s, m1, ctx, env, v, arg, u),
          u => Denotation.eval_obj(U, s, m2, ctx, env, v, arg, u),
          eval_obj_congr_same(U, s, m1, m2, ctx, env, v, arg, s2)),
        oi, h)

def integer_of_fwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +v: Support.Vertex(s),
    +prim: {Support.is_integer(s, v) == True{} : Bool},
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.IntegerOfExpr{v, prim, arg, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.IntegerOfExpr{v, prim, arg, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}:
      +ca: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)
      integer_of_split_to(U, s, r, m1, m2, ctx, env, v, arg, oi,
        split_copies(ModelsAgree(s, U, m1, m2), ca, ca, orc(Nat.add(ca, ca))), h)
    case Denotation.CollOut{}: h

def integer_of_bwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +v: Support.Vertex(s),
    +prim: {Support.is_integer(s, v) == True{} : Bool},
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    orc: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.IntegerOfExpr{v, prim, arg, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.IntegerOfExpr{v, prim, arg, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}:
      +ca: Nat = coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, arg)
      integer_of_split_of(U, s, r, m1, m2, ctx, env, v, arg, oi,
        split_copies(ModelsAgree(s, U, m1, m2), ca, ca, orc(Nat.add(ca, ca))), h)
    case Denotation.CollOut{}: h

# CardinalityExpr helpers.
def card_fwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    o1: ModelsAgreeOracle(s, U, m1, m2), o2: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.CardinalityExpr{k, arg, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.CardinalityExpr{k, arg, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}:
      Collection.card_result_congr(Denotation.CollCarrier(U, s, k),
        elem => Denotation.eval_coll(U, s, m1, ctx, env, k, arg, elem),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, arg, elem),
        eval_coll_congr_batch(U, s, m1, m2, ctx, env, k, arg, o1, o2),
        oi, h)
    case Denotation.CollOut{}: h

def card_bwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +k: Scope.Collection<s>,
    +arg: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +ty_eq: {ty == Scope.IntegerTy{} : Scope.Ty<s>},
    o3: ModelsAgreeOracle(s, U, m1, m2), o4: ModelsAgreeOracle(s, U, m1, m2),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.CardinalityExpr{k, arg, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.CardinalityExpr{k, arg, ty_eq}, out):
  match out:
    case Denotation.BoolOut{ob}: h
    case Denotation.IntOut{oi}:
      Collection.card_result_congr(Denotation.CollCarrier(U, s, k),
        elem => Denotation.eval_coll(U, s, m2, ctx, env, k, arg, elem),
        elem => Denotation.eval_coll(U, s, m1, ctx, env, k, arg, elem),
        Collection.batch_same_sym(Denotation.CollCarrier(U, s, k),
          elem => Denotation.eval_coll(U, s, m1, ctx, env, k, arg, elem),
          elem => Denotation.eval_coll(U, s, m2, ctx, env, k, arg, elem),
          eval_coll_congr_batch(U, s, m1, m2, ctx, env, k, arg, o3, o4)),
        oi, h)
    case Denotation.CollOut{}: h

# Universal quantifier congruence (both domain set and body predicate).
def univ_congr_none_step(-U: Data, -S1: U -> Type, -S2: U -> Type,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    s12: Collection.SubsetObj(U, S1, S2),
    bfwd: @+x: U -> @+ov: Maybe<&2, Bool> -> B1(x, ov) -> B2(x, ov),
    +x: U, pair: S1(x) & B1(x, None{})) -> Denotation.Universal(U, S2, B2, None{}):
  match pair:
    case (sx, bx): (x, (s12(x, sx), bfwd(x, None{}, bx)))

def univ_congr_def_step(-U: Data,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    bfwd: @+x: U -> @+ov: Maybe<&2, Bool> -> B1(x, ov) -> B2(x, ov),
    +x: U, def1: &v: Bool -> B1(x, Some{v})) -> &v: Bool -> B2(x, Some{v}):
  match def1:
    case (+v, hv): (v, bfwd(x, Some{v}, hv))

def universal_congr_both(-U: Data,
    -S1: U -> Type, -S2: U -> Type,
    -B1: U -> Maybe<&2, Bool> -> Type, -B2: U -> Maybe<&2, Bool> -> Type,
    same_s: Collection.SameObjSet(U, S1, S2),
    bfwd: @+x: U -> @+ov: Maybe<&2, Bool> -> B1(x, ov) -> B2(x, ov),
    bbwd: @+x: U -> @+ov: Maybe<&2, Bool> -> B2(x, ov) -> B1(x, ov),
    +ob: Maybe<&2, Bool>,
    u1: Denotation.Universal(U, S1, B1, ob)) -> Denotation.Universal(U, S2, B2, ob):
  match same_s:
    case (s12, s21):
      match ob:
        case None{}:
          match u1:
            case (+x, pair): univ_congr_none_step(U, S1, S2, B1, B2, s12, bfwd, x, pair)
        case Some{b}:
          match b:
            case True{}:
              x => s2x => bfwd(x, Some{True{}}, u1(x, s21(x, s2x)))
            case False{}:
              match u1:
                case (all_def, not_all_true):
                  (x => s2x => univ_congr_def_step(U, B1, B2, bfwd, x, all_def(x, s21(x, s2x))),
                   all_true2 => not_all_true(x => s1x => bbwd(x, Some{True{}}, all_true2(x, s12(x, s1x)))))

def all_fwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc_dom: ModelsAgreeOracle(s, U, m1, m2),
    eq_body: RawDenoteEquiv(U, s, r, m1, m2, b <> ctx, Scope.BooleanTy{}, body),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.AllExpr{b, fresh, domain, body, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.AllExpr{b, fresh, domain, body, ty_eq}, out):
  match eq_body:
    case (bfwd, bbwd):
      match out:
        case Denotation.BoolOut{ob}:
          universal_congr_both(U,
            u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, b), domain, u),
            u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, b), domain, u),
            x => ov => Denotation.DenotesRaw(U, s, r, m1, b <> ctx, Env.push(U, s, ctx, b, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
            x => ov => Denotation.DenotesRaw(U, s, r, m2, b <> ctx, Env.push(U, s, ctx, b, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
            eval_obj_congr_same(U, s, m1, m2, ctx, env, Scope.local_element(s, b), domain,
              orc_dom(coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}, domain))),
            x => ov => bfwd(Env.push(U, s, ctx, b, x, env), Denotation.BoolOut{ov}),
            x => ov => bbwd(Env.push(U, s, ctx, b, x, env), Denotation.BoolOut{ov}),
            ob, h)
        case Denotation.IntOut{oi}: h
        case Denotation.CollOut{}: h

def all_bwd_at(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    -ty: Scope.Ty<s>, +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc_dom: ModelsAgreeOracle(s, U, m1, m2),
    eq_body: RawDenoteEquiv(U, s, r, m1, m2, b <> ctx, Scope.BooleanTy{}, body),
    +out: Denotation.RawOutcome,
    h: Denotation.DenotesRaw(U, s, r, m2, ctx, env, ty, Expr.AllExpr{b, fresh, domain, body, ty_eq}, out)) ->
    Denotation.DenotesRaw(U, s, r, m1, ctx, env, ty, Expr.AllExpr{b, fresh, domain, body, ty_eq}, out):
  match eq_body:
    case (bfwd, bbwd):
      match out:
        case Denotation.BoolOut{ob}:
          universal_congr_both(U,
            u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, b), domain, u),
            u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, b), domain, u),
            x => ov => Denotation.DenotesRaw(U, s, r, m2, b <> ctx, Env.push(U, s, ctx, b, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
            x => ov => Denotation.DenotesRaw(U, s, r, m1, b <> ctx, Env.push(U, s, ctx, b, x, env), Scope.BooleanTy{}, body, Denotation.BoolOut{ov}),
            Collection.same_obj_sym(U,
              u => Denotation.eval_obj(U, s, m1, ctx, env, Scope.local_element(s, b), domain, u),
              u => Denotation.eval_obj(U, s, m2, ctx, env, Scope.local_element(s, b), domain, u),
              eval_obj_congr_same(U, s, m1, m2, ctx, env, Scope.local_element(s, b), domain,
                orc_dom(coll_agree_cost(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}, domain)))),
            x => ov => bbwd(Env.push(U, s, ctx, b, x, env), Denotation.BoolOut{ov}),
            x => ov => bfwd(Env.push(U, s, ctx, b, x, env), Denotation.BoolOut{ov}),
            ob, h)
        case Denotation.IntOut{oi}: h
        case Denotation.CollOut{}: h

def congr_all_split(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>,
    +b: Scope.Local<s>,
    +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>,
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>,
    +ty_eq: {ty == Scope.BooleanTy{} : Scope.Ty<s>},
    orc_dom_fwd: ModelsAgreeOracle(s, U, m1, m2),
    orc_dom_bwd: ModelsAgreeOracle(s, U, m1, m2),
    run_body_1: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, b <> ctx, Scope.BooleanTy{}, body)) ->
      RawDenoteEquiv(U, s, r, m1, m2, b <> ctx, Scope.BooleanTy{}, body),
    run_body_2: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, b <> ctx, Scope.BooleanTy{}, body)) ->
      RawDenoteEquiv(U, s, r, m1, m2, b <> ctx, Scope.BooleanTy{}, body),
    split: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, b <> ctx, Scope.BooleanTy{}, body)) &
           ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, b <> ctx, Scope.BooleanTy{}, body))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, Expr.AllExpr{b, fresh, domain, body, ty_eq}):
  match split:
    case (sb1, sb2):
      (env => out => h => all_fwd_at(U, s, r, m1, m2, ctx, env, ty, b, fresh, domain, body, ty_eq, orc_dom_fwd, run_body_1(sb1), out, h),
       env => out => h => all_bwd_at(U, s, r, m1, m2, ctx, env, ty, b, fresh, domain, body, ty_eq, orc_dom_bwd, run_body_2(sb2), out, h))

def denote_raw_congr_bounded(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +bound: Nat, +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +fits: Order.LE(Footprint.expr_size(s, ctx, ty, e), bound),
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, ty, e))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, e):
  match bound:
    case 0n:
      Index.absurd(
        RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, e),
        Natural.trans(1n, Footprint.expr_size(s, ctx, ty, e), 0n,
          Footprint.expr_size_pos(s, ctx, ty, e), fits))
    case 1n+n:
      match e:
        case Expr.BooleanExpr{value, ty_eq}:
          (env => out => h => raw_bool_lit_id(U, s, r, m1, m2, ctx, env, ty, value, ty_eq, out, h),
           env => out => h => raw_bool_lit_id(U, s, r, m2, m1, ctx, env, ty, value, ty_eq, out, h))
        case Expr.IntegerExpr{value, ty_eq}:
          (env => out => h => raw_int_lit_id(U, s, r, m1, m2, ctx, env, ty, value, ty_eq, out, h),
           env => out => h => raw_int_lit_id(U, s, r, m2, m1, ctx, env, ty, value, ty_eq, out, h))
        case Expr.EmptyExpr{shape, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.ThisExpr{ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.ExtentExpr{vertex, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.VarExpr{vertex, occ, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.MapExpr{edge, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.AndExpr{left, right, ty_eq}:
          congr_and_split(U, s, r, m1, m2, ctx, ty, left, right, ty_eq,
            sl => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.BooleanTy{}, left,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                Nat.add(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                fits),
              sl),
            sr => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.BooleanTy{}, right,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right),
                Nat.add(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                fits),
              sr),
            split_copies(ModelsAgreeOracle(s, U, m1, m2),
              denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left),
              denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right),
              sup))
        case Expr.NotExpr{arg, ty_eq}:
          congr_not_combine(U, s, r, m1, m2, ctx, ty, arg, ty_eq,
            denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.BooleanTy{}, arg, fits, sup))
        case Expr.EqualExpr{arg_ty, left, right, ty_eq}:
          match arg_ty:
            case Scope.BooleanTy{}:
              congr_eq_bool_split(U, s, r, m1, m2, ctx, ty, left, right, ty_eq,
                sl => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.BooleanTy{}, left,
                  Natural.trans(
                    Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                    Nat.add(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                    n,
                    Widen.le_add_left(
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                    fits),
                  sl),
                sr => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.BooleanTy{}, right,
                  Natural.trans(
                    Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right),
                    Nat.add(Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                    n,
                    Widen.le_add_right(
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.BooleanTy{}, right)),
                    fits),
                  sr),
                split_copies(ModelsAgreeOracle(s, U, m1, m2),
                  denote_agree_oracles(s, ctx, Scope.BooleanTy{}, left),
                  denote_agree_oracles(s, ctx, Scope.BooleanTy{}, right),
                  sup))
            case Scope.IntegerTy{}:
              congr_eq_int_split(U, s, r, m1, m2, ctx, ty, left, right, ty_eq,
                sl => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, left,
                  Natural.trans(
                    Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                    Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                    n,
                    Widen.le_add_left(
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                    fits),
                  sl),
                sr => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, right,
                  Natural.trans(
                    Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right),
                    Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                    n,
                    Widen.le_add_right(
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                      Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                    fits),
                  sr),
                split_copies(ModelsAgreeOracle(s, U, m1, m2),
                  denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
                  denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right),
                  sup))
            case Scope.CollectionTy{k}:
              match sup:
                case (ofwd, (obwd, u)):
                  (env => out => h => eq_coll_fwd_at(U, s, r, m1, m2, ctx, env, ty, k, left, right, ty_eq, ofwd, out, h),
                   env => out => h => eq_coll_bwd_at(U, s, r, m1, m2, ctx, env, ty, k, left, right, ty_eq, obwd, out, h))
        case Expr.LessExpr{left, right, ty_eq}:
          congr_less_split(U, s, r, m1, m2, ctx, ty, left, right, ty_eq,
            sl => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, left,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                fits),
              sl),
            sr => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, right,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right),
                Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                fits),
              sr),
            split_copies(ModelsAgreeOracle(s, U, m1, m2),
              denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
              denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right),
              sup))
        case Expr.ArithmeticExpr{op, left, right, ty_eq}:
          congr_arith_split(U, s, r, m1, m2, ctx, ty, op, left, right, ty_eq,
            sl => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, left,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                n,
                Widen.le_add_left(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                fits),
              sl),
            sr => denote_raw_congr_bounded(U, s, r, m1, m2, n, ctx, Scope.IntegerTy{}, right,
              Natural.trans(
                Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right),
                Nat.add(Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                n,
                Widen.le_add_right(
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, left),
                  Footprint.expr_size(s, ctx, Scope.IntegerTy{}, right)),
                fits),
              sr),
            split_copies(ModelsAgreeOracle(s, U, m1, m2),
              denote_agree_oracles(s, ctx, Scope.IntegerTy{}, left),
              denote_agree_oracles(s, ctx, Scope.IntegerTy{}, right),
              sup))
        case Expr.IntegerOfExpr{vertex, primitive, arg, ty_eq}:
          match sup:
            case (ofwd, (obwd, u)):
              (env => out => h => integer_of_fwd_at(U, s, r, m1, m2, ctx, env, ty, vertex, primitive, arg, ty_eq, ofwd, out, h),
               env => out => h => integer_of_bwd_at(U, s, r, m1, m2, ctx, env, ty, vertex, primitive, arg, ty_eq, obwd, out, h))
        case Expr.CardinalityExpr{shape, arg, ty_eq}:
          match sup:
            case (o1, (o2, (o3, (o4, u)))):
              (env => out => h => card_fwd_at(U, s, r, m1, m2, ctx, env, ty, shape, arg, ty_eq, o1, o2, out, h),
               env => out => h => card_bwd_at(U, s, r, m1, m2, ctx, env, ty, shape, arg, ty_eq, o3, o4, out, h))
        case Expr.SetOpExpr{op, shape, left, right, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.SubsetExpr{shape, left, right, ty_eq}:
          match sup:
            case (ofwd, (obwd, u)):
              (env => out => h => subset_fwd_at(U, s, r, m1, m2, ctx, env, ty, shape, left, right, ty_eq, ofwd, out, h),
               env => out => h => subset_bwd_at(U, s, r, m1, m2, ctx, env, ty, shape, left, right, ty_eq, obwd, out, h))
        case Expr.ImageExpr{src, dst, base, rel, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.JoinExpr{x, y, z, left, right, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.WidenObjectsExpr{src, dst, widen, arg, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.WidenRelationExpr{x, y, x2, y2, widen_src, widen_dst, arg, ty_eq}:
          (env => out => h => h, env => out => h => h)
        case Expr.AllExpr{binder, fresh, domain, body, ty_eq}:
          match sup:
            case (od1, (od2, rest)):
              +cb: Nat = denote_agree_oracles(s, binder <> ctx, Scope.BooleanTy{}, body)
              +body_fits: Order.LE(Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body), n) =
                Natural.trans(
                  Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body),
                  Nat.add(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
                    Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body)),
                  n,
                  Widen.le_add_right(
                    Footprint.expr_size(s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, binder)}}, domain),
                    Footprint.expr_size(s, binder <> ctx, Scope.BooleanTy{}, body)),
                  fits)
              congr_all_split(U, s, r, m1, m2, ctx, ty, binder, fresh, domain, body, ty_eq,
                od1, od2,
                sb1 => denote_raw_congr_bounded(U, s, r, m1, m2, n, binder <> ctx, Scope.BooleanTy{}, body, body_fits, sb1),
                sb2 => denote_raw_congr_bounded(U, s, r, m1, m2, n, binder <> ctx, Scope.BooleanTy{}, body, body_fits, sb2),
                split_copies(ModelsAgreeOracle(s, U, m1, m2), cb, cb, rest))

# [proof->req~clafer-constraint-denotation~1]
def denote_raw_congr(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, ty, e))) ->
    RawDenoteEquiv(U, s, r, m1, m2, ctx, ty, e):
  +sz: Nat = Footprint.expr_size(s, ctx, ty, e)
  denote_raw_congr_bounded(U, s, r, m1, m2, sz, ctx, ty, e, Order.refl(sz), sup)

def transport_denotes_realization(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, hr: {r1 == r2 : R.Code<U>},
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env: Env.Environment<U, s, ctx>, +ty: Scope.Ty<s>,
    +e: Expr.Expr<s, ctx, ty>, +out: Denotation.Outcome(U, s, ty),
    h: Denotation.Denotes(U, s, r1, m, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r2, m, ctx, env, ty, e, out):
  %hr : Denotation.Denotes(U, s, _, m, ctx, env, ty, e, out)
  h

def denote_congr_iff_of_raw(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    raw_eq: RawDenoteEquiv(U, s, r2, m1, m2, ctx, ty, e)) ->
    Denotation.Iff(
      Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out),
      Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)):
  match raw_eq:
    case (fwd, bwd):
      (h => fwd(env, Denotation.embed_outcome(U, s, ty, out),
              transport_denotes_realization(U, s, r1, r2, hr, m1, ctx, env, ty, e, out, h)),
       h => transport_denotes_realization(U, s, r2, r1, Equal.sym(R.Code<U>, r1, r2, hr),
              m1, ctx, env, ty, e, out,
              bwd(env, Denotation.embed_outcome(U, s, ty, out), h)))

def iff_fst(-A: Type, -B: Type, ab: Denotation.Iff(A, B), a: A) -> B:
  match ab:
    case (fwd, bwd): fwd(a)

def iff_snd(-A: Type, -B: Type, ab: Denotation.Iff(A, B), b: B) -> A:
  match ab:
    case (fwd, bwd): bwd(b)

# Only the primitive realization and the support's observable object/relation
# assignments enter the equations. Proofs of admissibility are not observations.
# [proof->req~clafer-constraint-denotation~1]
def denote_congr_iff(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, ty, e))) ->
    Denotation.Iff(
      Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out),
      Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)):
  denote_congr_iff_of_raw(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out,
    denote_raw_congr(U, s, r2, m1, m2, ctx, ty, e, sup))

# [proof->req~clafer-constraint-denotation~1]
def denote_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, ty, e)),
    h: Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out):
  iff_fst(
    Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out),
    Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out),
    denote_congr_iff(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup), h)

# [proof->req~clafer-constraint-denotation~1]
def denote_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, ty, e)),
    h: Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)) ->
    Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out):
  iff_snd(
    Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out),
    Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out),
    denote_congr_iff(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup), h)

# Specialized Boolean, Holds, and integer congruence wrappers.
def denotes_bool_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, e)),
    h: Denotation.DenotesBool(U, s, r1, m1, ctx, env, e, out)) ->
    Denotation.DenotesBool(U, s, r2, m2, ctx, env, e, out):
  denote_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, out, sup, h)

def denotes_bool_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +out: Maybe<&2, Bool>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, e)),
    h: Denotation.DenotesBool(U, s, r2, m2, ctx, env, e, out)) ->
    Denotation.DenotesBool(U, s, r1, m1, ctx, env, e, out):
  denote_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, out, sup, h)

def holds_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, e)),
    h: Denotation.Holds(U, s, r1, m1, ctx, env, e)) ->
    Denotation.Holds(U, s, r2, m2, ctx, env, e):
  denote_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, Some{True{}}, sup, h)

def holds_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.BooleanTy{}, e)),
    h: Denotation.Holds(U, s, r2, m2, ctx, env, e)) ->
    Denotation.Holds(U, s, r1, m1, ctx, env, e):
  denote_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.BooleanTy{}, e, Some{True{}}, sup, h)

def denotes_int_congr_to(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, e)),
    h: Denotation.DenotesInt(U, s, r1, m1, ctx, env, e, out)) ->
    Denotation.DenotesInt(U, s, r2, m2, ctx, env, e, out):
  denote_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.IntegerTy{}, e, out, sup, h)

def denotes_int_congr_of(-U: Data, +s: Support.Support,
    +r1: R.Code<U>, +r2: R.Code<U>, +hr: {r1 == r2 : R.Code<U>},
    +m1: Binding.ModelCode<s, U>, +m2: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +e: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +out: Maybe<&2, Z.Integer>,
    sup: ModelsAgreeSupply(s, U, m1, m2, denote_agree_oracles(s, ctx, Scope.IntegerTy{}, e)),
    h: Denotation.DenotesInt(U, s, r2, m2, ctx, env, e, out)) ->
    Denotation.DenotesInt(U, s, r1, m1, ctx, env, e, out):
  denote_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, Scope.IntegerTy{}, e, out, sup, h)

# ============================================================================
# 6. Environment congruence (EnvAgree, LookupAgree, environment_congr_to / of)
# ============================================================================

# Copyable positional agreement between two lexical environments.
# [impl->req~clafer-constraint-environments~1]
def EnvAgree(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>) -> Data:
  Support.PairD<
    {Env.this_of(U, s, ctx, env1) == Env.this_of(U, s, ctx, env2) : U},
    Env.ValsAgree(U, s, ctx, Env.vals_of(U, s, ctx, env1), Env.vals_of(U, s, ctx, env2))>

# Pointwise lookup agreement matching Clafer.Constraints.Expr.environment_congr.
# [impl->req~clafer-constraint-environments~1]
def LookupAgree(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>) -> Type:
  @+x: Support.Vertex(s) -> @+v: Scope.Var<s, ctx, x> ->
    {Env.lookup(U, s, ctx, x, env1, v) == Env.lookup(U, s, ctx, x, env2, v) : U}

def env_agree_refl(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env: Env.Environment<U, s, ctx>) -> EnvAgree(U, s, ctx, env, env):
  Support.PairD{{==}, Env.vals_agree_refl(U, s, ctx, Env.vals_of(U, s, ctx, env))}

def shift_lookup_copies(-U: Data, +s: Support.Support,
    +b: Scope.Local<s>, +rest: List<&2, Scope.Local<s>>,
    +x1: U, +x2: U, +a1: U, +a2: U,
    +t1: Env.EnvVals(U, s, rest), +t2: Env.EnvVals(U, s, rest),
    +k: Nat,
    lks: Copies(
           LookupAgree(U, s, b <> rest,
             Env.Environment{x1, Env.EnvCons{a1, t1}},
             Env.Environment{x2, Env.EnvCons{a2, t2}}), k)) ->
    Copies(LookupAgree(U, s, rest, Env.Environment{x1, t1}, Env.Environment{x2, t2}), k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match lks:
        case (lk, tl):
          (y => w => lk(y, Scope.var_there(s, b, rest, y, w)),
           shift_lookup_copies(U, s, b, rest, x1, x2, a1, a2, t1, t2, p, tl))

def vals_agree_of_lookup_copies(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +x1: U, +x2: U,
    +v1: Env.EnvVals(U, s, ctx), +v2: Env.EnvVals(U, s, ctx),
    lks: Copies(LookupAgree(U, s, ctx, Env.Environment{x1, v1}, Env.Environment{x2, v2}),
           List.length(&2, Scope.Local<s>, ctx))) ->
    Env.ValsAgree(U, s, ctx, v1, v2):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match v1 v2:
        case Env.EnvCons{a1, t1} Env.EnvCons{a2, t2}:
          match lks:
            case (lk_hd, lk_tl):
              Support.PairD{
                lk_hd(Scope.local_element(s, b), Scope.var_here(s, b, rest)),
                vals_agree_of_lookup_copies(U, s, rest, x1, x2, t1, t2,
                  shift_lookup_copies(U, s, b, rest, x1, x2, a1, a2, t1, t2,
                    List.length(&2, Scope.Local<s>, rest), lk_tl))}

def env_agree_of_lookup_copies(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    this_eq: {Env.this_of(U, s, ctx, env1) == Env.this_of(U, s, ctx, env2) : U},
    lks: Copies(LookupAgree(U, s, ctx, env1, env2), List.length(&2, Scope.Local<s>, ctx))) ->
    EnvAgree(U, s, ctx, env1, env2):
  match env1 env2:
    case Env.Environment{x1, v1} Env.Environment{x2, v2}:
      Support.PairD{this_eq, vals_agree_of_lookup_copies(U, s, ctx, x1, x2, v1, v2, lks)}

# [proof->req~clafer-constraint-environments~1]
def env_eq_of_agree(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    agree: EnvAgree(U, s, ctx, env1, env2)) ->
    {env1 == env2 : Env.Environment<U, s, ctx>}:
  match agree:
    case Support.PairD{this_eq, vals_eq}:
      Env.env_ext(U, s, ctx, env1, env2, this_eq, vals_eq)

def env_agree_to_lookup(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +agree: EnvAgree(U, s, ctx, env1, env2)) -> LookupAgree(U, s, ctx, env1, env2):
  +eq: {env1 == env2 : Env.Environment<U, s, ctx>} = env_eq_of_agree(U, s, ctx, env1, env2, agree)
  x => v => Equal.cong(Env.Environment<U, s, ctx>, U, e => Env.lookup(U, s, ctx, x, e, v), env1, env2, eq)

# [proof->req~clafer-constraint-environments~1]
def environment_coll_congr(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    agree: EnvAgree(U, s, ctx, env1, env2)) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env1, k, e, elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env2, k, e, elem)):
  +eq: {env1 == env2 : Env.Environment<U, s, ctx>} = env_eq_of_agree(U, s, ctx, env1, env2, agree)
  %eq : Denotation.CollSame(U, s, k,
          elem => Denotation.eval_coll(U, s, m, ctx, env1, k, e, elem),
          elem => Denotation.eval_coll(U, s, m, ctx, _, k, e, elem))
  Collection.same_obj_refl(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env1, k, e, elem))

# [proof->req~clafer-constraint-environments~1]
def environment_congr_to(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    agree: EnvAgree(U, s, ctx, env1, env2),
    h: Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out)) ->
    Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out):
  +eq: {env1 == env2 : Env.Environment<U, s, ctx>} = env_eq_of_agree(U, s, ctx, env1, env2, agree)
  %eq : Denotation.Denotes(U, s, r, m, ctx, _, ty, e, out)
  h

# [proof->req~clafer-constraint-environments~1]
def environment_congr_of(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    agree: EnvAgree(U, s, ctx, env1, env2),
    h: Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out)) ->
    Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out):
  +eq: {env1 == env2 : Env.Environment<U, s, ctx>} = env_eq_of_agree(U, s, ctx, env1, env2, agree)
  %Equal.sym(Env.Environment<U, s, ctx>, env1, env2, eq) :
    Denotation.Denotes(U, s, r, m, ctx, _, ty, e, out)
  h

# [proof->req~clafer-constraint-environments~1]
def environment_congr_iff(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    +agree: EnvAgree(U, s, ctx, env1, env2)) ->
    Denotation.Iff(
      Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out),
      Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out)):
  (h => environment_congr_to(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h),
   h => environment_congr_of(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h))

# [proof->req~clafer-constraint-environments~1]
def environment_congr_lookup_to(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    this_eq: {Env.this_of(U, s, ctx, env1) == Env.this_of(U, s, ctx, env2) : U},
    lks: Copies(LookupAgree(U, s, ctx, env1, env2), List.length(&2, Scope.Local<s>, ctx)),
    h: Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out)) ->
    Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out):
  environment_congr_to(U, s, r, m, ctx, env1, env2, ty, e, out,
    env_agree_of_lookup_copies(U, s, ctx, env1, env2, this_eq, lks), h)

# [proof->req~clafer-constraint-environments~1]
def environment_congr_lookup_of(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env1: Env.Environment<U, s, ctx>, +env2: Env.Environment<U, s, ctx>,
    +ty: Scope.Ty<s>, +e: Expr.Expr<s, ctx, ty>,
    +out: Denotation.Outcome(U, s, ty),
    this_eq: {Env.this_of(U, s, ctx, env1) == Env.this_of(U, s, ctx, env2) : U},
    lks: Copies(LookupAgree(U, s, ctx, env1, env2), List.length(&2, Scope.Local<s>, ctx)),
    h: Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out)) ->
    Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out):
  environment_congr_of(U, s, r, m, ctx, env1, env2, ty, e, out,
    env_agree_of_lookup_copies(U, s, ctx, env1, env2, this_eq, lks), h)

# ============================================================================
# 7. Widening path irrelevance (Clafer.Constraints.widening_path_irrelevant)
# ============================================================================

# Choosing another valid inheritance path changes only the typing witness.
# [proof->req~clafer-constraint-semantic-laws~1]
def widening_path_irrelevant(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +w1: Widen.Widen<s, x, y>, +w2: Widen.Widen<s, x, y>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>) ->
    Denotation.CollSame(U, s, Scope.Objects{y},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.widen_objects_expr(s, ctx, x, y, w1, a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.widen_objects_expr(s, ctx, x, y, w2, a), elem)):
  Collection.same_obj_refl(U, u => Denotation.eval_obj(U, s, m, ctx, env, x, a, u))

# Relation widening is likewise independent of the chosen endpoint widening paths.
# [proof->req~clafer-constraint-semantic-laws~1]
def widening_relation_path_irrelevant(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws1: Widen.Widen<s, x, x2>, +wd1: Widen.Widen<s, y, y2>,
    +ws2: Widen.Widen<s, x, x2>, +wd2: Widen.Widen<s, y, y2>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Denotation.CollSame(U, s, Scope.Relation{x2, y2},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x2, y2},
        Expr.widen_relation_expr(s, ctx, x, y, x2, y2, ws1, wd1, a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x2, y2},
        Expr.widen_relation_expr(s, ctx, x, y, x2, y2, ws2, wd2, a), elem)):
  Collection.same_obj_refl(Collection.ObjPair(U),
    p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, a, p))

# [proof->req~clafer-constraint-semantic-laws~1]
def widening_relation_rel_path_irrelevant(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +x2: Support.Vertex(s), +y2: Support.Vertex(s),
    +ws1: Widen.Widen<s, x, x2>, +wd1: Widen.Widen<s, y, y2>,
    +ws2: Widen.Widen<s, x, x2>, +wd2: Widen.Widen<s, y, y2>,
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Collection.SameRelSet(U,
      u => v => Denotation.eval_rel(U, s, m, ctx, env, x2, y2,
        Expr.widen_relation_expr(s, ctx, x, y, x2, y2, ws1, wd1, a), u, v),
      u => v => Denotation.eval_rel(U, s, m, ctx, env, x2, y2,
        Expr.widen_relation_expr(s, ctx, x, y, x2, y2, ws2, wd2, a), u, v)):
  Collection.same_rel_refl(U, u => v => Denotation.eval_rel(U, s, m, ctx, env, x, y, a, u, v))
