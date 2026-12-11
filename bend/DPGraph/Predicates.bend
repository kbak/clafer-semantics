import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib
import ./Graph.bend as Graph
import ./Span.bend as Span

# Typed DP-graph predicate vocabulary, constructive finite cardinal ranges,
# link-sensitive predicate evaluators, concrete semantic-model interpretation,
# and algebraic laws (SoSyM Table 3, A.1, B.1–B.3, accepted Q1 and Q8).

# ---------------------------------------------------------------------------
# Predicate vocabulary and arities (SoSyM Table 3 / A.1)
# ---------------------------------------------------------------------------

# [impl->req~predicate-arities~1]
type PredSym is Data:
  Inverse{}
  Commutation{}
  KeyPred{+k: Nat}
  Cover{+k: Nat}
  Disjoint{+k: Nat}
  SetValued{}
  Total{}
  SingleValued{}
  Inclusion{}
  TargetMult{+r: NatLib.Range}
  SourceMult{+r: NatLib.Range}

# [impl->req~predicate-arities~1]
def arity_nv(sym: PredSym) -> Nat:
  match sym:
    case Inverse{}: 2n
    case Commutation{}: 3n
    case KeyPred{k}: 1n+k
    case Cover{k}: 1n+k
    case Disjoint{k}: 1n+k
    case SetValued{}: 2n
    case Total{}: 2n
    case SingleValued{}: 2n
    case Inclusion{}: 2n
    case TargetMult{_}: 2n
    case SourceMult{_}: 2n

# [impl->req~predicate-arities~1]
def arity_ne(sym: PredSym) -> Nat:
  match sym:
    case Inverse{}: 2n
    case Commutation{}: 3n
    case KeyPred{k}: k
    case Cover{k}: k
    case Disjoint{k}: k
    case SetValued{}: 1n
    case Total{}: 1n
    case SingleValued{}: 1n
    case Inclusion{}: 1n
    case TargetMult{_}: 1n
    case SourceMult{_}: 1n

def vec_replicate(-A: Data, +n: Nat, +x: A) -> FinLib.Vec(A, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{x, vec_replicate(A, p, x)}

# [impl->req~predicate-arities~1]
def arity_graph(+sym: PredSym) -> Graph.Graph<arity_nv(sym), arity_ne(sym)>:
  match sym:
    case Inverse{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}}}}
    case Commutation{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{},
          FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}},
            FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}}}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}},
          FinLib.Cell{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}},
            FinLib.Cell{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}, FinLib.VNil{}}}}}
    case KeyPred{k}:
      Graph.Graph{
        vec_replicate(FinLib.At(1n+k), k, FinLib.ZeroIndex{}),
        FinLib.vec_map_next(k, k, FinLib.indices(k))}
    case Cover{k}:
      Graph.Graph{
        FinLib.vec_map_next(k, k, FinLib.indices(k)),
        vec_replicate(FinLib.At(1n+k), k, FinLib.ZeroIndex{})}
    case Disjoint{k}:
      Graph.Graph{
        FinLib.vec_map_next(k, k, FinLib.indices(k)),
        vec_replicate(FinLib.At(1n+k), k, FinLib.ZeroIndex{})}
    case SetValued{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}
    case Total{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}
    case SingleValued{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}
    case Inclusion{}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}
    case TargetMult{_}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}
    case SourceMult{_}:
      Graph.Graph{
        FinLib.Cell{FinLib.ZeroIndex{}, FinLib.VNil{}},
        FinLib.Cell{FinLib.NextIndex{FinLib.ZeroIndex{}}, FinLib.VNil{}}}

def pred_sym_eq(+a: PredSym, +b: PredSym) -> Bool:
  match a b:
    case Inverse{} Inverse{}: True{}
    case Commutation{} Commutation{}: True{}
    case KeyPred{k1} KeyPred{k2}: NatLib.nat_eq(k1, k2)
    case Cover{k1} Cover{k2}: NatLib.nat_eq(k1, k2)
    case Disjoint{k1} Disjoint{k2}: NatLib.nat_eq(k1, k2)
    case SetValued{} SetValued{}: True{}
    case Total{} Total{}: True{}
    case SingleValued{} SingleValued{}: True{}
    case Inclusion{} Inclusion{}: True{}
    case TargetMult{r1} TargetMult{r2}: NatLib.range_eq(r1, r2)
    case SourceMult{r1} SourceMult{r2}: NatLib.range_eq(r1, r2)
    case _ _: False{}

# [proof->req~predicate-arities~1]
def fan_out_zero_arity() -> Logic.And({arity_nv(KeyPred{0n}) == 1n : Nat}, {arity_ne(KeyPred{0n}) == 0n : Nat}):
  ({==}, {==})

# [proof->req~predicate-arities~1]
def fan_in_zero_arity() -> Logic.And({arity_nv(Cover{0n}) == 1n : Nat}, {arity_ne(Cover{0n}) == 0n : Nat}):
  ({==}, {==})

# ---------------------------------------------------------------------------
# Finite semantic models over universe At(nu)
# ---------------------------------------------------------------------------

# [impl->req~predicate-interpretation~1]
type SemModel<-nu: Nat, -nv: Nat, -ne: Nat> is Data:
  SemModel{
    +extents: FinLib.Vec(FinLib.Vec(Bool, nu), nv),
    +spans: FinLib.Vec(Span.Span(nu, nu), ne)
  }

def model_extents(-nu: Nat, -nv: Nat, -ne: Nat, m: SemModel<nu, nv, ne>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), nv):
  match m:
    case SemModel{ex, _}: ex

def model_spans(-nu: Nat, -nv: Nat, -ne: Nat, m: SemModel<nu, nv, ne>) ->
    FinLib.Vec(Span.Span(nu, nu), ne):
  match m:
    case SemModel{_, sp}: sp

def extent_at(+nu: Nat, +nv: Nat, +ne: Nat, +m: SemModel<nu, nv, ne>,
    v: FinLib.At(nv)) -> FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), nv, model_extents(nu, nv, ne, m), v)

def span_at(+nu: Nat, +nv: Nat, +ne: Nat, +m: SemModel<nu, nv, ne>,
    e: FinLib.At(ne)) -> Span.Span(nu, nu):
  FinLib.get(Span.Span(nu, nu), ne, model_spans(nu, nv, ne, m), e)

def vec_pullback(-A: Data, +n1: Nat, +n2: Nat,
    +idx: FinLib.Vec(FinLib.At(n2), n1),
    +xs: FinLib.Vec(A, n2)) -> FinLib.Vec(A, n1):
  match n1:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match idx:
        case FinLib.Cell{i, tl}:
          FinLib.Cell{FinLib.get(A, n2, xs, i), vec_pullback(A, p, n2, tl, xs)}

def vec_pullback_get(-A: Data, +n1: Nat, +n2: Nat,
    +idx: FinLib.Vec(FinLib.At(n2), n1), +xs: FinLib.Vec(A, n2), +i: FinLib.At(n1)) ->
    {FinLib.get(A, n1, vec_pullback(A, n1, n2, idx, xs), i) ==
     FinLib.get(A, n2, xs, FinLib.get(FinLib.At(n2), n1, idx, i)) : A}:
  match n1:
    case 0n:
      Empty.absurd(
        {FinLib.get(A, 0n, vec_pullback(A, 0n, n2, idx, xs), i) ==
         FinLib.get(A, n2, xs, FinLib.get(FinLib.At(n2), 0n, idx, i)) : A}, i)
    case 1n+p:
      match idx:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: vec_pullback_get(A, p, n2, tl, xs, j)

def vec_pullback_comp(-A: Data, +n1: Nat, +n2: Nat, +n3: Nat,
    +f: FinLib.Vec(FinLib.At(n2), n1), +g: FinLib.Vec(FinLib.At(n3), n2),
    +xs: FinLib.Vec(A, n3)) ->
    {vec_pullback(A, n1, n3, Graph.vec_comp(n1, n2, n3, f, g), xs) ==
     vec_pullback(A, n1, n2, f, vec_pullback(A, n2, n3, g, xs)) : FinLib.Vec(A, n1)}:
  match n1:
    case 0n: {==}
    case 1n+p:
      match f:
        case FinLib.Cell{hd, tl}:
          FinLib.cell_congr(A, FinLib.Vec(A, p),
            FinLib.get(A, n3, xs, FinLib.get(FinLib.At(n3), n2, g, hd)),
            FinLib.get(A, n2, vec_pullback(A, n2, n3, g, xs), hd),
            vec_pullback(A, p, n3, Graph.vec_comp(p, n2, n3, tl, g), xs),
            vec_pullback(A, p, n2, tl, vec_pullback(A, n2, n3, g, xs)),
            Equal.sym(A,
              FinLib.get(A, n2, vec_pullback(A, n2, n3, g, xs), hd),
              FinLib.get(A, n3, xs, FinLib.get(FinLib.At(n3), n2, g, hd)),
              vec_pullback_get(A, n2, n3, g, xs, hd)),
            vec_pullback_comp(A, p, n2, n3, tl, g, xs))

# [impl->req~predicate-interpretation~1]
def reduct_sem_model(+nu: Nat, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +m: SemModel<nu, nv2, ne2>) -> SemModel<nu, nv1, ne1>:
  match f m:
    case Graph.GraphMap{fo, fm} SemModel{ex, sp}:
      SemModel{
        vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex),
        vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp)}

# ---------------------------------------------------------------------------
# Constructive finite cardinal range InRange<r, n, mask> <-> CountInRange
# ---------------------------------------------------------------------------

def vec_all_in_mask(+m: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +vals: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match vals:
        case FinLib.Cell{hd, tl}:
          Bool.and(FinLib.get(Bool, n, mask, hd), vec_all_in_mask(p, n, mask, tl))

def vec_nodup_fin(+n: Nat, +m: Nat, +vals: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match vals:
        case FinLib.Cell{hd, tl}:
          Bool.and(Bool.not(Span.vec_mem_fin(n, p, hd, tl)), vec_nodup_fin(n, p, tl))

# [impl->req~predicate-multiplicity~1]
type LowerEmbed<-lo: Nat, -n: Nat, -mask: FinLib.Vec(Bool, n)> is Data:
  LowerEmbed{
    +vals: FinLib.Vec(FinLib.At(n), lo),
    +in_mask: {vec_all_in_mask(lo, n, mask, vals) == True{} : Bool},
    +inj: {vec_nodup_fin(n, lo, vals) == True{} : Bool}
  }

def codes_defined_on_mask(+h: Nat, +n: Nat,
    +mask: FinLib.Vec(Bool, n),
    +codes: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match mask codes:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}:
          codes_defined_on_mask(h, p, tm, tc)
        case FinLib.Cell{True{}, _} FinLib.Cell{None{}, _}: False{}
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{_}, tc}:
          codes_defined_on_mask(h, p, tm, tc)

def code_occurs_on_mask(+h: Nat, +n: Nat, +c: FinLib.At(h),
    +mask: FinLib.Vec(Bool, n),
    +codes: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match mask codes:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}:
          code_occurs_on_mask(h, p, c, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}:
          code_occurs_on_mask(h, p, c, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c2}, tc}:
          Bool.or(FinLib.fin_eq(h, c, c2), code_occurs_on_mask(h, p, c, tm, tc))

def codes_inj_on_mask(+h: Nat, +n: Nat,
    +mask: FinLib.Vec(Bool, n),
    +codes: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match mask codes:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}:
          codes_inj_on_mask(h, p, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}:
          codes_inj_on_mask(h, p, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c}, tc}:
          Bool.and(Bool.not(code_occurs_on_mask(h, p, c, tm, tc)),
            codes_inj_on_mask(h, p, tm, tc))

# [impl->req~predicate-multiplicity~1]
type FiniteUpperEmbed<-h: Nat, -n: Nat, -mask: FinLib.Vec(Bool, n)> is Data:
  FiniteUpperEmbed{
    +codes: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    +defined: {codes_defined_on_mask(h, n, mask, codes) == True{} : Bool},
    +inj: {codes_inj_on_mask(h, n, mask, codes) == True{} : Bool}
  }

def UpperEmbed(u: NatLib.Upper, -n: Nat, -mask: FinLib.Vec(Bool, n)) -> Data:
  match u:
    case NatLib.Unbounded{}: Unit
    case NatLib.Finite{h}: FiniteUpperEmbed<h, n, mask>

# [impl->req~predicate-multiplicity~1]
# [impl->req~reusable-span-laws~1]
type InRange<-r: NatLib.Range, -n: Nat, -mask: FinLib.Vec(Bool, n)> is Data:
  InRange{
    +lower: LowerEmbed<NatLib.range_lo(r), n, mask>,
    +upper: UpperEmbed(NatLib.range_hi(r), n, mask)
  }

# --- Lower bound direction 1: lo <= count_true(n, mask) -> LowerEmbed ---
def vec_take(-A: Data, +k: Nat, +m: Nat,
    +hle: NatLib.Le(m, k), +xs: FinLib.Vec(A, k)) -> FinLib.Vec(A, m):
  match k m:
    case _ 0n: FinLib.VNil{}
    case 0n 1n+mp: Logic.false_eq_true_absurd(hle, FinLib.Vec(A, 1n+mp))
    case 1n+kp 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{hd, vec_take(A, kp, mp, hle, tl)}

def vec_take_in_mask(+k: Nat, +m: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +hle: NatLib.Le(m, k), +xs: FinLib.Vec(FinLib.At(n), k),
    +hx: {vec_all_in_mask(k, n, mask, xs) == True{} : Bool}) ->
    {vec_all_in_mask(m, n, mask, vec_take(FinLib.At(n), k, m, hle, xs)) == True{} : Bool}:
  match k m:
    case _ 0n: {==}
    case 0n 1n+mp:
      Logic.false_eq_true_absurd(hle,
        {vec_all_in_mask(1n+mp, n, mask, vec_take(FinLib.At(n), 0n, 1n+mp, hle, xs)) == True{} : Bool})
    case 1n+kp 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          Logic.and_join(
            FinLib.get(Bool, n, mask, hd),
            vec_all_in_mask(mp, n, mask, vec_take(FinLib.At(n), kp, mp, hle, tl)),
            Logic.and_left(FinLib.get(Bool, n, mask, hd), vec_all_in_mask(kp, n, mask, tl), hx),
            vec_take_in_mask(kp, mp, n, mask, hle, tl,
              Logic.and_right(FinLib.get(Bool, n, mask, hd), vec_all_in_mask(kp, n, mask, tl), hx)))

def bool_or_false_left(+a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) ->
    {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: Logic.bool_absurd(h, {True{} == False{} : Bool})

def bool_or_false_right(+a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) ->
    {b == False{} : Bool}:
  match a:
    case False{}: h
    case True{}: Logic.bool_absurd(h, {b == False{} : Bool})

def bool_or_false_join(-a: Bool, -b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) ->
    {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == False{} : Bool}
  hb

def vec_take_not_mem(+n: Nat, +k: Nat, +m: Nat, +x: FinLib.At(n),
    +hle: NatLib.Le(m, k), +xs: FinLib.Vec(FinLib.At(n), k),
    +h: {Span.vec_mem_fin(n, k, x, xs) == False{} : Bool}) ->
    {Span.vec_mem_fin(n, m, x, vec_take(FinLib.At(n), k, m, hle, xs)) == False{} : Bool}:
  match k m:
    case _ 0n: {==}
    case 0n 1n+mp:
      Logic.false_eq_true_absurd(hle,
        {Span.vec_mem_fin(n, 1n+mp, x, vec_take(FinLib.At(n), 0n, 1n+mp, hle, xs)) == False{} : Bool})
    case 1n+kp 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          bool_or_false_join(
            FinLib.fin_eq(n, x, hd),
            Span.vec_mem_fin(n, mp, x, vec_take(FinLib.At(n), kp, mp, hle, tl)),
            bool_or_false_left(FinLib.fin_eq(n, x, hd), Span.vec_mem_fin(n, kp, x, tl), h),
            vec_take_not_mem(n, kp, mp, x, hle, tl,
              bool_or_false_right(FinLib.fin_eq(n, x, hd), Span.vec_mem_fin(n, kp, x, tl), h)))

def vec_take_nodup(+n: Nat, +k: Nat, +m: Nat,
    +hle: NatLib.Le(m, k), +xs: FinLib.Vec(FinLib.At(n), k),
    +hx: {vec_nodup_fin(n, k, xs) == True{} : Bool}) ->
    {vec_nodup_fin(n, m, vec_take(FinLib.At(n), k, m, hle, xs)) == True{} : Bool}:
  match k m:
    case _ 0n: {==}
    case 0n 1n+mp:
      Logic.false_eq_true_absurd(hle,
        {vec_nodup_fin(n, 1n+mp, vec_take(FinLib.At(n), 0n, 1n+mp, hle, xs)) == True{} : Bool})
    case 1n+kp 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          +hnot: {Span.vec_mem_fin(n, kp, hd, tl) == False{} : Bool} =
            Logic.not_true_to_false(Span.vec_mem_fin(n, kp, hd, tl),
              Logic.and_left(Bool.not(Span.vec_mem_fin(n, kp, hd, tl)), vec_nodup_fin(n, kp, tl), hx))
          +htl: {vec_nodup_fin(n, kp, tl) == True{} : Bool} =
            Logic.and_right(Bool.not(Span.vec_mem_fin(n, kp, hd, tl)), vec_nodup_fin(n, kp, tl), hx)
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(n, mp, hd, vec_take(FinLib.At(n), kp, mp, hle, tl))),
            vec_nodup_fin(n, mp, vec_take(FinLib.At(n), kp, mp, hle, tl)),
            Equal.cong(Bool, Bool, Bool.not,
              Span.vec_mem_fin(n, mp, hd, vec_take(FinLib.At(n), kp, mp, hle, tl)), False{},
              vec_take_not_mem(n, kp, mp, hd, hle, tl, hnot)),
            vec_take_nodup(n, kp, mp, hle, tl, htl))

def map_next_in_mask(+m: Nat, +n: Nat, +hd: Bool, +tl: FinLib.Vec(Bool, n),
    +xs: FinLib.Vec(FinLib.At(n), m),
    +h: {vec_all_in_mask(m, n, tl, xs) == True{} : Bool}) ->
    {vec_all_in_mask(m, 1n+n, FinLib.Cell{hd, tl}, FinLib.vec_map_next(n, m, xs)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{x, rest}:
          Logic.and_join(FinLib.get(Bool, n, tl, x),
            vec_all_in_mask(mp, 1n+n, FinLib.Cell{hd, tl}, FinLib.vec_map_next(n, mp, rest)),
            Logic.and_left(FinLib.get(Bool, n, tl, x), vec_all_in_mask(mp, n, tl, rest), h),
            map_next_in_mask(mp, n, hd, tl, rest,
              Logic.and_right(FinLib.get(Bool, n, tl, x), vec_all_in_mask(mp, n, tl, rest), h)))

def enum_true_in_mask(+n: Nat, +mask: FinLib.Vec(Bool, n)) ->
    {vec_all_in_mask(FinLib.count_true(n, mask), n, mask, FinLib.enum_true(n, mask)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask:
        case FinLib.Cell{False{}, tl}:
          map_next_in_mask(FinLib.count_true(p, tl), p, False{}, tl,
            FinLib.enum_true(p, tl), enum_true_in_mask(p, tl))
        case FinLib.Cell{True{}, tl}:
          map_next_in_mask(FinLib.count_true(p, tl), p, True{}, tl,
            FinLib.enum_true(p, tl), enum_true_in_mask(p, tl))

def zero_not_in_map_next(+n: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m)) ->
    {Span.vec_mem_fin(1n+n, m, FinLib.ZeroIndex{}, FinLib.vec_map_next(n, m, xs)) == False{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, rest}: zero_not_in_map_next(n, mp, rest)

def mem_map_next_eq(+n: Nat, +m: Nat, +x: FinLib.At(n), +xs: FinLib.Vec(FinLib.At(n), m)) ->
    {Span.vec_mem_fin(1n+n, m, FinLib.NextIndex{x}, FinLib.vec_map_next(n, m, xs)) ==
     Span.vec_mem_fin(n, m, x, xs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, rest}:
          Equal.cong(Bool, Bool, b => Bool.or(FinLib.fin_eq(n, x, hd), b),
            Span.vec_mem_fin(1n+n, mp, FinLib.NextIndex{x}, FinLib.vec_map_next(n, mp, rest)),
            Span.vec_mem_fin(n, mp, x, rest),
            mem_map_next_eq(n, mp, x, rest))

def map_next_nodup(+n: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m),
    +h: {vec_nodup_fin(n, m, xs) == True{} : Bool}) ->
    {vec_nodup_fin(1n+n, m, FinLib.vec_map_next(n, m, xs)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{x, rest}:
          +h1: {Bool.not(Span.vec_mem_fin(1n+n, mp, FinLib.NextIndex{x}, FinLib.vec_map_next(n, mp, rest))) == True{} : Bool} =
            Equal.trans(Bool,
              Bool.not(Span.vec_mem_fin(1n+n, mp, FinLib.NextIndex{x}, FinLib.vec_map_next(n, mp, rest))),
              Bool.not(Span.vec_mem_fin(n, mp, x, rest)), True{},
              Equal.cong(Bool, Bool, Bool.not,
                Span.vec_mem_fin(1n+n, mp, FinLib.NextIndex{x}, FinLib.vec_map_next(n, mp, rest)),
                Span.vec_mem_fin(n, mp, x, rest), mem_map_next_eq(n, mp, x, rest)),
              Logic.and_left(Bool.not(Span.vec_mem_fin(n, mp, x, rest)), vec_nodup_fin(n, mp, rest), h))
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(1n+n, mp, FinLib.NextIndex{x}, FinLib.vec_map_next(n, mp, rest))),
            vec_nodup_fin(1n+n, mp, FinLib.vec_map_next(n, mp, rest)),
            h1, map_next_nodup(n, mp, rest,
              Logic.and_right(Bool.not(Span.vec_mem_fin(n, mp, x, rest)), vec_nodup_fin(n, mp, rest), h)))

def enum_true_nodup(+n: Nat, +mask: FinLib.Vec(Bool, n)) ->
    {vec_nodup_fin(n, FinLib.count_true(n, mask), FinLib.enum_true(n, mask)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask:
        case FinLib.Cell{False{}, tl}:
          map_next_nodup(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl), enum_true_nodup(p, tl))
        case FinLib.Cell{True{}, tl}:
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(1n+p, FinLib.count_true(p, tl), FinLib.ZeroIndex{},
              FinLib.vec_map_next(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl)))),
            vec_nodup_fin(1n+p, FinLib.count_true(p, tl),
              FinLib.vec_map_next(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl))),
            Equal.cong(Bool, Bool, Bool.not,
              Span.vec_mem_fin(1n+p, FinLib.count_true(p, tl), FinLib.ZeroIndex{},
                FinLib.vec_map_next(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl))),
              False{}, zero_not_in_map_next(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl))),
            map_next_nodup(p, FinLib.count_true(p, tl), FinLib.enum_true(p, tl), enum_true_nodup(p, tl)))

def le_to_lower_embed(+lo: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +hle: NatLib.Le(lo, FinLib.count_true(n, mask))) -> LowerEmbed<lo, n, mask>:
  LowerEmbed{
    vec_take(FinLib.At(n), FinLib.count_true(n, mask), lo, hle, FinLib.enum_true(n, mask)),
    vec_take_in_mask(FinLib.count_true(n, mask), lo, n, mask, hle,
      FinLib.enum_true(n, mask), enum_true_in_mask(n, mask)),
    vec_take_nodup(n, FinLib.count_true(n, mask), lo, hle,
      FinLib.enum_true(n, mask), enum_true_nodup(n, mask))}

# --- Lower bound direction 2: LowerEmbed -> lo <= count_true(n, mask) (Pigeonhole) ---
def count_true_clear(+n: Nat, +mask: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    h: {FinLib.get(Bool, n, mask, i) == True{} : Bool}) ->
    {FinLib.count_true(n, mask) == 1n+FinLib.count_true(n, FinLib.set(Bool, n, mask, i, False{})) : Nat}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.count_true(0n, mask) == 1n+FinLib.count_true(0n, FinLib.set(Bool, 0n, mask, i, False{})) : Nat}, i)
    case 1n+p:
      match mask:
        case FinLib.Cell{hd, tl}:
          match hd:
            case False{}:
              match i:
                case FinLib.ZeroIndex{}:
                  Logic.false_eq_true_absurd(h,
                    {FinLib.count_true(p, tl) == 1n+FinLib.count_true(p, tl) : Nat})
                case FinLib.NextIndex{j}:
                  count_true_clear(p, tl, j, h)
            case True{}:
              match i:
                case FinLib.ZeroIndex{}: {==}
                case FinLib.NextIndex{j}:
                  Equal.cong(Nat, Nat, k => 1n+k,
                    FinLib.count_true(p, tl),
                    1n+FinLib.count_true(p, FinLib.set(Bool, p, tl, j, False{})),
                    count_true_clear(p, tl, j, h))

def get_set_neq(+n: Nat, +mask: FinLib.Vec(Bool, n), +i: FinLib.At(n), +j: FinLib.At(n), +v: Bool,
    hneq: {FinLib.fin_eq(n, i, j) == False{} : Bool}) ->
    {FinLib.get(Bool, n, FinLib.set(Bool, n, mask, i, v), j) == FinLib.get(Bool, n, mask, j) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, FinLib.set(Bool, 0n, mask, i, v), j) == FinLib.get(Bool, 0n, mask, j) : Bool}, i)
    case 1n+p:
      match mask:
        case FinLib.Cell{hd, tl}:
          match i j:
            case FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
              Logic.bool_absurd(hneq, {v == hd : Bool})
            case FinLib.ZeroIndex{} FinLib.NextIndex{_}: {==}
            case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip} FinLib.NextIndex{jp}:
              get_set_neq(p, tl, ip, jp, v, hneq)

def vec_in_cleared_mask(+m: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    +xs: FinLib.Vec(FinLib.At(n), m),
    +hin: {vec_all_in_mask(m, n, mask, xs) == True{} : Bool},
    +hnot: {Span.vec_mem_fin(n, m, i, xs) == False{} : Bool}) ->
    {vec_all_in_mask(m, n, FinLib.set(Bool, n, mask, i, False{}), xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{x, tl}:
          +hx: {FinLib.get(Bool, n, mask, x) == True{} : Bool} =
            Logic.and_left(FinLib.get(Bool, n, mask, x), vec_all_in_mask(mp, n, mask, tl), hin)
          +hneq: {FinLib.fin_eq(n, i, x) == False{} : Bool} =
            bool_or_false_left(FinLib.fin_eq(n, i, x), Span.vec_mem_fin(n, mp, i, tl), hnot)
          Logic.and_join(
            FinLib.get(Bool, n, FinLib.set(Bool, n, mask, i, False{}), x),
            vec_all_in_mask(mp, n, FinLib.set(Bool, n, mask, i, False{}), tl),
            Equal.trans(Bool,
              FinLib.get(Bool, n, FinLib.set(Bool, n, mask, i, False{}), x),
              FinLib.get(Bool, n, mask, x), True{},
              get_set_neq(n, mask, i, x, False{}, hneq), hx),
            vec_in_cleared_mask(mp, n, mask, i, tl,
              Logic.and_right(FinLib.get(Bool, n, mask, x), vec_all_in_mask(mp, n, mask, tl), hin),
              bool_or_false_right(FinLib.fin_eq(n, i, x), Span.vec_mem_fin(n, mp, i, tl), hnot)))

def lower_embed_to_le(+lo: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    emb: LowerEmbed<lo, n, mask>) -> NatLib.Le(lo, FinLib.count_true(n, mask)):
  match lo:
    case 0n: {==}
    case 1n+p:
      match emb:
        case LowerEmbed{vals, hin, hinj}:
          match vals:
            case FinLib.Cell{hd, tl}:
              +hhd: {FinLib.get(Bool, n, mask, hd) == True{} : Bool} =
                Logic.and_left(FinLib.get(Bool, n, mask, hd), vec_all_in_mask(p, n, mask, tl), hin)
              +hnot: {Span.vec_mem_fin(n, p, hd, tl) == False{} : Bool} =
                Logic.not_true_to_false(Span.vec_mem_fin(n, p, hd, tl),
                  Logic.and_left(Bool.not(Span.vec_mem_fin(n, p, hd, tl)), vec_nodup_fin(n, p, tl), hinj))
              +ih: NatLib.Le(p, FinLib.count_true(n, FinLib.set(Bool, n, mask, hd, False{}))) =
                lower_embed_to_le(p, n, FinLib.set(Bool, n, mask, hd, False{}),
                  LowerEmbed{tl,
                    vec_in_cleared_mask(p, n, mask, hd, tl,
                      Logic.and_right(FinLib.get(Bool, n, mask, hd), vec_all_in_mask(p, n, mask, tl), hin), hnot),
                    Logic.and_right(Bool.not(Span.vec_mem_fin(n, p, hd, tl)), vec_nodup_fin(n, p, tl), hinj)})
              %Equal.sym(Nat, FinLib.count_true(n, mask),
                 1n+FinLib.count_true(n, FinLib.set(Bool, n, mask, hd, False{})),
                 count_true_clear(n, mask, hd, hhd)) : NatLib.Le(1n+p, _)
              ih

# --- Upper bound direction 1: count_true(n, mask) <= h -> FiniteUpperEmbed ---
def map_next_maybe(+h: Nat, +n: Nat,
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) -> FinLib.Vec(Maybe<&2, FinLib.At(1n+h)>, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match cs:
        case FinLib.Cell{None{}, tl}: FinLib.Cell{None{}, map_next_maybe(h, p, tl)}
        case FinLib.Cell{Some{c}, tl}: FinLib.Cell{Some{FinLib.NextIndex{c}}, map_next_maybe(h, p, tl)}

def map_next_maybe_defined(+h: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    hd: {codes_defined_on_mask(h, n, mask, cs) == True{} : Bool}) ->
    {codes_defined_on_mask(1n+h, n, mask, map_next_maybe(h, n, cs)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{None{}, tc}:
          map_next_maybe_defined(h, p, tm, tc, hd)
        case FinLib.Cell{False{}, tm} FinLib.Cell{Some{_}, tc}:
          map_next_maybe_defined(h, p, tm, tc, hd)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}:
          Logic.false_eq_true_absurd(hd,
            {codes_defined_on_mask(1n+h, 1n+p, FinLib.Cell{True{}, tm},
               FinLib.Cell{None{}, map_next_maybe(h, p, tc)}) == True{} : Bool})
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{_}, tc}:
          map_next_maybe_defined(h, p, tm, tc, hd)

def zero_not_occurs_map_next(+h: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) ->
    {code_occurs_on_mask(1n+h, n, FinLib.ZeroIndex{}, mask, map_next_maybe(h, n, cs)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{None{}, tc}: zero_not_occurs_map_next(h, p, tm, tc)
        case FinLib.Cell{False{}, tm} FinLib.Cell{Some{_}, tc}: zero_not_occurs_map_next(h, p, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}: zero_not_occurs_map_next(h, p, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{_}, tc}: zero_not_occurs_map_next(h, p, tm, tc)

def occurs_map_next_eq(+h: Nat, +n: Nat, +c: FinLib.At(h), +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n)) ->
    {code_occurs_on_mask(1n+h, n, FinLib.NextIndex{c}, mask, map_next_maybe(h, n, cs)) ==
     code_occurs_on_mask(h, n, c, mask, cs) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{None{}, tc}: occurs_map_next_eq(h, p, c, tm, tc)
        case FinLib.Cell{False{}, tm} FinLib.Cell{Some{_}, tc}: occurs_map_next_eq(h, p, c, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}: occurs_map_next_eq(h, p, c, tm, tc)
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c2}, tc}:
          Equal.cong(Bool, Bool, b => Bool.or(FinLib.fin_eq(h, c, c2), b),
            code_occurs_on_mask(1n+h, p, FinLib.NextIndex{c}, tm, map_next_maybe(h, p, tc)),
            code_occurs_on_mask(h, p, c, tm, tc),
            occurs_map_next_eq(h, p, c, tm, tc))

def map_next_maybe_inj(+h: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    +hi: {codes_inj_on_mask(h, n, mask, cs) == True{} : Bool}) ->
    {codes_inj_on_mask(1n+h, n, mask, map_next_maybe(h, n, cs)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{None{}, tc}: map_next_maybe_inj(h, p, tm, tc, hi)
        case FinLib.Cell{False{}, tm} FinLib.Cell{Some{_}, tc}: map_next_maybe_inj(h, p, tm, tc, hi)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}: map_next_maybe_inj(h, p, tm, tc, hi)
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c}, tc}:
          Logic.and_join(
            Bool.not(code_occurs_on_mask(1n+h, p, FinLib.NextIndex{c}, tm, map_next_maybe(h, p, tc))),
            codes_inj_on_mask(1n+h, p, tm, map_next_maybe(h, p, tc)),
            Equal.trans(Bool,
              Bool.not(code_occurs_on_mask(1n+h, p, FinLib.NextIndex{c}, tm, map_next_maybe(h, p, tc))),
              Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), True{},
              Equal.cong(Bool, Bool, Bool.not,
                code_occurs_on_mask(1n+h, p, FinLib.NextIndex{c}, tm, map_next_maybe(h, p, tc)),
                code_occurs_on_mask(h, p, c, tm, tc), occurs_map_next_eq(h, p, c, tm, tc)),
              Logic.and_left(Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), codes_inj_on_mask(h, p, tm, tc), hi)),
            map_next_maybe_inj(h, p, tm, tc,
              Logic.and_right(Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), codes_inj_on_mask(h, p, tm, tc), hi)))

def lift_upper_false(+h: Nat, +p: Nat, +tm: FinLib.Vec(Bool, p),
    emb: FiniteUpperEmbed<h, p, tm>) ->
    FiniteUpperEmbed<h, 1n+p, FinLib.Cell{False{}, tm}>:
  match emb:
    case FiniteUpperEmbed{tc, td, ti}:
      FiniteUpperEmbed{FinLib.Cell{None{}, tc}, td, ti}

def lift_upper_true(+hp: Nat, +p: Nat, +tm: FinLib.Vec(Bool, p),
    emb: FiniteUpperEmbed<hp, p, tm>) ->
    FiniteUpperEmbed<1n+hp, 1n+p, FinLib.Cell{True{}, tm}>:
  match emb:
    case FiniteUpperEmbed{tc, td, ti}:
      FiniteUpperEmbed{
        FinLib.Cell{Some{FinLib.ZeroIndex{}}, map_next_maybe(hp, p, tc)},
        map_next_maybe_defined(hp, p, tm, tc, td),
        Logic.and_join(
          Bool.not(code_occurs_on_mask(1n+hp, p, FinLib.ZeroIndex{}, tm, map_next_maybe(hp, p, tc))),
          codes_inj_on_mask(1n+hp, p, tm, map_next_maybe(hp, p, tc)),
          Equal.cong(Bool, Bool, Bool.not,
            code_occurs_on_mask(1n+hp, p, FinLib.ZeroIndex{}, tm, map_next_maybe(hp, p, tc)),
            False{}, zero_not_occurs_map_next(hp, p, tm, tc)),
          map_next_maybe_inj(hp, p, tm, tc, ti))}

def le_to_finite_upper_embed(+n: Nat, +mask: FinLib.Vec(Bool, n), +h: Nat,
    hle: NatLib.Le(FinLib.count_true(n, mask), h)) -> FiniteUpperEmbed<h, n, mask>:
  match n:
    case 0n: FiniteUpperEmbed{FinLib.VNil{}, {==}, {==}}
    case 1n+p:
      match mask:
        case FinLib.Cell{False{}, tm}:
          lift_upper_false(h, p, tm, le_to_finite_upper_embed(p, tm, h, hle))
        case FinLib.Cell{True{}, tm}:
          match h:
            case 0n: Logic.false_eq_true_absurd(hle, FiniteUpperEmbed<0n, 1n+p, FinLib.Cell{True{}, tm}>)
            case 1n+hp:
              lift_upper_true(hp, p, tm, le_to_finite_upper_embed(p, tm, hp, hle))

# --- Upper bound direction 2: FiniteUpperEmbed -> count_true(n, mask) <= h (via lower_embed_to_le) ---
def all_true(+h: Nat) -> FinLib.Vec(Bool, h):
  vec_replicate(Bool, h, True{})

def count_true_all_true(+h: Nat) -> {FinLib.count_true(h, all_true(h)) == h : Nat}:
  match h:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k,
        FinLib.count_true(p, all_true(p)), p, count_true_all_true(p))

def get_all_true(+h: Nat, +i: FinLib.At(h)) -> {FinLib.get(Bool, h, all_true(h), i) == True{} : Bool}:
  match h:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, all_true(0n), i) == True{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_all_true(p, j)

def all_in_all_true(+m: Nat, +h: Nat, +xs: FinLib.Vec(FinLib.At(h), m)) ->
    {vec_all_in_mask(m, h, all_true(h), xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Logic.and_join(FinLib.get(Bool, h, all_true(h), hd),
            vec_all_in_mask(p, h, all_true(h), tl),
            get_all_true(h, hd), all_in_all_true(p, h, tl))

def extract_codes(+n: Nat, +h: Nat, +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    hdef: {codes_defined_on_mask(h, n, mask, cs) == True{} : Bool}) ->
    FinLib.Vec(FinLib.At(h), FinLib.count_true(n, mask)):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}: extract_codes(p, h, tm, tc, hdef)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, _}:
          Logic.false_eq_true_absurd(hdef, FinLib.Vec(FinLib.At(h), 1n+FinLib.count_true(p, tm)))
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c}, tc}:
          FinLib.Cell{c, extract_codes(p, h, tm, tc, hdef)}

def extract_codes_mem_eq(+n: Nat, +h: Nat, +c: FinLib.At(h), +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    +hdef: {codes_defined_on_mask(h, n, mask, cs) == True{} : Bool}) ->
    {Span.vec_mem_fin(h, FinLib.count_true(n, mask), c, extract_codes(n, h, mask, cs, hdef)) ==
     code_occurs_on_mask(h, n, c, mask, cs) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}:
          extract_codes_mem_eq(p, h, c, tm, tc, hdef)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}:
          Logic.false_eq_true_absurd(hdef,
            {Span.vec_mem_fin(h, 1n+FinLib.count_true(p, tm), c,
               extract_codes(1n+p, h, FinLib.Cell{True{}, tm}, FinLib.Cell{None{}, tc}, hdef)) ==
             code_occurs_on_mask(h, p, c, tm, tc) : Bool})
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c2}, tc}:
          Equal.cong(Bool, Bool, b => Bool.or(FinLib.fin_eq(h, c, c2), b),
            Span.vec_mem_fin(h, FinLib.count_true(p, tm), c, extract_codes(p, h, tm, tc, hdef)),
            code_occurs_on_mask(h, p, c, tm, tc),
            extract_codes_mem_eq(p, h, c, tm, tc, hdef))

def extract_codes_nodup(+n: Nat, +h: Nat, +mask: FinLib.Vec(Bool, n),
    +cs: FinLib.Vec(Maybe<&2, FinLib.At(h)>, n),
    +hdef: {codes_defined_on_mask(h, n, mask, cs) == True{} : Bool},
    +hinj: {codes_inj_on_mask(h, n, mask, cs) == True{} : Bool}) ->
    {vec_nodup_fin(h, FinLib.count_true(n, mask), extract_codes(n, h, mask, cs, hdef)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match mask cs:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tc}:
          extract_codes_nodup(p, h, tm, tc, hdef, hinj)
        case FinLib.Cell{True{}, tm} FinLib.Cell{None{}, tc}:
          Logic.false_eq_true_absurd(hdef,
            {vec_nodup_fin(h, 1n+FinLib.count_true(p, tm),
               extract_codes(1n+p, h, FinLib.Cell{True{}, tm}, FinLib.Cell{None{}, tc}, hdef)) == True{} : Bool})
        case FinLib.Cell{True{}, tm} FinLib.Cell{Some{c}, tc}:
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(h, FinLib.count_true(p, tm), c, extract_codes(p, h, tm, tc, hdef))),
            vec_nodup_fin(h, FinLib.count_true(p, tm), extract_codes(p, h, tm, tc, hdef)),
            Equal.trans(Bool,
              Bool.not(Span.vec_mem_fin(h, FinLib.count_true(p, tm), c, extract_codes(p, h, tm, tc, hdef))),
              Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), True{},
              Equal.cong(Bool, Bool, Bool.not,
                Span.vec_mem_fin(h, FinLib.count_true(p, tm), c, extract_codes(p, h, tm, tc, hdef)),
                code_occurs_on_mask(h, p, c, tm, tc), extract_codes_mem_eq(p, h, c, tm, tc, hdef)),
              Logic.and_left(Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), codes_inj_on_mask(h, p, tm, tc), hinj)),
            extract_codes_nodup(p, h, tm, tc, hdef,
              Logic.and_right(Bool.not(code_occurs_on_mask(h, p, c, tm, tc)), codes_inj_on_mask(h, p, tm, tc), hinj)))

def finite_upper_embed_to_le(+h: Nat, +n: Nat, +mask: FinLib.Vec(Bool, n),
    emb: FiniteUpperEmbed<h, n, mask>) -> NatLib.Le(FinLib.count_true(n, mask), h):
  match emb:
    case FiniteUpperEmbed{cs, hdef, hinj}:
      +vals: FinLib.Vec(FinLib.At(h), FinLib.count_true(n, mask)) = extract_codes(n, h, mask, cs, hdef)
      %count_true_all_true(h) : NatLib.Le(FinLib.count_true(n, mask), _)
      lower_embed_to_le(FinLib.count_true(n, mask), h, all_true(h),
        LowerEmbed{vals,
          all_in_all_true(FinLib.count_true(n, mask), h, vals),
          extract_codes_nodup(n, h, mask, cs, hdef, hinj)})

# [proof->req~predicate-multiplicity~1]
# [proof->req~reusable-span-laws~1]
def count_in_range_to_in_range(+r: NatLib.Range, +n: Nat, +mask: FinLib.Vec(Bool, n),
    cr: NatLib.CountInRange<r, FinLib.count_true(n, mask)>) -> InRange<r, n, mask>:
  match r cr:
    case NatLib.Range{lo, NatLib.Unbounded{}} NatLib.CountInRange{hlo, _}:
      InRange{le_to_lower_embed(lo, n, mask, hlo), Unit{}}
    case NatLib.Range{lo, NatLib.Finite{h}} NatLib.CountInRange{hlo, hhi}:
      InRange{le_to_lower_embed(lo, n, mask, hlo), le_to_finite_upper_embed(n, mask, h, hhi)}

# [proof->req~predicate-multiplicity~1]
# [proof->req~reusable-span-laws~1]
def in_range_to_count_in_range(+r: NatLib.Range, +n: Nat, +mask: FinLib.Vec(Bool, n),
    ir: InRange<r, n, mask>) -> NatLib.CountInRange<r, FinLib.count_true(n, mask)>:
  match r ir:
    case NatLib.Range{lo, NatLib.Unbounded{}} InRange{low, _}:
      NatLib.CountInRange{lower_embed_to_le(lo, n, mask, low), Unit{}}
    case NatLib.Range{lo, NatLib.Finite{h}} InRange{low, hi}:
      NatLib.CountInRange{lower_embed_to_le(lo, n, mask, low), finite_upper_embed_to_le(h, n, mask, hi)}

# ---------------------------------------------------------------------------
# Built-in link-sensitive predicates (SoSyM Table 3, A.1, Q1, Q8)
# ---------------------------------------------------------------------------

# [impl->req~predicate-unary-maps~1]
def set_valued_bool(+nu: Nat, +sp: Span.Span(nu, nu)) -> Bool:
  Span.set_valued_bool(nu, nu, sp)

def total_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a), NatLib.is_le(1n, Span.out_count(nu, nu, sp, a))),
            total_over(nu, src_ext, sp, p, tl))

# [impl->req~predicate-unary-maps~1]
def total_bool(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu)) -> Bool:
  total_over(nu, src_ext, sp, nu, FinLib.indices(nu))

def single_valued_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a), NatLib.is_le(Span.out_count(nu, nu, sp, a), 1n)),
            single_valued_over(nu, src_ext, sp, p, tl))

# [impl->req~predicate-unary-maps~1]
def single_valued_bool(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu)) -> Bool:
  single_valued_over(nu, src_ext, sp, nu, FinLib.indices(nu))

def subset_over(+nu: Nat, +a_ext: FinLib.Vec(Bool, nu), +b_ext: FinLib.Vec(Bool, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, a_ext, a), FinLib.get(Bool, nu, b_ext, a)),
            subset_over(nu, a_ext, b_ext, p, tl))

def subset_bool(+nu: Nat, +a_ext: FinLib.Vec(Bool, nu), +b_ext: FinLib.Vec(Bool, nu)) -> Bool:
  subset_over(nu, a_ext, b_ext, nu, FinLib.indices(nu))

def all_links_id_typed(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu)) -> Bool:
  match sp:
    case Nil{}: True{}
    case Span.Link{s, t} <> rest:
      Bool.and(
        Bool.and(FinLib.get(Bool, nu, src_ext, s),
          Bool.and(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t))),
        all_links_id_typed(nu, src_ext, tgt_ext, rest))

def all_src_unique_id_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a),
              NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n)),
            all_src_unique_id_over(nu, src_ext, sp, p, tl))

# Exact identity-link inclusion (DPGraph/Predicates/Meaning.lean `Inclusion`).
# [impl->req~predicate-unary-maps~1]
def inclusion_bool(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu)) -> Bool:
  Bool.and(
    all_links_id_typed(nu, src_ext, tgt_ext, sp),
    all_src_unique_id_over(nu, src_ext, sp, nu, FinLib.indices(nu)))

def tgt_of_id_pair_count_step(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +s: FinLib.At(nu), +t: FinLib.At(nu), +rest: Span.Span(nu, nu), +a: FinLib.At(nu),
    +hit: Bool, hhit: {Bool.and(FinLib.fin_eq(nu, s, a), FinLib.fin_eq(nu, t, a)) == hit : Bool},
    +hlinks: {all_links_id_typed(nu, src_ext, tgt_ext, Span.Link{s, t} <> rest) == True{} : Bool},
    +hcnt: {NatLib.nat_eq(Span.count_step(hit, Span.pair_count(nu, nu, rest, a, a)), 1n) == True{} : Bool},
    ih: {NatLib.nat_eq(Span.pair_count(nu, nu, rest, a, a), 1n) == True{} : Bool} ->
        {FinLib.get(Bool, nu, tgt_ext, a) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, tgt_ext, a) == True{} : Bool}:
  match hit:
    case False{}: ih(hcnt)
    case True{}:
      +h1: {Bool.and(FinLib.get(Bool, nu, src_ext, s),
              Bool.and(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t))) == True{} : Bool} =
        Logic.and_left(
          Bool.and(FinLib.get(Bool, nu, src_ext, s),
            Bool.and(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t))),
          all_links_id_typed(nu, src_ext, tgt_ext, rest), hlinks)
      +ht_in: {FinLib.get(Bool, nu, tgt_ext, t) == True{} : Bool} =
        Logic.and_left(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t),
          Logic.and_right(FinLib.get(Bool, nu, src_ext, s),
            Bool.and(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t)), h1))
      +et: {t == a : FinLib.At(nu)} =
        FinLib.fin_eq_sound(nu, t, a,
          Logic.and_right(FinLib.fin_eq(nu, s, a), FinLib.fin_eq(nu, t, a), hhit))
      %et : {FinLib.get(Bool, nu, tgt_ext, _) == True{} : Bool}
      ht_in

def tgt_of_id_pair_count(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu), +a: FinLib.At(nu),
    +hlinks: {all_links_id_typed(nu, src_ext, tgt_ext, sp) == True{} : Bool},
    +hcnt: {NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, tgt_ext, a) == True{} : Bool}:
  match sp:
    case Nil{}:
      Logic.false_eq_true_absurd(hcnt, {FinLib.get(Bool, nu, tgt_ext, a) == True{} : Bool})
    case Span.Link{s, t} <> rest:
      +hrest: {all_links_id_typed(nu, src_ext, tgt_ext, rest) == True{} : Bool} =
        Logic.and_right(
          Bool.and(FinLib.get(Bool, nu, src_ext, s),
            Bool.and(FinLib.get(Bool, nu, tgt_ext, t), FinLib.fin_eq(nu, s, t))),
          all_links_id_typed(nu, src_ext, tgt_ext, rest), hlinks)
      tgt_of_id_pair_count_step(nu, src_ext, tgt_ext, s, t, rest, a,
        Bool.and(FinLib.fin_eq(nu, s, a), FinLib.fin_eq(nu, t, a)), {==}, hlinks, hcnt,
        hc => tgt_of_id_pair_count(nu, src_ext, tgt_ext, rest, a, hrest, hc))

def inclusion_implies_subset_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu), +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m),
    +hlinks: {all_links_id_typed(nu, src_ext, tgt_ext, sp) == True{} : Bool},
    +huniq: {all_src_unique_id_over(nu, src_ext, sp, m, as) == True{} : Bool}) ->
    {subset_over(nu, src_ext, tgt_ext, m, as) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          +hhead: {Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a),
                     NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n)) == True{} : Bool} =
            Logic.and_left(
              Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a),
                NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n)),
              all_src_unique_id_over(nu, src_ext, sp, p, tl), huniq)
          Logic.and_join(
            Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a), FinLib.get(Bool, nu, tgt_ext, a)),
            subset_over(nu, src_ext, tgt_ext, p, tl),
            Logic.imp_complete(FinLib.get(Bool, nu, src_ext, a), FinLib.get(Bool, nu, tgt_ext, a),
              ha => tgt_of_id_pair_count(nu, src_ext, tgt_ext, sp, a, hlinks,
                      Logic.imp_sound(FinLib.get(Bool, nu, src_ext, a),
                        NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n), hhead, ha))),
            inclusion_implies_subset_over(nu, src_ext, tgt_ext, sp, p, tl, hlinks,
              Logic.and_right(
                Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a),
                  NatLib.nat_eq(Span.pair_count(nu, nu, sp, a, a), 1n)),
                all_src_unique_id_over(nu, src_ext, sp, p, tl), huniq)))

# [proof->req~predicate-unary-maps~1]
def inclusion_implies_subset(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +tgt_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu),
    +h: {inclusion_bool(nu, src_ext, tgt_ext, sp) == True{} : Bool}) ->
    {subset_bool(nu, src_ext, tgt_ext) == True{} : Bool}:
  inclusion_implies_subset_over(nu, src_ext, tgt_ext, sp, nu, FinLib.indices(nu),
    Logic.and_left(all_links_id_typed(nu, src_ext, tgt_ext, sp),
      all_src_unique_id_over(nu, src_ext, sp, nu, FinLib.indices(nu)), h),
    Logic.and_right(all_links_id_typed(nu, src_ext, tgt_ext, sp),
      all_src_unique_id_over(nu, src_ext, sp, nu, FinLib.indices(nu)), h))

# Multiplicity predicates and duality / 1..1 characterization.
def target_mult_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +r: NatLib.Range,
    +sp: Span.Span(nu, nu), +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, src_ext, a),
              NatLib.in_range_bool(r, Span.out_count(nu, nu, sp, a))),
            target_mult_over(nu, src_ext, r, sp, p, tl))

# [impl->req~predicate-multiplicity~1]
def target_mult_bool(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +r: NatLib.Range, +sp: Span.Span(nu, nu)) -> Bool:
  target_mult_over(nu, src_ext, r, sp, nu, FinLib.indices(nu))

def source_mult_over(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu), +r: NatLib.Range,
    +sp: Span.Span(nu, nu), +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b),
              NatLib.in_range_bool(r, Span.in_count(nu, nu, sp, b))),
            source_mult_over(nu, tgt_ext, r, sp, p, tl))

# [impl->req~predicate-multiplicity~1]
def source_mult_bool(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu),
    +r: NatLib.Range, +sp: Span.Span(nu, nu)) -> Bool:
  source_mult_over(nu, tgt_ext, r, sp, nu, FinLib.indices(nu))

def source_target_duality_over(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu), +r: NatLib.Range,
    +sp: Span.Span(nu, nu), +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) ->
    {source_mult_over(nu, tgt_ext, r, sp, m, bs) ==
     target_mult_over(nu, tgt_ext, r, Span.inverse(nu, nu, sp), m, bs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          %Span.in_count_eq_out_count_inverse(nu, nu, sp, b) :
            {Bool.and(
               Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b),
                 NatLib.in_range_bool(r, Span.in_count(nu, nu, sp, b))),
               source_mult_over(nu, tgt_ext, r, sp, p, tl)) ==
             Bool.and(
               Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b),
                 NatLib.in_range_bool(r, _)),
               target_mult_over(nu, tgt_ext, r, Span.inverse(nu, nu, sp), p, tl)) : Bool}
          %source_target_duality_over(nu, tgt_ext, r, sp, p, tl) :
            {Bool.and(
               Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b),
                 NatLib.in_range_bool(r, Span.in_count(nu, nu, sp, b))),
               source_mult_over(nu, tgt_ext, r, sp, p, tl)) ==
             Bool.and(
               Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b),
                 NatLib.in_range_bool(r, Span.in_count(nu, nu, sp, b))), _) : Bool}
          {==}

# [proof->req~predicate-multiplicity~1]
def source_target_duality(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu),
    +r: NatLib.Range, +sp: Span.Span(nu, nu)) ->
    {source_mult_bool(nu, tgt_ext, r, sp) ==
     target_mult_bool(nu, tgt_ext, r, Span.inverse(nu, nu, sp)) : Bool}:
  source_target_duality_over(nu, tgt_ext, r, sp, nu, FinLib.indices(nu))

def imp_and_distrib(+p: Bool, +q: Bool, +r: Bool) ->
    {Logic.imp_bool(p, Bool.and(q, r)) == Bool.and(Logic.imp_bool(p, q), Logic.imp_bool(p, r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def and_interchange(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
    {Bool.and(Bool.and(a, b), Bool.and(c, d)) == Bool.and(Bool.and(a, c), Bool.and(b, d)) : Bool}:
  match a b c d:
    case False{} _ _ _: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} _: {==}

def one_iff_total_single_over(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu), +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m)) ->
    {target_mult_over(nu, src_ext, NatLib.mandatory(), sp, m, as) ==
     Bool.and(total_over(nu, src_ext, sp, m, as), single_valued_over(nu, src_ext, sp, m, as)) : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          +pa: Bool = FinLib.get(Bool, nu, src_ext, a)
          +q1: Bool = NatLib.is_le(1n, Span.out_count(nu, nu, sp, a))
          +q2: Bool = NatLib.is_le(Span.out_count(nu, nu, sp, a), 1n)
          %Equal.sym(Bool,
            Logic.imp_bool(pa, Bool.and(q1, q2)),
            Bool.and(Logic.imp_bool(pa, q1), Logic.imp_bool(pa, q2)),
            imp_and_distrib(pa, q1, q2)) :
            {Bool.and(_, target_mult_over(nu, src_ext, NatLib.mandatory(), sp, p, tl)) ==
             Bool.and(Bool.and(Logic.imp_bool(pa, q1), total_over(nu, src_ext, sp, p, tl)),
                      Bool.and(Logic.imp_bool(pa, q2), single_valued_over(nu, src_ext, sp, p, tl))) : Bool}
          %Equal.sym(Bool,
            target_mult_over(nu, src_ext, NatLib.mandatory(), sp, p, tl),
            Bool.and(total_over(nu, src_ext, sp, p, tl), single_valued_over(nu, src_ext, sp, p, tl)),
            one_iff_total_single_over(nu, src_ext, sp, p, tl)) :
            {Bool.and(Bool.and(Logic.imp_bool(pa, q1), Logic.imp_bool(pa, q2)), _) ==
             Bool.and(Bool.and(Logic.imp_bool(pa, q1), total_over(nu, src_ext, sp, p, tl)),
                      Bool.and(Logic.imp_bool(pa, q2), single_valued_over(nu, src_ext, sp, p, tl))) : Bool}
          and_interchange(Logic.imp_bool(pa, q1), Logic.imp_bool(pa, q2),
            total_over(nu, src_ext, sp, p, tl), single_valued_over(nu, src_ext, sp, p, tl))

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-unary-maps~1]
def one_iff_total_single(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu)) ->
    {target_mult_bool(nu, src_ext, NatLib.mandatory(), sp) ==
     Bool.and(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp)) : Bool}:
  one_iff_total_single_over(nu, src_ext, sp, nu, FinLib.indices(nu))

# Inverse and Commutation (Q1).
# [impl->req~predicate-inverse~1]
def inverse_bool(+nu: Nat, +s1: Span.Span(nu, nu), +s2: Span.Span(nu, nu)) -> Bool:
  Span.same_pair_counts_bool(nu, nu, Span.inverse(nu, nu, s1), s2)

# [proof->req~predicate-inverse~1]
def inverse_symm(+nu: Nat, +s1: Span.Span(nu, nu), +s2: Span.Span(nu, nu)) ->
    {inverse_bool(nu, s1, s2) == inverse_bool(nu, s2, s1) : Bool}:
  Span.same_pair_counts_inverse(nu, nu, s1, s2)

# [impl->req~predicate-commutation~1]
def commutation_bool(+nu: Nat, +s1: Span.Span(nu, nu), +s2: Span.Span(nu, nu),
    +s3: Span.Span(nu, nu)) -> Bool:
  Span.same_pair_counts_bool(nu, nu, Span.comp(nu, nu, nu, s1, s2), s3)

def same_pair_counts_row_refl(+na: Nat, +nb: Nat, +sp: Span.Span(na, nb),
    +a: FinLib.At(na), +mb: Nat, +bs: FinLib.Vec(FinLib.At(nb), mb)) ->
    {Span.same_pair_counts_row(na, nb, sp, sp, a, mb, bs) == True{} : Bool}:
  match mb:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Logic.and_join(
            NatLib.nat_eq(Span.pair_count(na, nb, sp, a, b), Span.pair_count(na, nb, sp, a, b)),
            Span.same_pair_counts_row(na, nb, sp, sp, a, p, tl),
            NatLib.nat_eq_refl(Span.pair_count(na, nb, sp, a, b)),
            same_pair_counts_row_refl(na, nb, sp, a, p, tl))

def same_pair_counts_over_refl(+na: Nat, +nb: Nat, +sp: Span.Span(na, nb),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma)) ->
    {Span.same_pair_counts_over(na, nb, sp, sp, ma, as) == True{} : Bool}:
  match ma:
    case 0n: {==}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Logic.and_join(
            Span.same_pair_counts_row(na, nb, sp, sp, a, nb, FinLib.indices(nb)),
            Span.same_pair_counts_over(na, nb, sp, sp, p, tl),
            same_pair_counts_row_refl(na, nb, sp, a, nb, FinLib.indices(nb)),
            same_pair_counts_over_refl(na, nb, sp, p, tl))

# [proof->req~predicate-commutation~1]
def commutation_refl_comp(+nu: Nat, +s1: Span.Span(nu, nu), +s2: Span.Span(nu, nu)) ->
    {commutation_bool(nu, s1, s2, Span.comp(nu, nu, nu, s1, s2)) == True{} : Bool}:
  same_pair_counts_over_refl(nu, nu, Span.comp(nu, nu, nu, s1, s2), nu, FinLib.indices(nu))

# Cover and Q8 Disjointness.
def some_leg_hits(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +b: FinLib.At(nu)) -> Bool:
  match k:
    case 0n: False{}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Bool.or(NatLib.is_le(1n, Span.in_count(nu, nu, sp, b)),
            some_leg_hits(nu, p, tl, b))

def cover_over(+nu: Nat, +k: Nat, +tgt_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b), some_leg_hits(nu, k, legs, b)),
            cover_over(nu, k, tgt_ext, legs, p, tl))

# [impl->req~predicate-cover~1]
def cover_bool(+nu: Nat, +k: Nat, +tgt_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  cover_over(nu, k, tgt_ext, legs, nu, FinLib.indices(nu))

def is_empty_ext_over(+nu: Nat, +ext: FinLib.Vec(Bool, nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(Bool.not(FinLib.get(Bool, nu, ext, b)), is_empty_ext_over(nu, ext, p, tl))

def is_empty_ext_bool(+nu: Nat, +ext: FinLib.Vec(Bool, nu)) -> Bool:
  is_empty_ext_over(nu, ext, nu, FinLib.indices(nu))

def imp_false_eq_not(+b: Bool) -> {Logic.imp_bool(b, False{}) == Bool.not(b) : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def cover_zero_over(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) ->
    {cover_over(nu, 0n, tgt_ext, FinLib.VNil{}, m, bs) == is_empty_ext_over(nu, tgt_ext, m, bs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          %imp_false_eq_not(FinLib.get(Bool, nu, tgt_ext, b)) :
            {Bool.and(Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b), False{}),
               cover_over(nu, 0n, tgt_ext, FinLib.VNil{}, p, tl)) ==
             Bool.and(_, is_empty_ext_over(nu, tgt_ext, p, tl)) : Bool}
          %cover_zero_over(nu, tgt_ext, p, tl) :
            {Bool.and(Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b), False{}),
               cover_over(nu, 0n, tgt_ext, FinLib.VNil{}, p, tl)) ==
             Bool.and(Logic.imp_bool(FinLib.get(Bool, nu, tgt_ext, b), False{}), _) : Bool}
          {==}

# [proof->req~predicate-cover~1]
def cover_zero_iff_empty(+nu: Nat, +tgt_ext: FinLib.Vec(Bool, nu)) ->
    {cover_bool(nu, 0n, tgt_ext, FinLib.VNil{}) == is_empty_ext_bool(nu, tgt_ext) : Bool}:
  cover_zero_over(nu, tgt_ext, nu, FinLib.indices(nu))

# Accepted Q8 common-target disjointness: at most one distinct leg hits each b.
def legs_hitting_count(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +b: FinLib.At(nu)) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Span.count_step(NatLib.is_le(1n, Span.in_count(nu, nu, sp, b)),
            legs_hitting_count(nu, p, tl, b))

def disjoint_over(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(NatLib.is_le(legs_hitting_count(nu, k, legs, b), 1n),
            disjoint_over(nu, k, legs, p, tl))

# [impl->req~predicate-disjointness~1]
def disjoint_bool(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  disjoint_over(nu, k, legs, nu, FinLib.indices(nu))

def disjoint_zero_over(+nu: Nat, +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) ->
    {disjoint_over(nu, 0n, FinLib.VNil{}, m, bs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{_, tl}: disjoint_zero_over(nu, p, tl)

# [proof->req~predicate-disjointness~1]
def disjoint_zero(+nu: Nat) -> {disjoint_bool(nu, 0n, FinLib.VNil{}) == True{} : Bool}:
  disjoint_zero_over(nu, nu, FinLib.indices(nu))

def count_step_zero_le_one(+b: Bool) -> {NatLib.is_le(Span.count_step(b, 0n), 1n) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def disjoint_one_over(+nu: Nat, +sp: Span.Span(nu, nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) ->
    {disjoint_over(nu, 1n, FinLib.Cell{sp, FinLib.VNil{}}, m, bs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Logic.and_join(
            NatLib.is_le(Span.count_step(NatLib.is_le(1n, Span.in_count(nu, nu, sp, b)), 0n), 1n),
            disjoint_over(nu, 1n, FinLib.Cell{sp, FinLib.VNil{}}, p, tl),
            count_step_zero_le_one(NatLib.is_le(1n, Span.in_count(nu, nu, sp, b))),
            disjoint_one_over(nu, sp, p, tl))

# [proof->req~predicate-disjointness~1]
def disjoint_one(+nu: Nat, +sp: Span.Span(nu, nu)) ->
    {disjoint_bool(nu, 1n, FinLib.Cell{sp, FinLib.VNil{}}) == True{} : Bool}:
  disjoint_one_over(nu, sp, nu, FinLib.indices(nu))

# ---------------------------------------------------------------------------
# Bag-sensitive Key, existential-support Key (for comparison/mutation),
# and Functional Key equivalence on total single-valued spans
# ---------------------------------------------------------------------------

def same_bag_over(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(
            NatLib.nat_eq(Span.pair_count(nu, nu, sp, a1, b), Span.pair_count(nu, nu, sp, a2, b)),
            same_bag_over(nu, sp, a1, a2, p, tl))

def same_bag_bool(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu)) -> Bool:
  same_bag_over(nu, sp, a1, a2, nu, FinLib.indices(nu))

def all_legs_same_bag(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +a1: FinLib.At(nu), +a2: FinLib.At(nu)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Bool.and(same_bag_bool(nu, sp, a1, a2), all_legs_same_bag(nu, p, tl, a1, a2))

def bag_key_row(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2)) -> Bool:
  match m2:
    case 0n: True{}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          Bool.and(
            Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
              Logic.imp_bool(all_legs_same_bag(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))),
            bag_key_row(nu, k, src_ext, legs, a1, p, tl))

def bag_key_over(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1)) -> Bool:
  match m1:
    case 0n: True{}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          Bool.and(
            bag_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)),
            bag_key_over(nu, k, src_ext, legs, p, tl))

# [impl->req~predicate-key~1]
def bag_key_bool(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  bag_key_over(nu, k, src_ext, legs, nu, FinLib.indices(nu))

def subsingleton_ext_row(+nu: Nat, +ext: FinLib.Vec(Bool, nu), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2)) -> Bool:
  match m2:
    case 0n: True{}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          Bool.and(
            Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, ext, a1), FinLib.get(Bool, nu, ext, a2)),
              FinLib.fin_eq(nu, a1, a2)),
            subsingleton_ext_row(nu, ext, a1, p, tl))

def subsingleton_ext_over(+nu: Nat, +ext: FinLib.Vec(Bool, nu),
    +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1)) -> Bool:
  match m1:
    case 0n: True{}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          Bool.and(
            subsingleton_ext_row(nu, ext, a1, nu, FinLib.indices(nu)),
            subsingleton_ext_over(nu, ext, p, tl))

def subsingleton_ext_bool(+nu: Nat, +ext: FinLib.Vec(Bool, nu)) -> Bool:
  subsingleton_ext_over(nu, ext, nu, FinLib.indices(nu))

def key_zero_row(+nu: Nat, +ext: FinLib.Vec(Bool, nu), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2)) ->
    {bag_key_row(nu, 0n, ext, FinLib.VNil{}, a1, m2, a2s) ==
     subsingleton_ext_row(nu, ext, a1, m2, a2s) : Bool}:
  match m2:
    case 0n: {==}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          Equal.cong(Bool, Bool,
            r => Bool.and(
                   Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, ext, a1), FinLib.get(Bool, nu, ext, a2)),
                     FinLib.fin_eq(nu, a1, a2)), r),
            bag_key_row(nu, 0n, ext, FinLib.VNil{}, a1, p, tl),
            subsingleton_ext_row(nu, ext, a1, p, tl),
            key_zero_row(nu, ext, a1, p, tl))

def key_zero_over(+nu: Nat, +ext: FinLib.Vec(Bool, nu),
    +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1)) ->
    {bag_key_over(nu, 0n, ext, FinLib.VNil{}, m1, a1s) ==
     subsingleton_ext_over(nu, ext, m1, a1s) : Bool}:
  match m1:
    case 0n: {==}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          %key_zero_row(nu, ext, a1, nu, FinLib.indices(nu)) :
            {Bool.and(bag_key_row(nu, 0n, ext, FinLib.VNil{}, a1, nu, FinLib.indices(nu)),
               bag_key_over(nu, 0n, ext, FinLib.VNil{}, p, tl)) ==
             Bool.and(_, subsingleton_ext_over(nu, ext, p, tl)) : Bool}
          %key_zero_over(nu, ext, p, tl) :
            {Bool.and(bag_key_row(nu, 0n, ext, FinLib.VNil{}, a1, nu, FinLib.indices(nu)),
               bag_key_over(nu, 0n, ext, FinLib.VNil{}, p, tl)) ==
             Bool.and(bag_key_row(nu, 0n, ext, FinLib.VNil{}, a1, nu, FinLib.indices(nu)), _) : Bool}
          {==}

# [proof->req~predicate-key~1]
def key_zero_iff_subsingleton(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu)) ->
    {bag_key_bool(nu, 0n, src_ext, FinLib.VNil{}) == subsingleton_ext_bool(nu, src_ext) : Bool}:
  key_zero_over(nu, src_ext, nu, FinLib.indices(nu))

# Buggy existential-support key (for comparison / single-site mutation witness).
def same_support_over(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          Bool.and(
            Logic.bool_eq(Span.red_bool(nu, nu, sp, a1, b), Span.red_bool(nu, nu, sp, a2, b)),
            same_support_over(nu, sp, a1, a2, p, tl))

def all_legs_same_support(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +a1: FinLib.At(nu), +a2: FinLib.At(nu)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Bool.and(same_support_over(nu, sp, a1, a2, nu, FinLib.indices(nu)),
            all_legs_same_support(nu, p, tl, a1, a2))

def support_key_row(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2)) -> Bool:
  match m2:
    case 0n: True{}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          Bool.and(
            Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
              Logic.imp_bool(all_legs_same_support(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))),
            support_key_row(nu, k, src_ext, legs, a1, p, tl))

def support_key_over(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1)) -> Bool:
  match m1:
    case 0n: True{}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          Bool.and(
            support_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)),
            support_key_over(nu, k, src_ext, legs, p, tl))

def support_key_bool(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  support_key_over(nu, k, src_ext, legs, nu, FinLib.indices(nu))

# Functional key specialization (DPGraph/Predicates/FunctionalKey.lean).
def target_value_step(-nu: Nat, +matched: Bool, +t: FinLib.At(nu),
    +rest: Maybe<&2, FinLib.At(nu)>) -> Maybe<&2, FinLib.At(nu)>:
  match matched:
    case True{}: Some{t}
    case False{}: rest

# [impl->req~predicate-key-functional~1]
def target_value(+nu: Nat, +sp: Span.Span(nu, nu), +a: FinLib.At(nu)) -> Maybe<&2, FinLib.At(nu)>:
  match sp:
    case Nil{}: None{}
    case Span.Link{s, t} <> rest:
      target_value_step(nu, FinLib.fin_eq(nu, s, a), t, target_value(nu, rest, a))

def maybe_fin_eq(+nu: Nat, +x: Maybe<&2, FinLib.At(nu)>, +y: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match x y:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{a} Some{b}: FinLib.fin_eq(nu, a, b)

def all_legs_same_target(+nu: Nat, +k: Nat, +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +a1: FinLib.At(nu), +a2: FinLib.At(nu)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Bool.and(
            maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)),
            all_legs_same_target(nu, p, tl, a1, a2))

def func_key_row(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2)) -> Bool:
  match m2:
    case 0n: True{}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          Bool.and(
            Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
              Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))),
            func_key_row(nu, k, src_ext, legs, a1, p, tl))

def func_key_over(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1)) -> Bool:
  match m1:
    case 0n: True{}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          Bool.and(
            func_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)),
            func_key_over(nu, k, src_ext, legs, p, tl))

# [impl->req~predicate-key-functional~1]
def func_key_bool(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  func_key_over(nu, k, src_ext, legs, nu, FinLib.indices(nu))

def all_legs_total_single(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          Bool.and(
            Bool.and(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp)),
            all_legs_total_single(nu, p, src_ext, tl))

# Proof of functional_key_iff_bag_key on total single-valued spans.
def le_zero_eq_zero(+n: Nat, h: NatLib.Le(n, 0n)) -> {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Logic.false_eq_true_absurd(h, {1n+p == 0n : Nat})

def rw_le_zero(+a: Nat, +b: Nat, e: {a == 0n : Nat}, h: NatLib.Le(b, a)) -> NatLib.Le(b, 0n):
  %e : NatLib.Le(b, _)
  h

def pair_count_zero_of_out_zero(+nu: Nat, +sp: Span.Span(nu, nu),
    +a: FinLib.At(nu), +b: FinLib.At(nu),
    h: {Span.out_count(nu, nu, sp, a) == 0n : Nat}) ->
    {Span.pair_count(nu, nu, sp, a, b) == 0n : Nat}:
  le_zero_eq_zero(Span.pair_count(nu, nu, sp, a, b),
    rw_le_zero(Span.out_count(nu, nu, sp, a), Span.pair_count(nu, nu, sp, a, b), h,
      Span.pair_count_le_out_count(nu, nu, sp, a, b)))

def indicator_of_fin_eq(+nu: Nat, +t: FinLib.At(nu), +b: FinLib.At(nu)) -> Nat:
  Span.count_step(FinLib.fin_eq(nu, t, b), 0n)

type OutOneSpec<-nu: Nat, -sp: Span.Span(nu, nu), -a: FinLib.At(nu)> is Data:
  OutOneSpec{
    +val: FinLib.At(nu),
    +tv_eq: {target_value(nu, sp, a) == Some{val} : Maybe<&2, FinLib.At(nu)>}
  }

def maybe_indicator(+nu: Nat, +mv: Maybe<&2, FinLib.At(nu)>, +b: FinLib.At(nu)) -> Nat:
  match mv:
    case None{}: 0n
    case Some{v}: indicator_of_fin_eq(nu, v, b)

def out_one_pair_count_step(+nu: Nat, +s: FinLib.At(nu), +t: FinLib.At(nu), +rest: Span.Span(nu, nu),
    +a: FinLib.At(nu), +b: FinLib.At(nu),
    +hit: Bool, +hone: {Span.count_step(hit, Span.out_count(nu, nu, rest, a)) == 1n : Nat},
    ih: {Span.out_count(nu, nu, rest, a) == 1n : Nat} ->
        {Span.pair_count(nu, nu, rest, a, b) == maybe_indicator(nu, target_value(nu, rest, a), b) : Nat}) ->
    {Span.count_step(Bool.and(hit, FinLib.fin_eq(nu, t, b)), Span.pair_count(nu, nu, rest, a, b)) ==
     maybe_indicator(nu, target_value_step(nu, hit, t, target_value(nu, rest, a)), b) : Nat}:
  match hit:
    case False{}: ih(hone)
    case True{}:
      +hzero: {Span.out_count(nu, nu, rest, a) == 0n : Nat} =
        NatLib.nat_succ_inj(Span.out_count(nu, nu, rest, a), 0n, hone)
      %Equal.sym(Nat, Span.pair_count(nu, nu, rest, a, b), 0n,
         pair_count_zero_of_out_zero(nu, rest, a, b, hzero)) :
        {Span.count_step(FinLib.fin_eq(nu, t, b), _) ==
         Span.count_step(FinLib.fin_eq(nu, t, b), 0n) : Nat}
      {==}

def out_one_pair_count(+nu: Nat, +sp: Span.Span(nu, nu), +a: FinLib.At(nu), +b: FinLib.At(nu),
    +hone: {Span.out_count(nu, nu, sp, a) == 1n : Nat}) ->
    {Span.pair_count(nu, nu, sp, a, b) == maybe_indicator(nu, target_value(nu, sp, a), b) : Nat}:
  match sp:
    case Nil{}:
      NatLib.nat_zero_succ_absurd(0n, hone,
        {0n == maybe_indicator(nu, None{}, b) : Nat})
    case Span.Link{s, t} <> rest:
      out_one_pair_count_step(nu, s, t, rest, a, b, FinLib.fin_eq(nu, s, a), hone,
        hr => out_one_pair_count(nu, rest, a, b, hr))

def lift_out_one_false(+nu: Nat, +s: FinLib.At(nu), +t: FinLib.At(nu), +rest: Span.Span(nu, nu),
    +a: FinLib.At(nu), +hhit: {FinLib.fin_eq(nu, s, a) == False{} : Bool},
    spec: OutOneSpec<nu, rest, a>) -> OutOneSpec<nu, Span.Link{s, t} <> rest, a>:
  match spec:
    case OutOneSpec{v, ev}:
      OutOneSpec{v,
        Equal.trans(Maybe<&2, FinLib.At(nu)>,
          target_value_step(nu, FinLib.fin_eq(nu, s, a), t, target_value(nu, rest, a)),
          target_value(nu, rest, a), Some{v},
          Equal.cong(Bool, Maybe<&2, FinLib.At(nu)>,
            b => target_value_step(nu, b, t, target_value(nu, rest, a)),
            FinLib.fin_eq(nu, s, a), False{}, hhit), ev)}

def target_value_of_out_one_step(+nu: Nat, +s: FinLib.At(nu), +t: FinLib.At(nu), +rest: Span.Span(nu, nu),
    +a: FinLib.At(nu), +hit: Bool, +hhit: {FinLib.fin_eq(nu, s, a) == hit : Bool},
    +hone: {Span.count_step(hit, Span.out_count(nu, nu, rest, a)) == 1n : Nat},
    ih: {Span.out_count(nu, nu, rest, a) == 1n : Nat} -> OutOneSpec<nu, rest, a>) ->
    OutOneSpec<nu, Span.Link{s, t} <> rest, a>:
  match hit:
    case True{}:
      OutOneSpec{t,
        Equal.cong(Bool, Maybe<&2, FinLib.At(nu)>,
          b => target_value_step(nu, b, t, target_value(nu, rest, a)),
          FinLib.fin_eq(nu, s, a), True{}, hhit)}
    case False{}:
      lift_out_one_false(nu, s, t, rest, a, hhit, ih(hone))

def target_value_of_out_one(+nu: Nat, +sp: Span.Span(nu, nu), +a: FinLib.At(nu),
    +hone: {Span.out_count(nu, nu, sp, a) == 1n : Nat}) -> OutOneSpec<nu, sp, a>:
  match sp:
    case Nil{}:
      NatLib.nat_zero_succ_absurd(0n, hone, OutOneSpec<nu, Nil{}, a>)
    case Span.Link{s, t} <> rest:
      target_value_of_out_one_step(nu, s, t, rest, a, FinLib.fin_eq(nu, s, a), {==}, hone,
        hr => target_value_of_out_one(nu, rest, a, hr))

def rw_pair_eq_b(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +b1: FinLib.At(nu), +b2: FinLib.At(nu), e: {b1 == b2 : FinLib.At(nu)},
    h: {Span.pair_count(nu, nu, sp, a1, b2) == Span.pair_count(nu, nu, sp, a2, b2) : Nat}) ->
    {Span.pair_count(nu, nu, sp, a1, b1) == Span.pair_count(nu, nu, sp, a2, b1) : Nat}:
  %Equal.sym(FinLib.At(nu), b1, b2, e) :
    {Span.pair_count(nu, nu, sp, a1, _) == Span.pair_count(nu, nu, sp, a2, _) : Nat}
  h

def same_bag_over_at(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m), +b: FinLib.At(nu),
    hb: {Span.vec_mem_fin(nu, m, b, bs) == True{} : Bool},
    +h: {same_bag_over(nu, sp, a1, a2, m, bs) == True{} : Bool}) ->
    {Span.pair_count(nu, nu, sp, a1, b) == Span.pair_count(nu, nu, sp, a2, b) : Nat}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hb,
        {Span.pair_count(nu, nu, sp, a1, b) == Span.pair_count(nu, nu, sp, a2, b) : Nat})
    case 1n+p:
      match bs:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, b, hd), Span.vec_mem_fin(nu, p, b, tl),
            {Span.pair_count(nu, nu, sp, a1, b) == Span.pair_count(nu, nu, sp, a2, b) : Nat},
            hb,
            eq_b =>
              rw_pair_eq_b(nu, sp, a1, a2, b, hd, FinLib.fin_eq_sound(nu, b, hd, eq_b),
                NatLib.nat_eq_sound(Span.pair_count(nu, nu, sp, a1, hd), Span.pair_count(nu, nu, sp, a2, hd),
                  Logic.and_left(
                    NatLib.nat_eq(Span.pair_count(nu, nu, sp, a1, hd), Span.pair_count(nu, nu, sp, a2, hd)),
                    same_bag_over(nu, sp, a1, a2, p, tl), h))),
            in_tl => same_bag_over_at(nu, sp, a1, a2, p, tl, b, in_tl,
                       Logic.and_right(
                         NatLib.nat_eq(Span.pair_count(nu, nu, sp, a1, hd), Span.pair_count(nu, nu, sp, a2, hd)),
                         same_bag_over(nu, sp, a1, a2, p, tl), h)))

def same_bag_over_of_target_eq(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +h1: {Span.out_count(nu, nu, sp, a1) == 1n : Nat},
    +h2: {Span.out_count(nu, nu, sp, a2) == 1n : Nat},
    +htv: {target_value(nu, sp, a1) == target_value(nu, sp, a2) : Maybe<&2, FinLib.At(nu)>},
    +m: Nat, +bs: FinLib.Vec(FinLib.At(nu), m)) ->
    {same_bag_over(nu, sp, a1, a2, m, bs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match bs:
        case FinLib.Cell{b, tl}:
          +eq_cnt: {Span.pair_count(nu, nu, sp, a1, b) == Span.pair_count(nu, nu, sp, a2, b) : Nat} =
            Equal.trans(Nat,
              Span.pair_count(nu, nu, sp, a1, b),
              maybe_indicator(nu, target_value(nu, sp, a1), b),
              Span.pair_count(nu, nu, sp, a2, b),
              out_one_pair_count(nu, sp, a1, b, h1),
              Equal.trans(Nat,
                maybe_indicator(nu, target_value(nu, sp, a1), b),
                maybe_indicator(nu, target_value(nu, sp, a2), b),
                Span.pair_count(nu, nu, sp, a2, b),
                Equal.cong(Maybe<&2, FinLib.At(nu)>, Nat, mv => maybe_indicator(nu, mv, b),
                  target_value(nu, sp, a1), target_value(nu, sp, a2), htv),
                Equal.sym(Nat,
                  Span.pair_count(nu, nu, sp, a2, b),
                  maybe_indicator(nu, target_value(nu, sp, a2), b),
                  out_one_pair_count(nu, sp, a2, b, h2))))
          Logic.and_join(
            NatLib.nat_eq(Span.pair_count(nu, nu, sp, a1, b), Span.pair_count(nu, nu, sp, a2, b)),
            same_bag_over(nu, sp, a1, a2, p, tl),
            NatLib.nat_eq_complete(Span.pair_count(nu, nu, sp, a1, b), Span.pair_count(nu, nu, sp, a2, b), eq_cnt),
            same_bag_over_of_target_eq(nu, sp, a1, a2, h1, h2, htv, p, tl))

def maybe_fin_eq_sound(+nu: Nat, +x: Maybe<&2, FinLib.At(nu)>, +y: Maybe<&2, FinLib.At(nu)>,
    h: {maybe_fin_eq(nu, x, y) == True{} : Bool}) -> {x == y : Maybe<&2, FinLib.At(nu)>}:
  match x y:
    case None{} None{}: {==}
    case None{} Some{b}: Logic.false_eq_true_absurd(h, {None{} == Some{b} : Maybe<&2, FinLib.At(nu)>})
    case Some{a} None{}: Logic.false_eq_true_absurd(h, {Some{a} == None{} : Maybe<&2, FinLib.At(nu)>})
    case Some{a} Some{b}:
      Equal.cong(FinLib.At(nu), Maybe<&2, FinLib.At(nu)>, v => Some{v}, a, b, FinLib.fin_eq_sound(nu, a, b, h))

def count_step_eq_one_to_true(+b: Bool, h: {Span.count_step(b, 0n) == 1n : Nat}) -> {b == True{} : Bool}:
  match b:
    case False{}: NatLib.nat_zero_succ_absurd(0n, h, {False{} == True{} : Bool})
    case True{}: {==}

def same_bag_to_same_target_vals(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +h1: {Span.out_count(nu, nu, sp, a1) == 1n : Nat},
    +h2: {Span.out_count(nu, nu, sp, a2) == 1n : Nat},
    +v1: FinLib.At(nu), +ev1: {target_value(nu, sp, a1) == Some{v1} : Maybe<&2, FinLib.At(nu)>},
    +v2: FinLib.At(nu), +ev2: {target_value(nu, sp, a2) == Some{v2} : Maybe<&2, FinLib.At(nu)>},
    +hbag: {same_bag_bool(nu, sp, a1, a2) == True{} : Bool}) ->
    {maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)) == True{} : Bool}:
  +c1: {Span.pair_count(nu, nu, sp, a1, v1) == 1n : Nat} =
    Equal.trans(Nat,
      Span.pair_count(nu, nu, sp, a1, v1),
      maybe_indicator(nu, target_value(nu, sp, a1), v1), 1n,
      out_one_pair_count(nu, sp, a1, v1, h1),
      Equal.trans(Nat,
        maybe_indicator(nu, target_value(nu, sp, a1), v1),
        Span.count_step(FinLib.fin_eq(nu, v1, v1), 0n), 1n,
        Equal.cong(Maybe<&2, FinLib.At(nu)>, Nat, mv => maybe_indicator(nu, mv, v1),
          target_value(nu, sp, a1), Some{v1}, ev1),
        Equal.cong(Bool, Nat, b => Span.count_step(b, 0n),
          FinLib.fin_eq(nu, v1, v1), True{}, FinLib.fin_eq_refl(nu, v1))))
  +c2: {Span.pair_count(nu, nu, sp, a2, v1) == Span.count_step(FinLib.fin_eq(nu, v2, v1), 0n) : Nat} =
    Equal.trans(Nat,
      Span.pair_count(nu, nu, sp, a2, v1),
      maybe_indicator(nu, target_value(nu, sp, a2), v1),
      Span.count_step(FinLib.fin_eq(nu, v2, v1), 0n),
      out_one_pair_count(nu, sp, a2, v1, h2),
      Equal.cong(Maybe<&2, FinLib.At(nu)>, Nat, mv => maybe_indicator(nu, mv, v1),
        target_value(nu, sp, a2), Some{v2}, ev2))
  +eq_v12: {Span.count_step(FinLib.fin_eq(nu, v2, v1), 0n) == 1n : Nat} =
    Equal.trans(Nat,
      Span.count_step(FinLib.fin_eq(nu, v2, v1), 0n),
      Span.pair_count(nu, nu, sp, a2, v1), 1n,
      Equal.sym(Nat, Span.pair_count(nu, nu, sp, a2, v1),
        Span.count_step(FinLib.fin_eq(nu, v2, v1), 0n), c2),
      Equal.trans(Nat,
        Span.pair_count(nu, nu, sp, a2, v1), Span.pair_count(nu, nu, sp, a1, v1), 1n,
        Equal.sym(Nat, Span.pair_count(nu, nu, sp, a1, v1), Span.pair_count(nu, nu, sp, a2, v1),
          same_bag_over_at(nu, sp, a1, a2, nu, FinLib.indices(nu), v1, Span.vec_mem_indices(nu, v1), hbag)),
        c1))
  +feq: {FinLib.fin_eq(nu, v1, v2) == True{} : Bool} =
    Equal.trans(Bool, FinLib.fin_eq(nu, v1, v2), FinLib.fin_eq(nu, v2, v1), True{},
      Span.fin_eq_symm(nu, v1, v2), count_step_eq_one_to_true(FinLib.fin_eq(nu, v2, v1), eq_v12))
  %Equal.sym(Maybe<&2, FinLib.At(nu)>, target_value(nu, sp, a1), Some{v1}, ev1) :
    {maybe_fin_eq(nu, _, target_value(nu, sp, a2)) == True{} : Bool}
  %Equal.sym(Maybe<&2, FinLib.At(nu)>, target_value(nu, sp, a2), Some{v2}, ev2) :
    {maybe_fin_eq(nu, Some{v1}, _) == True{} : Bool}
  feq

def same_bag_to_same_target_specs(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +h1: {Span.out_count(nu, nu, sp, a1) == 1n : Nat},
    +h2: {Span.out_count(nu, nu, sp, a2) == 1n : Nat},
    +hbag: {same_bag_bool(nu, sp, a1, a2) == True{} : Bool},
    s1: OutOneSpec<nu, sp, a1>, s2: OutOneSpec<nu, sp, a2>) ->
    {maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)) == True{} : Bool}:
  match s1 s2:
    case OutOneSpec{v1, ev1} OutOneSpec{v2, ev2}:
      same_bag_to_same_target_vals(nu, sp, a1, a2, h1, h2, v1, ev1, v2, ev2, hbag)

def same_bag_to_same_target(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +h1: {Span.out_count(nu, nu, sp, a1) == 1n : Nat},
    +h2: {Span.out_count(nu, nu, sp, a2) == 1n : Nat},
    +hbag: {same_bag_bool(nu, sp, a1, a2) == True{} : Bool}) ->
    {maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)) == True{} : Bool}:
  same_bag_to_same_target_specs(nu, sp, a1, a2, h1, h2, hbag,
    target_value_of_out_one(nu, sp, a1, h1), target_value_of_out_one(nu, sp, a2, h2))

def same_target_eq_same_bag(+nu: Nat, +sp: Span.Span(nu, nu), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +h1: {Span.out_count(nu, nu, sp, a1) == 1n : Nat},
    +h2: {Span.out_count(nu, nu, sp, a2) == 1n : Nat}) ->
    {maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)) ==
     same_bag_bool(nu, sp, a1, a2) : Bool}:
  Span.bool_eq_of_iff(
    maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)),
    same_bag_bool(nu, sp, a1, a2),
    ht => same_bag_over_of_target_eq(nu, sp, a1, a2, h1, h2,
            maybe_fin_eq_sound(nu, target_value(nu, sp, a1), target_value(nu, sp, a2), ht),
            nu, FinLib.indices(nu)),
    hb => same_bag_to_same_target(nu, sp, a1, a2, h1, h2, hb))

def total_over_at(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m), +a: FinLib.At(nu),
    ha: {Span.vec_mem_fin(nu, m, a, as) == True{} : Bool},
    +ht: {total_over(nu, src_ext, sp, m, as) == True{} : Bool},
    +hin: {FinLib.get(Bool, nu, src_ext, a) == True{} : Bool}) ->
    NatLib.Le(1n, Span.out_count(nu, nu, sp, a)):
  match m:
    case 0n: Logic.false_eq_true_absurd(ha, NatLib.Le(1n, Span.out_count(nu, nu, sp, a)))
    case 1n+p:
      match as:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, a, hd), Span.vec_mem_fin(nu, p, a, tl),
            NatLib.Le(1n, Span.out_count(nu, nu, sp, a)), ha,
            eq_a =>
              +e: {a == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, a, hd, eq_a)
              +hhead: {Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(1n, Span.out_count(nu, nu, sp, hd))) == True{} : Bool} =
                Logic.and_left(
                  Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(1n, Span.out_count(nu, nu, sp, hd))),
                  total_over(nu, src_ext, sp, p, tl), ht)
              +hin_hd: {FinLib.get(Bool, nu, src_ext, hd) == True{} : Bool} =
                Equal.trans(Bool, FinLib.get(Bool, nu, src_ext, hd), FinLib.get(Bool, nu, src_ext, a), True{},
                  Equal.cong(FinLib.At(nu), Bool, x => FinLib.get(Bool, nu, src_ext, x), hd, a,
                    Equal.sym(FinLib.At(nu), a, hd, e)), hin)
              Equal.trans(Bool, NatLib.is_le(1n, Span.out_count(nu, nu, sp, a)),
                NatLib.is_le(1n, Span.out_count(nu, nu, sp, hd)), True{},
                Equal.cong(FinLib.At(nu), Bool, x => NatLib.is_le(1n, Span.out_count(nu, nu, sp, x)), a, hd, e),
                Logic.imp_sound(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(1n, Span.out_count(nu, nu, sp, hd)),
                  hhead, hin_hd)),
            in_tl => total_over_at(nu, src_ext, sp, p, tl, a, in_tl,
                       Logic.and_right(
                         Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(1n, Span.out_count(nu, nu, sp, hd))),
                         total_over(nu, src_ext, sp, p, tl), ht), hin))

def single_over_at(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +m: Nat, +as: FinLib.Vec(FinLib.At(nu), m), +a: FinLib.At(nu),
    ha: {Span.vec_mem_fin(nu, m, a, as) == True{} : Bool},
    +hs: {single_valued_over(nu, src_ext, sp, m, as) == True{} : Bool},
    +hin: {FinLib.get(Bool, nu, src_ext, a) == True{} : Bool}) ->
    NatLib.Le(Span.out_count(nu, nu, sp, a), 1n):
  match m:
    case 0n: Logic.false_eq_true_absurd(ha, NatLib.Le(Span.out_count(nu, nu, sp, a), 1n))
    case 1n+p:
      match as:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, a, hd), Span.vec_mem_fin(nu, p, a, tl),
            NatLib.Le(Span.out_count(nu, nu, sp, a), 1n), ha,
            eq_a =>
              +e: {a == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, a, hd, eq_a)
              +hhead: {Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(Span.out_count(nu, nu, sp, hd), 1n)) == True{} : Bool} =
                Logic.and_left(
                  Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(Span.out_count(nu, nu, sp, hd), 1n)),
                  single_valued_over(nu, src_ext, sp, p, tl), hs)
              +hin_hd: {FinLib.get(Bool, nu, src_ext, hd) == True{} : Bool} =
                Equal.trans(Bool, FinLib.get(Bool, nu, src_ext, hd), FinLib.get(Bool, nu, src_ext, a), True{},
                  Equal.cong(FinLib.At(nu), Bool, x => FinLib.get(Bool, nu, src_ext, x), hd, a,
                    Equal.sym(FinLib.At(nu), a, hd, e)), hin)
              Equal.trans(Bool, NatLib.is_le(Span.out_count(nu, nu, sp, a), 1n),
                NatLib.is_le(Span.out_count(nu, nu, sp, hd), 1n), True{},
                Equal.cong(FinLib.At(nu), Bool, x => NatLib.is_le(Span.out_count(nu, nu, sp, x), 1n), a, hd, e),
                Logic.imp_sound(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(Span.out_count(nu, nu, sp, hd), 1n),
                  hhead, hin_hd)),
            in_tl => single_over_at(nu, src_ext, sp, p, tl, a, in_tl,
                       Logic.and_right(
                         Logic.imp_bool(FinLib.get(Bool, nu, src_ext, hd), NatLib.is_le(Span.out_count(nu, nu, sp, hd), 1n)),
                         single_valued_over(nu, src_ext, sp, p, tl), hs), hin))

def out_count_eq_one_of_ts(+nu: Nat, +src_ext: FinLib.Vec(Bool, nu), +sp: Span.Span(nu, nu),
    +a: FinLib.At(nu),
    +ht: {total_bool(nu, src_ext, sp) == True{} : Bool},
    +hs: {single_valued_bool(nu, src_ext, sp) == True{} : Bool},
    +hin: {FinLib.get(Bool, nu, src_ext, a) == True{} : Bool}) ->
    {Span.out_count(nu, nu, sp, a) == 1n : Nat}:
  NatLib.le_antisym(Span.out_count(nu, nu, sp, a), 1n,
    single_over_at(nu, src_ext, sp, nu, FinLib.indices(nu), a, Span.vec_mem_indices(nu, a), hs, hin),
    total_over_at(nu, src_ext, sp, nu, FinLib.indices(nu), a, Span.vec_mem_indices(nu, a), ht, hin))

def all_legs_target_eq_bag(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +a1: FinLib.At(nu), +a2: FinLib.At(nu),
    +hts: {all_legs_total_single(nu, k, src_ext, legs) == True{} : Bool},
    +hin1: {FinLib.get(Bool, nu, src_ext, a1) == True{} : Bool},
    +hin2: {FinLib.get(Bool, nu, src_ext, a2) == True{} : Bool}) ->
    {all_legs_same_target(nu, k, legs, a1, a2) == all_legs_same_bag(nu, k, legs, a1, a2) : Bool}:
  match k:
    case 0n: {==}
    case 1n+p:
      match legs:
        case FinLib.Cell{sp, tl}:
          +hhead: {Bool.and(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp)) == True{} : Bool} =
            Logic.and_left(
              Bool.and(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp)),
              all_legs_total_single(nu, p, src_ext, tl), hts)
          +ht: {total_bool(nu, src_ext, sp) == True{} : Bool} =
            Logic.and_left(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp), hhead)
          +hs: {single_valued_bool(nu, src_ext, sp) == True{} : Bool} =
            Logic.and_right(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp), hhead)
          +htl: {all_legs_total_single(nu, p, src_ext, tl) == True{} : Bool} =
            Logic.and_right(
              Bool.and(total_bool(nu, src_ext, sp), single_valued_bool(nu, src_ext, sp)),
              all_legs_total_single(nu, p, src_ext, tl), hts)
          %same_target_eq_same_bag(nu, sp, a1, a2,
             out_count_eq_one_of_ts(nu, src_ext, sp, a1, ht, hs, hin1),
             out_count_eq_one_of_ts(nu, src_ext, sp, a2, ht, hs, hin2)) :
            {Bool.and(maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)),
               all_legs_same_target(nu, p, tl, a1, a2)) ==
             Bool.and(_, all_legs_same_bag(nu, p, tl, a1, a2)) : Bool}
          %all_legs_target_eq_bag(nu, p, src_ext, tl, a1, a2, htl, hin1, hin2) :
            {Bool.and(maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)),
               all_legs_same_target(nu, p, tl, a1, a2)) ==
             Bool.and(maybe_fin_eq(nu, target_value(nu, sp, a1), target_value(nu, sp, a2)), _) : Bool}
          {==}

def imp_eq_of_cond(+c: Bool, +a: Bool, +b: Bool,
    h: {c == True{} : Bool} -> {a == b : Bool}) ->
    {Logic.imp_bool(c, a) == Logic.imp_bool(c, b) : Bool}:
  match c:
    case False{}: {==}
    case True{}: h({==})

def func_key_row_eq_bag(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +a1: FinLib.At(nu),
    +m2: Nat, +a2s: FinLib.Vec(FinLib.At(nu), m2),
    +hts: {all_legs_total_single(nu, k, src_ext, legs) == True{} : Bool}) ->
    {func_key_row(nu, k, src_ext, legs, a1, m2, a2s) ==
     bag_key_row(nu, k, src_ext, legs, a1, m2, a2s) : Bool}:
  match m2:
    case 0n: {==}
    case 1n+p:
      match a2s:
        case FinLib.Cell{a2, tl}:
          +he: {Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
                  Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))) ==
                Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
                  Logic.imp_bool(all_legs_same_bag(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))) : Bool} =
            imp_eq_of_cond(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
              Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2)),
              Logic.imp_bool(all_legs_same_bag(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2)),
              hc =>
                +hc: {Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)) == True{} : Bool} = hc
                Equal.cong(Bool, Bool, x => Logic.imp_bool(x, FinLib.fin_eq(nu, a1, a2)),
                  all_legs_same_target(nu, k, legs, a1, a2), all_legs_same_bag(nu, k, legs, a1, a2),
                  all_legs_target_eq_bag(nu, k, src_ext, legs, a1, a2, hts,
                    Logic.and_left(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2), hc),
                    Logic.and_right(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2), hc))))
          %he :
            {Bool.and(
               Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
                 Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))),
               func_key_row(nu, k, src_ext, legs, a1, p, tl)) ==
             Bool.and(_, bag_key_row(nu, k, src_ext, legs, a1, p, tl)) : Bool}
          %func_key_row_eq_bag(nu, k, src_ext, legs, a1, p, tl, hts) :
            {Bool.and(
               Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
                 Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))),
               func_key_row(nu, k, src_ext, legs, a1, p, tl)) ==
             Bool.and(
               Logic.imp_bool(Bool.and(FinLib.get(Bool, nu, src_ext, a1), FinLib.get(Bool, nu, src_ext, a2)),
                 Logic.imp_bool(all_legs_same_target(nu, k, legs, a1, a2), FinLib.fin_eq(nu, a1, a2))), _) : Bool}
          {==}

def func_key_over_eq_bag(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k), +m1: Nat, +a1s: FinLib.Vec(FinLib.At(nu), m1),
    +hts: {all_legs_total_single(nu, k, src_ext, legs) == True{} : Bool}) ->
    {func_key_over(nu, k, src_ext, legs, m1, a1s) ==
     bag_key_over(nu, k, src_ext, legs, m1, a1s) : Bool}:
  match m1:
    case 0n: {==}
    case 1n+p:
      match a1s:
        case FinLib.Cell{a1, tl}:
          %func_key_row_eq_bag(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu), hts) :
            {Bool.and(func_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)),
               func_key_over(nu, k, src_ext, legs, p, tl)) ==
             Bool.and(_, bag_key_over(nu, k, src_ext, legs, p, tl)) : Bool}
          %func_key_over_eq_bag(nu, k, src_ext, legs, p, tl, hts) :
            {Bool.and(func_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)),
               func_key_over(nu, k, src_ext, legs, p, tl)) ==
             Bool.and(func_key_row(nu, k, src_ext, legs, a1, nu, FinLib.indices(nu)), _) : Bool}
          {==}

# [proof->req~predicate-key-functional~1]
def functional_key_iff_bag_key(+nu: Nat, +k: Nat, +src_ext: FinLib.Vec(Bool, nu),
    +legs: FinLib.Vec(Span.Span(nu, nu), k),
    +hts: {all_legs_total_single(nu, k, src_ext, legs) == True{} : Bool}) ->
    {func_key_bool(nu, k, src_ext, legs) == bag_key_bool(nu, k, src_ext, legs) : Bool}:
  func_key_over_eq_bag(nu, k, src_ext, legs, nu, FinLib.indices(nu), hts)

# ---------------------------------------------------------------------------
# Concrete interpretation of Formula<PredSym, nv, ne> in SemModel<nu, nv, ne>
# ---------------------------------------------------------------------------

def eval_unary_body(+nu: Nat, +sym: PredSym,
    +v0_ext: FinLib.Vec(Bool, nu), +v1_ext: FinLib.Vec(Bool, nu),
    +sp: Span.Span(nu, nu)) -> Bool:
  match sym:
    case SetValued{}: set_valued_bool(nu, sp)
    case Total{}: total_bool(nu, v0_ext, sp)
    case SingleValued{}: single_valued_bool(nu, v0_ext, sp)
    case Inclusion{}: inclusion_bool(nu, v0_ext, v1_ext, sp)
    case TargetMult{r}: target_mult_bool(nu, v0_ext, r, sp)
    case SourceMult{r}: source_mult_bool(nu, v1_ext, r, sp)
    case Inverse{}: False{}
    case Commutation{}: False{}
    case KeyPred{_}: False{}
    case Cover{_}: False{}
    case Disjoint{_}: False{}

def eval_unary(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: SemModel<nu, nv, ne>, +sym: PredSym, +anv: Nat, +ane: Nat,
    +b: Graph.GraphMap<anv, ane, nv, ne>) -> Bool:
  match anv:
    case 0n: False{}
    case 1n+v1:
      match v1:
        case 0n: False{}
        case 1n+v2:
          match v2:
            case 0n:
              match ane:
                case 0n: False{}
                case 1n+e1:
                  match e1:
                    case 0n:
                      match b:
                        case Graph.GraphMap{FinLib.Cell{x0, FinLib.Cell{x1, FinLib.VNil{}}}, FinLib.Cell{e0, FinLib.VNil{}}}:
                          eval_unary_body(nu, sym,
                            extent_at(nu, nv, ne, m, x0),
                            extent_at(nu, nv, ne, m, x1),
                            span_at(nu, nv, ne, m, e0))
                    case 1n+_: False{}
            case 1n+_: False{}

def eval_inverse_bound(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: SemModel<nu, nv, ne>, +anv: Nat, +ane: Nat,
    +b: Graph.GraphMap<anv, ane, nv, ne>) -> Bool:
  match anv:
    case 0n: False{}
    case 1n+v1:
      match v1:
        case 0n: False{}
        case 1n+v2:
          match v2:
            case 0n:
              match ane:
                case 0n: False{}
                case 1n+e1:
                  match e1:
                    case 0n: False{}
                    case 1n+e2:
                      match e2:
                        case 0n:
                          match b:
                            case Graph.GraphMap{_, FinLib.Cell{e0, FinLib.Cell{ee1, FinLib.VNil{}}}}:
                              inverse_bool(nu, span_at(nu, nv, ne, m, e0), span_at(nu, nv, ne, m, ee1))
                        case 1n+_: False{}
            case 1n+_: False{}

def eval_comm_bound(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: SemModel<nu, nv, ne>, +anv: Nat, +ane: Nat,
    +b: Graph.GraphMap<anv, ane, nv, ne>) -> Bool:
  match anv:
    case 0n: False{}
    case 1n+v1:
      match v1:
        case 0n: False{}
        case 1n+v2:
          match v2:
            case 0n: False{}
            case 1n+v3:
              match v3:
                case 0n:
                  match ane:
                    case 0n: False{}
                    case 1n+e1:
                      match e1:
                        case 0n: False{}
                        case 1n+e2:
                          match e2:
                            case 0n: False{}
                            case 1n+e3:
                              match e3:
                                case 0n:
                                  match b:
                                    case Graph.GraphMap{_, FinLib.Cell{e0, FinLib.Cell{ee1, FinLib.Cell{ee2, FinLib.VNil{}}}}}:
                                      commutation_bool(nu, span_at(nu, nv, ne, m, e0),
                                        span_at(nu, nv, ne, m, ee1), span_at(nu, nv, ne, m, ee2))
                                case 1n+_: False{}
                case 1n+_: False{}

def eval_bound_formula(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: SemModel<nu, nv, ne>, +sym: PredSym, +anv: Nat, +ane: Nat,
    +b: Graph.GraphMap<anv, ane, nv, ne>) -> Bool:
  match sym:
    case Inverse{}: eval_inverse_bound(nu, nv, ne, m, anv, ane, b)
    case Commutation{}: eval_comm_bound(nu, nv, ne, m, anv, ane, b)
    case KeyPred{k}:
      match anv:
        case 0n: False{}
        case 1n+p:
          match b:
            case Graph.GraphMap{FinLib.Cell{v0, _}, em}:
              Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                bag_key_bool(nu, ane, extent_at(nu, nv, ne, m, v0),
                  vec_pullback(Span.Span(nu, nu), ane, ne, em, model_spans(nu, nv, ne, m))))
    case Cover{k}:
      match anv:
        case 0n: False{}
        case 1n+p:
          match b:
            case Graph.GraphMap{FinLib.Cell{v0, _}, em}:
              Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                cover_bool(nu, ane, extent_at(nu, nv, ne, m, v0),
                  vec_pullback(Span.Span(nu, nu), ane, ne, em, model_spans(nu, nv, ne, m))))
    case Disjoint{k}:
      match anv:
        case 0n: False{}
        case 1n+p:
          match b:
            case Graph.GraphMap{_, em}:
              Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                disjoint_bool(nu, ane,
                  vec_pullback(Span.Span(nu, nu), ane, ne, em, model_spans(nu, nv, ne, m))))
    case SetValued{}: eval_unary(nu, nv, ne, m, SetValued{}, anv, ane, b)
    case Total{}: eval_unary(nu, nv, ne, m, Total{}, anv, ane, b)
    case SingleValued{}: eval_unary(nu, nv, ne, m, SingleValued{}, anv, ane, b)
    case Inclusion{}: eval_unary(nu, nv, ne, m, Inclusion{}, anv, ane, b)
    case TargetMult{r}: eval_unary(nu, nv, ne, m, TargetMult{r}, anv, ane, b)
    case SourceMult{r}: eval_unary(nu, nv, ne, m, SourceMult{r}, anv, ane, b)

# [impl->req~predicate-interpretation~1]
def eval_formula_bool(+nu: Nat, +nv: Nat, +ne: Nat,
    +m: SemModel<nu, nv, ne>, +phi: Graph.Formula<PredSym, nv, ne>) -> Bool:
  match phi:
    case Graph.Formula{sym, anv, ane, b}:
      eval_bound_formula(nu, nv, ne, m, sym, anv, ane, b)

def eval_unary_translate(+nu: Nat, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +m: SemModel<nu, nv2, ne2>, +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +sym: PredSym, +anv: Nat, +ane: Nat,
    +b: Graph.GraphMap<anv, ane, nv1, ne1>) ->
    {eval_unary(nu, nv2, ne2, m, sym, anv, ane, Graph.comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)) ==
     eval_unary(nu, nv1, ne1, reduct_sem_model(nu, nv1, ne1, nv2, ne2, f, m), sym, anv, ane, b) : Bool}:
  match m f anv:
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 0n: {==}
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 1n+v1:
      match v1:
        case 0n: {==}
        case 1n+v2:
          match v2:
            case 0n:
              match ane:
                case 0n: {==}
                case 1n+e1:
                  match e1:
                    case 0n:
                      match b:
                        case Graph.GraphMap{FinLib.Cell{x0, FinLib.Cell{x1, FinLib.VNil{}}}, FinLib.Cell{e0, FinLib.VNil{}}}:
                          %vec_pullback_get(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex, x0) :
                            {eval_unary_body(nu, sym, _,
                               FinLib.get(FinLib.Vec(Bool, nu), nv2, ex, FinLib.get(FinLib.At(nv2), nv1, fo, x1)),
                               FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, e0))) ==
                             eval_unary_body(nu, sym,
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x0),
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x1),
                               FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0)) : Bool}
                          %vec_pullback_get(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex, x1) :
                            {eval_unary_body(nu, sym,
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x0), _,
                               FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, e0))) ==
                             eval_unary_body(nu, sym,
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x0),
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x1),
                               FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0)) : Bool}
                          %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, e0) :
                            {eval_unary_body(nu, sym,
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x0),
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x1), _) ==
                             eval_unary_body(nu, sym,
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x0),
                               FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), x1),
                               FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0)) : Bool}
                          {==}
                    case 1n+_: {==}
            case 1n+_: {==}

def eval_inverse_translate(+nu: Nat, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +m: SemModel<nu, nv2, ne2>, +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +anv: Nat, +ane: Nat, +b: Graph.GraphMap<anv, ane, nv1, ne1>) ->
    {eval_inverse_bound(nu, nv2, ne2, m, anv, ane, Graph.comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)) ==
     eval_inverse_bound(nu, nv1, ne1, reduct_sem_model(nu, nv1, ne1, nv2, ne2, f, m), anv, ane, b) : Bool}:
  match m f anv:
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 0n: {==}
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 1n+v1:
      match v1:
        case 0n: {==}
        case 1n+v2:
          match v2:
            case 0n:
              match ane:
                case 0n: {==}
                case 1n+e1:
                  match e1:
                    case 0n: {==}
                    case 1n+e2:
                      match e2:
                        case 0n:
                          match b:
                            case Graph.GraphMap{_, FinLib.Cell{e0, FinLib.Cell{ee1, FinLib.VNil{}}}}:
                              %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, e0) :
                                {inverse_bool(nu, _,
                                   FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, ee1))) ==
                                 inverse_bool(nu,
                                   FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                   FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1)) : Bool}
                              %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, ee1) :
                                {inverse_bool(nu,
                                   FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0), _) ==
                                 inverse_bool(nu,
                                   FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                   FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1)) : Bool}
                              {==}
                        case 1n+_: {==}
            case 1n+_: {==}

def eval_comm_translate(+nu: Nat, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +m: SemModel<nu, nv2, ne2>, +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +anv: Nat, +ane: Nat, +b: Graph.GraphMap<anv, ane, nv1, ne1>) ->
    {eval_comm_bound(nu, nv2, ne2, m, anv, ane, Graph.comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)) ==
     eval_comm_bound(nu, nv1, ne1, reduct_sem_model(nu, nv1, ne1, nv2, ne2, f, m), anv, ane, b) : Bool}:
  match m f anv:
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 0n: {==}
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} 1n+v1:
      match v1:
        case 0n: {==}
        case 1n+v2:
          match v2:
            case 0n: {==}
            case 1n+v3:
              match v3:
                case 0n:
                  match ane:
                    case 0n: {==}
                    case 1n+e1:
                      match e1:
                        case 0n: {==}
                        case 1n+e2:
                          match e2:
                            case 0n: {==}
                            case 1n+e3:
                              match e3:
                                case 0n:
                                  match b:
                                    case Graph.GraphMap{_, FinLib.Cell{e0, FinLib.Cell{ee1, FinLib.Cell{ee2, FinLib.VNil{}}}}}:
                                      %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, e0) :
                                        {commutation_bool(nu, _,
                                           FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, ee1)),
                                           FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, ee2))) ==
                                         commutation_bool(nu,
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee2)) : Bool}
                                      %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, ee1) :
                                        {commutation_bool(nu,
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0), _,
                                           FinLib.get(Span.Span(nu, nu), ne2, sp, FinLib.get(FinLib.At(ne2), ne1, fm, ee2))) ==
                                         commutation_bool(nu,
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee2)) : Bool}
                                      %vec_pullback_get(Span.Span(nu, nu), ne1, ne2, fm, sp, ee2) :
                                        {commutation_bool(nu,
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1), _) ==
                                         commutation_bool(nu,
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), e0),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee1),
                                           FinLib.get(Span.Span(nu, nu), ne1, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp), ee2)) : Bool}
                                      {==}
                                case 1n+_: {==}
                case 1n+_: {==}

# [proof->req~predicate-interpretation~1]
def eval_formula_translate(+nu: Nat, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +m: SemModel<nu, nv2, ne2>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +phi: Graph.Formula<PredSym, nv1, ne1>) ->
    {eval_formula_bool(nu, nv2, ne2, m, Graph.translate(PredSym, nv1, ne1, nv2, ne2, phi, f)) ==
     eval_formula_bool(nu, nv1, ne1, reduct_sem_model(nu, nv1, ne1, nv2, ne2, f, m), phi) : Bool}:
  match m f phi:
    case SemModel{ex, sp} Graph.GraphMap{fo, fm} Graph.Formula{sym, anv, ane, b}:
      match sym:
        case Inverse{}: eval_inverse_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, anv, ane, b)
        case Commutation{}: eval_comm_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, anv, ane, b)
        case KeyPred{k}:
          match anv:
            case 0n: {==}
            case 1n+p:
              match b:
                case Graph.GraphMap{FinLib.Cell{v0, _}, em}:
                  %vec_pullback_get(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex, v0) :
                    {Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       bag_key_bool(nu, ane, _,
                         vec_pullback(Span.Span(nu, nu), ane, ne2, Graph.vec_comp(ane, ne1, ne2, em, fm), sp))) ==
                     Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       bag_key_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0),
                         vec_pullback(Span.Span(nu, nu), ane, ne1, em, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp)))) : Bool}
                  %vec_pullback_comp(Span.Span(nu, nu), ane, ne1, ne2, em, fm, sp) :
                    {Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       bag_key_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0),
                         vec_pullback(Span.Span(nu, nu), ane, ne2, Graph.vec_comp(ane, ne1, ne2, em, fm), sp))) ==
                     Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       bag_key_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0), _)) : Bool}
                  {==}
        case Cover{k}:
          match anv:
            case 0n: {==}
            case 1n+p:
              match b:
                case Graph.GraphMap{FinLib.Cell{v0, _}, em}:
                  %vec_pullback_get(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex, v0) :
                    {Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       cover_bool(nu, ane, _,
                         vec_pullback(Span.Span(nu, nu), ane, ne2, Graph.vec_comp(ane, ne1, ne2, em, fm), sp))) ==
                     Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       cover_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0),
                         vec_pullback(Span.Span(nu, nu), ane, ne1, em, vec_pullback(Span.Span(nu, nu), ne1, ne2, fm, sp)))) : Bool}
                  %vec_pullback_comp(Span.Span(nu, nu), ane, ne1, ne2, em, fm, sp) :
                    {Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       cover_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0),
                         vec_pullback(Span.Span(nu, nu), ane, ne2, Graph.vec_comp(ane, ne1, ne2, em, fm), sp))) ==
                     Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       cover_bool(nu, ane,
                         FinLib.get(FinLib.Vec(Bool, nu), nv1, vec_pullback(FinLib.Vec(Bool, nu), nv1, nv2, fo, ex), v0), _)) : Bool}
                  {==}
        case Disjoint{k}:
          match anv:
            case 0n: {==}
            case 1n+p:
              match b:
                case Graph.GraphMap{_, em}:
                  %vec_pullback_comp(Span.Span(nu, nu), ane, ne1, ne2, em, fm, sp) :
                    {Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       disjoint_bool(nu, ane, vec_pullback(Span.Span(nu, nu), ane, ne2, Graph.vec_comp(ane, ne1, ne2, em, fm), sp))) ==
                     Bool.and(Bool.and(NatLib.nat_eq(p, k), NatLib.nat_eq(ane, k)),
                       disjoint_bool(nu, ane, _)) : Bool}
                  {==}
        case SetValued{}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, SetValued{}, anv, ane, b)
        case Total{}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, Total{}, anv, ane, b)
        case SingleValued{}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, SingleValued{}, anv, ane, b)
        case Inclusion{}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, Inclusion{}, anv, ane, b)
        case TargetMult{r}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, TargetMult{r}, anv, ane, b)
        case SourceMult{r}: eval_unary_translate(nu, nv1, ne1, nv2, ne2, SemModel{ex, sp}, Graph.GraphMap{fo, fm}, SourceMult{r}, anv, ane, b)
