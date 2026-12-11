import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../DPGraph/Span.bend as Span
import ../../DPGraph/Predicates.bend as Predicates
import ../Core/MCS.bend as MCS
import ../Core/Groups.bend as Groups

# Finite structural satisfaction semantics for the guarded Clafer fragment
# (SoSyM §§5.3–5.5, 6.1–6.2, B.1–B.5, Table 3/A.1, Appendix 5, accepted Q8,
# D6 union groups, and #87 declaration disjointness).
# Canonical Lean reference: Clafer/Semantics/{Structural,Inheritance,Abstracts,Reachability}.lean.

# ---------------------------------------------------------------------------
# Finite candidates reusing Groups.RelConfig directly
# ---------------------------------------------------------------------------

# [impl->req~clafer-structural-satisfaction~1]
type FinCandidate<-n: Nat, -nu: Nat> is Data:
  FinCandidate{
    +root: FinLib.At(nu),
    +rel: Groups.RelConfig<n, nu>
  }

def cand_root(-n: Nat, -nu: Nat, c: FinCandidate<n, nu>) -> FinLib.At(nu):
  match c:
    case FinCandidate{r, _}: r

def cand_rel(-n: Nat, -nu: Nat, c: FinCandidate<n, nu>) -> Groups.RelConfig<n, nu>:
  match c:
    case FinCandidate{_, rl}: rl

def cand_in_head(+n: Nat, +nu: Nat, +c: FinCandidate<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> Bool:
  Groups.in_head(n, nu, cand_rel(n, nu, c), d, x)

def cand_contains(+n: Nat, +nu: Nat, +c: FinCandidate<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +x: FinLib.At(nu)) -> Bool:
  Groups.contains_at(n, nu, cand_rel(n, nu, c), d, p, x)

def cand_deref(+n: Nat, +nu: Nat, +c: FinCandidate<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu), +t: FinLib.At(nu)) -> Bool:
  Groups.deref_at(n, nu, cand_rel(n, nu, c), d, x, t)

# ---------------------------------------------------------------------------
# Boolean mask utilities and independent Data witness primitives
# ---------------------------------------------------------------------------

def vec_and(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.and(ha, hb), vec_and(p, ta, tb)}

def vec_bool_eq(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.bool_eq(ha, hb), vec_bool_eq(p, ta, tb))

def vec_bool_eq_refl(+k: Nat, +a: FinLib.Vec(Bool, k)) ->
    {vec_bool_eq(k, a, a) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+p:
      match a:
        case FinLib.Cell{ha, ta}:
          Logic.and_join(Logic.bool_eq(ha, ha), vec_bool_eq(p, ta, ta),
            Logic.bool_eq_refl(ha), vec_bool_eq_refl(p, ta))

def vec_bool_eq_sound(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_bool_eq(k, a, b) == True{} : Bool}) -> {a == b : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, p), ha, hb, ta, tb,
            Logic.bool_eq_sound(ha, hb,
              Logic.and_left(Logic.bool_eq(ha, hb), vec_bool_eq(p, ta, tb), h)),
            vec_bool_eq_sound(p, ta, tb,
              Logic.and_right(Logic.bool_eq(ha, hb), vec_bool_eq(p, ta, tb), h)))

def vec_bool_eq_complete(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    h: {a == b : FinLib.Vec(Bool, k)}) -> {vec_bool_eq(k, a, b) == True{} : Bool}:
  %h : {vec_bool_eq(k, a, _) == True{} : Bool}
  vec_bool_eq_refl(k, a)

def mask_subset_bool(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Bool:
  vec_bool_eq(k, vec_and(k, a, b), a)

def MaskSubset(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Data:
  {vec_and(k, a, b) == a : FinLib.Vec(Bool, k)}

def masks_disjoint_bool(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Bool:
  vec_bool_eq(k, vec_and(k, a, b), Groups.vec_false(k))

def MasksDisjoint(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Data:
  {vec_and(k, a, b) == Groups.vec_false(k) : FinLib.Vec(Bool, k)}

def singleton_mask(+k: Nat, +i: FinLib.At(k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: Empty.absurd(FinLib.Vec(Bool, 0n), i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: FinLib.Cell{True{}, Groups.vec_false(p)}
        case FinLib.NextIndex{j}: FinLib.Cell{False{}, singleton_mask(p, j)}

def get_indices(+k: Nat, +i: FinLib.At(k)) ->
    {FinLib.get(FinLib.At(k), k, FinLib.indices(k), i) == i : FinLib.At(k)}:
  match k:
    case 0n: Empty.absurd({FinLib.get(FinLib.At(0n), 0n, FinLib.indices(0n), i) == i : FinLib.At(0n)}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.trans(FinLib.At(1n+p),
            FinLib.get(FinLib.At(1n+p), p, FinLib.vec_map_next(p, p, FinLib.indices(p)), j),
            FinLib.NextIndex{FinLib.get(FinLib.At(p), p, FinLib.indices(p), j)},
            FinLib.NextIndex{j},
            FinLib.get_vec_map_next(p, p, FinLib.indices(p), j),
            Equal.cong(FinLib.At(p), FinLib.At(1n+p), x => FinLib.NextIndex{x},
              FinLib.get(FinLib.At(p), p, FinLib.indices(p), j), j, get_indices(p, j)))

def get_vec_false(+k: Nat, +i: FinLib.At(k)) ->
    {FinLib.get(Bool, k, Groups.vec_false(k), i) == False{} : Bool}:
  match k:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, Groups.vec_false(0n), i) == False{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_false(p, j)

def get_singleton_mask(+k: Nat, +i: FinLib.At(k), +j: FinLib.At(k)) ->
    {FinLib.get(Bool, k, singleton_mask(k, i), j) == FinLib.fin_eq(k, i, j) : Bool}:
  match k:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, singleton_mask(0n, i), j) == FinLib.fin_eq(0n, i, j) : Bool}, i)
    case 1n+p:
      match i j:
        case FinLib.ZeroIndex{} FinLib.ZeroIndex{}: {==}
        case FinLib.ZeroIndex{} FinLib.NextIndex{jp}: get_vec_false(p, jp)
        case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{ip} FinLib.NextIndex{jp}: get_singleton_mask(p, ip, jp)

def get_vec_and(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k), +i: FinLib.At(k)) ->
    {FinLib.get(Bool, k, vec_and(k, a, b), i) ==
     Bool.and(FinLib.get(Bool, k, a, i), FinLib.get(Bool, k, b, i)) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_and(0n, a, b), i) ==
         Bool.and(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool}, i)
    case 1n+p:
      match a b:
        case FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_and(p, ta, tb, j)

def get_vec_or(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k), +i: FinLib.At(k)) ->
    {FinLib.get(Bool, k, Groups.vec_or(k, a, b), i) ==
     Bool.or(FinLib.get(Bool, k, a, i), FinLib.get(Bool, k, b, i)) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Groups.vec_or(0n, a, b), i) ==
         Bool.or(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool}, i)
    case 1n+p:
      match a b:
        case FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_or(p, ta, tb, j)

def count_true_zero_eq_false(+k: Nat, +mask: FinLib.Vec(Bool, k),
    h: {FinLib.count_true(k, mask) == 0n : Nat}) ->
    {mask == Groups.vec_false(k) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match mask:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match mask:
        case FinLib.Cell{False{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, tl, Groups.vec_false(p),
            count_true_zero_eq_false(p, tl, h))
        case FinLib.Cell{True{}, tl}:
          NatLib.nat_zero_succ_absurd(FinLib.count_true(p, tl),
            Equal.sym(Nat, 1n+FinLib.count_true(p, tl), 0n, h),
            {FinLib.Cell{True{}, tl} == FinLib.Cell{False{}, Groups.vec_false(p)} : FinLib.Vec(Bool, 1n+p)})

def count_true_singleton(+k: Nat, +i: FinLib.At(k)) ->
    {FinLib.count_true(k, singleton_mask(k, i)) == 1n : Nat}:
  match k:
    case 0n: Empty.absurd({FinLib.count_true(0n, singleton_mask(0n, i)) == 1n : Nat}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Nat, m => 1n+m,
            FinLib.count_true(p, Groups.vec_false(p)), 0n, Groups.count_true_vec_false(p))
        case FinLib.NextIndex{j}: count_true_singleton(p, j)

# Witness that at least one entry in mask is True{}.
type AnyHit<-k: Nat, -mask: FinLib.Vec(Bool, k)> is Data:
  AnyHit{+idx: FinLib.At(k), +hit: {FinLib.get(Bool, k, mask, idx) == True{} : Bool}}

def lift_any_hit(+p: Nat, +tl: FinLib.Vec(Bool, p),
    res: AnyHit<p, tl>) -> AnyHit<1n+p, FinLib.Cell{False{}, tl}>:
  match res:
    case AnyHit{j, hj}: AnyHit{FinLib.NextIndex{j}, hj}

def any_hit_sound(+k: Nat, +mask: FinLib.Vec(Bool, k),
    h: {FinLib.vec_any_true(k, mask) == True{} : Bool}) -> AnyHit<k, mask>:
  match k:
    case 0n: Logic.false_eq_true_absurd(h, AnyHit<0n, mask>)
    case 1n+p:
      match mask:
        case FinLib.Cell{True{}, _}: AnyHit{FinLib.ZeroIndex{}, {==}}
        case FinLib.Cell{False{}, tl}: lift_any_hit(p, tl, any_hit_sound(p, tl, h))

def any_hit_complete(+k: Nat, +mask: FinLib.Vec(Bool, k),
    w: AnyHit<k, mask>) -> {FinLib.vec_any_true(k, mask) == True{} : Bool}:
  match k:
    case 0n:
      match w:
        case AnyHit{idx, _}: Empty.absurd({FinLib.vec_any_true(0n, mask) == True{} : Bool}, idx)
    case 1n+p:
      match mask w:
        case FinLib.Cell{True{}, _} AnyHit{_, _}: {==}
        case FinLib.Cell{False{}, tl} AnyHit{FinLib.ZeroIndex{}, hit}:
          Logic.false_eq_true_absurd(hit, {FinLib.vec_any_true(p, tl) == True{} : Bool})
        case FinLib.Cell{False{}, tl} AnyHit{FinLib.NextIndex{j}, hit}:
          any_hit_complete(p, tl, AnyHit{j, hit})

# Witness that exactly one entry in mask is True{}.
type UniqueHit<-k: Nat, -mask: FinLib.Vec(Bool, k)> is Data:
  UniqueHit{
    +witness: FinLib.At(k),
    +eq_single: {mask == singleton_mask(k, witness) : FinLib.Vec(Bool, k)}
  }

def lift_unique_hit(+p: Nat, +tl: FinLib.Vec(Bool, p),
    res: UniqueHit<p, tl>) -> UniqueHit<1n+p, FinLib.Cell{False{}, tl}>:
  match res:
    case UniqueHit{j, eqj}:
      UniqueHit{FinLib.NextIndex{j},
        Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
          t => FinLib.Cell{False{}, t}, tl, singleton_mask(p, j), eqj)}

def unique_hit_sound(+k: Nat, +mask: FinLib.Vec(Bool, k),
    h: {NatLib.nat_eq(FinLib.count_true(k, mask), 1n) == True{} : Bool}) ->
    UniqueHit<k, mask>:
  match k:
    case 0n: Logic.false_eq_true_absurd(h, UniqueHit<0n, mask>)
    case 1n+p:
      match mask:
        case FinLib.Cell{True{}, tl}:
          +h0: {FinLib.count_true(p, tl) == 0n : Nat} =
            NatLib.nat_eq_sound(FinLib.count_true(p, tl), 0n, h)
          UniqueHit{FinLib.ZeroIndex{},
            Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
              t => FinLib.Cell{True{}, t}, tl, Groups.vec_false(p),
              count_true_zero_eq_false(p, tl, h0))}
        case FinLib.Cell{False{}, tl}: lift_unique_hit(p, tl, unique_hit_sound(p, tl, h))

def unique_hit_complete(+k: Nat, +mask: FinLib.Vec(Bool, k),
    u: UniqueHit<k, mask>) ->
    {NatLib.nat_eq(FinLib.count_true(k, mask), 1n) == True{} : Bool}:
  match u:
    case UniqueHit{w, eq_s}:
      %Equal.sym(FinLib.Vec(Bool, k), mask, singleton_mask(k, w), eq_s) :
        {NatLib.nat_eq(FinLib.count_true(k, _), 1n) == True{} : Bool}
      NatLib.nat_eq_complete(FinLib.count_true(k, singleton_mask(k, w)), 1n,
        count_true_singleton(k, w))

# Witness that at most one entry in mask is True{}.
type AtMostOneHit<-k: Nat, -mask: FinLib.Vec(Bool, k)> is Data:
  ZeroHits{+eq_false: {mask == Groups.vec_false(k) : FinLib.Vec(Bool, k)}}
  OneHit{+witness: FinLib.At(k), +eq_single: {mask == singleton_mask(k, witness) : FinLib.Vec(Bool, k)}}

def lift_at_most_one(+p: Nat, +tl: FinLib.Vec(Bool, p),
    res: AtMostOneHit<p, tl>) -> AtMostOneHit<1n+p, FinLib.Cell{False{}, tl}>:
  match res:
    case ZeroHits{eqf}:
      ZeroHits{Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
        t => FinLib.Cell{False{}, t}, tl, Groups.vec_false(p), eqf)}
    case OneHit{j, eqs}:
      OneHit{FinLib.NextIndex{j},
        Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
          t => FinLib.Cell{False{}, t}, tl, singleton_mask(p, j), eqs)}

def at_most_one_sound(+k: Nat, +mask: FinLib.Vec(Bool, k),
    h: {NatLib.is_le(FinLib.count_true(k, mask), 1n) == True{} : Bool}) ->
    AtMostOneHit<k, mask>:
  match k:
    case 0n:
      match mask:
        case FinLib.VNil{}: ZeroHits{{==}}
    case 1n+p:
      match mask:
        case FinLib.Cell{True{}, tl}:
          +h0: {FinLib.count_true(p, tl) == 0n : Nat} =
            Predicates.le_zero_eq_zero(FinLib.count_true(p, tl), h)
          OneHit{FinLib.ZeroIndex{},
            Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
              t => FinLib.Cell{True{}, t}, tl, Groups.vec_false(p),
              count_true_zero_eq_false(p, tl, h0))}
        case FinLib.Cell{False{}, tl}: lift_at_most_one(p, tl, at_most_one_sound(p, tl, h))

def at_most_one_complete(+k: Nat, +mask: FinLib.Vec(Bool, k),
    w: AtMostOneHit<k, mask>) ->
    {NatLib.is_le(FinLib.count_true(k, mask), 1n) == True{} : Bool}:
  match w:
    case ZeroHits{eqf}:
      %Equal.sym(FinLib.Vec(Bool, k), mask, Groups.vec_false(k), eqf) :
        {NatLib.is_le(FinLib.count_true(k, _), 1n) == True{} : Bool}
      %Equal.sym(Nat, FinLib.count_true(k, Groups.vec_false(k)), 0n,
        Groups.count_true_vec_false(k)) :
        {NatLib.is_le(_, 1n) == True{} : Bool}
      {==}
    case OneHit{i, eqs}:
      %Equal.sym(FinLib.Vec(Bool, k), mask, singleton_mask(k, i), eqs) :
        {NatLib.is_le(FinLib.count_true(k, _), 1n) == True{} : Bool}
      %Equal.sym(Nat, FinLib.count_true(k, singleton_mask(k, i)), 1n,
        count_true_singleton(k, i)) :
        {NatLib.is_le(_, 1n) == True{} : Bool}
      {==}

# Column extraction, matrix transpose, and derived fiber masks.
def col_of_matrix(+m: Nat, +nu: Nat, +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +x: FinLib.At(nu)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rows:
        case FinLib.Cell{row, tl}:
          FinLib.Cell{FinLib.get(Bool, nu, row, x), col_of_matrix(k, nu, tl, x)}

def get_col_of_matrix(+m: Nat, +nu: Nat, +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +x: FinLib.At(nu), +p: FinLib.At(m)) ->
    {FinLib.get(Bool, m, col_of_matrix(m, nu, rows, x), p) ==
     FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), m, rows, p), x) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, col_of_matrix(0n, nu, rows, x), p) ==
         FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, p), x) : Bool}, p)
    case 1n+k:
      match rows:
        case FinLib.Cell{_, tl}:
          match p:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_col_of_matrix(k, nu, tl, x, j)

def transpose_go(+m: Nat, +nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +xs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          FinLib.Cell{col_of_matrix(nu, nu, mat, x), transpose_go(k, nu, mat, tl)}

def transpose_mat(+nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), nu):
  transpose_go(nu, nu, mat, FinLib.indices(nu))

def contains_mat(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), nu):
  FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, Groups.cfg_contains(n, nu, rel), d)

def deref_mat(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), nu):
  FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, Groups.cfg_deref(n, nu, rel), d)

def contains_col(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  col_of_matrix(nu, nu, contains_mat(n, nu, rel, d), x)

def deref_col(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +t: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  col_of_matrix(nu, nu, deref_mat(n, nu, rel, d), t)

def key_fiber_mask(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +t: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  vec_and(nu, Groups.contains_row(n, nu, rel, d, p), deref_col(n, nu, rel, d, t))

def direct_subtypes_go(+n: Nat, +nu: Nat, +d: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +sups: FinLib.Vec(Maybe<&2, FinLib.At(n)>, m),
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match sups heads:
        case FinLib.Cell{ms, ts} FinLib.Cell{hm, th}:
          FinLib.Cell{
            Bool.and(MCS.maybe_fin_eq(n, ms, Some{d}), FinLib.get(Bool, nu, hm, x)),
            direct_subtypes_go(n, nu, d, x, k, ts, th)}

def direct_subtypes_at(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, n):
  direct_subtypes_go(n, nu, d, x, n, MCS.fam_super(n, fam), Groups.cfg_head(n, nu, rel))

def non_root_decls_at(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +rel: Groups.RelConfig<n, nu>, +x: FinLib.At(nu)) -> FinLib.Vec(Bool, n):
  FinLib.set(Bool, n, col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x),
    MCS.fam_root(n, fam), False{})

def maybe_head_mask(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +md: Maybe<&2, FinLib.At(n)>) -> FinLib.Vec(Bool, nu):
  match md:
    case None{}: Groups.vec_false(nu)
    case Some{c}: Groups.head_mask(n, nu, rel, c)

# ---------------------------------------------------------------------------
# Shared matrix/row predicates (Typed, Parents/References, Multiplicities)
# ---------------------------------------------------------------------------

def row_typed_bool(+nu: Nat, +src_ok: Bool, +tgt_mask: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu)) -> Bool:
  match src_ok:
    case False{}: vec_bool_eq(nu, row, Groups.vec_false(nu))
    case True{}: mask_subset_bool(nu, row, tgt_mask)

def RowTyped(+nu: Nat, +src_ok: Bool, +tgt_mask: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu)) -> Data:
  match src_ok:
    case False{}: {row == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}
    case True{}: MaskSubset(nu, row, tgt_mask)

def row_typed_sound(+nu: Nat, +src_ok: Bool, +tgt_mask: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu),
    +h: {row_typed_bool(nu, src_ok, tgt_mask, row) == True{} : Bool}) ->
    RowTyped(nu, src_ok, tgt_mask, row):
  match src_ok:
    case False{}: vec_bool_eq_sound(nu, row, Groups.vec_false(nu), h)
    case True{}: vec_bool_eq_sound(nu, vec_and(nu, row, tgt_mask), row, h)

def row_typed_complete(+nu: Nat, +src_ok: Bool, +tgt_mask: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu), w: RowTyped(nu, src_ok, tgt_mask, row)) ->
    {row_typed_bool(nu, src_ok, tgt_mask, row) == True{} : Bool}:
  match src_ok:
    case False{}: vec_bool_eq_complete(nu, row, Groups.vec_false(nu), w)
    case True{}: vec_bool_eq_complete(nu, vec_and(nu, row, tgt_mask), row, w)

def mat_typed_bool(+m: Nat, +nu: Nat, +src_mask: FinLib.Vec(Bool, m),
    +tgt_mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match src_mask rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          Bool.and(row_typed_bool(nu, s, tgt_mask, r), mat_typed_bool(k, nu, ts, tgt_mask, tr))

def MatTyped(+m: Nat, +nu: Nat, +src_mask: FinLib.Vec(Bool, m),
    +tgt_mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match src_mask rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          Logic.And(RowTyped(nu, s, tgt_mask, r), MatTyped(k, nu, ts, tgt_mask, tr))

def mat_typed_sound(+m: Nat, +nu: Nat, +src_mask: FinLib.Vec(Bool, m),
    +tgt_mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {mat_typed_bool(m, nu, src_mask, tgt_mask, rows) == True{} : Bool}) ->
    MatTyped(m, nu, src_mask, tgt_mask, rows):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match src_mask rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          (row_typed_sound(nu, s, tgt_mask, r,
             Logic.and_left(row_typed_bool(nu, s, tgt_mask, r),
               mat_typed_bool(k, nu, ts, tgt_mask, tr), h)),
           mat_typed_sound(k, nu, ts, tgt_mask, tr,
             Logic.and_right(row_typed_bool(nu, s, tgt_mask, r),
               mat_typed_bool(k, nu, ts, tgt_mask, tr), h)))

def mat_typed_complete(+m: Nat, +nu: Nat, +src_mask: FinLib.Vec(Bool, m),
    +tgt_mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    w: MatTyped(m, nu, src_mask, tgt_mask, rows)) ->
    {mat_typed_bool(m, nu, src_mask, tgt_mask, rows) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match src_mask rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          match w:
            case (wr, wt):
              Logic.and_join(row_typed_bool(nu, s, tgt_mask, r),
                mat_typed_bool(k, nu, ts, tgt_mask, tr),
                row_typed_complete(nu, s, tgt_mask, r, wr),
                mat_typed_complete(k, nu, ts, tgt_mask, tr, wt))

def UniqueIfTrue(+in_h: Bool, +nu: Nat, +row: FinLib.Vec(Bool, nu)) -> Data:
  match in_h:
    case False{}: Unit
    case True{}: UniqueHit<nu, row>

def unique_if_true_sound(+in_h: Bool, +nu: Nat, +row: FinLib.Vec(Bool, nu),
    h: {Logic.imp_bool(in_h, NatLib.nat_eq(FinLib.count_true(nu, row), 1n)) == True{} : Bool}) ->
    UniqueIfTrue(in_h, nu, row):
  match in_h:
    case False{}: Unit{}
    case True{}: unique_hit_sound(nu, row, h)

def unique_if_true_complete(+in_h: Bool, +nu: Nat, +row: FinLib.Vec(Bool, nu),
    w: UniqueIfTrue(in_h, nu, row)) ->
    {Logic.imp_bool(in_h, NatLib.nat_eq(FinLib.count_true(nu, row), 1n)) == True{} : Bool}:
  match in_h:
    case False{}: {==}
    case True{}: unique_hit_complete(nu, row, w)

def rows_unique_bool(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          Bool.and(Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
            rows_unique_bool(k, nu, tm, tr))

def RowsUnique(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          Logic.And(UniqueIfTrue(b, nu, r), RowsUnique(k, nu, tm, tr))

def rows_unique_sound(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {rows_unique_bool(m, nu, mask, rows) == True{} : Bool}) ->
    RowsUnique(m, nu, mask, rows):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          +bh: Bool = Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n))
          (unique_if_true_sound(b, nu, r, Logic.and_left(bh, rows_unique_bool(k, nu, tm, tr), h)),
           rows_unique_sound(k, nu, tm, tr, Logic.and_right(bh, rows_unique_bool(k, nu, tm, tr), h)))

def rows_unique_complete(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m), w: RowsUnique(m, nu, mask, rows)) ->
    {rows_unique_bool(m, nu, mask, rows) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          match w:
            case (wr, wt):
              Logic.and_join(Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
                rows_unique_bool(k, nu, tm, tr),
                unique_if_true_complete(b, nu, r, wr),
                rows_unique_complete(k, nu, tm, tr, wt))

def rows_in_range_bool(+m: Nat, +nu: Nat, +rg: NatLib.Range,
    +mask: FinLib.Vec(Bool, m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          Bool.and(Logic.imp_bool(b, NatLib.in_range_bool(rg, FinLib.count_true(nu, r))),
            rows_in_range_bool(k, nu, rg, tm, tr))

def RowsInRange(+m: Nat, +nu: Nat, +rg: NatLib.Range,
    +mask: FinLib.Vec(Bool, m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          Logic.And(Groups.GroupAtBool(b, rg, nu, r), RowsInRange(k, nu, rg, tm, tr))

def rows_in_range_sound(+m: Nat, +nu: Nat, +rg: NatLib.Range,
    +mask: FinLib.Vec(Bool, m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {rows_in_range_bool(m, nu, rg, mask, rows) == True{} : Bool}) ->
    RowsInRange(m, nu, rg, mask, rows):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          +bh: Bool = Logic.imp_bool(b, NatLib.in_range_bool(rg, FinLib.count_true(nu, r)))
          (Groups.group_at_bool_sound(b, rg, nu, r,
             Logic.and_left(bh, rows_in_range_bool(k, nu, rg, tm, tr), h)),
           rows_in_range_sound(k, nu, rg, tm, tr,
             Logic.and_right(bh, rows_in_range_bool(k, nu, rg, tm, tr), h)))

def rows_in_range_complete(+m: Nat, +nu: Nat, +rg: NatLib.Range,
    +mask: FinLib.Vec(Bool, m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    w: RowsInRange(m, nu, rg, mask, rows)) ->
    {rows_in_range_bool(m, nu, rg, mask, rows) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          match w:
            case (wr, wt):
              Logic.and_join(Logic.imp_bool(b, NatLib.in_range_bool(rg, FinLib.count_true(nu, r))),
                rows_in_range_bool(k, nu, rg, tm, tr),
                Groups.group_at_bool_complete(b, rg, nu, r, wr),
                rows_in_range_complete(k, nu, rg, tm, tr, wt))

# ---------------------------------------------------------------------------
# Per-declaration Clause Definitions + Rooted (exact 10 structural clauses)
# ---------------------------------------------------------------------------

# Clause 1 (Typed per decl)
def typed_decl_bool(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) -> Bool:
  Bool.and(
    mat_typed_bool(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
      Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d)),
    mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel, d),
      maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      deref_mat(n, nu, rel, d)))

def TypedDecl(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) -> Data:
  Logic.And(
    MatTyped(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
      Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d)),
    MatTyped(nu, nu, Groups.head_mask(n, nu, rel, d),
      maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      deref_mat(n, nu, rel, d)))

def typed_decl_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +h: {typed_decl_bool(n, nu, fam, rel, d) == True{} : Bool}) ->
    TypedDecl(n, nu, fam, rel, d):
  +mc: Bool = mat_typed_bool(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
    Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d))
  +md: Bool = mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel, d),
    maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
    deref_mat(n, nu, rel, d))
  (mat_typed_sound(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
     Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d), Logic.and_left(mc, md, h)),
   mat_typed_sound(nu, nu, Groups.head_mask(n, nu, rel, d),
     maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
     deref_mat(n, nu, rel, d), Logic.and_right(mc, md, h)))

def typed_decl_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), w: TypedDecl(n, nu, fam, rel, d)) ->
    {typed_decl_bool(n, nu, fam, rel, d) == True{} : Bool}:
  match w:
    case (wc, wd):
      Logic.and_join(
        mat_typed_bool(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
          Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d)),
        mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel, d),
          maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          deref_mat(n, nu, rel, d)),
        mat_typed_complete(nu, nu, maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
          Groups.head_mask(n, nu, rel, d), contains_mat(n, nu, rel, d), wc),
        mat_typed_complete(nu, nu, Groups.head_mask(n, nu, rel, d),
          maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          deref_mat(n, nu, rel, d), wd))

# Clause 2 (Rooted: exact 3-part Configuration.Rooted)
def used_obj_at_bool(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +x: FinLib.At(nu)) -> Bool:
  Logic.imp_bool(Bool.not(FinLib.fin_eq(nu, x, r_obj)),
    FinLib.vec_any_true(n, non_root_decls_at(n, nu, fam, rel, x)))

def all_used_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(used_obj_at_bool(n, nu, fam, rel, r_obj, x),
            all_used_over(n, nu, fam, rel, r_obj, k, tl))

# [impl->req~clafer-structural-satisfaction~1]
def rooted_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = cand_root(n, nu, cand)
  Bool.and(
    vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)), singleton_mask(nu, r_obj)),
    Bool.and(
      vec_bool_eq(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n)),
      all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))))

def UsedObjAt(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +non_root: Bool) -> Data:
  match non_root:
    case False{}: Unit
    case True{}: AnyHit<n, non_root_decls_at(n, nu, fam, rel, x)>

def AllUsedOver(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Logic.And(UsedObjAt(n, nu, fam, rel, x, Bool.not(FinLib.fin_eq(nu, x, r_obj))),
            AllUsedOver(n, nu, fam, rel, r_obj, k, tl))

def RootedValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = cand_root(n, nu, cand)
  Logic.And(
    {Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)) == singleton_mask(nu, r_obj) : FinLib.Vec(Bool, nu)},
    Logic.And(
      {non_root_decls_at(n, nu, fam, rel, r_obj) == Groups.vec_false(n) : FinLib.Vec(Bool, n)},
      AllUsedOver(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))))

def used_obj_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +non_root: Bool,
    +h: {Logic.imp_bool(non_root, FinLib.vec_any_true(n, non_root_decls_at(n, nu, fam, rel, x))) == True{} : Bool}) ->
    UsedObjAt(n, nu, fam, rel, x, non_root):
  match non_root:
    case False{}: Unit{}
    case True{}: any_hit_sound(n, non_root_decls_at(n, nu, fam, rel, x), h)

def used_obj_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +non_root: Bool, w: UsedObjAt(n, nu, fam, rel, x, non_root)) ->
    {Logic.imp_bool(non_root, FinLib.vec_any_true(n, non_root_decls_at(n, nu, fam, rel, x))) == True{} : Bool}:
  match non_root:
    case False{}: {==}
    case True{}: any_hit_complete(n, non_root_decls_at(n, nu, fam, rel, x), w)

def all_used_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {all_used_over(n, nu, fam, rel, r_obj, m, xs) == True{} : Bool}) ->
    AllUsedOver(n, nu, fam, rel, r_obj, m, xs):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          (used_obj_sound(n, nu, fam, rel, x, Bool.not(FinLib.fin_eq(nu, x, r_obj)),
             Logic.and_left(used_obj_at_bool(n, nu, fam, rel, r_obj, x),
               all_used_over(n, nu, fam, rel, r_obj, k, tl), h)),
           all_used_sound(n, nu, fam, rel, r_obj, k, tl,
             Logic.and_right(used_obj_at_bool(n, nu, fam, rel, r_obj, x),
               all_used_over(n, nu, fam, rel, r_obj, k, tl), h)))

def all_used_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    w: AllUsedOver(n, nu, fam, rel, r_obj, m, xs)) ->
    {all_used_over(n, nu, fam, rel, r_obj, m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          match w:
            case (wx, wt):
              Logic.and_join(used_obj_at_bool(n, nu, fam, rel, r_obj, x),
                all_used_over(n, nu, fam, rel, r_obj, k, tl),
                used_obj_complete(n, nu, fam, rel, x, Bool.not(FinLib.fin_eq(nu, x, r_obj)), wx),
                all_used_complete(n, nu, fam, rel, r_obj, k, tl, wt))

def rooted_sound(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>,
    +h: {rooted_bool(n, nu, core, cand) == True{} : Bool}) -> RootedValid(n, nu, core, cand):
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = cand_root(n, nu, cand)
  +b1: Bool = vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)), singleton_mask(nu, r_obj))
  +b2: Bool = vec_bool_eq(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n))
  +b3: Bool = all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))
  +h23: {Bool.and(b2, b3) == True{} : Bool} = Logic.and_right(b1, Bool.and(b2, b3), h)
  (vec_bool_eq_sound(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)), singleton_mask(nu, r_obj),
     Logic.and_left(b1, Bool.and(b2, b3), h)),
   (vec_bool_eq_sound(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n),
      Logic.and_left(b2, b3, h23)),
    all_used_sound(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu), Logic.and_right(b2, b3, h23))))

def rooted_complete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>,
    w: RootedValid(n, nu, core, cand)) -> {rooted_bool(n, nu, core, cand) == True{} : Bool}:
  match w:
    case (w1, w23):
      match w23:
        case (w2, w3):
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
          +r_obj: FinLib.At(nu) = cand_root(n, nu, cand)
          Logic.and_join(
            vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)), singleton_mask(nu, r_obj)),
            Bool.and(
              vec_bool_eq(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n)),
              all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))),
            vec_bool_eq_complete(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
              singleton_mask(nu, r_obj), w1),
            Logic.and_join(
              vec_bool_eq(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n)),
              all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu)),
              vec_bool_eq_complete(n, non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n), w2),
              all_used_complete(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu), w3)))

# Clause 3 (Inherits per decl)
def inherits_opt_bool(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}: mask_subset_bool(nu, Groups.head_mask(n, nu, rel, d), Groups.head_mask(n, nu, rel, s))

def InheritsOpt(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>) -> Data:
  match ms:
    case None{}: Unit
    case Some{s}: MaskSubset(nu, Groups.head_mask(n, nu, rel, d), Groups.head_mask(n, nu, rel, s))

def inherits_opt_sound(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>,
    +h: {inherits_opt_bool(n, nu, rel, d, ms) == True{} : Bool}) ->
    InheritsOpt(n, nu, rel, d, ms):
  match ms:
    case None{}: Unit{}
    case Some{s}:
      vec_bool_eq_sound(nu,
        vec_and(nu, Groups.head_mask(n, nu, rel, d), Groups.head_mask(n, nu, rel, s)),
        Groups.head_mask(n, nu, rel, d), h)

def inherits_opt_complete(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>, w: InheritsOpt(n, nu, rel, d, ms)) ->
    {inherits_opt_bool(n, nu, rel, d, ms) == True{} : Bool}:
  match ms:
    case None{}: {==}
    case Some{s}:
      vec_bool_eq_complete(nu,
        vec_and(nu, Groups.head_mask(n, nu, rel, d), Groups.head_mask(n, nu, rel, s)),
        Groups.head_mask(n, nu, rel, d), w)

# Clause 4 (Abstracts per decl: Cover + accepted Q8 sibling disjointness)
def abstract_at_x_bool(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> Bool:
  +subs: FinLib.Vec(Bool, n) = direct_subtypes_at(n, nu, fam, rel, d, x)
  Bool.and(
    Logic.imp_bool(Groups.in_head(n, nu, rel, d, x), FinLib.vec_any_true(n, subs)),
    NatLib.is_le(FinLib.count_true(n, subs), 1n))

def abstract_xs(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(abstract_at_x_bool(n, nu, fam, rel, d, x),
            abstract_xs(n, nu, fam, rel, d, k, tl))

def AbstractCoverAt(+in_h: Bool, +n: Nat, +subs: FinLib.Vec(Bool, n)) -> Data:
  match in_h:
    case False{}: Unit
    case True{}: AnyHit<n, subs>

def AbstractXs(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +subs: FinLib.Vec(Bool, n) = direct_subtypes_at(n, nu, fam, rel, d, x)
          Logic.And(
            Logic.And(AbstractCoverAt(Groups.in_head(n, nu, rel, d, x), n, subs), AtMostOneHit<n, subs>),
            AbstractXs(n, nu, fam, rel, d, k, tl))

def AbstractDecl(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +is_abs: Bool) -> Data:
  match is_abs:
    case False{}: Unit
    case True{}: AbstractXs(n, nu, fam, rel, d, nu, FinLib.indices(nu))

def abstract_cover_sound(+in_h: Bool, +n: Nat, +subs: FinLib.Vec(Bool, n),
    h: {Logic.imp_bool(in_h, FinLib.vec_any_true(n, subs)) == True{} : Bool}) ->
    AbstractCoverAt(in_h, n, subs):
  match in_h:
    case False{}: Unit{}
    case True{}: any_hit_sound(n, subs, h)

def abstract_cover_complete(+in_h: Bool, +n: Nat, +subs: FinLib.Vec(Bool, n),
    w: AbstractCoverAt(in_h, n, subs)) ->
    {Logic.imp_bool(in_h, FinLib.vec_any_true(n, subs)) == True{} : Bool}:
  match in_h:
    case False{}: {==}
    case True{}: any_hit_complete(n, subs, w)

def abstract_xs_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {abstract_xs(n, nu, fam, rel, d, m, xs) == True{} : Bool}) ->
    AbstractXs(n, nu, fam, rel, d, m, xs):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +subs: FinLib.Vec(Bool, n) = direct_subtypes_at(n, nu, fam, rel, d, x)
          +hx: {abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool} =
            Logic.and_left(abstract_at_x_bool(n, nu, fam, rel, d, x),
              abstract_xs(n, nu, fam, rel, d, k, tl), h)
          +b1: Bool = Logic.imp_bool(Groups.in_head(n, nu, rel, d, x), FinLib.vec_any_true(n, subs))
          +b2: Bool = NatLib.is_le(FinLib.count_true(n, subs), 1n)
          ((abstract_cover_sound(Groups.in_head(n, nu, rel, d, x), n, subs, Logic.and_left(b1, b2, hx)),
            at_most_one_sound(n, subs, Logic.and_right(b1, b2, hx))),
           abstract_xs_sound(n, nu, fam, rel, d, k, tl,
             Logic.and_right(abstract_at_x_bool(n, nu, fam, rel, d, x),
               abstract_xs(n, nu, fam, rel, d, k, tl), h)))

def abstract_xs_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    w: AbstractXs(n, nu, fam, rel, d, m, xs)) ->
    {abstract_xs(n, nu, fam, rel, d, m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          match w:
            case (wx, wt):
              match wx:
                case (wcov, wdisj):
                  +subs: FinLib.Vec(Bool, n) = direct_subtypes_at(n, nu, fam, rel, d, x)
                  Logic.and_join(abstract_at_x_bool(n, nu, fam, rel, d, x),
                    abstract_xs(n, nu, fam, rel, d, k, tl),
                    Logic.and_join(
                      Logic.imp_bool(Groups.in_head(n, nu, rel, d, x), FinLib.vec_any_true(n, subs)),
                      NatLib.is_le(FinLib.count_true(n, subs), 1n),
                      abstract_cover_complete(Groups.in_head(n, nu, rel, d, x), n, subs, wcov),
                      at_most_one_complete(n, subs, wdisj)),
                    abstract_xs_complete(n, nu, fam, rel, d, k, tl, wt))

def abstract_decl_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +is_abs: Bool,
    +h: {Logic.imp_bool(is_abs, abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu))) == True{} : Bool}) ->
    AbstractDecl(n, nu, fam, rel, d, is_abs):
  match is_abs:
    case False{}: Unit{}
    case True{}: abstract_xs_sound(n, nu, fam, rel, d, nu, FinLib.indices(nu), h)

def abstract_decl_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +is_abs: Bool, w: AbstractDecl(n, nu, fam, rel, d, is_abs)) ->
    {Logic.imp_bool(is_abs, abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu))) == True{} : Bool}:
  match is_abs:
    case False{}: {==}
    case True{}: abstract_xs_complete(n, nu, fam, rel, d, nu, FinLib.indices(nu), w)

# Clauses 5 & 6 (Parents & References per decl via RowsUnique)
def opt_rows_unique_bool(+n: Nat, +nu: Nat, +opt: Maybe<&2, FinLib.At(n)>,
    +mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) -> Bool:
  match opt:
    case None{}: True{}
    case Some{_}: rows_unique_bool(nu, nu, mask, rows)

def OptRowsUnique(+n: Nat, +nu: Nat, +opt: Maybe<&2, FinLib.At(n)>,
    +mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) -> Data:
  match opt:
    case None{}: Unit
    case Some{_}: RowsUnique(nu, nu, mask, rows)

def opt_rows_unique_sound(+n: Nat, +nu: Nat, +opt: Maybe<&2, FinLib.At(n)>,
    +mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {opt_rows_unique_bool(n, nu, opt, mask, rows) == True{} : Bool}) ->
    OptRowsUnique(n, nu, opt, mask, rows):
  match opt:
    case None{}: Unit{}
    case Some{_}: rows_unique_sound(nu, nu, mask, rows, h)

def opt_rows_unique_complete(+n: Nat, +nu: Nat, +opt: Maybe<&2, FinLib.At(n)>,
    +mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    w: OptRowsUnique(n, nu, opt, mask, rows)) ->
    {opt_rows_unique_bool(n, nu, opt, mask, rows) == True{} : Bool}:
  match opt:
    case None{}: {==}
    case Some{_}: rows_unique_complete(nu, nu, mask, rows, w)

# Clause 7 (Keys per decl: uniqueness per (parent, target) on RefSetTo only)
def keys_ts(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          Bool.and(NatLib.is_le(FinLib.count_true(nu, key_fiber_mask(n, nu, rel, d, p, t)), 1n),
            keys_ts(n, nu, rel, d, p, k, tl))

def keys_ps(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)),
            keys_ps(n, nu, rel, d, k, tl))

def keys_ref_bool(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +rf: MCS.ReferenceTo<n>) -> Bool:
  match rf:
    case MCS.RefBasic{}: True{}
    case MCS.RefBagTo{_}: True{}
    case MCS.RefSetTo{_}: keys_ps(n, nu, rel, d, nu, FinLib.indices(nu))

def KeysTs(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          Logic.And(AtMostOneHit<nu, key_fiber_mask(n, nu, rel, d, p, t)>,
            KeysTs(n, nu, rel, d, p, k, tl))

def KeysPs(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Logic.And(KeysTs(n, nu, rel, d, p, nu, FinLib.indices(nu)),
            KeysPs(n, nu, rel, d, k, tl))

def KeysRef(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +rf: MCS.ReferenceTo<n>) -> Data:
  match rf:
    case MCS.RefBasic{}: Unit
    case MCS.RefBagTo{_}: Unit
    case MCS.RefSetTo{_}: KeysPs(n, nu, rel, d, nu, FinLib.indices(nu))

def keys_ts_sound(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m),
    +h: {keys_ts(n, nu, rel, d, p, m, ts) == True{} : Bool}) -> KeysTs(n, nu, rel, d, p, m, ts):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          +bt: Bool = NatLib.is_le(FinLib.count_true(nu, key_fiber_mask(n, nu, rel, d, p, t)), 1n)
          (at_most_one_sound(nu, key_fiber_mask(n, nu, rel, d, p, t),
             Logic.and_left(bt, keys_ts(n, nu, rel, d, p, k, tl), h)),
           keys_ts_sound(n, nu, rel, d, p, k, tl,
             Logic.and_right(bt, keys_ts(n, nu, rel, d, p, k, tl), h)))

def keys_ts_complete(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m),
    w: KeysTs(n, nu, rel, d, p, m, ts)) -> {keys_ts(n, nu, rel, d, p, m, ts) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          match w:
            case (wt, wr):
              Logic.and_join(NatLib.is_le(FinLib.count_true(nu, key_fiber_mask(n, nu, rel, d, p, t)), 1n),
                keys_ts(n, nu, rel, d, p, k, tl),
                at_most_one_complete(nu, key_fiber_mask(n, nu, rel, d, p, t), wt),
                keys_ts_complete(n, nu, rel, d, p, k, tl, wr))

def keys_ps_sound(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    +h: {keys_ps(n, nu, rel, d, m, ps) == True{} : Bool}) -> KeysPs(n, nu, rel, d, m, ps):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          (keys_ts_sound(n, nu, rel, d, p, nu, FinLib.indices(nu),
             Logic.and_left(keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)),
               keys_ps(n, nu, rel, d, k, tl), h)),
           keys_ps_sound(n, nu, rel, d, k, tl,
             Logic.and_right(keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)),
               keys_ps(n, nu, rel, d, k, tl), h)))

def keys_ps_complete(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    w: KeysPs(n, nu, rel, d, m, ps)) -> {keys_ps(n, nu, rel, d, m, ps) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          match w:
            case (wp, wr):
              Logic.and_join(keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)),
                keys_ps(n, nu, rel, d, k, tl),
                keys_ts_complete(n, nu, rel, d, p, nu, FinLib.indices(nu), wp),
                keys_ps_complete(n, nu, rel, d, k, tl, wr))

def keys_ref_sound(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +rf: MCS.ReferenceTo<n>,
    +h: {keys_ref_bool(n, nu, rel, d, rf) == True{} : Bool}) -> KeysRef(n, nu, rel, d, rf):
  match rf:
    case MCS.RefBasic{}: Unit{}
    case MCS.RefBagTo{_}: Unit{}
    case MCS.RefSetTo{_}: keys_ps_sound(n, nu, rel, d, nu, FinLib.indices(nu), h)

def keys_ref_complete(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +rf: MCS.ReferenceTo<n>, w: KeysRef(n, nu, rel, d, rf)) ->
    {keys_ref_bool(n, nu, rel, d, rf) == True{} : Bool}:
  match rf:
    case MCS.RefBasic{}: {==}
    case MCS.RefBagTo{_}: {==}
    case MCS.RefSetTo{_}: keys_ps_complete(n, nu, rel, d, nu, FinLib.indices(nu), w)

# Clause 8 (Multiplicities per decl: counting reference heads)
def mult_opt_bool(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{c}:
      rows_in_range_bool(nu, nu, MCS.multiplicity_of(n, fam, d),
        Groups.head_mask(n, nu, rel, c), contains_mat(n, nu, rel, d))

def MultOpt(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Data:
  match mp:
    case None{}: Unit
    case Some{c}:
      RowsInRange(nu, nu, MCS.multiplicity_of(n, fam, d),
        Groups.head_mask(n, nu, rel, c), contains_mat(n, nu, rel, d))

def mult_opt_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>,
    +h: {mult_opt_bool(n, nu, fam, rel, d, mp) == True{} : Bool}) ->
    MultOpt(n, nu, fam, rel, d, mp):
  match mp:
    case None{}: Unit{}
    case Some{c}:
      rows_in_range_sound(nu, nu, MCS.multiplicity_of(n, fam, d),
        Groups.head_mask(n, nu, rel, c), contains_mat(n, nu, rel, d), h)

def mult_opt_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>, w: MultOpt(n, nu, fam, rel, d, mp)) ->
    {mult_opt_bool(n, nu, fam, rel, d, mp) == True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{c}:
      rows_in_range_complete(nu, nu, MCS.multiplicity_of(n, fam, d),
        Groups.head_mask(n, nu, rel, c), contains_mat(n, nu, rel, d), w)

# Clause 9 (Groups per concrete decl via Groups.group_holds_bool / Groups.GroupHolds)
def GroupEmittedHolds(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +emitted: Bool) -> Data:
  match emitted:
    case False{}: Unit
    case True{}: Groups.GroupHolds(n, nu, core, rel, d)

def group_emitted_sound(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +emitted: Bool,
    +h: {Logic.imp_bool(emitted, Groups.group_holds_bool(n, nu, core, rel, d)) == True{} : Bool}) ->
    GroupEmittedHolds(n, nu, core, rel, d, emitted):
  match emitted:
    case False{}: Unit{}
    case True{}: Groups.group_holds_sound(n, nu, core, rel, d, h)

def group_emitted_complete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +emitted: Bool,
    w: GroupEmittedHolds(n, nu, core, rel, d, emitted)) ->
    {Logic.imp_bool(emitted, Groups.group_holds_bool(n, nu, core, rel, d)) == True{} : Bool}:
  match emitted:
    case False{}: {==}
    case True{}: Groups.group_holds_complete(n, nu, core, rel, d, w)

# Clause 10 (DeclarationDisjoint per decl: #87 super-comparability)
def disjoint_pair_bool(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +d2: FinLib.At(n)) -> Bool:
  Bool.or(
    Bool.or(Groups.ancestor_bool(n, fam, d1, d2), Groups.ancestor_bool(n, fam, d2, d1)),
    masks_disjoint_bool(nu, Groups.head_mask(n, nu, rel, d1), Groups.head_mask(n, nu, rel, d2)))

def disjoint_d2s(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match d2s:
        case FinLib.Cell{d2, tl}:
          Bool.and(disjoint_pair_bool(n, nu, fam, rel, d1, d2),
            disjoint_d2s(n, nu, fam, rel, d1, k, tl))

def DisjointPair(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +d2: FinLib.At(n)) -> Data:
  Logic.OrData(
    Logic.OrData(
      {Groups.ancestor_bool(n, fam, d1, d2) == True{} : Bool},
      {Groups.ancestor_bool(n, fam, d2, d1) == True{} : Bool}),
    MasksDisjoint(nu, Groups.head_mask(n, nu, rel, d1), Groups.head_mask(n, nu, rel, d2)))

def DisjointD2s(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match d2s:
        case FinLib.Cell{d2, tl}:
          Logic.And(DisjointPair(n, nu, fam, rel, d1, d2),
            DisjointD2s(n, nu, fam, rel, d1, k, tl))

def disjoint_pair_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +d2: FinLib.At(n),
    +h: {disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool}) ->
    DisjointPair(n, nu, fam, rel, d1, d2):
  +a12: Bool = Groups.ancestor_bool(n, fam, d1, d2)
  +a21: Bool = Groups.ancestor_bool(n, fam, d2, d1)
  +m1: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d1)
  +m2: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d2)
  Span.or_split_use(Bool.or(a12, a21), masks_disjoint_bool(nu, m1, m2),
    DisjointPair(n, nu, fam, rel, d1, d2), h,
    hanc => Inl{Logic.or_split(a12, a21, hanc)},
    hmd => Inr{vec_bool_eq_sound(nu, vec_and(nu, m1, m2), Groups.vec_false(nu), hmd)})

def disjoint_pair_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +d2: FinLib.At(n), w: DisjointPair(n, nu, fam, rel, d1, d2)) ->
    {disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool}:
  match w:
    case Inl{wa}:
      match wa:
        case Inl{h12}:
          +a12: Bool = Groups.ancestor_bool(n, fam, d1, d2)
          +a21: Bool = Groups.ancestor_bool(n, fam, d2, d1)
          +md: Bool = masks_disjoint_bool(nu, Groups.head_mask(n, nu, rel, d1), Groups.head_mask(n, nu, rel, d2))
          Logic.or_left_true(Bool.or(a12, a21), md, Logic.or_left_true(a12, a21, h12))
        case Inr{h21}:
          +a12: Bool = Groups.ancestor_bool(n, fam, d1, d2)
          +a21: Bool = Groups.ancestor_bool(n, fam, d2, d1)
          +md: Bool = masks_disjoint_bool(nu, Groups.head_mask(n, nu, rel, d1), Groups.head_mask(n, nu, rel, d2))
          Logic.or_left_true(Bool.or(a12, a21), md, Logic.or_right_true(a12, a21, h21))
    case Inr{hmd}:
      +a12: Bool = Groups.ancestor_bool(n, fam, d1, d2)
      +a21: Bool = Groups.ancestor_bool(n, fam, d2, d1)
      +m1: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d1)
      +m2: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d2)
      Logic.or_right_true(Bool.or(a12, a21), masks_disjoint_bool(nu, m1, m2),
        vec_bool_eq_complete(nu, vec_and(nu, m1, m2), Groups.vec_false(nu), hmd))

def disjoint_d2s_sound(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m),
    +h: {disjoint_d2s(n, nu, fam, rel, d1, m, d2s) == True{} : Bool}) ->
    DisjointD2s(n, nu, fam, rel, d1, m, d2s):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match d2s:
        case FinLib.Cell{d2, tl}:
          (disjoint_pair_sound(n, nu, fam, rel, d1, d2,
             Logic.and_left(disjoint_pair_bool(n, nu, fam, rel, d1, d2),
               disjoint_d2s(n, nu, fam, rel, d1, k, tl), h)),
           disjoint_d2s_sound(n, nu, fam, rel, d1, k, tl,
             Logic.and_right(disjoint_pair_bool(n, nu, fam, rel, d1, d2),
               disjoint_d2s(n, nu, fam, rel, d1, k, tl), h)))

def disjoint_d2s_complete(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m),
    w: DisjointD2s(n, nu, fam, rel, d1, m, d2s)) ->
    {disjoint_d2s(n, nu, fam, rel, d1, m, d2s) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match d2s:
        case FinLib.Cell{d2, tl}:
          match w:
            case (w2, wt):
              Logic.and_join(disjoint_pair_bool(n, nu, fam, rel, d1, d2),
                disjoint_d2s(n, nu, fam, rel, d1, k, tl),
                disjoint_pair_complete(n, nu, fam, rel, d1, d2, w2),
                disjoint_d2s_complete(n, nu, fam, rel, d1, k, tl, wt))

# ---------------------------------------------------------------------------
# Defunctionalized Declaration-Loop Dispatcher (shared by 9 per-decl clauses)
# ---------------------------------------------------------------------------

type DeclClause is Data:
  CTyped{}
  CInherits{}
  CAbstracts{}
  CParents{}
  CReferences{}
  CKeys{}
  CMultiplicity{}
  CGroups{}
  CDisjoint{}

def decl_clause_bool(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) -> Bool:
  match tag:
    case CTyped{}: typed_decl_bool(n, nu, MCS.core_family(n, core), rel, d)
    case CInherits{}: inherits_opt_bool(n, nu, rel, d, MCS.super_of(n, MCS.core_family(n, core), d))
    case CAbstracts{}:
      Logic.imp_bool(MCS.is_abstract_of(n, MCS.core_family(n, core), d),
        abstract_xs(n, nu, MCS.core_family(n, core), rel, d, nu, FinLib.indices(nu)))
    case CParents{}:
      opt_rows_unique_bool(n, nu, MCS.parent_of(n, MCS.core_family(n, core), d),
        Groups.head_mask(n, nu, rel, d), transpose_mat(nu, contains_mat(n, nu, rel, d)))
    case CReferences{}:
      opt_rows_unique_bool(n, nu,
        MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d)),
        Groups.head_mask(n, nu, rel, d), deref_mat(n, nu, rel, d))
    case CKeys{}: keys_ref_bool(n, nu, rel, d, MCS.reference_of(n, MCS.core_family(n, core), d))
    case CMultiplicity{}:
      mult_opt_bool(n, nu, MCS.core_family(n, core), rel, d,
        MCS.parent_of(n, MCS.core_family(n, core), d))
    case CGroups{}:
      Logic.imp_bool(Groups.group_emitted_bool(n, MCS.core_family(n, core), d),
        Groups.group_holds_bool(n, nu, core, rel, d))
    case CDisjoint{}: disjoint_d2s(n, nu, MCS.core_family(n, core), rel, d, n, FinLib.indices(n))

def DeclClauseValid(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n)) -> Data:
  match tag:
    case CTyped{}: TypedDecl(n, nu, MCS.core_family(n, core), rel, d)
    case CInherits{}: InheritsOpt(n, nu, rel, d, MCS.super_of(n, MCS.core_family(n, core), d))
    case CAbstracts{}:
      AbstractDecl(n, nu, MCS.core_family(n, core), rel, d,
        MCS.is_abstract_of(n, MCS.core_family(n, core), d))
    case CParents{}:
      OptRowsUnique(n, nu, MCS.parent_of(n, MCS.core_family(n, core), d),
        Groups.head_mask(n, nu, rel, d), transpose_mat(nu, contains_mat(n, nu, rel, d)))
    case CReferences{}:
      OptRowsUnique(n, nu,
        MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d)),
        Groups.head_mask(n, nu, rel, d), deref_mat(n, nu, rel, d))
    case CKeys{}: KeysRef(n, nu, rel, d, MCS.reference_of(n, MCS.core_family(n, core), d))
    case CMultiplicity{}:
      MultOpt(n, nu, MCS.core_family(n, core), rel, d,
        MCS.parent_of(n, MCS.core_family(n, core), d))
    case CGroups{}:
      GroupEmittedHolds(n, nu, core, rel, d,
        Groups.group_emitted_bool(n, MCS.core_family(n, core), d))
    case CDisjoint{}: DisjointD2s(n, nu, MCS.core_family(n, core), rel, d, n, FinLib.indices(n))

def decl_clause_sound(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    +h: {decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool}) ->
    DeclClauseValid(tag, n, nu, core, rel, d):
  match tag:
    case CTyped{}: typed_decl_sound(n, nu, MCS.core_family(n, core), rel, d, h)
    case CInherits{}:
      inherits_opt_sound(n, nu, rel, d, MCS.super_of(n, MCS.core_family(n, core), d), h)
    case CAbstracts{}:
      abstract_decl_sound(n, nu, MCS.core_family(n, core), rel, d,
        MCS.is_abstract_of(n, MCS.core_family(n, core), d), h)
    case CParents{}:
      opt_rows_unique_sound(n, nu, MCS.parent_of(n, MCS.core_family(n, core), d),
        Groups.head_mask(n, nu, rel, d), transpose_mat(nu, contains_mat(n, nu, rel, d)), h)
    case CReferences{}:
      opt_rows_unique_sound(n, nu,
        MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d)),
        Groups.head_mask(n, nu, rel, d), deref_mat(n, nu, rel, d), h)
    case CKeys{}:
      keys_ref_sound(n, nu, rel, d, MCS.reference_of(n, MCS.core_family(n, core), d), h)
    case CMultiplicity{}:
      mult_opt_sound(n, nu, MCS.core_family(n, core), rel, d,
        MCS.parent_of(n, MCS.core_family(n, core), d), h)
    case CGroups{}:
      group_emitted_sound(n, nu, core, rel, d,
        Groups.group_emitted_bool(n, MCS.core_family(n, core), d), h)
    case CDisjoint{}:
      disjoint_d2s_sound(n, nu, MCS.core_family(n, core), rel, d, n, FinLib.indices(n), h)

def decl_clause_complete(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    w: DeclClauseValid(tag, n, nu, core, rel, d)) ->
    {decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool}:
  match tag:
    case CTyped{}: typed_decl_complete(n, nu, MCS.core_family(n, core), rel, d, w)
    case CInherits{}:
      inherits_opt_complete(n, nu, rel, d, MCS.super_of(n, MCS.core_family(n, core), d), w)
    case CAbstracts{}:
      abstract_decl_complete(n, nu, MCS.core_family(n, core), rel, d,
        MCS.is_abstract_of(n, MCS.core_family(n, core), d), w)
    case CParents{}:
      opt_rows_unique_complete(n, nu, MCS.parent_of(n, MCS.core_family(n, core), d),
        Groups.head_mask(n, nu, rel, d), transpose_mat(nu, contains_mat(n, nu, rel, d)), w)
    case CReferences{}:
      opt_rows_unique_complete(n, nu,
        MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d)),
        Groups.head_mask(n, nu, rel, d), deref_mat(n, nu, rel, d), w)
    case CKeys{}:
      keys_ref_complete(n, nu, rel, d, MCS.reference_of(n, MCS.core_family(n, core), d), w)
    case CMultiplicity{}:
      mult_opt_complete(n, nu, MCS.core_family(n, core), rel, d,
        MCS.parent_of(n, MCS.core_family(n, core), d), w)
    case CGroups{}:
      group_emitted_complete(n, nu, core, rel, d,
        Groups.group_emitted_bool(n, MCS.core_family(n, core), d), w)
    case CDisjoint{}:
      disjoint_d2s_complete(n, nu, MCS.core_family(n, core), rel, d, n, FinLib.indices(n), w)

def all_decls_bool(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(decl_clause_bool(tag, n, nu, core, rel, d),
            all_decls_bool(tag, n, nu, core, rel, k, tl))

def AllDeclsValid(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Logic.And(DeclClauseValid(tag, n, nu, core, rel, d),
            AllDeclsValid(tag, n, nu, core, rel, k, tl))

def all_decls_sound(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {all_decls_bool(tag, n, nu, core, rel, m, ds) == True{} : Bool}) ->
    AllDeclsValid(tag, n, nu, core, rel, m, ds):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          (decl_clause_sound(tag, n, nu, core, rel, d,
             Logic.and_left(decl_clause_bool(tag, n, nu, core, rel, d),
               all_decls_bool(tag, n, nu, core, rel, k, tl), h)),
           all_decls_sound(tag, n, nu, core, rel, k, tl,
             Logic.and_right(decl_clause_bool(tag, n, nu, core, rel, d),
               all_decls_bool(tag, n, nu, core, rel, k, tl), h)))

def all_decls_complete(+tag: DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    w: AllDeclsValid(tag, n, nu, core, rel, m, ds)) ->
    {all_decls_bool(tag, n, nu, core, rel, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          match w:
            case (wd, wt):
              Logic.and_join(decl_clause_bool(tag, n, nu, core, rel, d),
                all_decls_bool(tag, n, nu, core, rel, k, tl),
                decl_clause_complete(tag, n, nu, core, rel, d, wd),
                all_decls_complete(tag, n, nu, core, rel, k, tl, wt))

# Public per-clause checkers and Data witness aliases.
# [impl->req~clafer-structural-satisfaction~1]
def typed_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CTyped{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def inherits_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CInherits{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def abstracts_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CAbstracts{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def parents_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CParents{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def references_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CReferences{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def keys_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CKeys{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def multiplicity_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CMultiplicity{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
# [impl->req~clafer-compile-groups~1]
def groups_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CGroups{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-structural-satisfaction~1]
def disjoint_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Bool:
  all_decls_bool(CDisjoint{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def TypedValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CTyped{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def InheritsValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CInherits{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def AbstractsValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CAbstracts{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def ParentsValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CParents{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def ReferencesValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CReferences{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def KeysValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CKeys{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def MultiplicitiesValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CMultiplicity{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# [impl->req~clafer-compile-groups~1]
def GroupsValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CGroups{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

def DisjointValid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +cand: FinCandidate<n, nu>) -> Data:
  AllDeclsValid(CDisjoint{}, n, nu, core, cand_rel(n, nu, cand), n, FinLib.indices(n))

# ---------------------------------------------------------------------------
# Bounded BFS containment reachability from cand.root (never follows deref)
# ---------------------------------------------------------------------------

def all_contains_from(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +p: FinLib.At(nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Groups.vec_or(nu, Groups.contains_row(n, nu, rel, d, p),
            all_contains_from(n, nu, rel, p, k, tl))

def reach_step_over(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +visited: FinLib.Vec(Bool, nu), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    FinLib.Vec(Bool, nu):
  match m:
    case 0n: visited
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Groups.vec_or(nu,
            Groups.select_row(nu, FinLib.get(Bool, nu, visited, p),
              all_contains_from(n, nu, rel, p, n, FinLib.indices(n))),
            reach_step_over(n, nu, rel, visited, k, tl))

def reach_iter(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +steps: Nat, +visited: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match steps:
    case 0n: visited
    case 1n+k:
      reach_iter(n, nu, rel, k, reach_step_over(n, nu, rel, visited, nu, FinLib.indices(nu)))

# [impl->req~clafer-structural-satisfaction~1]
def reachable_mask(+n: Nat, +nu: Nat, +cand: FinCandidate<n, nu>) -> FinLib.Vec(Bool, nu):
  reach_iter(n, nu, cand_rel(n, nu, cand), nu, singleton_mask(nu, cand_root(n, nu, cand)))

# [impl->req~clafer-structural-satisfaction~1]
def reaches_bool(+n: Nat, +nu: Nat, +cand: FinCandidate<n, nu>, +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, reachable_mask(n, nu, cand), x)

# [impl->req~clafer-structural-satisfaction~1]
def reachable_bool(+n: Nat, +nu: Nat, +cand: FinCandidate<n, nu>) -> Bool:
  FinLib.vec_all_true(nu, reachable_mask(n, nu, cand))

def reach_step_mono(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +visited: FinLib.Vec(Bool, nu), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    +x: FinLib.At(nu), +hx: {FinLib.get(Bool, nu, visited, x) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, reach_step_over(n, nu, rel, visited, m, ps), x) == True{} : Bool}:
  match m:
    case 0n: hx
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          +edge_row: FinLib.Vec(Bool, nu) =
            Groups.select_row(nu, FinLib.get(Bool, nu, visited, p),
              all_contains_from(n, nu, rel, p, n, FinLib.indices(n)))
          +rest: FinLib.Vec(Bool, nu) = reach_step_over(n, nu, rel, visited, k, tl)
          Equal.trans(Bool,
            FinLib.get(Bool, nu, Groups.vec_or(nu, edge_row, rest), x),
            Bool.or(FinLib.get(Bool, nu, edge_row, x), FinLib.get(Bool, nu, rest, x)),
            True{},
            get_vec_or(nu, edge_row, rest, x),
            Logic.or_right_true(FinLib.get(Bool, nu, edge_row, x), FinLib.get(Bool, nu, rest, x),
              reach_step_mono(n, nu, rel, visited, k, tl, x, hx)))

def reach_iter_mono(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +steps: Nat, +visited: FinLib.Vec(Bool, nu), +x: FinLib.At(nu),
    +hx: {FinLib.get(Bool, nu, visited, x) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, reach_iter(n, nu, rel, steps, visited), x) == True{} : Bool}:
  match steps:
    case 0n: hx
    case 1n+k:
      reach_iter_mono(n, nu, rel, k,
        reach_step_over(n, nu, rel, visited, nu, FinLib.indices(nu)), x,
        reach_step_mono(n, nu, rel, visited, nu, FinLib.indices(nu), x, hx))

# [proof->req~clafer-structural-satisfaction~1]
def root_reaches_bool(+n: Nat, +nu: Nat, +cand: FinCandidate<n, nu>) ->
    {reaches_bool(n, nu, cand, cand_root(n, nu, cand)) == True{} : Bool}:
  +r: FinLib.At(nu) = cand_root(n, nu, cand)
  reach_iter_mono(n, nu, cand_rel(n, nu, cand), nu, singleton_mask(nu, r), r,
    Equal.trans(Bool, FinLib.get(Bool, nu, singleton_mask(nu, r), r),
      FinLib.fin_eq(nu, r, r), True{},
      get_singleton_mask(nu, r, r), FinLib.fin_eq_refl(nu, r)))

# ---------------------------------------------------------------------------
# Combined 10-clause checker, StructuralValid witness record, and main theorems
# ---------------------------------------------------------------------------

# [impl->req~clafer-structural-satisfaction~1]
def structural_valid_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: FinCandidate<n, nu>) -> Bool:
  Bool.and(typed_bool(n, nu, core, cand),
    Bool.and(rooted_bool(n, nu, core, cand),
      Bool.and(inherits_bool(n, nu, core, cand),
        Bool.and(abstracts_bool(n, nu, core, cand),
          Bool.and(parents_bool(n, nu, core, cand),
            Bool.and(references_bool(n, nu, core, cand),
              Bool.and(keys_bool(n, nu, core, cand),
                Bool.and(multiplicity_bool(n, nu, core, cand),
                  Bool.and(groups_bool(n, nu, core, cand),
                    disjoint_bool(n, nu, core, cand))))))))))

# [impl->req~clafer-structural-satisfaction~1]
type StructuralValid<-n: Nat, -nu: Nat, -core: MCS.EffectiveCore<n>,
    -cand: FinCandidate<n, nu>> is Data:
  StructuralValid{
    +typed: TypedValid(n, nu, core, cand),
    +rooted: RootedValid(n, nu, core, cand),
    +inherits: InheritsValid(n, nu, core, cand),
    +abstracts: AbstractsValid(n, nu, core, cand),
    +parents: ParentsValid(n, nu, core, cand),
    +references: ReferencesValid(n, nu, core, cand),
    +keys: KeysValid(n, nu, core, cand),
    +multiplicities: MultiplicitiesValid(n, nu, core, cand),
    +groups: GroupsValid(n, nu, core, cand),
    +disjoint: DisjointValid(n, nu, core, cand)
  }

# [proof->req~clafer-structural-satisfaction~1]
def structural_valid_sound(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: FinCandidate<n, nu>,
    +h: {structural_valid_bool(n, nu, core, cand) == True{} : Bool}) ->
    StructuralValid<n, nu, core, cand>:
  +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
  +b1: Bool = typed_bool(n, nu, core, cand)
  +b2: Bool = rooted_bool(n, nu, core, cand)
  +b3: Bool = inherits_bool(n, nu, core, cand)
  +b4: Bool = abstracts_bool(n, nu, core, cand)
  +b5: Bool = parents_bool(n, nu, core, cand)
  +b6: Bool = references_bool(n, nu, core, cand)
  +b7: Bool = keys_bool(n, nu, core, cand)
  +b8: Bool = multiplicity_bool(n, nu, core, cand)
  +b9: Bool = groups_bool(n, nu, core, cand)
  +b10: Bool = disjoint_bool(n, nu, core, cand)
  +r9: Bool = Bool.and(b9, b10)
  +r8: Bool = Bool.and(b8, r9)
  +r7: Bool = Bool.and(b7, r8)
  +r6: Bool = Bool.and(b6, r7)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h2: {r2 == True{} : Bool} = Logic.and_right(b1, r2, h)
  +h3: {r3 == True{} : Bool} = Logic.and_right(b2, r3, h2)
  +h4: {r4 == True{} : Bool} = Logic.and_right(b3, r4, h3)
  +h5: {r5 == True{} : Bool} = Logic.and_right(b4, r5, h4)
  +h6: {r6 == True{} : Bool} = Logic.and_right(b5, r6, h5)
  +h7: {r7 == True{} : Bool} = Logic.and_right(b6, r7, h6)
  +h8: {r8 == True{} : Bool} = Logic.and_right(b7, r8, h7)
  +h9: {r9 == True{} : Bool} = Logic.and_right(b8, r9, h8)
  StructuralValid{
    all_decls_sound(CTyped{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b1, r2, h)),
    rooted_sound(n, nu, core, cand, Logic.and_left(b2, r3, h2)),
    all_decls_sound(CInherits{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b3, r4, h3)),
    all_decls_sound(CAbstracts{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b4, r5, h4)),
    all_decls_sound(CParents{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b5, r6, h5)),
    all_decls_sound(CReferences{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b6, r7, h6)),
    all_decls_sound(CKeys{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b7, r8, h7)),
    all_decls_sound(CMultiplicity{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b8, r9, h8)),
    all_decls_sound(CGroups{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_left(b9, b10, h9)),
    all_decls_sound(CDisjoint{}, n, nu, core, rel, n, FinLib.indices(n), Logic.and_right(b9, b10, h9))
  }

# [proof->req~clafer-structural-satisfaction~1]
def structural_valid_complete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: FinCandidate<n, nu>,
    v: StructuralValid<n, nu, core, cand>) ->
    {structural_valid_bool(n, nu, core, cand) == True{} : Bool}:
  match v:
    case StructuralValid{w1, w2, w3, w4, w5, w6, w7, w8, w9, w10}:
      +rel: Groups.RelConfig<n, nu> = cand_rel(n, nu, cand)
      +b1: Bool = typed_bool(n, nu, core, cand)
      +b2: Bool = rooted_bool(n, nu, core, cand)
      +b3: Bool = inherits_bool(n, nu, core, cand)
      +b4: Bool = abstracts_bool(n, nu, core, cand)
      +b5: Bool = parents_bool(n, nu, core, cand)
      +b6: Bool = references_bool(n, nu, core, cand)
      +b7: Bool = keys_bool(n, nu, core, cand)
      +b8: Bool = multiplicity_bool(n, nu, core, cand)
      +b9: Bool = groups_bool(n, nu, core, cand)
      +b10: Bool = disjoint_bool(n, nu, core, cand)
      +r9: Bool = Bool.and(b9, b10)
      +r8: Bool = Bool.and(b8, r9)
      +r7: Bool = Bool.and(b7, r8)
      +r6: Bool = Bool.and(b6, r7)
      +r5: Bool = Bool.and(b5, r6)
      +r4: Bool = Bool.and(b4, r5)
      +r3: Bool = Bool.and(b3, r4)
      +r2: Bool = Bool.and(b2, r3)
      Logic.and_join(b1, r2, all_decls_complete(CTyped{}, n, nu, core, rel, n, FinLib.indices(n), w1),
        Logic.and_join(b2, r3, rooted_complete(n, nu, core, cand, w2),
          Logic.and_join(b3, r4, all_decls_complete(CInherits{}, n, nu, core, rel, n, FinLib.indices(n), w3),
            Logic.and_join(b4, r5, all_decls_complete(CAbstracts{}, n, nu, core, rel, n, FinLib.indices(n), w4),
              Logic.and_join(b5, r6, all_decls_complete(CParents{}, n, nu, core, rel, n, FinLib.indices(n), w5),
                Logic.and_join(b6, r7, all_decls_complete(CReferences{}, n, nu, core, rel, n, FinLib.indices(n), w6),
                  Logic.and_join(b7, r8, all_decls_complete(CKeys{}, n, nu, core, rel, n, FinLib.indices(n), w7),
                    Logic.and_join(b8, r9, all_decls_complete(CMultiplicity{}, n, nu, core, rel, n, FinLib.indices(n), w8),
                      Logic.and_join(b9, b10,
                        all_decls_complete(CGroups{}, n, nu, core, rel, n, FinLib.indices(n), w9),
                        all_decls_complete(CDisjoint{}, n, nu, core, rel, n, FinLib.indices(n), w10))))))))))
