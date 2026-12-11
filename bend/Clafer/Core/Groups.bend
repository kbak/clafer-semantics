import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../DPGraph/Span.bend as Span
import ../../DPGraph/Predicates.bend as Predicates
import ./MCS.bend as MCS

# Effective Clafer group semantics over finite relational configurations:
# reflexive-transitive super ancestry, D6 set-union child-object masks across
# own and inherited containment fibers, naive per-declaration sum contrast,
# concrete group emission, empty/direct reduction laws, and constructive
# soundness/completeness against DPGraph.Predicates.InRange and CountInRange
# (SoSyM §4.2.1, §6.2.2, Appendix 3, accepted D6).

# ---------------------------------------------------------------------------
# Relational configurations over declaration index At(n) and universe At(nu)
# ---------------------------------------------------------------------------

# [impl->req~clafer-compile-groups~1]
type RelConfig<-n: Nat, -nu: Nat> is Data:
  RelConfig{
    +head: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +deref: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)
  }

def cfg_head(-n: Nat, -nu: Nat, cfg: RelConfig<n, nu>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), n):
  match cfg:
    case RelConfig{hd, _, _}: hd

def cfg_contains(-n: Nat, -nu: Nat, cfg: RelConfig<n, nu>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n):
  match cfg:
    case RelConfig{_, ct, _}: ct

def cfg_deref(-n: Nat, -nu: Nat, cfg: RelConfig<n, nu>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n):
  match cfg:
    case RelConfig{_, _, dr}: dr

def head_mask(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>, +d: FinLib.At(n)) ->
    FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), n, cfg_head(n, nu, cfg), d)

def in_head(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, head_mask(n, nu, cfg, d), x)

def contains_row(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), nu,
    FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, cfg_contains(n, nu, cfg), d), x)

def contains_at(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu), +y: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, contains_row(n, nu, cfg, d, x), y)

def deref_row(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), nu,
    FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, cfg_deref(n, nu, cfg), d), x)

def deref_at(+n: Nat, +nu: Nat, +cfg: RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu), +y: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, deref_row(n, nu, cfg, d, x), y)

# ---------------------------------------------------------------------------
# Reflexive-transitive super hierarchy (canonical definition reused by V2-05)
# ---------------------------------------------------------------------------

# [impl->req~clafer-compile-groups~1]
def ancestor_step(+n: Nat, +fam: MCS.Family<n>, +steps: Nat,
    +mp: Maybe<&2, FinLib.At(n)>, +s: FinLib.At(n)) -> Bool:
  match steps:
    case 0n:
      match mp:
        case None{}: False{}
        case Some{p}: FinLib.fin_eq(n, p, s)
    case 1n+k:
      match mp:
        case None{}: False{}
        case Some{p}:
          Bool.or(FinLib.fin_eq(n, p, s),
            ancestor_step(n, fam, k, MCS.super_of(n, fam, p), s))

# Reflexive transitive closure of `super` in `n` steps over At(n).
# [impl->req~clafer-compile-groups~1]
def ancestor_bool(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +s: FinLib.At(n)) -> Bool:
  ancestor_step(n, fam, n, Some{p}, s)

def ancestor_step_refl(+n: Nat, +fam: MCS.Family<n>, +steps: Nat, +p: FinLib.At(n)) ->
    {ancestor_step(n, fam, steps, Some{p}, p) == True{} : Bool}:
  match steps:
    case 0n: FinLib.fin_eq_refl(n, p)
    case 1n+k:
      Logic.or_left_true(FinLib.fin_eq(n, p, p),
        ancestor_step(n, fam, k, MCS.super_of(n, fam, p), p),
        FinLib.fin_eq_refl(n, p))

# [proof->req~clafer-compile-groups~1]
def ancestor_refl(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n)) ->
    {ancestor_bool(n, fam, p, p) == True{} : Bool}:
  ancestor_step_refl(n, fam, n, p)

# ---------------------------------------------------------------------------
# Boolean mask helpers, D6 set-union child masks, direct masks, and naive sum
# ---------------------------------------------------------------------------

def vec_false(+nu: Nat) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{False{}, vec_false(p)}

def vec_or(+nu: Nat, +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.or(ha, hb), vec_or(p, ta, tb)}

def select_row(+nu: Nat, +cond: Bool, +row: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match cond:
    case True{}: row
    case False{}: vec_false(nu)

def vec_or_false_l(+nu: Nat, +xs: FinLib.Vec(Bool, nu)) ->
    {vec_or(nu, vec_false(nu), xs) == xs : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{hd, t},
            vec_or(p, vec_false(p), tl), tl,
            vec_or_false_l(p, tl))

def vec_or_congr(+nu: Nat,
    +a1: FinLib.Vec(Bool, nu), +a2: FinLib.Vec(Bool, nu),
    +b1: FinLib.Vec(Bool, nu), +b2: FinLib.Vec(Bool, nu),
    ea: {a1 == a2 : FinLib.Vec(Bool, nu)},
    eb: {b1 == b2 : FinLib.Vec(Bool, nu)}) ->
    {vec_or(nu, a1, b1) == vec_or(nu, a2, b2) : FinLib.Vec(Bool, nu)}:
  Equal.trans(FinLib.Vec(Bool, nu),
    vec_or(nu, a1, b1), vec_or(nu, a2, b1), vec_or(nu, a2, b2),
    Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), x => vec_or(nu, x, b1), a1, a2, ea),
    Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), y => vec_or(nu, a2, y), b1, b2, eb))

def count_true_vec_false(+nu: Nat) -> {FinLib.count_true(nu, vec_false(nu)) == 0n : Nat}:
  match nu:
    case 0n: {==}
    case 1n+p: count_true_vec_false(p)

def parent_is_direct_maybe(+n: Nat, +p: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: False{}
    case Some{a}: FinLib.fin_eq(n, a, p)

def parent_is_direct(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +c: FinLib.At(n)) -> Bool:
  parent_is_direct_maybe(n, p, MCS.parent_of(n, fam, c))

def parent_is_ancestor_maybe(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: False{}
    case Some{a}: ancestor_bool(n, fam, p, a)

def parent_is_ancestor(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +c: FinLib.At(n)) -> Bool:
  parent_is_ancestor_maybe(n, fam, p, MCS.parent_of(n, fam, c))

def direct_child_objects_mask_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: vec_false(nu)
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          vec_or(nu,
            select_row(nu, parent_is_direct(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
            direct_child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl))

# Direct-only child-object mask (own children with parent(c) == Some{p}).
# [impl->req~clafer-compile-groups~1]
def direct_child_objects_mask(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  direct_child_objects_mask_over(n, nu, fam, cfg, p, x, n, FinLib.indices(n))

def child_objects_mask_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: vec_false(nu)
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          vec_or(nu,
            select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
            child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl))

# D6 set union across own and inherited child heads at one parent object x.
# [impl->req~clafer-compile-groups~1]
def child_objects_mask(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  child_objects_mask_over(n, nu, fam, cfg, p, x, n, FinLib.indices(n))

def sum_child_counts_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Nat:
  match m:
    case 0n: 0n
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Nat.add(
            FinLib.count_true(nu,
              select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x))),
            sum_child_counts_over(n, nu, fam, cfg, p, x, k, tl))

# Naive per-declaration sum (mutation contrast to D6 union deduplication).
def sum_child_counts(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu)) -> Nat:
  sum_child_counts_over(n, nu, fam, cfg, p, x, n, FinLib.indices(n))

# ---------------------------------------------------------------------------
# Group satisfaction checkers, naive-sum variant, and concrete emission rule
# ---------------------------------------------------------------------------

def group_holds_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(
            Logic.imp_bool(
              in_head(n, nu, cfg, p, x),
              NatLib.in_range_bool(
                MCS.group_of(n, core, p),
                FinLib.count_true(nu,
                  child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x)))),
            group_holds_over(n, nu, core, cfg, p, k, tl))

# [impl->req~clafer-compile-groups~1]
def group_holds_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n)) -> Bool:
  group_holds_over(n, nu, core, cfg, p, nu, FinLib.indices(nu))

def group_holds_sum_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(
            Logic.imp_bool(
              in_head(n, nu, cfg, p, x),
              NatLib.in_range_bool(
                MCS.group_of(n, core, p),
                sum_child_counts(n, nu, MCS.core_family(n, core), cfg, p, x))),
            group_holds_sum_over(n, nu, core, cfg, p, k, tl))

def group_holds_sum_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n)) -> Bool:
  group_holds_sum_over(n, nu, core, cfg, p, nu, FinLib.indices(nu))

# One generated group formula for every concrete context (including empty groups).
# [impl->req~clafer-compile-groups~1]
def group_emitted_bool(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n)) -> Bool:
  Bool.not(MCS.is_abstract_of(n, fam, p))

# ---------------------------------------------------------------------------
# Proof 1: empty_group_holds_iff
# ---------------------------------------------------------------------------

def no_group_children_over(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(Bool.not(parent_is_ancestor(n, fam, p, c)),
            no_group_children_over(n, fam, p, k, tl))

def no_group_children_bool(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n)) -> Bool:
  no_group_children_over(n, fam, p, n, FinLib.indices(n))

def child_objects_mask_empty_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m),
    +hempty: {no_group_children_over(n, fam, p, m, cs) == True{} : Bool}) ->
    {child_objects_mask_over(n, nu, fam, cfg, p, x, m, cs) == vec_false(nu) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          +hnot: {Bool.not(parent_is_ancestor(n, fam, p, c)) == True{} : Bool} =
            Logic.and_left(Bool.not(parent_is_ancestor(n, fam, p, c)),
              no_group_children_over(n, fam, p, k, tl), hempty)
          +hfalse: {parent_is_ancestor(n, fam, p, c) == False{} : Bool} =
            Logic.not_true_to_false(parent_is_ancestor(n, fam, p, c), hnot)
          +htl: {no_group_children_over(n, fam, p, k, tl) == True{} : Bool} =
            Logic.and_right(Bool.not(parent_is_ancestor(n, fam, p, c)),
              no_group_children_over(n, fam, p, k, tl), hempty)
          +ehead: {select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x)) ==
                   vec_false(nu) : FinLib.Vec(Bool, nu)} =
            Equal.cong(Bool, FinLib.Vec(Bool, nu),
              b => select_row(nu, b, contains_row(n, nu, cfg, c, x)),
              parent_is_ancestor(n, fam, p, c), False{}, hfalse)
          +etail: {child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl) == vec_false(nu) :
                   FinLib.Vec(Bool, nu)} =
            child_objects_mask_empty_over(n, nu, fam, cfg, p, x, k, tl, htl)
          Equal.trans(FinLib.Vec(Bool, nu),
            vec_or(nu,
              select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
              child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl)),
            vec_or(nu, vec_false(nu), vec_false(nu)),
            vec_false(nu),
            vec_or_congr(nu,
              select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
              vec_false(nu),
              child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl),
              vec_false(nu),
              ehead, etail),
            vec_or_false_l(nu, vec_false(nu)))

def child_objects_mask_empty(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +hempty: {no_group_children_bool(n, fam, p) == True{} : Bool}) ->
    {child_objects_mask(n, nu, fam, cfg, p, x) == vec_false(nu) : FinLib.Vec(Bool, nu)}:
  child_objects_mask_empty_over(n, nu, fam, cfg, p, x, n, FinLib.indices(n), hempty)

def and_imp_eq_imp_or(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(Logic.imp_bool(a, c), Logic.imp_bool(b, c)) ==
     Logic.imp_bool(Bool.or(a, b), c) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def vec_any_indexed(+nu: Nat, +m: Nat, +hm: FinLib.Vec(Bool, nu),
    +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: False{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.or(FinLib.get(Bool, nu, hm, x), vec_any_indexed(nu, k, hm, tl))

def vec_any_indexed_map_next(+p: Nat, +m: Nat, +hd: Bool, +tl: FinLib.Vec(Bool, p),
    +ys: FinLib.Vec(FinLib.At(p), m)) ->
    {vec_any_indexed(1n+p, m, FinLib.Cell{hd, tl}, FinLib.vec_map_next(p, m, ys)) ==
     vec_any_indexed(p, m, tl, ys) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ys:
        case FinLib.Cell{y, rest}:
          Equal.cong(Bool, Bool, b => Bool.or(FinLib.get(Bool, p, tl, y), b),
            vec_any_indexed(1n+p, k, FinLib.Cell{hd, tl}, FinLib.vec_map_next(p, k, rest)),
            vec_any_indexed(p, k, tl, rest),
            vec_any_indexed_map_next(p, k, hd, tl, rest))

def vec_any_indexed_indices(+nu: Nat, +hm: FinLib.Vec(Bool, nu)) ->
    {vec_any_indexed(nu, nu, hm, FinLib.indices(nu)) == FinLib.vec_any_true(nu, hm) : Bool}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match hm:
        case FinLib.Cell{hd, tl}:
          Equal.cong(Bool, Bool, b => Bool.or(hd, b),
            vec_any_indexed(1n+p, p, FinLib.Cell{hd, tl},
              FinLib.vec_map_next(p, p, FinLib.indices(p))),
            FinLib.vec_any_true(p, tl),
            Equal.trans(Bool,
              vec_any_indexed(1n+p, p, FinLib.Cell{hd, tl},
                FinLib.vec_map_next(p, p, FinLib.indices(p))),
              vec_any_indexed(p, p, tl, FinLib.indices(p)),
              FinLib.vec_any_true(p, tl),
              vec_any_indexed_map_next(p, p, hd, tl, FinLib.indices(p)),
              vec_any_indexed_indices(p, tl)))

def bool_and_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.and(a1, b1), Bool.and(a2, b1), Bool.and(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.and(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Bool.and(a2, y), b1, b2, eb))

def empty_group_holds_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +hempty: {no_group_children_bool(n, MCS.core_family(n, core), p) == True{} : Bool},
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {group_holds_over(n, nu, core, cfg, p, m, xs) ==
     Logic.imp_bool(vec_any_indexed(nu, m, head_mask(n, nu, cfg, p), xs),
       NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +r: NatLib.Range = MCS.group_of(n, core, p)
          +mask: FinLib.Vec(Bool, nu) = child_objects_mask(n, nu, fam, cfg, p, x)
          +cnt: Nat = FinLib.count_true(nu, mask)
          +hx: Bool = in_head(n, nu, cfg, p, x)
          +r0: Bool = NatLib.in_range_bool(r, 0n)
          +ecnt: {cnt == 0n : Nat} =
            Equal.trans(Nat, cnt, FinLib.count_true(nu, vec_false(nu)), 0n,
              Equal.cong(FinLib.Vec(Bool, nu), Nat, v => FinLib.count_true(nu, v),
                mask, vec_false(nu), child_objects_mask_empty(n, nu, fam, cfg, p, x, hempty)),
              count_true_vec_false(nu))
          +ehd: {Logic.imp_bool(hx, NatLib.in_range_bool(r, cnt)) == Logic.imp_bool(hx, r0) : Bool} =
            Equal.cong(Nat, Bool, c => Logic.imp_bool(hx, NatLib.in_range_bool(r, c)), cnt, 0n, ecnt)
          +any_tl: Bool = vec_any_indexed(nu, k, head_mask(n, nu, cfg, p), tl)
          Equal.trans(Bool,
            Bool.and(Logic.imp_bool(hx, NatLib.in_range_bool(r, cnt)),
              group_holds_over(n, nu, core, cfg, p, k, tl)),
            Bool.and(Logic.imp_bool(hx, r0), Logic.imp_bool(any_tl, r0)),
            Logic.imp_bool(Bool.or(hx, any_tl), r0),
            bool_and_congr(
              Logic.imp_bool(hx, NatLib.in_range_bool(r, cnt)), Logic.imp_bool(hx, r0),
              group_holds_over(n, nu, core, cfg, p, k, tl), Logic.imp_bool(any_tl, r0),
              ehd, empty_group_holds_over(n, nu, core, cfg, p, hempty, k, tl)),
            and_imp_eq_imp_or(hx, any_tl, r0))

# Empty group inventories have 0 children at every x in head(p), so
# group_holds_bool reduces to (head(p) nonempty -> in_range_bool(group(p), 0)).
# [proof->req~clafer-compile-groups~1]
def empty_group_holds_iff(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +hempty: {no_group_children_bool(n, MCS.core_family(n, core), p) == True{} : Bool}) ->
    {group_holds_bool(n, nu, core, cfg, p) ==
     Logic.imp_bool(FinLib.vec_any_true(nu, head_mask(n, nu, cfg, p)),
       NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)) : Bool}:
  Equal.trans(Bool,
    group_holds_over(n, nu, core, cfg, p, nu, FinLib.indices(nu)),
    Logic.imp_bool(vec_any_indexed(nu, nu, head_mask(n, nu, cfg, p), FinLib.indices(nu)),
      NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)),
    Logic.imp_bool(FinLib.vec_any_true(nu, head_mask(n, nu, cfg, p)),
      NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)),
    empty_group_holds_over(n, nu, core, cfg, p, hempty, nu, FinLib.indices(nu)),
    Equal.cong(Bool, Bool,
      b => Logic.imp_bool(b, NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)),
      vec_any_indexed(nu, nu, head_mask(n, nu, cfg, p), FinLib.indices(nu)),
      FinLib.vec_any_true(nu, head_mask(n, nu, cfg, p)),
      vec_any_indexed_indices(nu, head_mask(n, nu, cfg, p))))

# ---------------------------------------------------------------------------
# Proof 2: direct_group_agrees
# ---------------------------------------------------------------------------

def no_strict_ancestor_children_over(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(
            Logic.imp_bool(parent_is_ancestor(n, fam, p, c), parent_is_direct(n, fam, p, c)),
            no_strict_ancestor_children_over(n, fam, p, k, tl))

def no_strict_ancestor_children_bool(+n: Nat, +fam: MCS.Family<n>, +p: FinLib.At(n)) -> Bool:
  no_strict_ancestor_children_over(n, fam, p, n, FinLib.indices(n))

def parent_direct_implies_ancestor_maybe(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>,
    h: {parent_is_direct_maybe(n, p, mp) == True{} : Bool}) ->
    {parent_is_ancestor_maybe(n, fam, p, mp) == True{} : Bool}:
  match mp:
    case None{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case Some{a}:
      +ea: {a == p : FinLib.At(n)} = FinLib.fin_eq_sound(n, a, p, h)
      %Equal.sym(FinLib.At(n), a, p, ea) : {ancestor_bool(n, fam, p, _) == True{} : Bool}
      ancestor_refl(n, fam, p)

def parent_direct_implies_ancestor(+n: Nat, +fam: MCS.Family<n>,
    +p: FinLib.At(n), +c: FinLib.At(n),
    h: {parent_is_direct(n, fam, p, c) == True{} : Bool}) ->
    {parent_is_ancestor(n, fam, p, c) == True{} : Bool}:
  parent_direct_implies_ancestor_maybe(n, fam, p, MCS.parent_of(n, fam, c), h)

def direct_group_agrees_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m),
    +hno_inh: {no_strict_ancestor_children_over(n, fam, p, m, cs) == True{} : Bool}) ->
    {child_objects_mask_over(n, nu, fam, cfg, p, x, m, cs) ==
     direct_child_objects_mask_over(n, nu, fam, cfg, p, x, m, cs) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          +himp: {Logic.imp_bool(parent_is_ancestor(n, fam, p, c),
                    parent_is_direct(n, fam, p, c)) == True{} : Bool} =
            Logic.and_left(
              Logic.imp_bool(parent_is_ancestor(n, fam, p, c), parent_is_direct(n, fam, p, c)),
              no_strict_ancestor_children_over(n, fam, p, k, tl), hno_inh)
          +htl: {no_strict_ancestor_children_over(n, fam, p, k, tl) == True{} : Bool} =
            Logic.and_right(
              Logic.imp_bool(parent_is_ancestor(n, fam, p, c), parent_is_direct(n, fam, p, c)),
              no_strict_ancestor_children_over(n, fam, p, k, tl), hno_inh)
          +eflag: {parent_is_ancestor(n, fam, p, c) == parent_is_direct(n, fam, p, c) : Bool} =
            Span.bool_eq_of_iff(
              parent_is_ancestor(n, fam, p, c),
              parent_is_direct(n, fam, p, c),
              ha => Logic.imp_sound(parent_is_ancestor(n, fam, p, c),
                      parent_is_direct(n, fam, p, c), himp, ha),
              hd => parent_direct_implies_ancestor(n, fam, p, c, hd))
          vec_or_congr(nu,
            select_row(nu, parent_is_ancestor(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
            select_row(nu, parent_is_direct(n, fam, p, c), contains_row(n, nu, cfg, c, x)),
            child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl),
            direct_child_objects_mask_over(n, nu, fam, cfg, p, x, k, tl),
            Equal.cong(Bool, FinLib.Vec(Bool, nu),
              b => select_row(nu, b, contains_row(n, nu, cfg, c, x)),
              parent_is_ancestor(n, fam, p, c),
              parent_is_direct(n, fam, p, c),
              eflag),
            direct_group_agrees_over(n, nu, fam, cfg, p, x, k, tl, htl))

# When no strict ancestor of p declares children, the full D6 union mask
# agrees identically with the direct-only child-object mask.
# [proof->req~clafer-compile-groups~1]
def direct_group_agrees(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +hno_inh: {no_strict_ancestor_children_bool(n, fam, p) == True{} : Bool}) ->
    {child_objects_mask(n, nu, fam, cfg, p, x) ==
     direct_child_objects_mask(n, nu, fam, cfg, p, x) : FinLib.Vec(Bool, nu)}:
  direct_group_agrees_over(n, nu, fam, cfg, p, x, n, FinLib.indices(n), hno_inh)

# ---------------------------------------------------------------------------
# Proof 3: group_holds_sound & group_holds_complete (InRange / CountInRange)
# ---------------------------------------------------------------------------

def GroupAtBool(+in_h: Bool, +r: NatLib.Range, +nu: Nat,
    +mask: FinLib.Vec(Bool, nu)) -> Data:
  match in_h:
    case False{}: Unit
    case True{}: Predicates.InRange<r, nu, mask>

def GroupAt(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu)) -> Data:
  GroupAtBool(
    in_head(n, nu, cfg, p, x),
    MCS.group_of(n, core, p),
    nu,
    child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x))

def GroupHoldsOver(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Logic.And(
            GroupAt(n, nu, core, cfg, p, x),
            GroupHoldsOver(n, nu, core, cfg, p, k, tl))

# Independent Data-kinded group meaning: every x in head(p) carries an
# explicit DPGraph.Predicates.InRange witness on its child_objects_mask.
# [impl->req~clafer-compile-groups~1]
def GroupHolds(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n)) -> Data:
  GroupHoldsOver(n, nu, core, cfg, p, nu, FinLib.indices(nu))

def group_at_bool_sound(+in_h: Bool, +r: NatLib.Range, +nu: Nat,
    +mask: FinLib.Vec(Bool, nu),
    +h: {Logic.imp_bool(in_h, NatLib.in_range_bool(r, FinLib.count_true(nu, mask))) == True{} : Bool}) ->
    GroupAtBool(in_h, r, nu, mask):
  match in_h:
    case False{}: Unit{}
    case True{}:
      Predicates.count_in_range_to_in_range(r, nu, mask,
        NatLib.in_range_sound(r, FinLib.count_true(nu, mask), h))

def group_at_bool_complete(+in_h: Bool, +r: NatLib.Range, +nu: Nat,
    +mask: FinLib.Vec(Bool, nu),
    +g: GroupAtBool(in_h, r, nu, mask)) ->
    {Logic.imp_bool(in_h, NatLib.in_range_bool(r, FinLib.count_true(nu, mask))) == True{} : Bool}:
  match in_h:
    case False{}: {==}
    case True{}:
      NatLib.in_range_complete(r, FinLib.count_true(nu, mask),
        Predicates.in_range_to_count_in_range(r, nu, mask, g))

def group_holds_sound_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {group_holds_over(n, nu, core, cfg, p, m, xs) == True{} : Bool}) ->
    GroupHoldsOver(n, nu, core, cfg, p, m, xs):
  match m:
    case 0n: Unit{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +r: NatLib.Range = MCS.group_of(n, core, p)
          +mask: FinLib.Vec(Bool, nu) =
            child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x)
          +bx: Bool = Logic.imp_bool(in_head(n, nu, cfg, p, x),
            NatLib.in_range_bool(r, FinLib.count_true(nu, mask)))
          +btl: Bool = group_holds_over(n, nu, core, cfg, p, k, tl)
          (group_at_bool_sound(in_head(n, nu, cfg, p, x), r, nu, mask,
             Logic.and_left(bx, btl, h)),
           group_holds_sound_over(n, nu, core, cfg, p, k, tl,
             Logic.and_right(bx, btl, h)))

# [proof->req~clafer-compile-groups~1]
def group_holds_sound(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +h: {group_holds_bool(n, nu, core, cfg, p) == True{} : Bool}) ->
    GroupHolds(n, nu, core, cfg, p):
  group_holds_sound_over(n, nu, core, cfg, p, nu, FinLib.indices(nu), h)

def group_holds_complete_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +gh: GroupHoldsOver(n, nu, core, cfg, p, m, xs)) ->
    {group_holds_over(n, nu, core, cfg, p, m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          match gh:
            case (gx, gtl):
              Logic.and_join(
                Logic.imp_bool(
                  in_head(n, nu, cfg, p, x),
                  NatLib.in_range_bool(
                    MCS.group_of(n, core, p),
                    FinLib.count_true(nu,
                      child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x)))),
                group_holds_over(n, nu, core, cfg, p, k, tl),
                group_at_bool_complete(
                  in_head(n, nu, cfg, p, x),
                  MCS.group_of(n, core, p),
                  nu,
                  child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x),
                  gx),
                group_holds_complete_over(n, nu, core, cfg, p, k, tl, gtl))

# [proof->req~clafer-compile-groups~1]
def group_holds_complete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +gh: GroupHolds(n, nu, core, cfg, p)) ->
    {group_holds_bool(n, nu, core, cfg, p) == True{} : Bool}:
  group_holds_complete_over(n, nu, core, cfg, p, nu, FinLib.indices(nu), gh)

# Extract per-object InRange / CountInRange witnesses at any x in head(p).
def group_holds_over_at(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +gh: GroupHoldsOver(n, nu, core, cfg, p, m, xs),
    +x: FinLib.At(nu),
    +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    GroupAt(n, nu, core, cfg, p, x):
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, GroupAt(n, nu, core, cfg, p, x))
    case 1n+k:
      match xs:
        case FinLib.Cell{y, tl}:
          match gh:
            case (gy, gtl):
              Span.or_split_use(
                FinLib.fin_eq(nu, x, y),
                Span.vec_mem_fin(nu, k, x, tl),
                GroupAt(n, nu, core, cfg, p, x),
                hmem,
                heq =>
                  +exy: {x == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, y, heq)
                  %Equal.sym(FinLib.At(nu), x, y, exy) : GroupAt(n, nu, core, cfg, p, _)
                  gy,
                hrest => group_holds_over_at(n, nu, core, cfg, p, k, tl, gtl, x, hrest))

def group_at_to_in_range(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n), +x: FinLib.At(nu),
    +hx: {in_head(n, nu, cfg, p, x) == True{} : Bool},
    +gx: GroupAt(n, nu, core, cfg, p, x)) ->
    Predicates.InRange<MCS.group_of(n, core, p), nu,
      child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x)>:
  %hx : GroupAtBool(_, MCS.group_of(n, core, p), nu,
          child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x))
  gx

def group_holds_in_range_at(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +gh: GroupHolds(n, nu, core, cfg, p),
    +x: FinLib.At(nu),
    +hx: {in_head(n, nu, cfg, p, x) == True{} : Bool}) ->
    Predicates.InRange<MCS.group_of(n, core, p), nu,
      child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x)>:
  group_at_to_in_range(n, nu, core, cfg, p, x, hx,
    group_holds_over_at(n, nu, core, cfg, p, nu, FinLib.indices(nu), gh, x,
      Span.vec_mem_indices(nu, x)))

def group_holds_count_in_range_at(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cfg: RelConfig<n, nu>, +p: FinLib.At(n),
    +gh: GroupHolds(n, nu, core, cfg, p),
    +x: FinLib.At(nu),
    +hx: {in_head(n, nu, cfg, p, x) == True{} : Bool}) ->
    NatLib.CountInRange<MCS.group_of(n, core, p),
      FinLib.count_true(nu,
        child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x))>:
  Predicates.in_range_to_count_in_range(
    MCS.group_of(n, core, p), nu,
    child_objects_mask(n, nu, MCS.core_family(n, core), cfg, p, x),
    group_holds_in_range_at(n, nu, core, cfg, p, gh, x, hx))
