import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics

# Shared behavioral identities, finite-lasso infinite traces, lifetime
# start/end boundaries, and pool-restricted structural state validation
# (Juodisius et al. §5 Definitions 1–3 and 5, pinned errata T1/T7/T11).
# Canonical Lean reference: Clafer/Behavioral/{Trace,Lasso,LassoValidation}.lean.

# ---------------------------------------------------------------------------
# Finite-lasso slot indexing over At(1n+last)
# ---------------------------------------------------------------------------

def lift_fin_succ_opt(-p: Nat, +res: Maybe<&2, FinLib.At(1n+p)>) ->
    Maybe<&2, FinLib.At(1n+(1n+p))>:
  match res:
    case None{}: None{}
    case Some{nxt}: Some{FinLib.NextIndex{nxt}}

# [impl->req~behavioral-traces~1]
def fin_succ_opt(+last: Nat, +i: FinLib.At(1n+last)) -> Maybe<&2, FinLib.At(1n+last)>:
  match last:
    case 0n:
      match i:
        case FinLib.ZeroIndex{}: None{}
        case FinLib.NextIndex{e}: Empty.absurd(Maybe<&2, FinLib.At(1n)>, e)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: Some{FinLib.NextIndex{FinLib.ZeroIndex{}}}
        case FinLib.NextIndex{j}: lift_fin_succ_opt(p, fin_succ_opt(p, j))

def slot_step_from(-last: Nat, +loop: FinLib.At(1n+last),
    +res: Maybe<&2, FinLib.At(1n+last)>) -> FinLib.At(1n+last):
  match res:
    case None{}: loop
    case Some{nxt}: nxt

# Advances slot i by 1 while i < last, otherwise jumps to loop (Lasso.next).
# [impl->req~behavioral-traces~1]
def slot_step(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(1n+last)) -> FinLib.At(1n+last):
  slot_step_from(last, loop, fin_succ_opt(last, i))

# Infinite unfolding index of a nonempty finite lasso at natural time t.
# [impl->req~behavioral-traces~1]
def slot_at(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) -> FinLib.At(1n+last):
  match t:
    case 0n: FinLib.ZeroIndex{}
    case 1n+p: slot_step(last, loop, slot_at(last, loop, p))

def at_one_eq_zero(+i: FinLib.At(1n)) -> {i == FinLib.ZeroIndex{} : FinLib.At(1n)}:
  match i:
    case FinLib.ZeroIndex{}: {==}
    case FinLib.NextIndex{e}:
      Empty.absurd({FinLib.NextIndex{e} == FinLib.ZeroIndex{} : FinLib.At(1n)}, e)

# ---------------------------------------------------------------------------
# Shared static Identities and finite-lasso LassoTrace (100% Data-first)
# ---------------------------------------------------------------------------

# Time-independent identity pool: synthetic root, static declaration head
# memberships (super-closed), and fixed static parent assignment.
# [impl->req~behavioral-identities~1]
type Identities<-n: Nat, -nu: Nat> is Data:
  Identities{
    +root: FinLib.At(nu),
    +head: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +parent: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu)
  }

def ids_root(-n: Nat, -nu: Nat, ids: Identities<n, nu>) -> FinLib.At(nu):
  match ids:
    case Identities{r, _, _}: r

def ids_head(-n: Nat, -nu: Nat, ids: Identities<n, nu>) -> FinLib.Vec(FinLib.Vec(Bool, nu), n):
  match ids:
    case Identities{_, hd, _}: hd

def ids_parent(-n: Nat, -nu: Nat, ids: Identities<n, nu>) ->
    FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu):
  match ids:
    case Identities{_, _, par}: par

# Nonempty finite-lasso trace of length 1n+last over declaration index At(n)
# and shared identity pool At(nu).
# [impl->req~behavioral-traces~1]
type LassoTrace<-n: Nat, -nu: Nat, -last: Nat> is Data:
  LassoTrace{
    +ids: Identities<n, nu>,
    +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +deref: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), 1n+last)
  }

def trace_ids(-n: Nat, -nu: Nat, -last: Nat, tr: LassoTrace<n, nu, last>) -> Identities<n, nu>:
  match tr:
    case LassoTrace{ids, _, _, _}: ids

def trace_loop(-n: Nat, -nu: Nat, -last: Nat, tr: LassoTrace<n, nu, last>) -> FinLib.At(1n+last):
  match tr:
    case LassoTrace{_, lp, _, _}: lp

def trace_live(-n: Nat, -nu: Nat, -last: Nat, tr: LassoTrace<n, nu, last>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match tr:
    case LassoTrace{_, _, lv, _}: lv

def trace_deref(-n: Nat, -nu: Nat, -last: Nat, tr: LassoTrace<n, nu, last>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), 1n+last):
  match tr:
    case LassoTrace{_, _, _, dr}: dr

# ---------------------------------------------------------------------------
# Time-indexed presence, lifetime starts/ends, ownership, and dereferencing
# ---------------------------------------------------------------------------

# [impl->req~behavioral-traces~1]
def live_mask_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>, +t: Nat) ->
    FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
    trace_live(n, nu, last, tr),
    slot_at(last, trace_loop(n, nu, last, tr), t))

# [impl->req~behavioral-traces~1]
def is_live_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, live_mask_at(n, nu, last, tr, t), x)

# T7: time zero is a birth when live; every absent-to-live edge is another.
# [impl->req~behavioral-traces~1]
def starts_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu)) -> Bool:
  match t:
    case 0n: is_live_at(n, nu, last, tr, 0n, x)
    case 1n+p:
      Bool.and(is_live_at(n, nu, last, tr, 1n+p, x),
        Bool.not(is_live_at(n, nu, last, tr, p, x)))

# Last live state before absence; permanent lives never end.
# [impl->req~behavioral-traces~1]
def ends_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu)) -> Bool:
  Bool.and(is_live_at(n, nu, last, tr, t, x),
    Bool.not(is_live_at(n, nu, last, tr, 1n+t, x)))

# Actual ownership at time t (both endpoints live + static parent assignment).
# [impl->req~behavioral-identities~1]
def parent_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +p: FinLib.At(nu), +x: FinLib.At(nu)) -> Bool:
  Bool.and(is_live_at(n, nu, last, tr, t, x),
    Bool.and(is_live_at(n, nu, last, tr, t, p),
      MCS.maybe_fin_eq(nu,
        FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, ids_parent(n, nu, trace_ids(n, nu, last, tr)), x),
        Some{p})))

# Raw dereference entry at time t (never silently filtered).
# [impl->req~behavioral-traces~1]
def deref_at(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +d: FinLib.At(n), +x: FinLib.At(nu), +y: FinLib.At(nu)) -> Bool:
  +s: FinLib.At(1n+last) = slot_at(last, trace_loop(n, nu, last, tr), t)
  +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n) =
    FinLib.get(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), 1n+last,
      trace_deref(n, nu, last, tr), s)
  FinLib.get(Bool, nu,
    FinLib.get(FinLib.Vec(Bool, nu), nu,
      FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, dr, d), x), y)

# ---------------------------------------------------------------------------
# Static identity validation (matches Clafer.Behavioral.Identities.Valid)
# ---------------------------------------------------------------------------

def zero_mat_rows(+m: Nat, +nu: Nat) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k: FinLib.Cell{Groups.vec_false(nu), zero_mat_rows(k, nu)}

def zero_mats(+n: Nat, +nu: Nat) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+k: FinLib.Cell{zero_mat_rows(nu, nu), zero_mats(k, nu)}

# Head-only FinCandidate view of static identities for reusing Semantics checks.
def ids_head_cand(+n: Nat, +nu: Nat, +ids: Identities<n, nu>) -> Semantics.FinCandidate<n, nu>:
  Semantics.FinCandidate{
    ids_root(n, nu, ids),
    Groups.RelConfig{ids_head(n, nu, ids), zero_mats(n, nu), zero_mats(n, nu)}
  }

def id_parent_typed_opt(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +p: FinLib.At(nu), +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: MCS.is_abstract_of(n, fam, d)
    case Some{c}:
      FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), n, ids_head(n, nu, ids), c), p)

def id_parent_typed_decl(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +x: FinLib.At(nu), +p: FinLib.At(nu), +d: FinLib.At(n)) -> Bool:
  Logic.imp_bool(
    FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), n, ids_head(n, nu, ids), d), x),
    id_parent_typed_opt(n, nu, fam, ids, p, d, MCS.parent_of(n, fam, d)))

def id_parent_typed_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +x: FinLib.At(nu), +p: FinLib.At(nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(id_parent_typed_decl(n, nu, fam, ids, x, p, d),
            id_parent_typed_over(n, nu, fam, ids, x, p, k, tl))

def id_parent_check_opt(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +x: FinLib.At(nu), +mp: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match mp:
    case None{}: FinLib.fin_eq(nu, x, ids_root(n, nu, ids))
    case Some{p}:
      Bool.and(
        Bool.not(FinLib.fin_eq(nu, x, ids_root(n, nu, ids))),
        id_parent_typed_over(n, nu, fam, ids, x, p, n, FinLib.indices(n)))

def id_parents_over(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(
            id_parent_check_opt(n, nu, fam, ids, x,
              FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, ids_parent(n, nu, ids), x)),
            id_parents_over(n, nu, fam, ids, k, tl))

# [impl->req~behavioral-identities~1]
def identities_valid_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +ids: Identities<n, nu>) -> Bool:
  +hc: Semantics.FinCandidate<n, nu> = ids_head_cand(n, nu, ids)
  Bool.and(Semantics.rooted_bool(n, nu, core, hc),
    Bool.and(Semantics.inherits_bool(n, nu, core, hc),
      Bool.and(Semantics.abstracts_bool(n, nu, core, hc),
        Bool.and(Semantics.disjoint_bool(n, nu, core, hc),
          id_parents_over(n, nu, MCS.core_family(n, core), ids, nu, FinLib.indices(nu))))))

# ---------------------------------------------------------------------------
# Pool-restricted relational presentation per slot and trace validity
# ---------------------------------------------------------------------------

def intersect_heads(+m: Nat, +nu: Nat, +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +lv: FinLib.Vec(Bool, nu)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match heads:
        case FinLib.Cell{hm, tl}:
          FinLib.Cell{Semantics.vec_and(nu, hm, lv), intersect_heads(k, nu, tl, lv)}

def contains_entry(+nu: Nat, +has_par: Bool, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu), +p: FinLib.At(nu), +x: FinLib.At(nu)) -> Bool:
  Bool.and(has_par,
    Bool.and(FinLib.get(Bool, nu, lv, p),
      Bool.and(FinLib.get(Bool, nu, lv, x),
        Bool.and(
          MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p}),
          FinLib.get(Bool, nu, hd_d, x)))))

def build_contains_row(+nu: Nat, +has_par: Bool, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu), +p: FinLib.At(nu),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          FinLib.Cell{contains_entry(nu, has_par, lv, par_vec, hd_d, p, x),
            build_contains_row(nu, has_par, lv, par_vec, hd_d, p, k, tl)}

def build_contains_mat(+nu: Nat, +has_par: Bool, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          FinLib.Cell{
            build_contains_row(nu, has_par, lv, par_vec, hd_d, p, nu, FinLib.indices(nu)),
            build_contains_mat(nu, has_par, lv, par_vec, hd_d, k, tl)}

def build_contains_all(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +lv: FinLib.Vec(Bool, nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          FinLib.Cell{
            build_contains_mat(nu,
              Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d)),
              lv, ids_parent(n, nu, ids),
              FinLib.get(FinLib.Vec(Bool, nu), n, ids_head(n, nu, ids), d),
              nu, FinLib.indices(nu)),
            build_contains_all(n, nu, fam, ids, lv, k, tl)}

# Pool presentation at slot s (Clafer.Behavioral.Trace.raw / Lasso.candidate).
# Head and containment are restricted to live[s]; deref[s] is retained literally.
# [impl->req~behavioral-snapshot-bridge~1]
def raw_rel_at_slot(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +s: FinLib.At(1n+last)) -> Groups.RelConfig<n, nu>:
  +ids: Identities<n, nu> = trace_ids(n, nu, last, tr)
  +lv: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, trace_live(n, nu, last, tr), s)
  +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n) =
    FinLib.get(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), 1n+last,
      trace_deref(n, nu, last, tr), s)
  Groups.RelConfig{
    intersect_heads(n, nu, ids_head(n, nu, ids), lv),
    build_contains_all(n, nu, MCS.core_family(n, core), ids, lv, n, FinLib.indices(n)),
    dr
  }

def parent_live_opt(+nu: Nat, +lv: FinLib.Vec(Bool, nu), +mp: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{p}: FinLib.get(Bool, nu, lv, p)

def parent_live_over(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, lv, x),
              parent_live_opt(nu, lv, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x))),
            parent_live_over(nu, lv, par_vec, k, tl))

# Pool-restricted structural state clauses (Clafer.Behavioral.Trace.StateValid).
# Dead pool identities are intentionally excluded from Rooted ambient coverage.
# [impl->req~behavioral-snapshot-bridge~1]
def state_valid_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
  Bool.and(Semantics.typed_bool(n, nu, core, cand),
    Bool.and(
      Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
        Semantics.singleton_mask(nu, r_obj)),
      Bool.and(
        Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
          Groups.vec_false(n)),
        Bool.and(Semantics.inherits_bool(n, nu, core, cand),
          Bool.and(Semantics.abstracts_bool(n, nu, core, cand),
            Bool.and(Semantics.parents_bool(n, nu, core, cand),
              Bool.and(Semantics.references_bool(n, nu, core, cand),
                Bool.and(Semantics.keys_bool(n, nu, core, cand),
                  Bool.and(Semantics.multiplicity_bool(n, nu, core, cand),
                    Bool.and(Semantics.groups_bool(n, nu, core, cand),
                      Semantics.disjoint_bool(n, nu, core, cand)))))))))))

# [impl->req~behavioral-traces~1]
def slot_valid_bool(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +s: FinLib.At(1n+last)) -> Bool:
  +ids: Identities<n, nu> = trace_ids(n, nu, last, tr)
  +lv: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, trace_live(n, nu, last, tr), s)
  +cand_s: Semantics.FinCandidate<n, nu> =
    Semantics.FinCandidate{ids_root(n, nu, ids), raw_rel_at_slot(n, nu, last, core, tr, s)}
  Bool.and(FinLib.get(Bool, nu, lv, ids_root(n, nu, ids)),
    Bool.and(parent_live_over(nu, lv, ids_parent(n, nu, ids), nu, FinLib.indices(nu)),
      state_valid_bool(n, nu, core, cand_s)))

def all_slots_valid(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(slot_valid_bool(n, nu, last, core, tr, s),
            all_slots_valid(n, nu, last, core, tr, k, tl))

# [impl->req~behavioral-traces~1]
def trace_valid_bool(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>) -> Bool:
  Bool.and(
    identities_valid_bool(n, nu, core, trace_ids(n, nu, last, tr)),
    all_slots_valid(n, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)))

# [impl->req~behavioral-traces~1]
def trace_admissible_bool(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>) -> Bool:
  Bool.and(MCS.core_well_formed_bool(n, core),
    Bool.and(MCS.core_supported_bool(n, core),
      trace_valid_bool(n, nu, last, core, tr)))

# ---------------------------------------------------------------------------
# Indexing lemmas for raw_rel_at_slot (shared with Snapshot.bend)
# ---------------------------------------------------------------------------

def get_intersect_heads(+m: Nat, +nu: Nat, +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +lv: FinLib.Vec(Bool, nu), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), m, intersect_heads(m, nu, heads, lv), i) ==
     Semantics.vec_and(nu, FinLib.get(FinLib.Vec(Bool, nu), m, heads, i), lv) :
     FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(Bool, nu), 0n, intersect_heads(0n, nu, heads, lv), i) ==
         Semantics.vec_and(nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, heads, i), lv) :
         FinLib.Vec(Bool, nu)}, i)
    case 1n+k:
      match heads:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_intersect_heads(k, nu, tl, lv, j)

def get_build_contains_row(+nu: Nat, +has_par: Bool, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu), +p: FinLib.At(nu),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, build_contains_row(nu, has_par, lv, par_vec, hd_d, p, m, xs), i) ==
     contains_entry(nu, has_par, lv, par_vec, hd_d, p, FinLib.get(FinLib.At(nu), m, xs, i)) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, build_contains_row(nu, has_par, lv, par_vec, hd_d, p, 0n, xs), i) ==
         contains_entry(nu, has_par, lv, par_vec, hd_d, p, FinLib.get(FinLib.At(nu), 0n, xs, i)) : Bool},
        i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}:
              get_build_contains_row(nu, has_par, lv, par_vec, hd_d, p, k, tl, j)

def get_build_contains_mat(+nu: Nat, +has_par: Bool, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), m, build_contains_mat(nu, has_par, lv, par_vec, hd_d, m, ps), i) ==
     build_contains_row(nu, has_par, lv, par_vec, hd_d,
       FinLib.get(FinLib.At(nu), m, ps, i), nu, FinLib.indices(nu)) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(Bool, nu), 0n, build_contains_mat(nu, has_par, lv, par_vec, hd_d, 0n, ps), i) ==
         build_contains_row(nu, has_par, lv, par_vec, hd_d,
           FinLib.get(FinLib.At(nu), 0n, ps, i), nu, FinLib.indices(nu)) : FinLib.Vec(Bool, nu)}, i)
    case 1n+k:
      match ps:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}:
              get_build_contains_mat(nu, has_par, lv, par_vec, hd_d, k, tl, j)

def get_build_contains_all(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +ids: Identities<n, nu>,
    +lv: FinLib.Vec(Bool, nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m,
       build_contains_all(n, nu, fam, ids, lv, m, ds), i) ==
     build_contains_mat(nu,
       Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, FinLib.get(FinLib.At(n), m, ds, i))),
       lv, ids_parent(n, nu, ids),
       FinLib.get(FinLib.Vec(Bool, nu), n, ids_head(n, nu, ids), FinLib.get(FinLib.At(n), m, ds, i)),
       nu, FinLib.indices(nu)) : FinLib.Vec(FinLib.Vec(Bool, nu), nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 0n,
           build_contains_all(n, nu, fam, ids, lv, 0n, ds), i) ==
         build_contains_mat(nu,
           Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, FinLib.get(FinLib.At(n), 0n, ds, i))),
           lv, ids_parent(n, nu, ids),
           FinLib.get(FinLib.Vec(Bool, nu), n, ids_head(n, nu, ids), FinLib.get(FinLib.At(n), 0n, ds, i)),
           nu, FinLib.indices(nu)) : FinLib.Vec(FinLib.Vec(Bool, nu), nu)}, i)
    case 1n+k:
      match ds:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}:
              get_build_contains_all(n, nu, fam, ids, lv, k, tl, j)

# ---------------------------------------------------------------------------
# Theorem 1: parent_stable (across any two times, including across absence)
# ---------------------------------------------------------------------------

def maybe_fin_eq_some_inj(+nu: Nat, +mp: Maybe<&2, FinLib.At(nu)>,
    +p: FinLib.At(nu), +q: FinLib.At(nu),
    hp: {MCS.maybe_fin_eq(nu, mp, Some{p}) == True{} : Bool},
    hq: {MCS.maybe_fin_eq(nu, mp, Some{q}) == True{} : Bool}) ->
    {p == q : FinLib.At(nu)}:
  match mp:
    case None{}: Logic.false_eq_true_absurd(hp, {p == q : FinLib.At(nu)})
    case Some{r}:
      Equal.trans(FinLib.At(nu), p, r, q,
        Equal.sym(FinLib.At(nu), r, p, FinLib.fin_eq_sound(nu, r, p, hp)),
        FinLib.fin_eq_sound(nu, r, q, hq))

# [proof->req~behavioral-identities~1]
def parent_stable(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +i: Nat, +j: Nat, +p: FinLib.At(nu), +q: FinLib.At(nu), +x: FinLib.At(nu),
    hi: {parent_at(n, nu, last, tr, i, p, x) == True{} : Bool},
    hj: {parent_at(n, nu, last, tr, j, q, x) == True{} : Bool}) ->
    {p == q : FinLib.At(nu)}:
  +mp: Maybe<&2, FinLib.At(nu)> =
    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, ids_parent(n, nu, trace_ids(n, nu, last, tr)), x)
  +hi2: {Bool.and(is_live_at(n, nu, last, tr, i, p), MCS.maybe_fin_eq(nu, mp, Some{p})) == True{} : Bool} =
    Logic.and_right(is_live_at(n, nu, last, tr, i, x),
      Bool.and(is_live_at(n, nu, last, tr, i, p), MCS.maybe_fin_eq(nu, mp, Some{p})), hi)
  +hj2: {Bool.and(is_live_at(n, nu, last, tr, j, q), MCS.maybe_fin_eq(nu, mp, Some{q})) == True{} : Bool} =
    Logic.and_right(is_live_at(n, nu, last, tr, j, x),
      Bool.and(is_live_at(n, nu, last, tr, j, q), MCS.maybe_fin_eq(nu, mp, Some{q})), hj)
  maybe_fin_eq_some_inj(nu, mp, p, q,
    Logic.and_right(is_live_at(n, nu, last, tr, i, p), MCS.maybe_fin_eq(nu, mp, Some{p}), hi2),
    Logic.and_right(is_live_at(n, nu, last, tr, j, q), MCS.maybe_fin_eq(nu, mp, Some{q}), hj2))

# ---------------------------------------------------------------------------
# Theorem 2: end_then_start (reappearance after an end has a start in between)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-traces~1]
type ExistsStartAfter<-n: Nat, -nu: Nat, -last: Nat,
    -tr: LassoTrace<n, nu, last>, -t: Nat, -k: Nat, -x: FinLib.At(nu)> is Data:
  StartAfter{
    +s: Nat,
    +hge: NatLib.Le(1n+t, s),
    +hle: NatLib.Le(s, Nat.add(1n+t, k)),
    +hstart: {starts_at(n, nu, last, tr, s, x) == True{} : Bool}
  }

def le_add_right(+a: Nat, +b: Nat) -> NatLib.Le(a, Nat.add(a, b)):
  match a:
    case 0n: {==}
    case 1n+ap: le_add_right(ap, b)

def lift_start_after(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +kp: Nat, +x: FinLib.At(nu),
    w: ExistsStartAfter<n, nu, last, tr, t, kp, x>) ->
    ExistsStartAfter<n, nu, last, tr, t, 1n+kp, x>:
  match w:
    case StartAfter{s, hge, hle_kp, hstart}:
      +hle: NatLib.Le(s, Nat.add(1n+t, 1n+kp)) =
        %Equal.sym(Nat, Nat.add(1n+t, 1n+kp), 1n+Nat.add(1n+t, kp), NatLib.add_succ_r(1n+t, kp)) :
          NatLib.Le(s, _)
        Span.le_step_r(s, Nat.add(1n+t, kp), hle_kp)
      StartAfter{s, hge, hle, hstart}

def end_then_start_step(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu), +kp: Nat,
    +prev_live: Bool,
    +hprev: {is_live_at(n, nu, last, tr, Nat.add(1n+t, kp), x) == prev_live : Bool},
    +hcur: {is_live_at(n, nu, last, tr, 1n+Nat.add(1n+t, kp), x) == True{} : Bool},
    ih: {is_live_at(n, nu, last, tr, Nat.add(1n+t, kp), x) == True{} : Bool} ->
        ExistsStartAfter<n, nu, last, tr, t, kp, x>) ->
    ExistsStartAfter<n, nu, last, tr, t, 1n+kp, x>:
  match prev_live:
    case False{}:
      +prev: Nat = Nat.add(1n+t, kp)
      +hnot: {Bool.not(is_live_at(n, nu, last, tr, prev, x)) == True{} : Bool} =
        Equal.cong(Bool, Bool, Bool.not, is_live_at(n, nu, last, tr, prev, x), False{}, hprev)
      +hs: {starts_at(n, nu, last, tr, 1n+prev, x) == True{} : Bool} =
        Logic.and_join(is_live_at(n, nu, last, tr, 1n+prev, x),
          Bool.not(is_live_at(n, nu, last, tr, prev, x)), hcur, hnot)
      +hle: NatLib.Le(1n+prev, Nat.add(1n+t, 1n+kp)) =
        %Equal.sym(Nat, Nat.add(1n+t, 1n+kp), 1n+prev, NatLib.add_succ_r(1n+t, kp)) :
          NatLib.Le(1n+prev, _)
        NatLib.le_refl(1n+prev)
      StartAfter{1n+prev, Span.le_step_r(1n+t, prev, le_add_right(1n+t, kp)), hle, hs}
    case True{}:
      lift_start_after(n, nu, last, tr, t, kp, x, ih(hprev))

def end_then_start_go(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu), +k: Nat,
    +habs: {is_live_at(n, nu, last, tr, 1n+t, x) == False{} : Bool},
    +hlive: {is_live_at(n, nu, last, tr, Nat.add(1n+t, k), x) == True{} : Bool}) ->
    ExistsStartAfter<n, nu, last, tr, t, k, x>:
  match k:
    case 0n:
      +htrue: {is_live_at(n, nu, last, tr, 1n+t, x) == True{} : Bool} =
        %NatLib.add_zero_r(1n+t) : {is_live_at(n, nu, last, tr, _, x) == True{} : Bool}
        hlive
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, is_live_at(n, nu, last, tr, 1n+t, x), True{},
          Equal.sym(Bool, is_live_at(n, nu, last, tr, 1n+t, x), False{}, habs), htrue),
        ExistsStartAfter<n, nu, last, tr, t, 0n, x>)
    case 1n+kp:
      +hcur: {is_live_at(n, nu, last, tr, 1n+Nat.add(1n+t, kp), x) == True{} : Bool} =
        %NatLib.add_succ_r(1n+t, kp) : {is_live_at(n, nu, last, tr, _, x) == True{} : Bool}
        hlive
      end_then_start_step(n, nu, last, tr, t, x, kp,
        is_live_at(n, nu, last, tr, Nat.add(1n+t, kp), x), {==}, hcur,
        hp => end_then_start_go(n, nu, last, tr, t, x, kp, habs, hp))

# [proof->req~behavioral-traces~1]
def end_then_start(+n: Nat, +nu: Nat, +last: Nat, +tr: LassoTrace<n, nu, last>,
    +t: Nat, +x: FinLib.At(nu), +k: Nat,
    hend: {ends_at(n, nu, last, tr, t, x) == True{} : Bool},
    hlive: {is_live_at(n, nu, last, tr, Nat.add(1n+t, k), x) == True{} : Bool}) ->
    ExistsStartAfter<n, nu, last, tr, t, k, x>:
  +hnot: {Bool.not(is_live_at(n, nu, last, tr, 1n+t, x)) == True{} : Bool} =
    Logic.and_right(is_live_at(n, nu, last, tr, t, x),
      Bool.not(is_live_at(n, nu, last, tr, 1n+t, x)), hend)
  end_then_start_go(n, nu, last, tr, t, x, k,
    Logic.not_true_to_false(is_live_at(n, nu, last, tr, 1n+t, x), hnot), hlive)

# ---------------------------------------------------------------------------
# Theorems 3 & 4: root_starts_iff_zero and root_never_ends
# ---------------------------------------------------------------------------

def all_slots_valid_at(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {all_slots_valid(n, nu, last, core, tr, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hmem: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {slot_valid_bool(n, nu, last, core, tr, s) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, {slot_valid_bool(n, nu, last, core, tr, s) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {slot_valid_bool(n, nu, last, core, tr, s) == True{} : Bool}, hmem,
            heq =>
              +es: {s == hd : FinLib.At(1n+last)} = FinLib.fin_eq_sound(1n+last, s, hd, heq)
              %Equal.sym(FinLib.At(1n+last), s, hd, es) :
                {slot_valid_bool(n, nu, last, core, tr, _) == True{} : Bool}
              Logic.and_left(slot_valid_bool(n, nu, last, core, tr, hd),
                all_slots_valid(n, nu, last, core, tr, k, tl), h),
            hrest =>
              all_slots_valid_at(n, nu, last, core, tr, k, tl,
                Logic.and_right(slot_valid_bool(n, nu, last, core, tr, hd),
                  all_slots_valid(n, nu, last, core, tr, k, tl), h), s, hrest))

def trace_valid_slot(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +s: FinLib.At(1n+last),
    +hv: {trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}) ->
    {slot_valid_bool(n, nu, last, core, tr, s) == True{} : Bool}:
  all_slots_valid_at(n, nu, last, core, tr, 1n+last, FinLib.indices(1n+last),
    Logic.and_right(
      identities_valid_bool(n, nu, core, trace_ids(n, nu, last, tr)),
      all_slots_valid(n, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)), hv),
    s, Span.vec_mem_indices(1n+last, s))

def trace_valid_root_live(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +t: Nat,
    +hv: {trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}) ->
    {is_live_at(n, nu, last, tr, t, ids_root(n, nu, trace_ids(n, nu, last, tr))) == True{} : Bool}:
  +s: FinLib.At(1n+last) = slot_at(last, trace_loop(n, nu, last, tr), t)
  +ids: Identities<n, nu> = trace_ids(n, nu, last, tr)
  +lv: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, trace_live(n, nu, last, tr), s)
  +cand_s: Semantics.FinCandidate<n, nu> =
    Semantics.FinCandidate{ids_root(n, nu, ids), raw_rel_at_slot(n, nu, last, core, tr, s)}
  Logic.and_left(
    FinLib.get(Bool, nu, lv, ids_root(n, nu, ids)),
    Bool.and(parent_live_over(nu, lv, ids_parent(n, nu, ids), nu, FinLib.indices(nu)),
      state_valid_bool(n, nu, core, cand_s)),
    trace_valid_slot(n, nu, last, core, tr, s, hv))

# [proof->req~behavioral-traces~1]
def root_starts_iff_zero(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +t: Nat,
    +hv: {trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}) ->
    {starts_at(n, nu, last, tr, t, ids_root(n, nu, trace_ids(n, nu, last, tr))) ==
     NatLib.nat_eq(t, 0n) : Bool}:
  match t:
    case 0n: trace_valid_root_live(n, nu, last, core, tr, 0n, hv)
    case 1n+p:
      +r: FinLib.At(nu) = ids_root(n, nu, trace_ids(n, nu, last, tr))
      +h1: {is_live_at(n, nu, last, tr, 1n+p, r) == True{} : Bool} =
        trace_valid_root_live(n, nu, last, core, tr, 1n+p, hv)
      +h0: {is_live_at(n, nu, last, tr, p, r) == True{} : Bool} =
        trace_valid_root_live(n, nu, last, core, tr, p, hv)
      %Equal.sym(Bool, is_live_at(n, nu, last, tr, 1n+p, r), True{}, h1) :
        {Bool.and(_, Bool.not(is_live_at(n, nu, last, tr, p, r))) == False{} : Bool}
      %Equal.sym(Bool, is_live_at(n, nu, last, tr, p, r), True{}, h0) :
        {Bool.not(_) == False{} : Bool}
      {==}

# [proof->req~behavioral-traces~1]
def root_never_ends(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: LassoTrace<n, nu, last>, +t: Nat,
    +hv: {trace_valid_bool(n, nu, last, core, tr) == True{} : Bool}) ->
    {ends_at(n, nu, last, tr, t, ids_root(n, nu, trace_ids(n, nu, last, tr))) == False{} : Bool}:
  +r: FinLib.At(nu) = ids_root(n, nu, trace_ids(n, nu, last, tr))
  +h0: {is_live_at(n, nu, last, tr, t, r) == True{} : Bool} =
    trace_valid_root_live(n, nu, last, core, tr, t, hv)
  +h1: {is_live_at(n, nu, last, tr, 1n+t, r) == True{} : Bool} =
    trace_valid_root_live(n, nu, last, core, tr, 1n+t, hv)
  %Equal.sym(Bool, is_live_at(n, nu, last, tr, t, r), True{}, h0) :
    {Bool.and(_, Bool.not(is_live_at(n, nu, last, tr, 1n+t, r))) == False{} : Bool}
  %Equal.sym(Bool, is_live_at(n, nu, last, tr, 1n+t, r), True{}, h1) :
    {Bool.not(_) == False{} : Bool}
  {==}
