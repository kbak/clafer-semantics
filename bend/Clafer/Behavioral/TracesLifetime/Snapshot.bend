import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ./Trace.bend as Trace

# Live structural snapshot presentation and constant-trace embedding for the
# guarded EffectiveCore.WellFormed / Supported fragment
# (Juodisius et al. §5 Definitions 2–3 and 5.1/5.3, pinned errata T1/T7/T11).
# Canonical Lean reference: Clafer/Behavioral/Snapshot.lean.

# ---------------------------------------------------------------------------
# Constant all-live mask, parent extraction, constant_trace, and slot_cand_raw
# ---------------------------------------------------------------------------

# [impl->req~behavioral-snapshot-bridge~1]
def all_true(+nu: Nat) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{True{}, all_true(p)}

def lift_maybe_next(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) -> Maybe<&2, FinLib.At(1n+p)>:
  match m:
    case None{}: None{}
    case Some{j}: Some{FinLib.NextIndex{j}}

def find_first_true(+k: Nat, +mask: FinLib.Vec(Bool, k)) -> Maybe<&2, FinLib.At(k)>:
  match k:
    case 0n: None{}
    case 1n+p:
      match mask:
        case FinLib.Cell{True{}, _}: Some{FinLib.ZeroIndex{}}
        case FinLib.Cell{False{}, tl}: lift_maybe_next(p, find_first_true(p, tl))

def all_parents_of_go(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Groups.vec_or(nu,
            Semantics.contains_col(n, nu, rel, d, x),
            all_parents_of_go(n, nu, rel, x, k, tl))

def parent_mask_of(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  all_parents_of_go(n, nu, rel, x, n, FinLib.indices(n))

def extract_parent_of(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu)) -> Maybe<&2, FinLib.At(nu)>:
  find_first_true(nu, parent_mask_of(n, nu, rel, x))

def extract_parent_vec_go(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          FinLib.Cell{extract_parent_of(n, nu, rel, x),
            extract_parent_vec_go(n, nu, rel, k, tl)}

# Extracts each object's static parent from cand.rel.contains.
# [impl->req~behavioral-snapshot-bridge~1]
def extract_parent_vec(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu):
  extract_parent_vec_go(n, nu, Semantics.cand_rel(n, nu, cand), nu, FinLib.indices(nu))

# Static identity inventory derived from a structural candidate.
# [impl->req~behavioral-snapshot-bridge~1]
def identities_of_cand(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Trace.Identities<n, nu>:
  Trace.Identities{
    Semantics.cand_root(n, nu, cand),
    Groups.cfg_head(n, nu, Semantics.cand_rel(n, nu, cand)),
    extract_parent_vec(n, nu, core, cand)
  }

# One-slot constant lasso trace with every pool object permanently live.
# [impl->req~behavioral-traces~1]
# [impl->req~behavioral-snapshot-bridge~1]
def constant_trace(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Trace.LassoTrace<n, nu, 0n>:
  Trace.LassoTrace{
    identities_of_cand(n, nu, core, cand),
    FinLib.ZeroIndex{},
    FinLib.Cell{all_true(nu), FinLib.VNil{}},
    FinLib.Cell{Groups.cfg_deref(n, nu, Semantics.cand_rel(n, nu, cand)), FinLib.VNil{}}
  }

# Raw structural candidate at lasso slot s (pool presentation).
# [impl->req~behavioral-snapshot-bridge~1]
def slot_cand_raw(+n: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<n>,
    +tr: Trace.LassoTrace<n, nu, last>, +s: FinLib.At(1n+last)) -> Semantics.FinCandidate<n, nu>:
  Semantics.FinCandidate{
    Trace.ids_root(n, nu, Trace.trace_ids(n, nu, last, tr)),
    Trace.raw_rel_at_slot(n, nu, last, core, tr, s)
  }

# ---------------------------------------------------------------------------
# Basic vector/mask lemmas and Theorems 5 & 6 (constant lifetime laws)
# ---------------------------------------------------------------------------

def get_all_true(+nu: Nat, +x: FinLib.At(nu)) ->
    {FinLib.get(Bool, nu, all_true(nu), x) == True{} : Bool}:
  match nu:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, all_true(0n), x) == True{} : Bool}, x)
    case 1n+p:
      match x:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_all_true(p, j)

def vec_and_all_true(+nu: Nat, +xs: FinLib.Vec(Bool, nu)) ->
    {Semantics.vec_and(nu, xs, all_true(nu)) == xs : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{False{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, Semantics.vec_and(p, tl, all_true(p)), tl,
            vec_and_all_true(p, tl))
        case FinLib.Cell{True{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{True{}, t}, Semantics.vec_and(p, tl, all_true(p)), tl,
            vec_and_all_true(p, tl))

def intersect_heads_all_true(+m: Nat, +nu: Nat, +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {Trace.intersect_heads(m, nu, heads, all_true(nu)) == heads : FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n:
      match heads:
        case FinLib.VNil{}: {==}
    case 1n+k:
      match heads:
        case FinLib.Cell{hm, tl}:
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            Semantics.vec_and(nu, hm, all_true(nu)), hm,
            Trace.intersect_heads(k, nu, tl, all_true(nu)), tl,
            vec_and_all_true(nu, hm), intersect_heads_all_true(k, nu, tl))

def find_first_true_false(+k: Nat) ->
    {find_first_true(k, Groups.vec_false(k)) == None{} : Maybe<&2, FinLib.At(k)>}:
  match k:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Maybe<&2, FinLib.At(p)>, Maybe<&2, FinLib.At(1n+p)>,
        m => lift_maybe_next(p, m),
        find_first_true(p, Groups.vec_false(p)), None{},
        find_first_true_false(p))

def find_first_true_singleton(+k: Nat, +p: FinLib.At(k)) ->
    {find_first_true(k, Semantics.singleton_mask(k, p)) == Some{p} : Maybe<&2, FinLib.At(k)>}:
  match k:
    case 0n:
      Empty.absurd({find_first_true(0n, Semantics.singleton_mask(0n, p)) == Some{p} : Maybe<&2, FinLib.At(0n)>}, p)
    case 1n+q:
      match p:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.cong(Maybe<&2, FinLib.At(q)>, Maybe<&2, FinLib.At(1n+q)>,
            m => lift_maybe_next(q, m),
            find_first_true(q, Semantics.singleton_mask(q, j)), Some{j},
            find_first_true_singleton(q, j))

def constant_is_live(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, +t: Nat, +x: FinLib.At(nu)) ->
    {Trace.is_live_at(n, nu, 0n, constant_trace(n, nu, core, cand), t, x) == True{} : Bool}:
  +s: FinLib.At(1n) = Trace.slot_at(0n, FinLib.ZeroIndex{}, t)
  %Equal.sym(FinLib.At(1n), s, FinLib.ZeroIndex{}, Trace.at_one_eq_zero(s)) :
    {FinLib.get(Bool, nu,
       FinLib.get(FinLib.Vec(Bool, nu), 1n, FinLib.Cell{all_true(nu), FinLib.VNil{}}, _), x) == True{} : Bool}
  get_all_true(nu, x)

# [proof->req~behavioral-traces~1]
def constant_starts_iff_zero(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, +t: Nat, +x: FinLib.At(nu)) ->
    {Trace.starts_at(n, nu, 0n, constant_trace(n, nu, core, cand), t, x) ==
     NatLib.nat_eq(t, 0n) : Bool}:
  match t:
    case 0n: constant_is_live(n, nu, core, cand, 0n, x)
    case 1n+p:
      +tr: Trace.LassoTrace<n, nu, 0n> = constant_trace(n, nu, core, cand)
      +h1: {Trace.is_live_at(n, nu, 0n, tr, 1n+p, x) == True{} : Bool} =
        constant_is_live(n, nu, core, cand, 1n+p, x)
      +h0: {Trace.is_live_at(n, nu, 0n, tr, p, x) == True{} : Bool} =
        constant_is_live(n, nu, core, cand, p, x)
      %Equal.sym(Bool, Trace.is_live_at(n, nu, 0n, tr, 1n+p, x), True{}, h1) :
        {Bool.and(_, Bool.not(Trace.is_live_at(n, nu, 0n, tr, p, x))) == False{} : Bool}
      %Equal.sym(Bool, Trace.is_live_at(n, nu, 0n, tr, p, x), True{}, h0) :
        {Bool.not(_) == False{} : Bool}
      {==}

# [proof->req~behavioral-traces~1]
def constant_never_ends(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, +t: Nat, +x: FinLib.At(nu)) ->
    {Trace.ends_at(n, nu, 0n, constant_trace(n, nu, core, cand), t, x) == False{} : Bool}:
  +tr: Trace.LassoTrace<n, nu, 0n> = constant_trace(n, nu, core, cand)
  +h0: {Trace.is_live_at(n, nu, 0n, tr, t, x) == True{} : Bool} =
    constant_is_live(n, nu, core, cand, t, x)
  +h1: {Trace.is_live_at(n, nu, 0n, tr, 1n+t, x) == True{} : Bool} =
    constant_is_live(n, nu, core, cand, 1n+t, x)
  %Equal.sym(Bool, Trace.is_live_at(n, nu, 0n, tr, t, x), True{}, h0) :
    {Bool.and(_, Bool.not(Trace.is_live_at(n, nu, 0n, tr, 1n+t, x))) == False{} : Bool}
  %Equal.sym(Bool, Trace.is_live_at(n, nu, 0n, tr, 1n+t, x), True{}, h1) :
    {Bool.not(_) == False{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# Indexing helpers and extraction from core_well_formed / core_supported / check
# ---------------------------------------------------------------------------

def get_extract_parent_vec_go(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(Maybe<&2, FinLib.At(nu)>, m, extract_parent_vec_go(n, nu, rel, m, xs), i) ==
     extract_parent_of(n, nu, rel, FinLib.get(FinLib.At(nu), m, xs, i)) : Maybe<&2, FinLib.At(nu)>}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Maybe<&2, FinLib.At(nu)>, 0n, extract_parent_vec_go(n, nu, rel, 0n, xs), i) ==
         extract_parent_of(n, nu, rel, FinLib.get(FinLib.At(nu), 0n, xs, i)) : Maybe<&2, FinLib.At(nu)>}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_extract_parent_vec_go(n, nu, rel, k, tl, j)

def get_extract_parent_vec(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, +x: FinLib.At(nu)) ->
    {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, extract_parent_vec(n, nu, core, cand), x) ==
     extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x) : Maybe<&2, FinLib.At(nu)>}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  Equal.trans(Maybe<&2, FinLib.At(nu)>,
    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, extract_parent_vec_go(n, nu, rel, nu, FinLib.indices(nu)), x),
    extract_parent_of(n, nu, rel, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x)),
    extract_parent_of(n, nu, rel, x),
    get_extract_parent_vec_go(n, nu, rel, nu, FinLib.indices(nu), x),
    Equal.cong(FinLib.At(nu), Maybe<&2, FinLib.At(nu)>, z => extract_parent_of(n, nu, rel, z),
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x), x, Semantics.get_indices(nu, x)))

def get_transpose_go(+m: Nat, +nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +xs: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), m, Semantics.transpose_go(m, nu, mat, xs), i) ==
     Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), m, xs, i)) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(Bool, nu), 0n, Semantics.transpose_go(0n, nu, mat, xs), i) ==
         Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), 0n, xs, i)) : FinLib.Vec(Bool, nu)}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_transpose_go(k, nu, mat, tl, j)

def get_transpose_mat(+nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +x: FinLib.At(nu)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), x) ==
     Semantics.col_of_matrix(nu, nu, mat, x) : FinLib.Vec(Bool, nu)}:
  Equal.trans(FinLib.Vec(Bool, nu),
    FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_go(nu, nu, mat, FinLib.indices(nu)), x),
    Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x)),
    Semantics.col_of_matrix(nu, nu, mat, x),
    get_transpose_go(nu, nu, mat, FinLib.indices(nu), x),
    Equal.cong(FinLib.At(nu), FinLib.Vec(Bool, nu), z => Semantics.col_of_matrix(nu, nu, mat, z),
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x), x, Semantics.get_indices(nu, x)))

def get_set_ne_false(-A: Data, +k: Nat, +xs: FinLib.Vec(A, k), +r: FinLib.At(k), +v: A,
    +i: FinLib.At(k), +hne: {FinLib.fin_eq(k, i, r) == False{} : Bool}) ->
    {FinLib.get(A, k, FinLib.set(A, k, xs, r, v), i) == FinLib.get(A, k, xs, i) : A}:
  match k:
    case 0n:
      Empty.absurd({FinLib.get(A, 0n, FinLib.set(A, 0n, xs, r, v), i) == FinLib.get(A, 0n, xs, i) : A}, i)
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}:
          match r i:
            case FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
              Logic.bool_absurd(hne, {v == FinLib.get(A, 1n+p, xs, FinLib.ZeroIndex{}) : A})
            case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
            case FinLib.ZeroIndex{} FinLib.NextIndex{_}: {==}
            case FinLib.NextIndex{rp} FinLib.NextIndex{ip}:
              get_set_ne_false(A, p, tl, rp, v, ip, hne)

def get_set_same(-A: Data, +k: Nat, +xs: FinLib.Vec(A, k), +r: FinLib.At(k), +v: A) ->
    {FinLib.get(A, k, FinLib.set(A, k, xs, r, v), r) == v : A}:
  match k:
    case 0n: Empty.absurd({FinLib.get(A, 0n, FinLib.set(A, 0n, xs, r, v), r) == v : A}, r)
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}:
          match r:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{rp}: get_set_same(A, p, tl, rp, v)

def get_direct_subtypes_go(+n: Nat, +nu: Nat, +d: FinLib.At(n), +x: FinLib.At(nu),
    +m: Nat, +sups: FinLib.Vec(Maybe<&2, FinLib.At(n)>, m),
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m), +c: FinLib.At(m)) ->
    {FinLib.get(Bool, m, Semantics.direct_subtypes_go(n, nu, d, x, m, sups, heads), c) ==
     Bool.and(MCS.maybe_fin_eq(n, FinLib.get(Maybe<&2, FinLib.At(n)>, m, sups, c), Some{d}),
       FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), m, heads, c), x)) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Semantics.direct_subtypes_go(n, nu, d, x, 0n, sups, heads), c) ==
         Bool.and(MCS.maybe_fin_eq(n, FinLib.get(Maybe<&2, FinLib.At(n)>, 0n, sups, c), Some{d}),
           FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, heads, c), x)) : Bool}, c)
    case 1n+k:
      match sups heads:
        case FinLib.Cell{_, ts} FinLib.Cell{_, th}:
          match c:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_direct_subtypes_go(n, nu, d, x, k, ts, th, j)

# --- Generic clause & core property extractors ---

def all_decls_at(+tag: Semantics.DeclClause, +n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {Semantics.all_decls_bool(tag, n, nu, core, rel, m, ds) == True{} : Bool},
    +d: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d, ds) == True{} : Bool}) ->
    {Semantics.decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Semantics.decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(n, d, hd), Span.vec_mem_fin(n, k, d, tl),
            {Semantics.decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool}, hmem,
            heq =>
              +ed: {d == hd : FinLib.At(n)} = FinLib.fin_eq_sound(n, d, hd, heq)
              %Equal.sym(FinLib.At(n), d, hd, ed) :
                {Semantics.decl_clause_bool(tag, n, nu, core, rel, _) == True{} : Bool}
              Logic.and_left(Semantics.decl_clause_bool(tag, n, nu, core, rel, hd),
                Semantics.all_decls_bool(tag, n, nu, core, rel, k, tl), h),
            hrest =>
              all_decls_at(tag, n, nu, core, rel, k, tl,
                Logic.and_right(Semantics.decl_clause_bool(tag, n, nu, core, rel, hd),
                  Semantics.all_decls_bool(tag, n, nu, core, rel, k, tl), h), d, hrest))

def fam_decls_wf_at(+n: Nat, +fam: MCS.Family<n>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {MCS.fam_all_decls_wf(n, fam, m, ds) == True{} : Bool},
    +d: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d, ds) == True{} : Bool}) ->
    {MCS.fam_decl_wf_ok(n, fam, d) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hmem, {MCS.fam_decl_wf_ok(n, fam, d) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(n, d, hd), Span.vec_mem_fin(n, k, d, tl),
            {MCS.fam_decl_wf_ok(n, fam, d) == True{} : Bool}, hmem,
            heq =>
              +ed: {d == hd : FinLib.At(n)} = FinLib.fin_eq_sound(n, d, hd, heq)
              %Equal.sym(FinLib.At(n), d, hd, ed) : {MCS.fam_decl_wf_ok(n, fam, _) == True{} : Bool}
              Logic.and_left(MCS.fam_decl_wf_ok(n, fam, hd), MCS.fam_all_decls_wf(n, fam, k, tl), h),
            hrest =>
              fam_decls_wf_at(n, fam, k, tl,
                Logic.and_right(MCS.fam_decl_wf_ok(n, fam, hd), MCS.fam_all_decls_wf(n, fam, k, tl), h),
                d, hrest))

def core_wf_fam(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}) ->
    {MCS.family_well_formed_bool(n, MCS.core_family(n, core)) == True{} : Bool}:
  Logic.and_left(
    MCS.family_well_formed_bool(n, MCS.core_family(n, core)),
    Bool.and(MCS.vec_nodup_nat(n, MCS.core_ids(n, core)),
      MCS.valid_groups_over(n, core, n, FinLib.indices(n))),
    hwf)

def maybe_is_none_eq(-A: Data, +m: Maybe<&2, A>,
    h: {Syntax.maybe_is_none(A, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case None{}: {==}
    case Some{x}: Logic.false_eq_true_absurd(h, {Some{x} == None{} : Maybe<&2, A>})

def wf_root_parent_none(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}) ->
    {MCS.parent_of(n, MCS.core_family(n, core), MCS.fam_root(n, MCS.core_family(n, core))) ==
     None{} : Maybe<&2, FinLib.At(n)>}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +r: FinLib.At(n) = MCS.fam_root(n, fam)
  +hroot: {MCS.fam_root_shape_ok(n, fam) == True{} : Bool} =
    Logic.and_left(MCS.fam_root_shape_ok(n, fam),
      MCS.fam_all_decls_wf(n, fam, n, FinLib.indices(n)), core_wf_fam(n, core, hwf))
  +b_rest: Bool = Bool.and(MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, r)),
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.super_of(n, fam, r)),
      Bool.not(MCS.is_abstract_of(n, fam, r))))
  maybe_is_none_eq(FinLib.At(n), MCS.parent_of(n, fam, r),
    Logic.and_left(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, r)), b_rest, hroot))

def wf_decl_at(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}, +d: FinLib.At(n)) ->
    {MCS.fam_decl_wf_ok(n, MCS.core_family(n, core), d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  fam_decls_wf_at(n, fam, n, FinLib.indices(n),
    Logic.and_right(MCS.fam_root_shape_ok(n, fam),
      MCS.fam_all_decls_wf(n, fam, n, FinLib.indices(n)), core_wf_fam(n, core, hwf)),
    d, Span.vec_mem_indices(n, d))

def wf_parent_none_abstract(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}, +d: FinLib.At(n),
    +hnone: {MCS.parent_of(n, MCS.core_family(n, core), d) == None{} : Maybe<&2, FinLib.At(n)>},
    +hne: {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == False{} : Bool}) ->
    {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hd: {MCS.fam_decl_wf_ok(n, fam, d) == True{} : Bool} = wf_decl_at(n, core, hwf, d)
  +b1: Bool = Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
    FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))
  +b2: Bool = MCS.fam_prim_shape_ok(n, fam, d, MCS.origin_of(n, fam, d))
  +b3: Bool = MCS.fam_unique_prim_at(n, fam, d, MCS.origin_of(n, fam, d))
  +b4: Bool = Logic.imp_bool(
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))),
    MCS.is_abstract_of(n, fam, d))
  +b5: Bool = Bool.and(MCS.fam_nested_abs_ok(n, fam, d, MCS.parent_of(n, fam, d)),
    Bool.and(MCS.fam_inh_ok(n, fam, d, MCS.super_of(n, fam, d)),
      Bool.and(MCS.parent_acyclic_from(n, fam, n, Some{d}),
        Bool.and(MCS.super_acyclic_from(n, fam, n, Some{d}),
          NatLib.valid_range_bool(MCS.multiplicity_of(n, fam, d))))))
  +h2: {Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))) == True{} : Bool} =
    Logic.and_right(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))), hd)
  +h3: {Bool.and(b3, Bool.and(b4, b5)) == True{} : Bool} =
    Logic.and_right(b2, Bool.and(b3, Bool.and(b4, b5)), h2)
  +h4: {b4 == True{} : Bool} = Logic.and_left(b4, b5, Logic.and_right(b3, Bool.and(b4, b5), h3))
  +hpn: {Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)) == True{} : Bool} =
    Equal.cong(Maybe<&2, FinLib.At(n)>, Bool, m => Syntax.maybe_is_none(FinLib.At(n), m),
      MCS.parent_of(n, fam, d), None{}, hnone)
  +hnr: {Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam))) == True{} : Bool} =
    Equal.cong(Bool, Bool, Bool.not, FinLib.fin_eq(n, d, MCS.fam_root(n, fam)), False{}, hne)
  Logic.imp_sound(
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))),
    MCS.is_abstract_of(n, fam, d), h4,
    Logic.and_join(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam))), hpn, hnr))

def wf_super_acyclic(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool}, +d: FinLib.At(n)) ->
    {MCS.super_acyclic_from(n, MCS.core_family(n, core), n, Some{d}) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hd: {MCS.fam_decl_wf_ok(n, fam, d) == True{} : Bool} = wf_decl_at(n, core, hwf, d)
  +b1: Bool = Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
    FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))
  +b2: Bool = MCS.fam_prim_shape_ok(n, fam, d, MCS.origin_of(n, fam, d))
  +b3: Bool = MCS.fam_unique_prim_at(n, fam, d, MCS.origin_of(n, fam, d))
  +b4: Bool = Logic.imp_bool(
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))),
    MCS.is_abstract_of(n, fam, d))
  +b5: Bool = MCS.fam_nested_abs_ok(n, fam, d, MCS.parent_of(n, fam, d))
  +b6: Bool = MCS.fam_inh_ok(n, fam, d, MCS.super_of(n, fam, d))
  +b7: Bool = MCS.parent_acyclic_from(n, fam, n, Some{d})
  +b8: Bool = MCS.super_acyclic_from(n, fam, n, Some{d})
  +b9: Bool = NatLib.valid_range_bool(MCS.multiplicity_of(n, fam, d))
  +r8: Bool = Bool.and(b8, b9)
  +r7: Bool = Bool.and(b7, r8)
  +r6: Bool = Bool.and(b6, r7)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h8: {r8 == True{} : Bool} =
    Logic.and_right(b7, r8, Logic.and_right(b6, r7, Logic.and_right(b5, r6,
      Logic.and_right(b4, r5, Logic.and_right(b3, r4, Logic.and_right(b2, r3,
        Logic.and_right(b1, r2, hd)))))))
  Logic.and_left(b8, b9, h8)

def supp_over_at(+n: Nat, +core: MCS.EffectiveCore<n>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {MCS.core_supported_over(n, core, m, ds) == True{} : Bool},
    +d: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d, ds) == True{} : Bool}) ->
    {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hmem, {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(n, d, hd), Span.vec_mem_fin(n, k, d, tl),
            {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool}, hmem,
            heq =>
              +ed: {d == hd : FinLib.At(n)} = FinLib.fin_eq_sound(n, d, hd, heq)
              %Equal.sym(FinLib.At(n), d, hd, ed) :
                {MCS.core_decl_supported_ok(n, core, _) == True{} : Bool}
              Logic.and_left(MCS.core_decl_supported_ok(n, core, hd),
                MCS.core_supported_over(n, core, k, tl), h),
            hrest =>
              supp_over_at(n, core, k, tl,
                Logic.and_right(MCS.core_decl_supported_ok(n, core, hd),
                  MCS.core_supported_over(n, core, k, tl), h), d, hrest))

def supp_abstract_parent_none(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool}, +d: FinLib.At(n),
    +habs: {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == True{} : Bool}) ->
    {MCS.parent_of(n, MCS.core_family(n, core), d) == None{} : Maybe<&2, FinLib.At(n)>}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hd: {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool} =
    supp_over_at(n, core, n, FinLib.indices(n), hsupp, d, Span.vec_mem_indices(n, d))
  +b1: Bool = Bool.or(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
    Syntax.origin_is_user(MCS.origin_of(n, fam, d)))
  +ba_rest: Bool = Bool.and(MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d)),
    Bool.and(MCS.no_child_of_over(n, fam, d, n, FinLib.indices(n)),
      Bool.and(NatLib.range_eq(MCS.group_of(n, core, d), NatLib.unrestricted()),
        Bool.or(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.unrestricted()),
          Bool.and(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.exact_range(0n)),
            MCS.no_concrete_desc_over(n, fam, d, n, FinLib.indices(n)))))))
  +b2: Bool = Logic.imp_bool(MCS.is_abstract_of(n, fam, d),
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)), ba_rest))
  +b3: Bool = Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
    Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      Logic.imp_bool(NatLib.is_lt(0n, NatLib.range_lo(MCS.group_of(n, core, d))),
        MCS.has_child_of_over(n, fam, d, n, FinLib.indices(n)))))
  +h2: {b2 == True{} : Bool} = Logic.and_left(b2, b3, Logic.and_right(b1, Bool.and(b2, b3), hd))
  +hpn: {Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)), ba_rest) == True{} : Bool} =
    Logic.imp_sound(MCS.is_abstract_of(n, fam, d),
      Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)), ba_rest), h2, habs)
  maybe_is_none_eq(FinLib.At(n), MCS.parent_of(n, fam, d),
    Logic.and_left(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)), ba_rest, hpn))

def supp_parent_some_concrete(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool}, +d: FinLib.At(n),
    +c: FinLib.At(n),
    +hp: {MCS.parent_of(n, MCS.core_family(n, core), d) == Some{c} : Maybe<&2, FinLib.At(n)>},
    +is_abs: Bool, +ha: {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == is_abs : Bool}) ->
    {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == False{} : Bool}:
  match is_abs:
    case False{}: ha
    case True{}:
      +hnone: {MCS.parent_of(n, MCS.core_family(n, core), d) == None{} : Maybe<&2, FinLib.At(n)>} =
        supp_abstract_parent_none(n, core, hsupp, d, ha)
      MCS.maybe_none_some_absurd(FinLib.At(n), c,
        Equal.trans(Maybe<&2, FinLib.At(n)>, None{}, MCS.parent_of(n, MCS.core_family(n, core), d), Some{c},
          Equal.sym(Maybe<&2, FinLib.At(n)>, MCS.parent_of(n, MCS.core_family(n, core), d), None{}, hnone), hp),
        {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == False{} : Bool})

def supp_super_abstract_match(+n: Nat, +fam: MCS.Family<n>, +d: FinLib.At(n), +s: FinLib.At(n),
    +ms: Maybe<&2, FinLib.At(n)>, +hms: {ms == Some{s} : Maybe<&2, FinLib.At(n)>},
    +hok: {MCS.supp_super_ok(n, fam, d, ms) == True{} : Bool}) ->
    {MCS.is_abstract_of(n, fam, s) == True{} : Bool}:
  match ms:
    case None{}:
      MCS.maybe_none_some_absurd(FinLib.At(n), s, hms, {MCS.is_abstract_of(n, fam, s) == True{} : Bool})
    case Some{q}:
      +eqs: {q == s : FinLib.At(n)} = MCS.maybe_some_inj(FinLib.At(n), q, s, hms)
      %eqs : {MCS.is_abstract_of(n, fam, _) == True{} : Bool}
      Logic.and_left(MCS.is_abstract_of(n, fam, q),
        MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d)), hok)

def supp_super_abstract(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +d: FinLib.At(n), +s: FinLib.At(n),
    +hsup: {MCS.super_of(n, MCS.core_family(n, core), d) == Some{s} : Maybe<&2, FinLib.At(n)>}) ->
    {MCS.is_abstract_of(n, MCS.core_family(n, core), s) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hd: {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool} =
    supp_over_at(n, core, n, FinLib.indices(n), hsupp, d, Span.vec_mem_indices(n, d))
  +b1: Bool = Bool.or(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
    Syntax.origin_is_user(MCS.origin_of(n, fam, d)))
  +b2: Bool = Logic.imp_bool(MCS.is_abstract_of(n, fam, d),
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.and(MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d)),
        Bool.and(MCS.no_child_of_over(n, fam, d, n, FinLib.indices(n)),
          Bool.and(NatLib.range_eq(MCS.group_of(n, core, d), NatLib.unrestricted()),
            Bool.or(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.unrestricted()),
              Bool.and(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.exact_range(0n)),
                MCS.no_concrete_desc_over(n, fam, d, n, FinLib.indices(n)))))))))
  +b3: Bool = MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d))
  +b4: Bool = Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
    Logic.imp_bool(NatLib.is_lt(0n, NatLib.range_lo(MCS.group_of(n, core, d))),
      MCS.has_child_of_over(n, fam, d, n, FinLib.indices(n))))
  +h3: {b3 == True{} : Bool} =
    Logic.and_left(b3, b4, Logic.and_right(b2, Bool.and(b3, b4),
      Logic.and_right(b1, Bool.and(b2, Bool.and(b3, b4)), hd)))
  supp_super_abstract_match(n, fam, d, s, MCS.super_of(n, fam, d), hsup, h3)

def rw_is_abs(+n: Nat, +fam: MCS.Family<n>, +q: FinLib.At(n), +s: FinLib.At(n),
    eqs: {q == s : FinLib.At(n)},
    hq: {MCS.is_abstract_of(n, fam, q) == True{} : Bool}) ->
    {MCS.is_abstract_of(n, fam, s) == True{} : Bool}:
  %eqs : {MCS.is_abstract_of(n, fam, _) == True{} : Bool}
  hq

def ancestor_step_none(+n: Nat, +fam: MCS.Family<n>, +k: Nat, +s: FinLib.At(n)) ->
    {False{} == Groups.ancestor_step(n, fam, k, None{}, s) : Bool}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

def ancestor_step_from_super(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +k: Nat, +p: FinLib.At(n), +s: FinLib.At(n),
    +ms: Maybe<&2, FinLib.At(n)>,
    +hms: {MCS.super_of(n, MCS.core_family(n, core), p) == ms : Maybe<&2, FinLib.At(n)>},
    +hrest: {Groups.ancestor_step(n, MCS.core_family(n, core), k, ms, s) == True{} : Bool},
    ih: @+q: FinLib.At(n) ->
        {Groups.ancestor_step(n, MCS.core_family(n, core), k, Some{q}, s) == True{} : Bool} ->
        Logic.OrData({q == s : FinLib.At(n)}, {MCS.is_abstract_of(n, MCS.core_family(n, core), s) == True{} : Bool})) ->
    Logic.OrData({p == s : FinLib.At(n)}, {MCS.is_abstract_of(n, MCS.core_family(n, core), s) == True{} : Bool}):
  match ms:
    case None{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, Groups.ancestor_step(n, fam, k, None{}, s), True{},
          ancestor_step_none(n, fam, k, s), hrest),
        Logic.OrData({p == s : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, s) == True{} : Bool}))
    case Some{q}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +hq: {MCS.is_abstract_of(n, fam, q) == True{} : Bool} =
        supp_super_abstract(n, core, hsupp, p, q, hms)
      Span.or_elim(
        {q == s : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, s) == True{} : Bool},
        Logic.OrData({p == s : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, s) == True{} : Bool}),
        ih(q)(hrest),
        eqs => Inr{rw_is_abs(n, fam, q, s, eqs, hq)},
        hs => Inr{hs})

def ancestor_step_eq_or_abs(+n: Nat, +core: MCS.EffectiveCore<n>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +steps: Nat, +p: FinLib.At(n), +s: FinLib.At(n),
    +hanc: {Groups.ancestor_step(n, MCS.core_family(n, core), steps, Some{p}, s) == True{} : Bool}) ->
    Logic.OrData({p == s : FinLib.At(n)}, {MCS.is_abstract_of(n, MCS.core_family(n, core), s) == True{} : Bool}):
  match steps:
    case 0n: Inl{FinLib.fin_eq_sound(n, p, s, hanc)}
    case 1n+k:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      Span.or_split_use(
        FinLib.fin_eq(n, p, s),
        Groups.ancestor_step(n, fam, k, MCS.super_of(n, fam, p), s),
        Logic.OrData({p == s : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, s) == True{} : Bool}),
        hanc,
        heq => Inl{FinLib.fin_eq_sound(n, p, s, heq)},
        hrest =>
          ancestor_step_from_super(n, core, hsupp, k, p, s, MCS.super_of(n, fam, p), {==}, hrest,
            +q => hr => ancestor_step_eq_or_abs(n, core, hsupp, k, q, s, hr)))

# ---------------------------------------------------------------------------
# Typed/Parents/Abstracts/Disjoint extraction and concrete declaration descent
# ---------------------------------------------------------------------------

def row_typed_false_at(+nu: Nat, +tgt: FinLib.Vec(Bool, nu), +row: FinLib.Vec(Bool, nu),
    +h: {Semantics.row_typed_bool(nu, False{}, tgt, row) == True{} : Bool}, +x: FinLib.At(nu)) ->
    {FinLib.get(Bool, nu, row, x) == False{} : Bool}:
  +er: {row == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)} =
    Semantics.vec_bool_eq_sound(nu, row, Groups.vec_false(nu), h)
  Equal.trans(Bool, FinLib.get(Bool, nu, row, x), FinLib.get(Bool, nu, Groups.vec_false(nu), x), False{},
    Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, x), row, Groups.vec_false(nu), er),
    Semantics.get_vec_false(nu, x))

def row_typed_true_at(+nu: Nat, +tgt: FinLib.Vec(Bool, nu), +row: FinLib.Vec(Bool, nu),
    +h: {Semantics.row_typed_bool(nu, True{}, tgt, row) == True{} : Bool}, +x: FinLib.At(nu),
    +hx: {FinLib.get(Bool, nu, row, x) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, tgt, x) == True{} : Bool}:
  +ea: {Semantics.vec_and(nu, row, tgt) == row : FinLib.Vec(Bool, nu)} =
    Semantics.vec_bool_eq_sound(nu, Semantics.vec_and(nu, row, tgt), row, h)
  +hboth: {Bool.and(FinLib.get(Bool, nu, row, x), FinLib.get(Bool, nu, tgt, x)) == True{} : Bool} =
    Equal.trans(Bool,
      Bool.and(FinLib.get(Bool, nu, row, x), FinLib.get(Bool, nu, tgt, x)),
      FinLib.get(Bool, nu, Semantics.vec_and(nu, row, tgt), x), True{},
      Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.vec_and(nu, row, tgt), x),
        Bool.and(FinLib.get(Bool, nu, row, x), FinLib.get(Bool, nu, tgt, x)),
        Semantics.get_vec_and(nu, row, tgt, x)),
      Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.vec_and(nu, row, tgt), x),
        FinLib.get(Bool, nu, row, x), True{},
        Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, x),
          Semantics.vec_and(nu, row, tgt), row, ea), hx))
  Logic.and_right(FinLib.get(Bool, nu, row, x), FinLib.get(Bool, nu, tgt, x), hboth)

def mat_typed_at(+m: Nat, +nu: Nat, +src: FinLib.Vec(Bool, m), +tgt: FinLib.Vec(Bool, nu),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {Semantics.mat_typed_bool(m, nu, src, tgt, rows) == True{} : Bool}, +p: FinLib.At(m)) ->
    {Semantics.row_typed_bool(nu, FinLib.get(Bool, m, src, p), tgt,
       FinLib.get(FinLib.Vec(Bool, nu), m, rows, p)) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Semantics.row_typed_bool(nu, FinLib.get(Bool, 0n, src, p), tgt,
           FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, p)) == True{} : Bool}, p)
    case 1n+k:
      match src rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          match p:
            case FinLib.ZeroIndex{}:
              Logic.and_left(Semantics.row_typed_bool(nu, s, tgt, r),
                Semantics.mat_typed_bool(k, nu, ts, tgt, tr), h)
            case FinLib.NextIndex{j}:
              mat_typed_at(k, nu, ts, tgt, tr,
                Logic.and_right(Semantics.row_typed_bool(nu, s, tgt, r),
                  Semantics.mat_typed_bool(k, nu, ts, tgt, tr), h), j)

def row_typed_endpoints(+nu: Nat, +src_ok: Bool, +tgt: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu),
    +h: {Semantics.row_typed_bool(nu, src_ok, tgt, row) == True{} : Bool},
    +x: FinLib.At(nu), +hx: {FinLib.get(Bool, nu, row, x) == True{} : Bool}) ->
    Logic.And({src_ok == True{} : Bool}, {FinLib.get(Bool, nu, tgt, x) == True{} : Bool}):
  match src_ok:
    case False{}:
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, FinLib.get(Bool, nu, row, x), True{},
          Equal.sym(Bool, FinLib.get(Bool, nu, row, x), False{}, row_typed_false_at(nu, tgt, row, h, x)),
          hx),
        Logic.And({False{} == True{} : Bool}, {FinLib.get(Bool, nu, tgt, x) == True{} : Bool}))
    case True{}: ({==}, row_typed_true_at(nu, tgt, row, h, x, hx))

def contains_typed_endpoints(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu), +x: FinLib.At(nu),
    +hc: {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p, x) == True{} : Bool}) ->
    Logic.And(
      {FinLib.get(Bool, nu,
         Semantics.maybe_head_mask(n, nu, Semantics.cand_rel(n, nu, cand),
           MCS.parent_of(n, MCS.core_family(n, core), d)), p) == True{} : Bool},
      {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool}):
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +htd: {Semantics.typed_decl_bool(n, nu, fam, rel, d) == True{} : Bool} =
    all_decls_at(Semantics.CTyped{}, n, nu, core, rel, n, FinLib.indices(n), htyp, d,
      Span.vec_mem_indices(n, d))
  +hm: {Semantics.mat_typed_bool(nu, nu,
          Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
          Groups.head_mask(n, nu, rel, d), Semantics.contains_mat(n, nu, rel, d)) == True{} : Bool} =
    Logic.and_left(
      Semantics.mat_typed_bool(nu, nu,
        Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
        Groups.head_mask(n, nu, rel, d), Semantics.contains_mat(n, nu, rel, d)),
      Semantics.mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel, d),
        Semantics.maybe_head_mask(n, nu, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
        Semantics.deref_mat(n, nu, rel, d)),
      htd)
  row_typed_endpoints(nu,
    FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p),
    Groups.head_mask(n, nu, rel, d),
    Groups.contains_row(n, nu, rel, d, p),
    mat_typed_at(nu, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)),
      Groups.head_mask(n, nu, rel, d), Semantics.contains_mat(n, nu, rel, d), hm, p),
    x, hc)

def rows_unique_at(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {Semantics.rows_unique_bool(m, nu, mask, rows) == True{} : Bool}, +x: FinLib.At(m)) ->
    {Logic.imp_bool(FinLib.get(Bool, m, mask, x),
       NatLib.nat_eq(FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), m, rows, x)), 1n)) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Logic.imp_bool(FinLib.get(Bool, 0n, mask, x),
           NatLib.nat_eq(FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, x)), 1n)) == True{} : Bool},
        x)
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          match x:
            case FinLib.ZeroIndex{}:
              Logic.and_left(Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
                Semantics.rows_unique_bool(k, nu, tm, tr), h)
            case FinLib.NextIndex{j}:
              rows_unique_at(k, nu, tm, tr,
                Logic.and_right(Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
                  Semantics.rows_unique_bool(k, nu, tm, tr), h), j)

def opt_rows_unique_some(+n: Nat, +nu: Nat, +opt: Maybe<&2, FinLib.At(n)>, +c: FinLib.At(n),
    +hopt: {opt == Some{c} : Maybe<&2, FinLib.At(n)>},
    +mask: FinLib.Vec(Bool, nu), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {Semantics.opt_rows_unique_bool(n, nu, opt, mask, rows) == True{} : Bool}) ->
    {Semantics.rows_unique_bool(nu, nu, mask, rows) == True{} : Bool}:
  %hopt : {Semantics.opt_rows_unique_bool(n, nu, _, mask, rows) == True{} : Bool}
  h

def parents_unique_col(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +c: FinLib.At(n),
    +hp: {MCS.parent_of(n, MCS.core_family(n, core), d) == Some{c} : Maybe<&2, FinLib.At(n)>},
    +x: FinLib.At(nu),
    +hx: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool}) ->
    Semantics.UniqueHit<nu, Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d, x)>:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +hd: {Semantics.opt_rows_unique_bool(n, nu, MCS.parent_of(n, fam, d),
          Groups.head_mask(n, nu, rel, d),
          Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d))) == True{} : Bool} =
    all_decls_at(Semantics.CParents{}, n, nu, core, rel, n, FinLib.indices(n), hpar, d,
      Span.vec_mem_indices(n, d))
  +hru: {Semantics.rows_unique_bool(nu, nu, Groups.head_mask(n, nu, rel, d),
           Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d))) == True{} : Bool} =
    opt_rows_unique_some(n, nu, MCS.parent_of(n, fam, d), c, hp,
      Groups.head_mask(n, nu, rel, d),
      Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d)), hd)
  +hcnt_tr: {NatLib.nat_eq(FinLib.count_true(nu,
               FinLib.get(FinLib.Vec(Bool, nu), nu,
                 Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d)), x)), 1n) == True{} : Bool} =
    Logic.imp_sound(Groups.in_head(n, nu, rel, d, x),
      NatLib.nat_eq(FinLib.count_true(nu,
        FinLib.get(FinLib.Vec(Bool, nu), nu,
          Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d)), x)), 1n),
      rows_unique_at(nu, nu, Groups.head_mask(n, nu, rel, d),
        Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d)), hru, x), hx)
  +hcnt: {NatLib.nat_eq(FinLib.count_true(nu, Semantics.contains_col(n, nu, rel, d, x)), 1n) == True{} : Bool} =
    %get_transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d), x) :
      {NatLib.nat_eq(FinLib.count_true(nu, _), 1n) == True{} : Bool}
    hcnt_tr
  Semantics.unique_hit_sound(nu, Semantics.contains_col(n, nu, rel, d, x), hcnt)

# --- Super-height descent to find a concrete declaration for any x != root ---

def super_height(+n: Nat, +fam: MCS.Family<n>, +fuel: Nat, +mc: Maybe<&2, FinLib.At(n)>) -> Nat:
  match fuel:
    case 0n: 0n
    case 1n+p:
      match mc:
        case None{}: 0n
        case Some{c}: 1n+super_height(n, fam, p, MCS.super_of(n, fam, c))

def super_height_le_fuel(+n: Nat, +fam: MCS.Family<n>, +fuel: Nat, +mc: Maybe<&2, FinLib.At(n)>) ->
    NatLib.Le(super_height(n, fam, fuel, mc), fuel):
  match fuel:
    case 0n: {==}
    case 1n+p:
      match mc:
        case None{}: {==}
        case Some{c}: super_height_le_fuel(n, fam, p, MCS.super_of(n, fam, c))

def super_height_irrel(+n: Nat, +fam: MCS.Family<n>, +f1: Nat, +f2: Nat,
    +mc: Maybe<&2, FinLib.At(n)>,
    +h1: {MCS.super_acyclic_from(n, fam, f1, mc) == True{} : Bool},
    +h2: {MCS.super_acyclic_from(n, fam, f2, mc) == True{} : Bool}) ->
    {super_height(n, fam, f1, mc) == super_height(n, fam, f2, mc) : Nat}:
  match f1 f2:
    case 0n 0n: {==}
    case 0n 1n+p2:
      match mc:
        case None{}: {==}
        case Some{_}: Logic.false_eq_true_absurd(h1, {0n == super_height(n, fam, 1n+p2, mc) : Nat})
    case 1n+p1 0n:
      match mc:
        case None{}: {==}
        case Some{_}: Logic.false_eq_true_absurd(h2, {super_height(n, fam, 1n+p1, mc) == 0n : Nat})
    case 1n+p1 1n+p2:
      match mc:
        case None{}: {==}
        case Some{c}:
          Equal.cong(Nat, Nat, k => 1n+k,
            super_height(n, fam, p1, MCS.super_of(n, fam, c)),
            super_height(n, fam, p2, MCS.super_of(n, fam, c)),
            super_height_irrel(n, fam, p1, p2, MCS.super_of(n, fam, c), h1, h2))

def super_height_step(+n: Nat, +fam: MCS.Family<n>, +c: FinLib.At(n), +d: FinLib.At(n),
    +hsup: {MCS.super_of(n, fam, c) == Some{d} : Maybe<&2, FinLib.At(n)>},
    +hac: {MCS.super_acyclic_from(n, fam, n, Some{c}) == True{} : Bool},
    +had: {MCS.super_acyclic_from(n, fam, n, Some{d}) == True{} : Bool}) ->
    {super_height(n, fam, n, Some{c}) == 1n+super_height(n, fam, n, Some{d}) : Nat}:
  match n:
    case 0n:
      Empty.absurd({super_height(0n, fam, 0n, Some{c}) == 1n+super_height(0n, fam, 0n, Some{d}) : Nat}, c)
    case 1n+p:
      +had_p: {MCS.super_acyclic_from(1n+p, fam, p, Some{d}) == True{} : Bool} =
        %hsup : {MCS.super_acyclic_from(1n+p, fam, p, _) == True{} : Bool}
        hac
      +eh1: {super_height(1n+p, fam, p, MCS.super_of(1n+p, fam, c)) ==
             super_height(1n+p, fam, p, Some{d}) : Nat} =
        Equal.cong(Maybe<&2, FinLib.At(1n+p)>, Nat, m => super_height(1n+p, fam, p, m),
          MCS.super_of(1n+p, fam, c), Some{d}, hsup)
      Equal.cong(Nat, Nat, k => 1n+k,
        super_height(1n+p, fam, p, MCS.super_of(1n+p, fam, c)),
        super_height(1n+p, fam, 1n+p, Some{d}),
        Equal.trans(Nat,
          super_height(1n+p, fam, p, MCS.super_of(1n+p, fam, c)),
          super_height(1n+p, fam, p, Some{d}),
          super_height(1n+p, fam, 1n+p, Some{d}),
          eh1, super_height_irrel(1n+p, fam, p, 1n+p, Some{d}, had_p, had)))

def not_succ_le_self(+a: Nat, h: NatLib.Le(1n+a, a)) -> Empty:
  match a:
    case 0n: Logic.true_eq_false_empty(Equal.sym(Bool, False{}, True{}, h))
    case 1n+p: not_succ_le_self(p, h)

def abstract_xs_at(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.abstract_xs(n, nu, fam, rel, d, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool})
    case 1n+k:
      match xs:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, x, hd), Span.vec_mem_fin(nu, k, x, tl),
            {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool}, hmem,
            heq =>
              +ex: {x == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, hd, heq)
              %Equal.sym(FinLib.At(nu), x, hd, ex) :
                {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, _) == True{} : Bool}
              Logic.and_left(Semantics.abstract_at_x_bool(n, nu, fam, rel, d, hd),
                Semantics.abstract_xs(n, nu, fam, rel, d, k, tl), h),
            hrest =>
              abstract_xs_at(n, nu, fam, rel, d, k, tl,
                Logic.and_right(Semantics.abstract_at_x_bool(n, nu, fam, rel, d, hd),
                  Semantics.abstract_xs(n, nu, fam, rel, d, k, tl), h), x, hrest))

def maybe_fin_eq_some_eq(+n: Nat, +ms: Maybe<&2, FinLib.At(n)>, +d: FinLib.At(n),
    h: {MCS.maybe_fin_eq(n, ms, Some{d}) == True{} : Bool}) ->
    {ms == Some{d} : Maybe<&2, FinLib.At(n)>}:
  match ms:
    case None{}: Logic.false_eq_true_absurd(h, {None{} == Some{d} : Maybe<&2, FinLib.At(n)>})
    case Some{q}:
      Equal.cong(FinLib.At(n), Maybe<&2, FinLib.At(n)>, z => Some{z}, q, d,
        FinLib.fin_eq_sound(n, q, d, h))

type DirectSubWitness<-n: Nat, -nu: Nat, -fam: MCS.Family<n>, -rel: Groups.RelConfig<n, nu>,
    -d: FinLib.At(n), -x: FinLib.At(nu)> is Data:
  DirectSub{
    +sub: FinLib.At(n),
    +hsup: {MCS.super_of(n, fam, sub) == Some{d} : Maybe<&2, FinLib.At(n)>},
    +hin: {Groups.in_head(n, nu, rel, sub, x) == True{} : Bool}
  }

def direct_sub_from_hit(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +x: FinLib.At(nu),
    w: Semantics.AnyHit<n, Semantics.direct_subtypes_at(n, nu, fam, rel, d, x)>) ->
    DirectSubWitness<n, nu, fam, rel, d, x>:
  match w:
    case Semantics.AnyHit{c, hhit}:
      +hboth: {Bool.and(MCS.maybe_fin_eq(n, MCS.super_of(n, fam, c), Some{d}),
                 Groups.in_head(n, nu, rel, c, x)) == True{} : Bool} =
        Equal.trans(Bool,
          Bool.and(MCS.maybe_fin_eq(n, MCS.super_of(n, fam, c), Some{d}),
            Groups.in_head(n, nu, rel, c, x)),
          FinLib.get(Bool, n, Semantics.direct_subtypes_at(n, nu, fam, rel, d, x), c), True{},
          Equal.sym(Bool,
            FinLib.get(Bool, n, Semantics.direct_subtypes_at(n, nu, fam, rel, d, x), c),
            Bool.and(MCS.maybe_fin_eq(n, MCS.super_of(n, fam, c), Some{d}),
              Groups.in_head(n, nu, rel, c, x)),
            get_direct_subtypes_go(n, nu, d, x, n, MCS.fam_super(n, fam),
              Groups.cfg_head(n, nu, rel), c)),
          hhit)
      DirectSub{
        c,
        maybe_fin_eq_some_eq(n, MCS.super_of(n, fam, c), d,
          Logic.and_left(MCS.maybe_fin_eq(n, MCS.super_of(n, fam, c), Some{d}),
            Groups.in_head(n, nu, rel, c, x), hboth)),
        Logic.and_right(MCS.maybe_fin_eq(n, MCS.super_of(n, fam, c), Some{d}),
          Groups.in_head(n, nu, rel, c, x), hboth)
      }

def abstract_direct_sub(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +habs_all: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +x: FinLib.At(nu),
    +his_abs: {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == True{} : Bool},
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool}) ->
    DirectSubWitness<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), d, x>:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +hcd: {Logic.imp_bool(MCS.is_abstract_of(n, fam, d),
           Semantics.abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu))) == True{} : Bool} =
    all_decls_at(Semantics.CAbstracts{}, n, nu, core, rel, n, FinLib.indices(n), habs_all, d,
      Span.vec_mem_indices(n, d))
  +hxs: {Semantics.abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu)) == True{} : Bool} =
    Logic.imp_sound(MCS.is_abstract_of(n, fam, d),
      Semantics.abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu)), hcd, his_abs)
  +hatx: {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool} =
    abstract_xs_at(n, nu, fam, rel, d, nu, FinLib.indices(nu), hxs, x, Span.vec_mem_indices(nu, x))
  +subs: FinLib.Vec(Bool, n) = Semantics.direct_subtypes_at(n, nu, fam, rel, d, x)
  +hany: {FinLib.vec_any_true(n, subs) == True{} : Bool} =
    Logic.imp_sound(Groups.in_head(n, nu, rel, d, x), FinLib.vec_any_true(n, subs),
      Logic.and_left(
        Logic.imp_bool(Groups.in_head(n, nu, rel, d, x), FinLib.vec_any_true(n, subs)),
        NatLib.is_le(FinLib.count_true(n, subs), 1n), hatx),
      hin)
  direct_sub_from_hit(n, nu, fam, rel, d, x, Semantics.any_hit_sound(n, subs, hany))

type ConcreteDecl<-n: Nat, -nu: Nat, -fam: MCS.Family<n>, -rel: Groups.RelConfig<n, nu>,
    -x: FinLib.At(nu)> is Data:
  ConcreteDecl{
    +decl: FinLib.At(n),
    +hconc: {MCS.is_abstract_of(n, fam, decl) == False{} : Bool},
    +hin: {Groups.in_head(n, nu, rel, decl, x) == True{} : Bool}
  }

def descend_concrete_sub(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +x: FinLib.At(nu), +budget: Nat, +d: FinLib.At(n),
    +hbud: NatLib.Le(n, Nat.add(budget, super_height(n, MCS.core_family(n, core), n, Some{d}))),
    w: DirectSubWitness<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), d, x>,
    ih: @+bp: Nat -> @+c: FinLib.At(n) -> {budget == 1n+bp : Nat} ->
        NatLib.Le(n, Nat.add(bp, super_height(n, MCS.core_family(n, core), n, Some{c}))) ->
        {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), c, x) == True{} : Bool} ->
        ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>) ->
    ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>:
  match budget w:
    case 0n DirectSub{c, hsup, _}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +hd_ht: Nat = super_height(n, fam, n, Some{d})
      +hc_ht: Nat = super_height(n, fam, n, Some{c})
      +eh: {hc_ht == 1n+hd_ht : Nat} =
        super_height_step(n, fam, c, d, hsup,
          wf_super_acyclic(n, core, hwf, c), wf_super_acyclic(n, core, hwf, d))
      +hle1: NatLib.Le(1n+hd_ht, n) =
        %eh : NatLib.Le(_, n)
        super_height_le_fuel(n, fam, n, Some{c})
      Empty.absurd(ConcreteDecl<n, nu, fam, rel, x>,
        not_succ_le_self(hd_ht, NatLib.le_trans(1n+hd_ht, n, hd_ht, hle1, hbud)))
    case 1n+bp DirectSub{c, hsup, hinc}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +hd_ht: Nat = super_height(n, fam, n, Some{d})
      +hc_ht: Nat = super_height(n, fam, n, Some{c})
      +eh: {hc_ht == 1n+hd_ht : Nat} =
        super_height_step(n, fam, c, d, hsup,
          wf_super_acyclic(n, core, hwf, c), wf_super_acyclic(n, core, hwf, d))
      +hbud_c: NatLib.Le(n, Nat.add(bp, hc_ht)) =
        %Equal.sym(Nat, hc_ht, 1n+hd_ht, eh) : NatLib.Le(n, Nat.add(bp, _))
        %Equal.sym(Nat, Nat.add(bp, 1n+hd_ht), 1n+Nat.add(bp, hd_ht), NatLib.add_succ_r(bp, hd_ht)) :
          NatLib.Le(n, _)
        hbud
      ih(bp)(c)({==})(hbud_c)(hinc)

def descend_concrete_branch(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +budget: Nat, +d: FinLib.At(n),
    +hbud: NatLib.Le(n, Nat.add(budget, super_height(n, MCS.core_family(n, core), n, Some{d}))),
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool},
    +is_abs: Bool, +ha: {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == is_abs : Bool},
    ih: @+bp: Nat -> @+c: FinLib.At(n) -> {budget == 1n+bp : Nat} ->
        NatLib.Le(n, Nat.add(bp, super_height(n, MCS.core_family(n, core), n, Some{c}))) ->
        {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), c, x) == True{} : Bool} ->
        ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>) ->
    ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>:
  match is_abs:
    case False{}: ConcreteDecl{d, ha, hin}
    case True{}:
      descend_concrete_sub(n, nu, core, cand, hwf, x, budget, d, hbud,
        abstract_direct_sub(n, nu, core, cand, habs, d, x, ha, hin), ih)

def rw_budget_le(+n: Nat, +h: Nat, +bp0: Nat, +bp: Nat,
    e: {bp0 == bp : Nat},
    hbc: NatLib.Le(n, Nat.add(bp, h))) -> NatLib.Le(n, Nat.add(bp0, h)):
  %Equal.sym(Nat, bp0, bp, e) : NatLib.Le(n, Nat.add(_, h))
  hbc

def descend_concrete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +budget: Nat, +d: FinLib.At(n),
    +hbud: NatLib.Le(n, Nat.add(budget, super_height(n, MCS.core_family(n, core), n, Some{d}))),
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool}) ->
    ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>:
  match budget:
    case 0n:
      descend_concrete_branch(n, nu, core, cand, hwf, habs, x, 0n, d, hbud, hin,
        MCS.is_abstract_of(n, MCS.core_family(n, core), d), {==},
        +bp => +c => heq => _ => _ =>
          NatLib.nat_zero_succ_absurd(bp, heq,
            ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>))
    case 1n+bp0:
      descend_concrete_branch(n, nu, core, cand, hwf, habs, x, 1n+bp0, d, hbud, hin,
        MCS.is_abstract_of(n, MCS.core_family(n, core), d), {==},
        +bp => +c => heq => hbc => hinc =>
          descend_concrete(n, nu, core, cand, hwf, habs, x, bp0, c,
            rw_budget_le(n, super_height(n, MCS.core_family(n, core), n, Some{c}),
              bp0, bp, NatLib.nat_succ_inj(bp0, bp, heq), hbc),
            hinc))

def all_used_at(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.all_used_over(n, nu, fam, rel, r_obj, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool})
    case 1n+k:
      match xs:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, x, hd), Span.vec_mem_fin(nu, k, x, tl),
            {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool}, hmem,
            heq =>
              +ex: {x == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, hd, heq)
              %Equal.sym(FinLib.At(nu), x, hd, ex) :
                {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, _) == True{} : Bool}
              Logic.and_left(Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, hd),
                Semantics.all_used_over(n, nu, fam, rel, r_obj, k, tl), h),
            hrest =>
              all_used_at(n, nu, fam, rel, r_obj, k, tl,
                Logic.and_right(Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, hd),
                  Semantics.all_used_over(n, nu, fam, rel, r_obj, k, tl), h), x, hrest))

def non_root_hit_to_decl(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +d: FinLib.At(n),
    +hhit: {FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d) == True{} : Bool},
    +eqr: Bool, +heqr: {FinLib.fin_eq(n, d, MCS.fam_root(n, fam)) == eqr : Bool}) ->
    {Groups.in_head(n, nu, rel, d, x) == True{} : Bool}:
  match eqr:
    case True{}:
      +ed: {d == MCS.fam_root(n, fam) : FinLib.At(n)} =
        FinLib.fin_eq_sound(n, d, MCS.fam_root(n, fam), heqr)
      +hf: {FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d) == False{} : Bool} =
        %Equal.sym(FinLib.At(n), d, MCS.fam_root(n, fam), ed) :
          {FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), _) == False{} : Bool}
        get_set_same(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x),
          MCS.fam_root(n, fam), False{})
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{},
          FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d), True{},
          Equal.sym(Bool,
            FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d), False{}, hf),
          hhit),
        {Groups.in_head(n, nu, rel, d, x) == True{} : Bool})
    case False{}:
      +ec: {FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d) ==
            FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x), d) : Bool} =
        get_set_ne_false(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x),
          MCS.fam_root(n, fam), False{}, d, heqr)
      Equal.trans(Bool,
        Groups.in_head(n, nu, rel, d, x),
        FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x), d), True{},
        Equal.sym(Bool,
          FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x), d),
          Groups.in_head(n, nu, rel, d, x),
          Semantics.get_col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x, d)),
        Equal.trans(Bool,
          FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x), d),
          FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d), True{},
          Equal.sym(Bool,
            FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, x), d),
            FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), x), d), ec),
          hhit))

def concrete_decl_from_hit(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    w: Semantics.AnyHit<n,
         Semantics.non_root_decls_at(n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x)>) ->
    ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>:
  match w:
    case Semantics.AnyHit{d, hhit}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      descend_concrete(n, nu, core, cand, hwf, habs, x, n, d,
        Trace.le_add_right(n, super_height(n, fam, n, Some{d})),
        non_root_hit_to_decl(n, nu, fam, rel, x, d, hhit, FinLib.fin_eq(n, d, MCS.fam_root(n, fam)), {==}))

def find_concrete_decl(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool}) ->
    ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
  +b1: Bool = Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
    Semantics.singleton_mask(nu, r_obj))
  +b2: Bool = Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
    Groups.vec_false(n))
  +b3: Bool = Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))
  +hall: {b3 == True{} : Bool} = Logic.and_right(b2, b3, Logic.and_right(b1, Bool.and(b2, b3), hroot))
  +hused: {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool} =
    all_used_at(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu), hall, x, Span.vec_mem_indices(nu, x))
  +hnot: {Bool.not(FinLib.fin_eq(nu, x, r_obj)) == True{} : Bool} =
    Equal.cong(Bool, Bool, Bool.not, FinLib.fin_eq(nu, x, r_obj), False{}, hne)
  +hany: {FinLib.vec_any_true(n, Semantics.non_root_decls_at(n, nu, fam, rel, x)) == True{} : Bool} =
    Logic.imp_sound(Bool.not(FinLib.fin_eq(nu, x, r_obj)),
      FinLib.vec_any_true(n, Semantics.non_root_decls_at(n, nu, fam, rel, x)), hused, hnot)
  concrete_decl_from_hit(n, nu, core, cand, hwf, habs, x,
    Semantics.any_hit_sound(n, Semantics.non_root_decls_at(n, nu, fam, rel, x), hany))

# --- Uniqueness of concrete declaration per object (from Disjoint + Supported) ---

def disjoint_d2s_at(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d1: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m),
    +h: {Semantics.disjoint_d2s(n, nu, fam, rel, d1, m, d2s) == True{} : Bool},
    +d2: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d2, d2s) == True{} : Bool}) ->
    {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool})
    case 1n+k:
      match d2s:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(n, d2, hd), Span.vec_mem_fin(n, k, d2, tl),
            {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool}, hmem,
            heq =>
              +ed: {d2 == hd : FinLib.At(n)} = FinLib.fin_eq_sound(n, d2, hd, heq)
              %Equal.sym(FinLib.At(n), d2, hd, ed) :
                {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, _) == True{} : Bool}
              Logic.and_left(Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, hd),
                Semantics.disjoint_d2s(n, nu, fam, rel, d1, k, tl), h),
            hrest =>
              disjoint_d2s_at(n, nu, fam, rel, d1, k, tl,
                Logic.and_right(Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, hd),
                  Semantics.disjoint_d2s(n, nu, fam, rel, d1, k, tl), h), d2, hrest))

def unique_concrete_decl(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d1: FinLib.At(n), +d2: FinLib.At(n), +x: FinLib.At(nu),
    +hc1: {MCS.is_abstract_of(n, MCS.core_family(n, core), d1) == False{} : Bool},
    +hc2: {MCS.is_abstract_of(n, MCS.core_family(n, core), d2) == False{} : Bool},
    +h1: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d1, x) == True{} : Bool},
    +h2: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d2, x) == True{} : Bool}) ->
    {d1 == d2 : FinLib.At(n)}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +hp: {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool} =
    disjoint_d2s_at(n, nu, fam, rel, d1, n, FinLib.indices(n),
      all_decls_at(Semantics.CDisjoint{}, n, nu, core, rel, n, FinLib.indices(n), hdisj, d1,
        Span.vec_mem_indices(n, d1)),
      d2, Span.vec_mem_indices(n, d2))
  +m1: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d1)
  +m2: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d2)
  Span.or_split_use(
    Bool.or(Groups.ancestor_bool(n, fam, d1, d2), Groups.ancestor_bool(n, fam, d2, d1)),
    Semantics.masks_disjoint_bool(nu, m1, m2),
    {d1 == d2 : FinLib.At(n)}, hp,
    hanc =>
      Span.or_split_use(
        Groups.ancestor_bool(n, fam, d1, d2), Groups.ancestor_bool(n, fam, d2, d1),
        {d1 == d2 : FinLib.At(n)}, hanc,
        h12 =>
          Span.or_elim({d1 == d2 : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, d2) == True{} : Bool},
            {d1 == d2 : FinLib.At(n)},
            ancestor_step_eq_or_abs(n, core, hsupp, n, d1, d2, h12),
            eq => eq,
            ha2 => Logic.false_eq_true_absurd(
                     Equal.trans(Bool, False{}, MCS.is_abstract_of(n, fam, d2), True{},
                       Equal.sym(Bool, MCS.is_abstract_of(n, fam, d2), False{}, hc2), ha2),
                     {d1 == d2 : FinLib.At(n)})),
        h21 =>
          Span.or_elim({d2 == d1 : FinLib.At(n)}, {MCS.is_abstract_of(n, fam, d1) == True{} : Bool},
            {d1 == d2 : FinLib.At(n)},
            ancestor_step_eq_or_abs(n, core, hsupp, n, d2, d1, h21),
            eq => Equal.sym(FinLib.At(n), d2, d1, eq),
            ha1 => Logic.false_eq_true_absurd(
                     Equal.trans(Bool, False{}, MCS.is_abstract_of(n, fam, d1), True{},
                       Equal.sym(Bool, MCS.is_abstract_of(n, fam, d1), False{}, hc1), ha1),
                     {d1 == d2 : FinLib.At(n)}))),
    hmd =>
      +e0: {Semantics.vec_and(nu, m1, m2) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)} =
        Semantics.vec_bool_eq_sound(nu, Semantics.vec_and(nu, m1, m2), Groups.vec_false(nu), hmd)
      +hf: {Bool.and(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x)) == False{} : Bool} =
        Equal.trans(Bool,
          Bool.and(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x)),
          FinLib.get(Bool, nu, Semantics.vec_and(nu, m1, m2), x), False{},
          Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.vec_and(nu, m1, m2), x),
            Bool.and(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x)),
            Semantics.get_vec_and(nu, m1, m2, x)),
          Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.vec_and(nu, m1, m2), x),
            FinLib.get(Bool, nu, Groups.vec_false(nu), x), False{},
            Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, x),
              Semantics.vec_and(nu, m1, m2), Groups.vec_false(nu), e0),
            Semantics.get_vec_false(nu, x)))
      Logic.bool_absurd(
        Equal.trans(Bool, True{}, Bool.and(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x)), False{},
          Equal.sym(Bool, Bool.and(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x)), True{},
            Logic.and_join(FinLib.get(Bool, nu, m1, x), FinLib.get(Bool, nu, m2, x), h1, h2)),
          hf),
        {d1 == d2 : FinLib.At(n)}))

# ---------------------------------------------------------------------------
# Exact characterization of root / non-root parents and contains recovery
# ---------------------------------------------------------------------------

def non_root_head_false_at_root(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +hne: {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == False{} : Bool}) ->
    {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, Semantics.cand_root(n, nu, cand)) == False{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
  +b1: Bool = Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
    Semantics.singleton_mask(nu, r_obj))
  +b2: Bool = Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
    Groups.vec_false(n))
  +b3: Bool = Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))
  +e2: {Semantics.non_root_decls_at(n, nu, fam, rel, r_obj) == Groups.vec_false(n) : FinLib.Vec(Bool, n)} =
    Semantics.vec_bool_eq_sound(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
      Groups.vec_false(n), Logic.and_left(b2, b3, Logic.and_right(b1, Bool.and(b2, b3), hroot)))
  Equal.trans(Bool,
    Groups.in_head(n, nu, rel, d, r_obj),
    FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj), d), False{},
    Equal.sym(Bool,
      FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj), d),
      Groups.in_head(n, nu, rel, d, r_obj),
      Semantics.get_col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj, d)),
    Equal.trans(Bool,
      FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj), d),
      FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), d), False{},
      Equal.sym(Bool,
        FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), d),
        FinLib.get(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj), d),
        get_set_ne_false(Bool, n, Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), r_obj),
          MCS.fam_root(n, fam), False{}, d, hne)),
      Equal.trans(Bool,
        FinLib.get(Bool, n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), d),
        FinLib.get(Bool, n, Groups.vec_false(n), d), False{},
        Equal.cong(FinLib.Vec(Bool, n), Bool, v => FinLib.get(Bool, n, v, d),
          Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n), e2),
        Semantics.get_vec_false(n, d))))

def contains_at_root_step_ep(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu),
    +is_r: Bool, +his_r: {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == is_r : Bool},
    ep: Logic.And(
          {FinLib.get(Bool, nu,
             Semantics.maybe_head_mask(n, nu, Semantics.cand_rel(n, nu, cand),
               MCS.parent_of(n, MCS.core_family(n, core), d)), p) == True{} : Bool},
          {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d,
             Semantics.cand_root(n, nu, cand)) == True{} : Bool})) ->
    {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p,
       Semantics.cand_root(n, nu, cand)) == False{} : Bool}:
  match is_r:
    case True{}:
      match ep:
        case (hp_ok, _):
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
          +ed: {d == MCS.fam_root(n, fam) : FinLib.At(n)} =
            FinLib.fin_eq_sound(n, d, MCS.fam_root(n, fam), his_r)
          +hnone: {MCS.parent_of(n, fam, d) == None{} : Maybe<&2, FinLib.At(n)>} =
            %Equal.sym(FinLib.At(n), d, MCS.fam_root(n, fam), ed) :
              {MCS.parent_of(n, fam, _) == None{} : Maybe<&2, FinLib.At(n)>}
            wf_root_parent_none(n, core, hwf)
          +hf: {FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p) == False{} : Bool} =
            Equal.trans(Bool,
              FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p),
              FinLib.get(Bool, nu, Groups.vec_false(nu), p), False{},
              Equal.cong(Maybe<&2, FinLib.At(n)>, Bool,
                m => FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, m), p),
                MCS.parent_of(n, fam, d), None{}, hnone),
              Semantics.get_vec_false(nu, p))
          Logic.false_eq_true_absurd(
            Equal.trans(Bool, False{},
              FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p), True{},
              Equal.sym(Bool,
                FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p), False{}, hf),
              hp_ok),
            {Groups.contains_at(n, nu, rel, d, p, r_obj) == False{} : Bool})
    case False{}:
      match ep:
        case (_, hx_ok):
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
          +hf: {Groups.in_head(n, nu, rel, d, r_obj) == False{} : Bool} =
            non_root_head_false_at_root(n, nu, core, cand, hroot, d, his_r)
          Logic.false_eq_true_absurd(
            Equal.trans(Bool, False{}, Groups.in_head(n, nu, rel, d, r_obj), True{},
              Equal.sym(Bool, Groups.in_head(n, nu, rel, d, r_obj), False{}, hf), hx_ok),
            {Groups.contains_at(n, nu, rel, d, p, r_obj) == False{} : Bool})

def contains_at_root_step(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu),
    +val: Bool, +hval: {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p,
      Semantics.cand_root(n, nu, cand)) == val : Bool},
    +is_r: Bool, +his_r: {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == is_r : Bool}) ->
    {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p,
       Semantics.cand_root(n, nu, cand)) == False{} : Bool}:
  match val:
    case False{}: hval
    case True{}:
      contains_at_root_step_ep(n, nu, core, cand, hwf, hroot, d, p, is_r, his_r,
        contains_typed_endpoints(n, nu, core, cand, htyp, d, p,
          Semantics.cand_root(n, nu, cand), hval))

def contains_at_root_false(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu)) ->
    {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p,
       Semantics.cand_root(n, nu, cand)) == False{} : Bool}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  contains_at_root_step(n, nu, core, cand, hwf, htyp, hroot, d, p,
    Groups.contains_at(n, nu, rel, d, p, Semantics.cand_root(n, nu, cand)), {==},
    FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))), {==})

def all_parents_root_false_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m), +p: FinLib.At(nu)) ->
    {FinLib.get(Bool, nu,
       all_parents_of_go(n, nu, Semantics.cand_rel(n, nu, cand),
         Semantics.cand_root(n, nu, cand), m, ds), p) == False{} : Bool}:
  match m:
    case 0n: Semantics.get_vec_false(nu, p)
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
          +col: FinLib.Vec(Bool, nu) = Semantics.contains_col(n, nu, rel, d, r_obj)
          +rest: FinLib.Vec(Bool, nu) = all_parents_of_go(n, nu, rel, r_obj, k, tl)
          +hc: {FinLib.get(Bool, nu, col, p) == False{} : Bool} =
            Equal.trans(Bool, FinLib.get(Bool, nu, col, p),
              Groups.contains_at(n, nu, rel, d, p, r_obj), False{},
              Semantics.get_col_of_matrix(nu, nu, Semantics.contains_mat(n, nu, rel, d), r_obj, p),
              contains_at_root_false(n, nu, core, cand, hwf, htyp, hroot, d, p))
          +hr: {FinLib.get(Bool, nu, rest, p) == False{} : Bool} =
            all_parents_root_false_over(n, nu, core, cand, hwf, htyp, hroot, k, tl, p)
          Equal.trans(Bool, FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p),
            Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)), False{},
            Semantics.get_vec_or(nu, col, rest, p),
            Finite.bool_or_congr(FinLib.get(Bool, nu, col, p), False{},
              FinLib.get(Bool, nu, rest, p), False{}, hc, hr))

def extract_parent_root_none(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool}) ->
    {extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand),
       Semantics.cand_root(n, nu, cand)) == None{} : Maybe<&2, FinLib.At(nu)>}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
  +em: {parent_mask_of(n, nu, rel, r_obj) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)} =
    FinLib.vec_bool_ext(nu, parent_mask_of(n, nu, rel, r_obj), Groups.vec_false(nu),
      +p => Equal.trans(Bool,
        FinLib.get(Bool, nu, parent_mask_of(n, nu, rel, r_obj), p), False{},
        FinLib.get(Bool, nu, Groups.vec_false(nu), p),
        all_parents_root_false_over(n, nu, core, cand, hwf, htyp, hroot, n, FinLib.indices(n), p),
        Equal.sym(Bool, FinLib.get(Bool, nu, Groups.vec_false(nu), p), False{},
          Semantics.get_vec_false(nu, p))))
  Equal.trans(Maybe<&2, FinLib.At(nu)>,
    find_first_true(nu, parent_mask_of(n, nu, rel, r_obj)),
    find_first_true(nu, Groups.vec_false(nu)), None{},
    Equal.cong(FinLib.Vec(Bool, nu), Maybe<&2, FinLib.At(nu)>, m => find_first_true(nu, m),
      parent_mask_of(n, nu, rel, r_obj), Groups.vec_false(nu), em),
    find_first_true_false(nu))

# --- Non-root object canonical (d0, c0, p0) bundle ---

type NonRootOwner<-n: Nat, -nu: Nat, -core: MCS.EffectiveCore<n>,
    -cand: Semantics.FinCandidate<n, nu>, -x: FinLib.At(nu)> is Data:
  NonRootOwner{
    +d0: FinLib.At(n),
    +c0: FinLib.At(n),
    +p0: FinLib.At(nu),
    +hconc: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hpar_d: {MCS.parent_of(n, MCS.core_family(n, core), d0) == Some{c0} : Maybe<&2, FinLib.At(n)>},
    +hcol: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
            Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)}
  }

def decl_ne_root_of_non_root_obj(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +x: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool},
    +eqr: Bool, +heqr: {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == eqr : Bool}) ->
    {FinLib.fin_eq(n, d, MCS.fam_root(n, MCS.core_family(n, core))) == False{} : Bool}:
  match eqr:
    case False{}: heqr
    case True{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      +ed: {d == MCS.fam_root(n, fam) : FinLib.At(n)} =
        FinLib.fin_eq_sound(n, d, MCS.fam_root(n, fam), heqr)
      +h1: {Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)) == Semantics.singleton_mask(nu, r_obj) : FinLib.Vec(Bool, nu)} =
        Semantics.vec_bool_eq_sound(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
          Semantics.singleton_mask(nu, r_obj),
          Logic.and_left(
            Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
              Semantics.singleton_mask(nu, r_obj)),
            Bool.and(
              Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n)),
              Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))),
            hroot))
      +hin_r: {Groups.in_head(n, nu, rel, MCS.fam_root(n, fam), x) == True{} : Bool} =
        %ed : {Groups.in_head(n, nu, rel, _, x) == True{} : Bool}
        hin
      +heqx: {FinLib.fin_eq(nu, r_obj, x) == True{} : Bool} =
        Equal.trans(Bool, FinLib.fin_eq(nu, r_obj, x),
          FinLib.get(Bool, nu, Semantics.singleton_mask(nu, r_obj), x), True{},
          Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, r_obj), x),
            FinLib.fin_eq(nu, r_obj, x), Semantics.get_singleton_mask(nu, r_obj, x)),
          Equal.trans(Bool,
            FinLib.get(Bool, nu, Semantics.singleton_mask(nu, r_obj), x),
            Groups.in_head(n, nu, rel, MCS.fam_root(n, fam), x), True{},
            Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, x),
              Semantics.singleton_mask(nu, r_obj), Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
              Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
                Semantics.singleton_mask(nu, r_obj), h1)),
            hin_r))
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, FinLib.fin_eq(nu, x, r_obj), True{},
          Equal.sym(Bool, FinLib.fin_eq(nu, x, r_obj), False{}, hne),
          Equal.trans(Bool, FinLib.fin_eq(nu, x, r_obj), FinLib.fin_eq(nu, r_obj, x), True{},
            Span.fin_eq_symm(nu, x, r_obj), heqx)),
        {FinLib.fin_eq(n, d, MCS.fam_root(n, fam)) == False{} : Bool})

def owner_from_unique(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, +x: FinLib.At(nu),
    +d0: FinLib.At(n), +c0: FinLib.At(n),
    +hconc: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d0) == Some{c0} : Maybe<&2, FinLib.At(n)>},
    u: Semantics.UniqueHit<nu, Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x)>) ->
    NonRootOwner<n, nu, core, cand, x>:
  match u:
    case Semantics.UniqueHit{p0, hcol}: NonRootOwner{d0, c0, p0, hconc, hin, hmp, hcol}

def owner_from_parent_opt(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    +d0: FinLib.At(n),
    +hconc: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d0) == mp : Maybe<&2, FinLib.At(n)>}) ->
    NonRootOwner<n, nu, core, cand, x>:
  match mp:
    case None{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +hdne: {FinLib.fin_eq(n, d0, MCS.fam_root(n, fam)) == False{} : Bool} =
        decl_ne_root_of_non_root_obj(n, nu, core, cand, hroot, d0, x, hne, hin,
          FinLib.fin_eq(n, d0, MCS.fam_root(n, fam)), {==})
      +habs_d0: {MCS.is_abstract_of(n, fam, d0) == True{} : Bool} =
        wf_parent_none_abstract(n, core, hwf, d0, hmp, hdne)
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, MCS.is_abstract_of(n, fam, d0), True{},
          Equal.sym(Bool, MCS.is_abstract_of(n, fam, d0), False{}, hconc), habs_d0),
        NonRootOwner<n, nu, core, cand, x>)
    case Some{c0}:
      owner_from_unique(n, nu, core, cand, x, d0, c0, hconc, hin, hmp,
        parents_unique_col(n, nu, core, cand, hpar, d0, c0, hmp, x, hin))

def owner_from_concrete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    cd: ConcreteDecl<n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand), x>) ->
    NonRootOwner<n, nu, core, cand, x>:
  match cd:
    case ConcreteDecl{d0, hconc, hin}:
      owner_from_parent_opt(n, nu, core, cand, hwf, hroot, hpar, x, hne, d0, hconc, hin,
        MCS.parent_of(n, MCS.core_family(n, core), d0), {==})

def find_non_root_owner(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool}) ->
    NonRootOwner<n, nu, core, cand, x>:
  owner_from_concrete(n, nu, core, cand, hwf, hroot, hpar, x, hne,
    find_concrete_decl(n, nu, core, cand, hwf, hroot, habs, x, hne))

def contains_implies_eq_owner_ep(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d0: FinLib.At(n), +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +x: FinLib.At(nu), +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu),
    +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d) == mp : Maybe<&2, FinLib.At(n)>},
    ep: Logic.And(
          {FinLib.get(Bool, nu,
             Semantics.maybe_head_mask(n, nu, Semantics.cand_rel(n, nu, cand),
               MCS.parent_of(n, MCS.core_family(n, core), d)), p) == True{} : Bool},
          {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool})) ->
    {d == d0 : FinLib.At(n)}:
  match mp:
    case None{}:
      match ep:
        case (hp_ok, _):
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +hf: {FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p) == False{} : Bool} =
            Equal.trans(Bool,
              FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p),
              FinLib.get(Bool, nu, Groups.vec_false(nu), p), False{},
              Equal.cong(Maybe<&2, FinLib.At(n)>, Bool,
                m => FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, m), p),
                MCS.parent_of(n, fam, d), None{}, hmp),
              Semantics.get_vec_false(nu, p))
          Logic.false_eq_true_absurd(
            Equal.trans(Bool, False{},
              FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p), True{},
              Equal.sym(Bool,
                FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p), False{}, hf),
              hp_ok),
            {d == d0 : FinLib.At(n)})
    case Some{c}:
      match ep:
        case (_, hx_ok):
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          unique_concrete_decl(n, nu, core, cand, hsupp, hdisj, d, d0, x,
            supp_parent_some_concrete(n, core, hsupp, d, c, hmp, MCS.is_abstract_of(n, fam, d), {==}),
            hconc0, hx_ok, hin0)

def contains_implies_eq_owner_decl(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d0: FinLib.At(n), +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +x: FinLib.At(nu), +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu),
    +hc: {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p, x) == True{} : Bool},
    +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d) == mp : Maybe<&2, FinLib.At(n)>}) ->
    {d == d0 : FinLib.At(n)}:
  contains_implies_eq_owner_ep(n, nu, core, cand, hsupp, hdisj, d0, hconc0, x, hin0, d, p, mp, hmp,
    contains_typed_endpoints(n, nu, core, cand, htyp, d, p, x, hc))

def contains_implies_eq_owner_parent(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +x: FinLib.At(nu), +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)},
    +d: FinLib.At(n), +p: FinLib.At(nu),
    +hc: {Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p, x) == True{} : Bool}) ->
    {FinLib.fin_eq(nu, p0, p) == True{} : Bool}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +ed: {d == d0 : FinLib.At(n)} =
    contains_implies_eq_owner_decl(n, nu, core, cand, hsupp, htyp, hdisj, d0, hconc0, x, hin0,
      d, p, hc, MCS.parent_of(n, MCS.core_family(n, core), d), {==})
  +hc0: {Groups.contains_at(n, nu, rel, d0, p, x) == True{} : Bool} =
    %ed : {Groups.contains_at(n, nu, rel, _, p, x) == True{} : Bool}
    hc
  Equal.trans(Bool, FinLib.fin_eq(nu, p0, p),
    FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p), True{},
    Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p),
      FinLib.fin_eq(nu, p0, p), Semantics.get_singleton_mask(nu, p0, p)),
    Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p),
      FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p), True{},
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, p),
        Semantics.singleton_mask(nu, p0), Semantics.contains_col(n, nu, rel, d0, x),
        Equal.sym(FinLib.Vec(Bool, nu), Semantics.contains_col(n, nu, rel, d0, x),
          Semantics.singleton_mask(nu, p0), hcol0)),
      Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p),
        Groups.contains_at(n, nu, rel, d0, p, x), True{},
        Semantics.get_col_of_matrix(nu, nu, Semantics.contains_mat(n, nu, rel, d0), x, p), hc0)))

def all_parents_true_implies_p0(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +x: FinLib.At(nu), +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m), +p: FinLib.At(nu),
    +h: {FinLib.get(Bool, nu, all_parents_of_go(n, nu, Semantics.cand_rel(n, nu, cand), x, m, ds), p) == True{} : Bool}) ->
    {FinLib.fin_eq(nu, p0, p) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, FinLib.get(Bool, nu, Groups.vec_false(nu), p), True{},
          Equal.sym(Bool, FinLib.get(Bool, nu, Groups.vec_false(nu), p), False{},
            Semantics.get_vec_false(nu, p)), h),
        {FinLib.fin_eq(nu, p0, p) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +col: FinLib.Vec(Bool, nu) = Semantics.contains_col(n, nu, rel, d, x)
          +rest: FinLib.Vec(Bool, nu) = all_parents_of_go(n, nu, rel, x, k, tl)
          +hor: {Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)) == True{} : Bool} =
            Equal.trans(Bool, Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)),
              FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p), True{},
              Equal.sym(Bool, FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p),
                Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)),
                Semantics.get_vec_or(nu, col, rest, p)), h)
          Span.or_split_use(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p),
            {FinLib.fin_eq(nu, p0, p) == True{} : Bool}, hor,
            h1 =>
              +hc: {Groups.contains_at(n, nu, rel, d, p, x) == True{} : Bool} =
                Equal.trans(Bool, Groups.contains_at(n, nu, rel, d, p, x),
                  FinLib.get(Bool, nu, col, p), True{},
                  Equal.sym(Bool, FinLib.get(Bool, nu, col, p), Groups.contains_at(n, nu, rel, d, p, x),
                    Semantics.get_col_of_matrix(nu, nu, Semantics.contains_mat(n, nu, rel, d), x, p)), h1)
              contains_implies_eq_owner_parent(n, nu, core, cand, hsupp, htyp, hdisj,
                d0, p0, hconc0, x, hin0, hcol0, d, p, hc),
            h2 =>
              all_parents_true_implies_p0(n, nu, core, cand, hsupp, htyp, hdisj,
                d0, p0, hconc0, x, hin0, hcol0, k, tl, p, h2))

def all_parents_of_member(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +x: FinLib.At(nu), +d0: FinLib.At(n), +p: FinLib.At(nu),
    +hcol: {FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +hmem: {Span.vec_mem_fin(n, m, d0, ds) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, all_parents_of_go(n, nu, rel, x, m, ds), p) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {FinLib.get(Bool, nu, all_parents_of_go(n, nu, rel, x, 0n, ds), p) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +col: FinLib.Vec(Bool, nu) = Semantics.contains_col(n, nu, rel, d, x)
          +rest: FinLib.Vec(Bool, nu) = all_parents_of_go(n, nu, rel, x, k, tl)
          Span.or_split_use(FinLib.fin_eq(n, d0, d), Span.vec_mem_fin(n, k, d0, tl),
            {FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p) == True{} : Bool}, hmem,
            heq =>
              +ed: {d0 == d : FinLib.At(n)} = FinLib.fin_eq_sound(n, d0, d, heq)
              +hcd: {FinLib.get(Bool, nu, col, p) == True{} : Bool} =
                %ed : {FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, _, x), p) == True{} : Bool}
                hcol
              Equal.trans(Bool, FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p),
                Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)), True{},
                Semantics.get_vec_or(nu, col, rest, p),
                Logic.or_left_true(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p), hcd)),
            hrest =>
              Equal.trans(Bool, FinLib.get(Bool, nu, Groups.vec_or(nu, col, rest), p),
                Bool.or(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p)), True{},
                Semantics.get_vec_or(nu, col, rest, p),
                Logic.or_right_true(FinLib.get(Bool, nu, col, p), FinLib.get(Bool, nu, rest, p),
                  all_parents_of_member(n, nu, rel, x, d0, p, hcol, k, tl, hrest))))

def extract_parent_non_root_eq(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)}) ->
    {extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x) == Some{p0} : Maybe<&2, FinLib.At(nu)>}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +em: {parent_mask_of(n, nu, rel, x) == Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)} =
    FinLib.vec_bool_ext(nu, parent_mask_of(n, nu, rel, x), Semantics.singleton_mask(nu, p0),
      +p =>
        Span.bool_eq_of_iff(
          FinLib.get(Bool, nu, parent_mask_of(n, nu, rel, x), p),
          FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p),
          hl =>
            Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p),
              FinLib.fin_eq(nu, p0, p), True{},
              Semantics.get_singleton_mask(nu, p0, p),
              all_parents_true_implies_p0(n, nu, core, cand, hsupp, htyp, hdisj,
                d0, p0, hconc0, x, hin0, hcol0, n, FinLib.indices(n), p, hl)),
          hr =>
            +hc0p: {FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p) == True{} : Bool} =
              %Equal.sym(FinLib.Vec(Bool, nu), Semantics.contains_col(n, nu, rel, d0, x),
                Semantics.singleton_mask(nu, p0), hcol0) :
                {FinLib.get(Bool, nu, _, p) == True{} : Bool}
              hr
            all_parents_of_member(n, nu, rel, x, d0, p, hc0p, n, FinLib.indices(n),
              Span.vec_mem_indices(n, d0))))
  Equal.trans(Maybe<&2, FinLib.At(nu)>,
    find_first_true(nu, parent_mask_of(n, nu, rel, x)),
    find_first_true(nu, Semantics.singleton_mask(nu, p0)), Some{p0},
    Equal.cong(FinLib.Vec(Bool, nu), Maybe<&2, FinLib.At(nu)>, m => find_first_true(nu, m),
      parent_mask_of(n, nu, rel, x), Semantics.singleton_mask(nu, p0), em),
    find_first_true_singleton(nu, p0))

# ---------------------------------------------------------------------------
# Identities validity and full raw_rel_at_slot == cand.rel recovery
# ---------------------------------------------------------------------------

type CheckClauses<-n: Nat, -nu: Nat, -core: MCS.EffectiveCore<n>,
    -cand: Semantics.FinCandidate<n, nu>> is Data:
  CheckClauses{
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hinh: {Semantics.inherits_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +href: {Semantics.references_bool(n, nu, core, cand) == True{} : Bool},
    +hkey: {Semantics.keys_bool(n, nu, core, cand) == True{} : Bool},
    +hmul: {Semantics.multiplicity_bool(n, nu, core, cand) == True{} : Bool},
    +hgrp: {Semantics.groups_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool}
  }

def split_check_clauses(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hchk: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    CheckClauses<n, nu, core, cand>:
  +b1: Bool = Semantics.typed_bool(n, nu, core, cand)
  +b2: Bool = Semantics.rooted_bool(n, nu, core, cand)
  +b3: Bool = Semantics.inherits_bool(n, nu, core, cand)
  +b4: Bool = Semantics.abstracts_bool(n, nu, core, cand)
  +b5: Bool = Semantics.parents_bool(n, nu, core, cand)
  +b6: Bool = Semantics.references_bool(n, nu, core, cand)
  +b7: Bool = Semantics.keys_bool(n, nu, core, cand)
  +b8: Bool = Semantics.multiplicity_bool(n, nu, core, cand)
  +b9: Bool = Semantics.groups_bool(n, nu, core, cand)
  +b10: Bool = Semantics.disjoint_bool(n, nu, core, cand)
  +r9: Bool = Bool.and(b9, b10)
  +r8: Bool = Bool.and(b8, r9)
  +r7: Bool = Bool.and(b7, r8)
  +r6: Bool = Bool.and(b6, r7)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h2: {r2 == True{} : Bool} = Logic.and_right(b1, r2, hchk)
  +h3: {r3 == True{} : Bool} = Logic.and_right(b2, r3, h2)
  +h4: {r4 == True{} : Bool} = Logic.and_right(b3, r4, h3)
  +h5: {r5 == True{} : Bool} = Logic.and_right(b4, r5, h4)
  +h6: {r6 == True{} : Bool} = Logic.and_right(b5, r6, h5)
  +h7: {r7 == True{} : Bool} = Logic.and_right(b6, r7, h6)
  +h8: {r8 == True{} : Bool} = Logic.and_right(b7, r8, h7)
  +h9: {r9 == True{} : Bool} = Logic.and_right(b8, r9, h8)
  CheckClauses{
    Logic.and_left(b1, r2, hchk), Logic.and_left(b2, r3, h2),
    Logic.and_left(b3, r4, h3), Logic.and_left(b4, r5, h4),
    Logic.and_left(b5, r6, h5), Logic.and_left(b6, r7, h6),
    Logic.and_left(b7, r8, h7), Logic.and_left(b8, r9, h8),
    Logic.and_left(b9, b10, h9), Logic.and_right(b9, b10, h9)
  }

def state_valid_of_clauses(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>, c: CheckClauses<n, nu, core, cand>) ->
    {Trace.state_valid_bool(n, nu, core, cand) == True{} : Bool}:
  match c:
    case CheckClauses{htyp, hroot, hinh, habs, hpar, href, hkey, hmul, hgrp, hdisj}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      +b1: Bool = Semantics.typed_bool(n, nu, core, cand)
      +rb1: Bool = Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
        Semantics.singleton_mask(nu, r_obj))
      +rb2: Bool = Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
        Groups.vec_false(n))
      +rb3: Bool = Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))
      +b3: Bool = Semantics.inherits_bool(n, nu, core, cand)
      +b4: Bool = Semantics.abstracts_bool(n, nu, core, cand)
      +b5: Bool = Semantics.parents_bool(n, nu, core, cand)
      +b6: Bool = Semantics.references_bool(n, nu, core, cand)
      +b7: Bool = Semantics.keys_bool(n, nu, core, cand)
      +b8: Bool = Semantics.multiplicity_bool(n, nu, core, cand)
      +b9: Bool = Semantics.groups_bool(n, nu, core, cand)
      +b10: Bool = Semantics.disjoint_bool(n, nu, core, cand)
      +r9: Bool = Bool.and(b9, b10)
      +r8: Bool = Bool.and(b8, r9)
      +r7: Bool = Bool.and(b7, r8)
      +r6: Bool = Bool.and(b6, r7)
      +r5: Bool = Bool.and(b5, r6)
      +r4: Bool = Bool.and(b4, r5)
      +r3: Bool = Bool.and(b3, r4)
      +r2b: Bool = Bool.and(rb2, r3)
      +r2a: Bool = Bool.and(rb1, r2b)
      +hr1: {rb1 == True{} : Bool} = Logic.and_left(rb1, Bool.and(rb2, rb3), hroot)
      +hr2: {rb2 == True{} : Bool} = Logic.and_left(rb2, rb3, Logic.and_right(rb1, Bool.and(rb2, rb3), hroot))
      Logic.and_join(b1, r2a, htyp,
        Logic.and_join(rb1, r2b, hr1,
          Logic.and_join(rb2, r3, hr2,
            Logic.and_join(b3, r4, hinh,
              Logic.and_join(b4, r5, habs,
                Logic.and_join(b5, r6, hpar,
                  Logic.and_join(b6, r7, href,
                    Logic.and_join(b7, r8, hkey,
                      Logic.and_join(b8, r9, hmul,
                        Logic.and_join(b9, b10, hgrp, hdisj))))))))))

def id_parent_typed_opt_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)},
    +d: FinLib.At(n), +hin_d: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d, x) == True{} : Bool},
    +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d) == mp : Maybe<&2, FinLib.At(n)>}) ->
    {Trace.id_parent_typed_opt(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), p0, d, mp) == True{} : Bool}:
  match mp:
    case None{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      wf_parent_none_abstract(n, core, hwf, d, hmp,
        decl_ne_root_of_non_root_obj(n, nu, core, cand, hroot, d, x, hne, hin_d,
          FinLib.fin_eq(n, d, MCS.fam_root(n, fam)), {==}))
    case Some{c}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +ed: {d == d0 : FinLib.At(n)} =
        unique_concrete_decl(n, nu, core, cand, hsupp, hdisj, d, d0, x,
          supp_parent_some_concrete(n, core, hsupp, d, c, hmp, MCS.is_abstract_of(n, fam, d), {==}),
          hconc0, hin_d, hin0)
      +hcol_p0: {FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0) == True{} : Bool} =
        Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0),
          FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p0), True{},
          Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, p0),
            Semantics.contains_col(n, nu, rel, d0, x), Semantics.singleton_mask(nu, p0), hcol0),
          Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p0),
            FinLib.fin_eq(nu, p0, p0), True{},
            Semantics.get_singleton_mask(nu, p0, p0), FinLib.fin_eq_refl(nu, p0)))
      +hc0: {Groups.contains_at(n, nu, rel, d0, p0, x) == True{} : Bool} =
        Equal.trans(Bool, Groups.contains_at(n, nu, rel, d0, p0, x),
          FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0), True{},
          Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0),
            Groups.contains_at(n, nu, rel, d0, p0, x),
            Semantics.get_col_of_matrix(nu, nu, Semantics.contains_mat(n, nu, rel, d0), x, p0)),
          hcol_p0)
      +hc: {Groups.contains_at(n, nu, rel, d, p0, x) == True{} : Bool} =
        %Equal.sym(FinLib.At(n), d, d0, ed) : {Groups.contains_at(n, nu, rel, _, p0, x) == True{} : Bool}
        hc0
      Span.and_elim(
        {FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d)), p0) == True{} : Bool},
        {Groups.in_head(n, nu, rel, d, x) == True{} : Bool},
        {Groups.in_head(n, nu, rel, c, p0) == True{} : Bool},
        contains_typed_endpoints(n, nu, core, cand, htyp, d, p0, x, hc),
        hp_ok => _ =>
          %hmp : {FinLib.get(Bool, nu, Semantics.maybe_head_mask(n, nu, rel, _), p0) == True{} : Bool}
          hp_ok)

def id_parent_typed_decl_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)},
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), d) == mp : Maybe<&2, FinLib.At(n)>}) ->
    {Trace.id_parent_typed_decl(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x, p0, d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
  Logic.imp_complete(Groups.in_head(n, nu, rel, d, x),
    Trace.id_parent_typed_opt(n, nu, fam, ids, p0, d, MCS.parent_of(n, fam, d)),
    hin_d =>
      %Equal.sym(Maybe<&2, FinLib.At(n)>, MCS.parent_of(n, fam, d), mp, hmp) :
        {Trace.id_parent_typed_opt(n, nu, fam, ids, p0, d, _) == True{} : Bool}
      id_parent_typed_opt_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, hdisj,
        x, hne, d0, p0, hconc0, hin0, hcol0, d, hin_d, mp, hmp))

def id_parent_typed_over_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +hne: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    +d0: FinLib.At(n), +p0: FinLib.At(nu),
    +hconc0: {MCS.is_abstract_of(n, MCS.core_family(n, core), d0) == False{} : Bool},
    +hin0: {Groups.in_head(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) == True{} : Bool},
    +hcol0: {Semantics.contains_col(n, nu, Semantics.cand_rel(n, nu, cand), d0, x) ==
             Semantics.singleton_mask(nu, p0) : FinLib.Vec(Bool, nu)},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    {Trace.id_parent_typed_over(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x, p0, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
          Logic.and_join(
            Trace.id_parent_typed_decl(n, nu, fam, ids, x, p0, d),
            Trace.id_parent_typed_over(n, nu, fam, ids, x, p0, k, tl),
            id_parent_typed_decl_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, hdisj,
              x, hne, d0, p0, hconc0, hin0, hcol0, d, MCS.parent_of(n, fam, d), {==}),
            id_parent_typed_over_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, hdisj,
              x, hne, d0, p0, hconc0, hin0, hcol0, k, tl))

def id_parent_x_non_root_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu),
    +his_r: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == False{} : Bool},
    ow: NonRootOwner<n, nu, core, cand, x>) ->
    {Trace.id_parent_check_opt(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x,
       extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x)) == True{} : Bool}:
  match ow:
    case NonRootOwner{d0, _, p0, hconc0, hin0, _, hcol0}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      %Equal.sym(Maybe<&2, FinLib.At(nu)>,
        extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x), Some{p0},
        extract_parent_non_root_eq(n, nu, core, cand, hsupp, htyp, hdisj,
          x, d0, p0, hconc0, hin0, hcol0)) :
        {Trace.id_parent_check_opt(n, nu, fam, ids, x, _) == True{} : Bool}
      Logic.and_join(Bool.not(FinLib.fin_eq(nu, x, r_obj)),
        Trace.id_parent_typed_over(n, nu, fam, ids, x, p0, n, FinLib.indices(n)),
        Equal.cong(Bool, Bool, Bool.not, FinLib.fin_eq(nu, x, r_obj), False{}, his_r),
        id_parent_typed_over_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, hdisj,
          x, his_r, d0, p0, hconc0, hin0, hcol0, n, FinLib.indices(n)))

def id_parent_x_branch(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +is_r: Bool,
    +his_r: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == is_r : Bool}) ->
    {Trace.id_parent_check_opt(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x,
       extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x)) == True{} : Bool}:
  match is_r:
    case True{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      +ex: {x == r_obj : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, r_obj, his_r)
      %Equal.sym(FinLib.At(nu), x, r_obj, ex) :
        {Trace.id_parent_check_opt(n, nu, fam, ids, _,
           extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), _)) == True{} : Bool}
      %Equal.sym(Maybe<&2, FinLib.At(nu)>,
        extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), r_obj), None{},
        extract_parent_root_none(n, nu, core, cand, hwf, htyp, hroot)) :
        {Trace.id_parent_check_opt(n, nu, fam, ids, r_obj, _) == True{} : Bool}
      FinLib.fin_eq_refl(nu, r_obj)
    case False{}:
      id_parent_x_non_root_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, hdisj, x, his_r,
        find_non_root_owner(n, nu, core, cand, hwf, hroot, habs, hpar, x, his_r))

def id_parent_x_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +x: FinLib.At(nu), +is_r: Bool,
    +his_r: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == is_r : Bool}) ->
    {Trace.id_parent_check_opt(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x,
       FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, extract_parent_vec(n, nu, core, cand), x)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, FinLib.At(nu)>,
    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, extract_parent_vec(n, nu, core, cand), x),
    extract_parent_of(n, nu, Semantics.cand_rel(n, nu, cand), x),
    get_extract_parent_vec(n, nu, core, cand, x)) :
    {Trace.id_parent_check_opt(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), x, _) == True{} : Bool}
  id_parent_x_branch(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj, x, is_r, his_r)

def id_parents_over_ok(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Trace.id_parents_over(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
          Logic.and_join(
            Trace.id_parent_check_opt(n, nu, fam, ids, x,
              FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, extract_parent_vec(n, nu, core, cand), x)),
            Trace.id_parents_over(n, nu, fam, ids, k, tl),
            id_parent_x_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj,
              x, FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)), {==}),
            id_parents_over_ok(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj, k, tl))

def all_used_head_irrel(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, c1, d1}, r_obj, m, xs) ==
     Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, c2, d2}, r_obj, m, xs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Equal.cong(Bool, Bool,
            b => Bool.and(Semantics.used_obj_at_bool(n, nu, fam, Groups.RelConfig{hd, c1, d1}, r_obj, x), b),
            Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, c1, d1}, r_obj, k, tl),
            Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, c2, d2}, r_obj, k, tl),
            all_used_head_irrel(n, nu, fam, hd, c1, d1, c2, d2, r_obj, k, tl))

def inherits_opt_head_irrel(+n: Nat, +nu: Nat,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>) ->
    {Semantics.inherits_opt_bool(n, nu, Groups.RelConfig{hd, c1, d1}, d, ms) ==
     Semantics.inherits_opt_bool(n, nu, Groups.RelConfig{hd, c2, d2}, d, ms) : Bool}:
  match ms:
    case None{}: {==}
    case Some{_}: {==}

def inherits_head_irrel(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    {Semantics.all_decls_bool(Semantics.CInherits{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, m, ds) ==
     Semantics.all_decls_bool(Semantics.CInherits{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, m, ds) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +ms: Maybe<&2, FinLib.At(n)> = MCS.super_of(n, MCS.core_family(n, core), d)
          Groups.bool_and_congr(
            Semantics.inherits_opt_bool(n, nu, Groups.RelConfig{hd, c1, d1}, d, ms),
            Semantics.inherits_opt_bool(n, nu, Groups.RelConfig{hd, c2, d2}, d, ms),
            Semantics.all_decls_bool(Semantics.CInherits{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, k, tl),
            Semantics.all_decls_bool(Semantics.CInherits{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, k, tl),
            inherits_opt_head_irrel(n, nu, hd, c1, d1, c2, d2, d, ms),
            inherits_head_irrel(n, nu, core, hd, c1, d1, c2, d2, k, tl))

def abstract_xs_head_irrel(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c1, d1}, d, m, xs) ==
     Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c2, d2}, d, m, xs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Equal.cong(Bool, Bool,
            b => Bool.and(Semantics.abstract_at_x_bool(n, nu, fam, Groups.RelConfig{hd, c1, d1}, d, x), b),
            Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c1, d1}, d, k, tl),
            Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c2, d2}, d, k, tl),
            abstract_xs_head_irrel(n, nu, fam, hd, c1, d1, c2, d2, d, k, tl))

def abstracts_head_irrel(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    {Semantics.all_decls_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, m, ds) ==
     Semantics.all_decls_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, m, ds) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +ed: {Semantics.decl_clause_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, d) ==
                Semantics.decl_clause_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, d) : Bool} =
            Equal.cong(Bool, Bool, b => Logic.imp_bool(MCS.is_abstract_of(n, fam, d), b),
              Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c1, d1}, d, nu, FinLib.indices(nu)),
              Semantics.abstract_xs(n, nu, fam, Groups.RelConfig{hd, c2, d2}, d, nu, FinLib.indices(nu)),
              abstract_xs_head_irrel(n, nu, fam, hd, c1, d1, c2, d2, d, nu, FinLib.indices(nu)))
          Groups.bool_and_congr(
            Semantics.decl_clause_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, d),
            Semantics.decl_clause_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, d),
            Semantics.all_decls_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, k, tl),
            Semantics.all_decls_bool(Semantics.CAbstracts{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, k, tl),
            ed, abstracts_head_irrel(n, nu, core, hd, c1, d1, c2, d2, k, tl))

def disjoint_d2s_head_irrel(+n: Nat, +nu: Nat, +fam: MCS.Family<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +da: FinLib.At(n), +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m)) ->
    {Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c1, d1}, da, m, d2s) ==
     Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c2, d2}, da, m, d2s) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match d2s:
        case FinLib.Cell{db, tl}:
          Equal.cong(Bool, Bool,
            b => Bool.and(Semantics.disjoint_pair_bool(n, nu, fam, Groups.RelConfig{hd, c1, d1}, da, db), b),
            Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c1, d1}, da, k, tl),
            Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c2, d2}, da, k, tl),
            disjoint_d2s_head_irrel(n, nu, fam, hd, c1, d1, c2, d2, da, k, tl))

def disjoint_head_irrel(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    {Semantics.all_decls_bool(Semantics.CDisjoint{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, m, ds) ==
     Semantics.all_decls_bool(Semantics.CDisjoint{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, m, ds) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{da, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          Groups.bool_and_congr(
            Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c1, d1}, da, n, FinLib.indices(n)),
            Semantics.disjoint_d2s(n, nu, fam, Groups.RelConfig{hd, c2, d2}, da, n, FinLib.indices(n)),
            Semantics.all_decls_bool(Semantics.CDisjoint{}, n, nu, core, Groups.RelConfig{hd, c1, d1}, k, tl),
            Semantics.all_decls_bool(Semantics.CDisjoint{}, n, nu, core, Groups.RelConfig{hd, c2, d2}, k, tl),
            disjoint_d2s_head_irrel(n, nu, fam, hd, c1, d1, c2, d2, da, n, FinLib.indices(n)),
            disjoint_head_irrel(n, nu, core, hd, c1, d1, c2, d2, k, tl))

def constant_ids_valid_from(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +r_obj: FinLib.At(nu),
    +hd: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +ct: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    cls: CheckClauses<n, nu, core, Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}>) ->
    {Trace.identities_valid_bool(n, nu, core,
       identities_of_cand(n, nu, core, Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}})) == True{} : Bool}:
  match cls:
    case CheckClauses{htyp, hroot, hinh, habs, hpar, _, _, _, _, hdisj}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +c0: Semantics.FinCandidate<n, nu> = Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}
      +zm: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n) = Trace.zero_mats(n, nu)
      +hc: Semantics.FinCandidate<n, nu> = Trace.ids_head_cand(n, nu, identities_of_cand(n, nu, core, c0))
      +hroot_hc: {Semantics.rooted_bool(n, nu, core, hc) == True{} : Bool} =
        %Equal.sym(Bool,
          Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, zm, zm}, r_obj, nu, FinLib.indices(nu)),
          Semantics.all_used_over(n, nu, fam, Groups.RelConfig{hd, ct, dr}, r_obj, nu, FinLib.indices(nu)),
          all_used_head_irrel(n, nu, fam, hd, zm, zm, ct, dr, r_obj, nu, FinLib.indices(nu))) :
          {Bool.and(
             Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, Groups.RelConfig{hd, zm, zm}, MCS.fam_root(n, fam)),
               Semantics.singleton_mask(nu, r_obj)),
             Bool.and(
               Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, Groups.RelConfig{hd, zm, zm}, r_obj),
                 Groups.vec_false(n)), _)) == True{} : Bool}
        hroot
      +hinh_hc: {Semantics.inherits_bool(n, nu, core, hc) == True{} : Bool} =
        Equal.trans(Bool, Semantics.inherits_bool(n, nu, core, hc),
          Semantics.inherits_bool(n, nu, core, c0), True{},
          inherits_head_irrel(n, nu, core, hd, zm, zm, ct, dr, n, FinLib.indices(n)), hinh)
      +habs_hc: {Semantics.abstracts_bool(n, nu, core, hc) == True{} : Bool} =
        Equal.trans(Bool, Semantics.abstracts_bool(n, nu, core, hc),
          Semantics.abstracts_bool(n, nu, core, c0), True{},
          abstracts_head_irrel(n, nu, core, hd, zm, zm, ct, dr, n, FinLib.indices(n)), habs)
      +hdisj_hc: {Semantics.disjoint_bool(n, nu, core, hc) == True{} : Bool} =
        Equal.trans(Bool, Semantics.disjoint_bool(n, nu, core, hc),
          Semantics.disjoint_bool(n, nu, core, c0), True{},
          disjoint_head_irrel(n, nu, core, hd, zm, zm, ct, dr, n, FinLib.indices(n)), hdisj)
      +b5: Bool = Trace.id_parents_over(n, nu, fam, identities_of_cand(n, nu, core, c0), nu, FinLib.indices(nu))
      +b4: Bool = Semantics.disjoint_bool(n, nu, core, hc)
      +b3: Bool = Semantics.abstracts_bool(n, nu, core, hc)
      +b2: Bool = Semantics.inherits_bool(n, nu, core, hc)
      +b1: Bool = Semantics.rooted_bool(n, nu, core, hc)
      +r4: Bool = Bool.and(b4, b5)
      +r3: Bool = Bool.and(b3, r4)
      +r2: Bool = Bool.and(b2, r3)
      Logic.and_join(b1, r2, hroot_hc,
        Logic.and_join(b2, r3, hinh_hc,
          Logic.and_join(b3, r4, habs_hc,
            Logic.and_join(b4, b5, hdisj_hc,
              id_parents_over_ok(n, nu, core, c0, hwf, hsupp, htyp, hroot, habs, hpar, hdisj,
                nu, FinLib.indices(nu))))))

def constant_ids_valid(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hchk: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    {Trace.identities_valid_bool(n, nu, core, identities_of_cand(n, nu, core, cand)) == True{} : Bool}:
  match cand:
    case Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}:
      constant_ids_valid_from(n, nu, core, r_obj, hd, ct, dr, hwf, hsupp,
        split_check_clauses(n, nu, core, Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}, hchk))

# --- 3D tensor recovery: build_contains_all == cand.rel.contains ---

def vec_tab(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n),
    +m: Nat, +idxs: FinLib.Vec(FinLib.At(n), m)) -> FinLib.Vec(A, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match idxs:
        case FinLib.Cell{i, tl}: FinLib.Cell{FinLib.get(A, n, xs, i), vec_tab(A, n, xs, k, tl)}

def vec_tab_map_next(-A: Data, +p: Nat, +hd: A, +tl: FinLib.Vec(A, p),
    +m: Nat, +idxs: FinLib.Vec(FinLib.At(p), m)) ->
    {vec_tab(A, 1n+p, FinLib.Cell{hd, tl}, m, FinLib.vec_map_next(p, m, idxs)) ==
     vec_tab(A, p, tl, m, idxs) : FinLib.Vec(A, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match idxs:
        case FinLib.Cell{i, rest}:
          Equal.cong(FinLib.Vec(A, k), FinLib.Vec(A, 1n+k),
            t => FinLib.Cell{FinLib.get(A, p, tl, i), t},
            vec_tab(A, 1n+p, FinLib.Cell{hd, tl}, k, FinLib.vec_map_next(p, k, rest)),
            vec_tab(A, p, tl, k, rest),
            vec_tab_map_next(A, p, hd, tl, k, rest))

def vec_tab_indices(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n)) ->
    {vec_tab(A, n, xs, n, FinLib.indices(n)) == xs : FinLib.Vec(A, n)}:
  match n:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(A, p), FinLib.Vec(A, 1n+p),
            t => FinLib.Cell{hd, t},
            vec_tab(A, 1n+p, FinLib.Cell{hd, tl}, p, FinLib.vec_map_next(p, p, FinLib.indices(p))),
            tl,
            Equal.trans(FinLib.Vec(A, p),
              vec_tab(A, 1n+p, FinLib.Cell{hd, tl}, p, FinLib.vec_map_next(p, p, FinLib.indices(p))),
              vec_tab(A, p, tl, p, FinLib.indices(p)), tl,
              vec_tab_map_next(A, p, hd, tl, p, FinLib.indices(p)),
              vec_tab_indices(A, p, tl)))

def maybe_is_some_split(+n: Nat, +mp: Maybe<&2, FinLib.At(n)>,
    +h: {Syntax.maybe_is_some(FinLib.At(n), mp) == True{} : Bool},
    -R: Type, f: @+c: FinLib.At(n) -> {mp == Some{c} : Maybe<&2, FinLib.At(n)>} -> R) -> R:
  match mp:
    case None{}: Logic.false_eq_true_absurd(h, R)
    case Some{c}: f(c)({==})

def bool_and_false_r(+a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def contains_entry_non_root_eq(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu), +x: FinLib.At(nu),
    ow: NonRootOwner<n, nu, core, cand, x>) ->
    {Trace.contains_entry(nu,
       Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, MCS.core_family(n, core), d)),
       all_true(nu), extract_parent_vec(n, nu, core, cand),
       Groups.head_mask(n, nu, Semantics.cand_rel(n, nu, cand), d), p, x) ==
     Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p, x) : Bool}:
  match ow:
    case NonRootOwner{d0, c0, p0, hconc0, hin0, hpar_d0, hcol0}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +has_par: Bool = Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d))
      +hd_d: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
      +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu) = extract_parent_vec(n, nu, core, cand)
      +hpv: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, x) == Some{p0} : Maybe<&2, FinLib.At(nu)>} =
        Equal.trans(Maybe<&2, FinLib.At(nu)>,
          FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, x),
          extract_parent_of(n, nu, rel, x), Some{p0},
          get_extract_parent_vec(n, nu, core, cand, x),
          extract_parent_non_root_eq(n, nu, core, cand, hsupp, htyp, hdisj,
            x, d0, p0, hconc0, hin0, hcol0))
      +ep1: Bool = FinLib.get(Bool, nu, all_true(nu), p)
      +ep2: Bool = FinLib.get(Bool, nu, all_true(nu), x)
      +ep3: Bool = MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, x), Some{p})
      +ep4: Bool = FinLib.get(Bool, nu, hd_d, x)
      +er3: Bool = Bool.and(ep3, ep4)
      +er2: Bool = Bool.and(ep2, er3)
      +er1: Bool = Bool.and(ep1, er2)
      Span.bool_eq_of_iff(
        Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, x),
        Groups.contains_at(n, nu, rel, d, p, x),
        hl =>
          +hl: {Bool.and(has_par, er1) == True{} : Bool} = hl
          +hl1: {has_par == True{} : Bool} = Logic.and_left(has_par, er1, hl)
          +hl_r3: {er3 == True{} : Bool} =
            Logic.and_right(ep2, er3, Logic.and_right(ep1, er2, Logic.and_right(has_par, er1, hl)))
          +hpeq: {FinLib.fin_eq(nu, p0, p) == True{} : Bool} =
            %hpv : {MCS.maybe_fin_eq(nu, _, Some{p}) == True{} : Bool}
            Logic.and_left(ep3, ep4, hl_r3)
          +ep: {p0 == p : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, p0, p, hpeq)
          +hind: {ep4 == True{} : Bool} = Logic.and_right(ep3, ep4, hl_r3)
          maybe_is_some_split(n, MCS.parent_of(n, fam, d), hl1,
            {Groups.contains_at(n, nu, rel, d, p, x) == True{} : Bool},
            +c => hmp =>
              +ed: {d == d0 : FinLib.At(n)} =
                unique_concrete_decl(n, nu, core, cand, hsupp, hdisj, d, d0, x,
                  supp_parent_some_concrete(n, core, hsupp, d, c, hmp, MCS.is_abstract_of(n, fam, d), {==}),
                  hconc0, hind, hin0)
              %Equal.sym(FinLib.At(n), d, d0, ed) : {Groups.contains_at(n, nu, rel, _, p, x) == True{} : Bool}
              %ep : {Groups.contains_at(n, nu, rel, d0, _, x) == True{} : Bool}
              Equal.trans(Bool, Groups.contains_at(n, nu, rel, d0, p0, x),
                FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0), True{},
                Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0),
                  Groups.contains_at(n, nu, rel, d0, p0, x),
                  Semantics.get_col_of_matrix(nu, nu, Semantics.contains_mat(n, nu, rel, d0), x, p0)),
                Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.contains_col(n, nu, rel, d0, x), p0),
                  FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p0), True{},
                  Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.get(Bool, nu, v, p0),
                    Semantics.contains_col(n, nu, rel, d0, x), Semantics.singleton_mask(nu, p0), hcol0),
                  Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, p0), p0),
                    FinLib.fin_eq(nu, p0, p0), True{},
                    Semantics.get_singleton_mask(nu, p0, p0), FinLib.fin_eq_refl(nu, p0))))),
        hr =>
          +hr: {Groups.contains_at(n, nu, rel, d, p, x) == True{} : Bool} = hr
          +ed: {d == d0 : FinLib.At(n)} =
            contains_implies_eq_owner_decl(n, nu, core, cand, hsupp, htyp, hdisj,
              d0, hconc0, x, hin0, d, p, hr, MCS.parent_of(n, fam, d), {==})
          +hpeq: {FinLib.fin_eq(nu, p0, p) == True{} : Bool} =
            contains_implies_eq_owner_parent(n, nu, core, cand, hsupp, htyp, hdisj,
              d0, p0, hconc0, x, hin0, hcol0, d, p, hr)
          +hhas: {has_par == True{} : Bool} =
            %Equal.sym(FinLib.At(n), d, d0, ed) :
              {Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, _)) == True{} : Bool}
            Equal.cong(Maybe<&2, FinLib.At(n)>, Bool, m => Syntax.maybe_is_some(FinLib.At(n), m),
              MCS.parent_of(n, fam, d0), Some{c0}, hpar_d0)
          +hind: {ep4 == True{} : Bool} =
            %Equal.sym(FinLib.At(n), d, d0, ed) : {Groups.in_head(n, nu, rel, _, x) == True{} : Bool}
            hin0
          +hmpeq: {ep3 == True{} : Bool} =
            %Equal.sym(Maybe<&2, FinLib.At(nu)>, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, x), Some{p0}, hpv) :
              {MCS.maybe_fin_eq(nu, _, Some{p}) == True{} : Bool}
            hpeq
          Logic.and_join(has_par, er1, hhas,
            Logic.and_join(ep1, er2, get_all_true(nu, p),
              Logic.and_join(ep2, er3, get_all_true(nu, x),
                Logic.and_join(ep3, ep4, hmpeq, hind)))))

def contains_entry_eq_at(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu), +x: FinLib.At(nu),
    +is_r: Bool, +his_r: {FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)) == is_r : Bool}) ->
    {Trace.contains_entry(nu,
       Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, MCS.core_family(n, core), d)),
       all_true(nu), extract_parent_vec(n, nu, core, cand),
       Groups.head_mask(n, nu, Semantics.cand_rel(n, nu, cand), d), p, x) ==
     Groups.contains_at(n, nu, Semantics.cand_rel(n, nu, cand), d, p, x) : Bool}:
  match is_r:
    case True{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      +has_par: Bool = Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d))
      +hd_d: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
      +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu) = extract_parent_vec(n, nu, core, cand)
      +ex: {x == r_obj : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, r_obj, his_r)
      %Equal.sym(FinLib.At(nu), x, r_obj, ex) :
        {Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, _) ==
         Groups.contains_at(n, nu, rel, d, p, _) : Bool}
      +hpar_none: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, r_obj) == None{} : Maybe<&2, FinLib.At(nu)>} =
        Equal.trans(Maybe<&2, FinLib.At(nu)>,
          FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, r_obj),
          extract_parent_of(n, nu, rel, r_obj), None{},
          get_extract_parent_vec(n, nu, core, cand, r_obj),
          extract_parent_root_none(n, nu, core, cand, hwf, htyp, hroot))
      +hlhs: {Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, r_obj) == False{} : Bool} =
        %Equal.sym(Bool, FinLib.get(Bool, nu, all_true(nu), p), True{}, get_all_true(nu, p)) :
          {Bool.and(has_par, Bool.and(_,
             Bool.and(FinLib.get(Bool, nu, all_true(nu), r_obj),
               Bool.and(MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, r_obj), Some{p}),
                 FinLib.get(Bool, nu, hd_d, r_obj))))) == False{} : Bool}
        %Equal.sym(Bool, FinLib.get(Bool, nu, all_true(nu), r_obj), True{}, get_all_true(nu, r_obj)) :
          {Bool.and(has_par, Bool.and(_,
             Bool.and(MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, r_obj), Some{p}),
               FinLib.get(Bool, nu, hd_d, r_obj)))) == False{} : Bool}
        %Equal.sym(Maybe<&2, FinLib.At(nu)>, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, pv, r_obj), None{}, hpar_none) :
          {Bool.and(has_par, Bool.and(MCS.maybe_fin_eq(nu, _, Some{p}), FinLib.get(Bool, nu, hd_d, r_obj))) == False{} : Bool}
        bool_and_false_r(has_par)
      Equal.trans(Bool, Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, r_obj), False{},
        Groups.contains_at(n, nu, rel, d, p, r_obj), hlhs,
        Equal.sym(Bool, Groups.contains_at(n, nu, rel, d, p, r_obj), False{},
          contains_at_root_false(n, nu, core, cand, hwf, htyp, hroot, d, p)))
    case False{}:
      contains_entry_non_root_eq(n, nu, core, cand, hsupp, htyp, hdisj, d, p, x,
        find_non_root_owner(n, nu, core, cand, hwf, hroot, habs, hpar, x, his_r))

def contains_row_eq(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +p: FinLib.At(nu)) ->
    {Trace.build_contains_row(nu,
       Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, MCS.core_family(n, core), d)),
       all_true(nu), extract_parent_vec(n, nu, core, cand),
       Groups.head_mask(n, nu, Semantics.cand_rel(n, nu, cand), d), p, nu, FinLib.indices(nu)) ==
     Groups.contains_row(n, nu, Semantics.cand_rel(n, nu, cand), d, p) : FinLib.Vec(Bool, nu)}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +has_par: Bool = Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d))
  +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu) = extract_parent_vec(n, nu, core, cand)
  +hd_d: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
  FinLib.vec_bool_ext(nu,
    Trace.build_contains_row(nu, has_par, all_true(nu), pv, hd_d, p, nu, FinLib.indices(nu)),
    Groups.contains_row(n, nu, rel, d, p),
    +x =>
      Equal.trans(Bool,
        FinLib.get(Bool, nu,
          Trace.build_contains_row(nu, has_par, all_true(nu), pv, hd_d, p, nu, FinLib.indices(nu)), x),
        Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, x),
        Groups.contains_at(n, nu, rel, d, p, x),
        Equal.trans(Bool,
          FinLib.get(Bool, nu,
            Trace.build_contains_row(nu, has_par, all_true(nu), pv, hd_d, p, nu, FinLib.indices(nu)), x),
          Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p,
            FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x)),
          Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, x),
          Trace.get_build_contains_row(nu, has_par, all_true(nu), pv, hd_d, p, nu, FinLib.indices(nu), x),
          Equal.cong(FinLib.At(nu), Bool,
            z => Trace.contains_entry(nu, has_par, all_true(nu), pv, hd_d, p, z),
            FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), x), x, Semantics.get_indices(nu, x))),
        contains_entry_eq_at(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj,
          d, p, x, FinLib.fin_eq(nu, x, Semantics.cand_root(n, nu, cand)), {==})))

def contains_mat_eq_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    {Trace.build_contains_mat(nu,
       Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, MCS.core_family(n, core), d)),
       all_true(nu), extract_parent_vec(n, nu, core, cand),
       Groups.head_mask(n, nu, Semantics.cand_rel(n, nu, cand), d), m, ps) ==
     vec_tab(FinLib.Vec(Bool, nu), nu, Semantics.contains_mat(n, nu, Semantics.cand_rel(n, nu, cand), d),
       m, ps) : FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +has_par: Bool = Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d))
          +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu) = extract_parent_vec(n, nu, core, cand)
          +hd_d: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            Trace.build_contains_row(nu, has_par, all_true(nu), pv, hd_d, p, nu, FinLib.indices(nu)),
            Groups.contains_row(n, nu, rel, d, p),
            Trace.build_contains_mat(nu, has_par, all_true(nu), pv, hd_d, k, tl),
            vec_tab(FinLib.Vec(Bool, nu), nu, Semantics.contains_mat(n, nu, rel, d), k, tl),
            contains_row_eq(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj, d, p),
            contains_mat_eq_over(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj, d, k, tl))

def contains_all_eq_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) ->
    {Trace.build_contains_all(n, nu, MCS.core_family(n, core),
       identities_of_cand(n, nu, core, cand), all_true(nu), m, ds) ==
     vec_tab(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n,
       Groups.cfg_contains(n, nu, Semantics.cand_rel(n, nu, cand)), m, ds) :
     FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
          +has_par: Bool = Syntax.maybe_is_some(FinLib.At(n), MCS.parent_of(n, fam, d))
          +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu) = extract_parent_vec(n, nu, core, cand)
          +hd_d: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
          +em_d: {Trace.build_contains_mat(nu, has_par, all_true(nu), pv, hd_d, nu, FinLib.indices(nu)) ==
                  Semantics.contains_mat(n, nu, rel, d) : FinLib.Vec(FinLib.Vec(Bool, nu), nu)} =
            Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
              Trace.build_contains_mat(nu, has_par, all_true(nu), pv, hd_d, nu, FinLib.indices(nu)),
              vec_tab(FinLib.Vec(Bool, nu), nu, Semantics.contains_mat(n, nu, rel, d), nu, FinLib.indices(nu)),
              Semantics.contains_mat(n, nu, rel, d),
              contains_mat_eq_over(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj,
                d, nu, FinLib.indices(nu)),
              vec_tab_indices(FinLib.Vec(Bool, nu), nu, Semantics.contains_mat(n, nu, rel, d)))
          FinLib.cell_congr(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
            FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), k),
            Trace.build_contains_mat(nu, has_par, all_true(nu), pv, hd_d, nu, FinLib.indices(nu)),
            Semantics.contains_mat(n, nu, rel, d),
            Trace.build_contains_all(n, nu, fam, identities_of_cand(n, nu, core, cand), all_true(nu), k, tl),
            vec_tab(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, Groups.cfg_contains(n, nu, rel), k, tl),
            em_d,
            contains_all_eq_over(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj, k, tl))

def rel_config_congr(-n: Nat, -nu: Nat,
    +h1: FinLib.Vec(FinLib.Vec(Bool, nu), n), +h2: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +dr: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    eh: {h1 == h2 : FinLib.Vec(FinLib.Vec(Bool, nu), n)},
    ec: {c1 == c2 : FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)}) ->
    {Groups.RelConfig{h1, c1, dr} == Groups.RelConfig{h2, c2, dr} : Groups.RelConfig<n, nu>}:
  Equal.trans(Groups.RelConfig<n, nu>,
    Groups.RelConfig{h1, c1, dr}, Groups.RelConfig{h2, c1, dr}, Groups.RelConfig{h2, c2, dr},
    Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), n), Groups.RelConfig<n, nu>,
      h => Groups.RelConfig{h, c1, dr}, h1, h2, eh),
    Equal.cong(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), Groups.RelConfig<n, nu>,
      c => Groups.RelConfig{h2, c, dr}, c1, c2, ec))

def constant_slot_cand_eq(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +htyp: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool},
    +hroot: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool},
    +habs: {Semantics.abstracts_bool(n, nu, core, cand) == True{} : Bool},
    +hpar: {Semantics.parents_bool(n, nu, core, cand) == True{} : Bool},
    +hdisj: {Semantics.disjoint_bool(n, nu, core, cand) == True{} : Bool}) ->
    {slot_cand_raw(n, nu, 0n, core, constant_trace(n, nu, core, cand), FinLib.ZeroIndex{}) ==
     cand : Semantics.FinCandidate<n, nu>}:
  match cand:
    case Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}:
      +c0: Semantics.FinCandidate<n, nu> = Semantics.FinCandidate{r_obj, Groups.RelConfig{hd, ct, dr}}
      +ect: {Trace.build_contains_all(n, nu, MCS.core_family(n, core),
               identities_of_cand(n, nu, core, c0), all_true(nu), n, FinLib.indices(n)) ==
             ct : FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)} =
        Equal.trans(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
          Trace.build_contains_all(n, nu, MCS.core_family(n, core),
            identities_of_cand(n, nu, core, c0), all_true(nu), n, FinLib.indices(n)),
          vec_tab(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, ct, n, FinLib.indices(n)), ct,
          contains_all_eq_over(n, nu, core, c0, hwf, hsupp, htyp, hroot, habs, hpar, hdisj,
            n, FinLib.indices(n)),
          vec_tab_indices(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n, ct))
      Equal.cong(Groups.RelConfig<n, nu>, Semantics.FinCandidate<n, nu>,
        rel => Semantics.FinCandidate{r_obj, rel},
        Trace.raw_rel_at_slot(n, nu, 0n, core, constant_trace(n, nu, core, c0), FinLib.ZeroIndex{}),
        Groups.RelConfig{hd, ct, dr},
        rel_config_congr(n, nu,
          Trace.intersect_heads(n, nu, hd, all_true(nu)), hd,
          Trace.build_contains_all(n, nu, MCS.core_family(n, core),
            identities_of_cand(n, nu, core, c0), all_true(nu), n, FinLib.indices(n)),
          ct, dr, intersect_heads_all_true(n, nu, hd), ect))

def parent_live_opt_all_true(+nu: Nat, +mp: Maybe<&2, FinLib.At(nu)>) ->
    {Trace.parent_live_opt(nu, all_true(nu), mp) == True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{p}: get_all_true(nu, p)

def parent_live_all_true(+nu: Nat, +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Trace.parent_live_over(nu, all_true(nu), par_vec, m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +h1: {Logic.imp_bool(FinLib.get(Bool, nu, all_true(nu), x),
                  Trace.parent_live_opt(nu, all_true(nu),
                    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x))) == True{} : Bool} =
            Logic.imp_complete(FinLib.get(Bool, nu, all_true(nu), x),
              Trace.parent_live_opt(nu, all_true(nu),
                FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x)),
              _ => parent_live_opt_all_true(nu,
                     FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x)))
          Logic.and_join(
            Logic.imp_bool(FinLib.get(Bool, nu, all_true(nu), x),
              Trace.parent_live_opt(nu, all_true(nu),
                FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x))),
            Trace.parent_live_over(nu, all_true(nu), par_vec, k, tl),
            h1, parent_live_all_true(nu, par_vec, k, tl))

# ---------------------------------------------------------------------------
# Theorem 7: constant_valid_of_check (+ constant_admissible_of_check)
# ---------------------------------------------------------------------------

def constant_valid_from(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hids: {Trace.identities_valid_bool(n, nu, core, identities_of_cand(n, nu, core, cand)) == True{} : Bool},
    cls: CheckClauses<n, nu, core, cand>) ->
    {Trace.trace_valid_bool(n, nu, 0n, core, constant_trace(n, nu, core, cand)) == True{} : Bool}:
  match cls:
    case CheckClauses{htyp, hroot, hinh, habs, hpar, href, hkey, hmul, hgrp, hdisj}:
      +tr: Trace.LassoTrace<n, nu, 0n> = constant_trace(n, nu, core, cand)
      +ids: Trace.Identities<n, nu> = identities_of_cand(n, nu, core, cand)
      +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
      +ecand: {slot_cand_raw(n, nu, 0n, core, tr, FinLib.ZeroIndex{}) == cand : Semantics.FinCandidate<n, nu>} =
        constant_slot_cand_eq(n, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj)
      +hsv_cand: {Trace.state_valid_bool(n, nu, core, cand) == True{} : Bool} =
        state_valid_of_clauses(n, nu, core, cand,
          CheckClauses{htyp, hroot, hinh, habs, hpar, href, hkey, hmul, hgrp, hdisj})
      +hsv_slot: {Trace.state_valid_bool(n, nu, core, slot_cand_raw(n, nu, 0n, core, tr, FinLib.ZeroIndex{})) == True{} : Bool} =
        %Equal.sym(Semantics.FinCandidate<n, nu>,
          slot_cand_raw(n, nu, 0n, core, tr, FinLib.ZeroIndex{}), cand, ecand) :
          {Trace.state_valid_bool(n, nu, core, _) == True{} : Bool}
        hsv_cand
      +hslot0: {Trace.slot_valid_bool(n, nu, 0n, core, tr, FinLib.ZeroIndex{}) == True{} : Bool} =
        Logic.and_join(FinLib.get(Bool, nu, all_true(nu), r_obj),
          Bool.and(Trace.parent_live_over(nu, all_true(nu), extract_parent_vec(n, nu, core, cand), nu, FinLib.indices(nu)),
            Trace.state_valid_bool(n, nu, core, slot_cand_raw(n, nu, 0n, core, tr, FinLib.ZeroIndex{}))),
          get_all_true(nu, r_obj),
          Logic.and_join(
            Trace.parent_live_over(nu, all_true(nu), extract_parent_vec(n, nu, core, cand), nu, FinLib.indices(nu)),
            Trace.state_valid_bool(n, nu, core, slot_cand_raw(n, nu, 0n, core, tr, FinLib.ZeroIndex{})),
            parent_live_all_true(nu, extract_parent_vec(n, nu, core, cand), nu, FinLib.indices(nu)),
            hsv_slot))
      Logic.and_join(Trace.identities_valid_bool(n, nu, core, ids),
        Bool.and(Trace.slot_valid_bool(n, nu, 0n, core, tr, FinLib.ZeroIndex{}), True{}),
        hids,
        Logic.and_join(Trace.slot_valid_bool(n, nu, 0n, core, tr, FinLib.ZeroIndex{}), True{},
          hslot0, {==}))

# [proof->req~behavioral-snapshot-bridge~1]
def constant_valid_of_check(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hchk: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    {Trace.trace_valid_bool(n, nu, 0n, core, constant_trace(n, nu, core, cand)) == True{} : Bool}:
  constant_valid_from(n, nu, core, cand, hwf, hsupp,
    constant_ids_valid(n, nu, core, cand, hwf, hsupp, hchk),
    split_check_clauses(n, nu, core, cand, hchk))

# [proof->req~behavioral-snapshot-bridge~1]
def constant_admissible_of_check(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +hwf: {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(n, core) == True{} : Bool},
    +hchk: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    {Trace.trace_admissible_bool(n, nu, 0n, core, constant_trace(n, nu, core, cand)) == True{} : Bool}:
  Logic.and_join(MCS.core_well_formed_bool(n, core),
    Bool.and(MCS.core_supported_bool(n, core),
      Trace.trace_valid_bool(n, nu, 0n, core, constant_trace(n, nu, core, cand))),
    hwf,
    Logic.and_join(MCS.core_supported_bool(n, core),
      Trace.trace_valid_bool(n, nu, 0n, core, constant_trace(n, nu, core, cand)),
      hsupp, constant_valid_of_check(n, nu, core, cand, hwf, hsupp, hchk)))
