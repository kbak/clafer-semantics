import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../Observation/References.bend as Refs
import ../Observation/Partial.bend as Partial

# Shallow lifetime-scoped modifiers (initial, final, finalref, finaltarget),
# effective inheritance accumulation, dynamic enum finality, lifetime stability
# vs adjacent-step stability, inherited-reference finality implications, and
# source-formula expansion with signed lowering agreement
# (Juodisius et al. §§6.1–6.2 p.2:32, pinned T7/T8, accepted D5).
# Canonical Lean reference: Clafer/Behavioral/Modifiers.lean.

# ---------------------------------------------------------------------------
# 1. Pure-Data modifier, modifier-set, view, and placement ASTs
# ---------------------------------------------------------------------------

# [impl->req~behavioral-modifiers~1]
type Modifier is Data:
  MInitial{}
  MFinal{}
  MFinalRef{}
  MFinalTarget{}

def modifier_eq(+a: Modifier, +b: Modifier) -> Bool:
  match a b:
    case MInitial{} MInitial{}: True{}
    case MFinal{} MFinal{}: True{}
    case MFinalRef{} MFinalRef{}: True{}
    case MFinalTarget{} MFinalTarget{}: True{}
    case _ _: False{}

# [impl->req~behavioral-modifiers~1]
type ModSet is Data:
  ModSet{+initial: Bool, +final: Bool, +final_ref: Bool, +final_target: Bool}

def mod_initial(ms: ModSet) -> Bool:
  match ms:
    case ModSet{i, _, _, _}: i

def mod_final(ms: ModSet) -> Bool:
  match ms:
    case ModSet{_, f, _, _}: f

def mod_final_ref(ms: ModSet) -> Bool:
  match ms:
    case ModSet{_, _, fr, _}: fr

def mod_final_target(ms: ModSet) -> Bool:
  match ms:
    case ModSet{_, _, _, ft}: ft

def mod_set_empty() -> ModSet:
  ModSet{False{}, False{}, False{}, False{}}

def mod_set_or(+a: ModSet, +b: ModSet) -> ModSet:
  match a b:
    case ModSet{i1, f1, fr1, ft1} ModSet{i2, f2, fr2, ft2}:
      ModSet{Bool.or(i1, i2), Bool.or(f1, f2), Bool.or(fr1, fr2), Bool.or(ft1, ft2)}

def mod_set_has(+ms: ModSet, +m: Modifier) -> Bool:
  match m:
    case MInitial{}: mod_initial(ms)
    case MFinal{}: mod_final(ms)
    case MFinalRef{}: mod_final_ref(ms)
    case MFinalTarget{}: mod_final_target(ms)

def mod_set_eq(+a: ModSet, +b: ModSet) -> Bool:
  match a b:
    case ModSet{i1, f1, fr1, ft1} ModSet{i2, f2, fr2, ft2}:
      Bool.and(Logic.bool_eq(i1, i2),
        Bool.and(Logic.bool_eq(f1, f2),
          Bool.and(Logic.bool_eq(fr1, fr2), Logic.bool_eq(ft1, ft2))))

# [impl->req~behavioral-modifiers~1]
type ModView<-nc: Nat> is Data:
  VHeads{+d: FinLib.At(nc)}
  VRef{+d: FinLib.At(nc)}
  VTargets{+d: FinLib.At(nc)}

# [impl->req~behavioral-modifiers~1]
type Placement<-nc: Nat> is Data:
  PAll{}
  PParents{+d: FinLib.At(nc)}
  PHeads{+d: FinLib.At(nc)}

# [impl->req~behavioral-modifiers~1]
type PlacedFormula<-nc: Nat> is Data:
  PlacedFormula{+place: Placement<nc>, +formula: Formula.SourceFormula}

# ---------------------------------------------------------------------------
# 2. Dynamic enum finality and effective inherited modifier accumulation
# ---------------------------------------------------------------------------

# [impl->req~behavioral-modifiers~1]
def enum_literal_mods(+is_dynamic: Bool) -> ModSet:
  match is_dynamic:
    case True{}: ModSet{False{}, True{}, False{}, False{}}
    case False{}: mod_set_empty()

def select_mod_set(+cond: Bool, +ms: ModSet) -> ModSet:
  match cond:
    case True{}: ms
    case False{}: mod_set_empty()

def effective_mods_over(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc),
    +m: Nat, +ancs: FinLib.Vec(FinLib.At(nc), m)) -> ModSet:
  match m:
    case 0n: mod_set_empty()
    case 1n+k:
      match ancs:
        case FinLib.Cell{a, tl}:
          mod_set_or(
            select_mod_set(Groups.ancestor_bool(nc, fam, d, a),
              FinLib.get(ModSet, nc, authored, a)),
            effective_mods_over(nc, fam, authored, d, k, tl))

# [impl->req~behavioral-modifiers~1]
def effective_mods(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc)) -> ModSet:
  effective_mods_over(nc, fam, authored, d, nc, FinLib.indices(nc))

# ---------------------------------------------------------------------------
# 3. Lifetime-bounded stability vs adjacent-step stability
# ---------------------------------------------------------------------------

def obs_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t: Nat) -> FinLib.Vec(Bool, nu):
  FinLib.get(FinLib.Vec(Bool, nu), 1n+last, obs, Lifetime.slot_at(last, loop, t))

def obs_eq(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t1: Nat, +t2: Nat) -> Bool:
  Formula.vec_bool_eq(nu, obs_at(nu, last, loop, obs, t1), obs_at(nu, last, loop, obs, t2))

# [impl->req~behavioral-modifiers~1]
def stable_within(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: True{}
    case 1n+f:
      Bool.and(
        stable_within(nu, last, loop, P, obs, f, t),
        Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+f, t),
          obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), t)))

# [impl->req~behavioral-modifiers~1]
def stable_adjacent_within(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: True{}
    case 1n+f:
      Bool.and(
        stable_adjacent_within(nu, last, loop, P, obs, f, t),
        Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+f, t),
          obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), Nat.add(t, f))))

# Horizon-1n+last stability covers all 1n+last lasso transitions (including loop-back).
# [impl->req~behavioral-modifiers~1]
def stable_bool(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t: Nat) -> Bool:
  stable_within(nu, last, loop, P, obs, 1n+last, t)

# [impl->req~behavioral-modifiers~1]
def stable_adjacent_bool(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t: Nat) -> Bool:
  stable_adjacent_within(nu, last, loop, P, obs, 1n+last, t)

def stable_sig_from(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{stable_bool(nu, last, loop, P, obs, t),
        stable_sig_from(nu, last, loop, P, obs, mp, 1n+t)}

def stable_adjacent_sig_from(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{stable_adjacent_bool(nu, last, loop, P, obs, t),
        stable_adjacent_sig_from(nu, last, loop, P, obs, mp, 1n+t)}

# [impl->req~behavioral-modifiers~1]
def stable_sig(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)) -> Lifetime.Sig(last):
  stable_sig_from(nu, last, loop, P, obs, 1n+last, 0n)

# [impl->req~behavioral-modifiers~1]
def stable_adjacent_sig(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)) -> Lifetime.Sig(last):
  stable_adjacent_sig_from(nu, last, loop, P, obs, 1n+last, 0n)

# ---------------------------------------------------------------------------
# 4. Trace-level modifier semantics (inherited references + set-image targets)
# ---------------------------------------------------------------------------

def slot_live_at_vec(+nu: Nat, +last: Nat,
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +s: FinLib.At(1n+last), +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), x)

def edge_both_live_vec(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +s: FinLib.At(1n+last), +x: FinLib.At(nu)) -> Bool:
  Bool.and(slot_live_at_vec(nu, last, live, s, x),
    slot_live_at_vec(nu, last, live, Lifetime.slot_step(last, loop, s), x))

def extract_deref_decl(+nc: Nat, +nu: Nat, +m: Nat,
    +dr_slots: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc), m),
    +ow: FinLib.At(nc)) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match dr_slots:
        case FinLib.Cell{dr_s, tl}:
          FinLib.Cell{FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc, dr_s, ow),
            extract_deref_decl(nc, nu, k, tl, ow)}

def slot_obs_heads_zip(+nu: Nat, +p: FinLib.At(nu), +m: Nat,
    +hd: FinLib.Vec(Bool, m), +lv: FinLib.Vec(Bool, m),
    +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match hd lv pv:
        case FinLib.Cell{bh, th} FinLib.Cell{bl, tl} FinLib.Cell{mp, tp}:
          FinLib.Cell{
            Bool.and(bh, Bool.and(bl, MCS.maybe_fin_eq(nu, mp, Some{p}))),
            slot_obs_heads_zip(nu, p, k, th, tl, tp)}

def slot_obs_heads_live(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hd_d: FinLib.Vec(Bool, nu), +p: FinLib.At(nu), +p_live: Bool) -> FinLib.Vec(Bool, nu):
  match p_live:
    case False{}: Groups.vec_false(nu)
    case True{}: slot_obs_heads_zip(nu, p, nu, hd_d, lv, par_vec)

def slot_inh_deref_head(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +dr_s: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +h: FinLib.At(nu),
    +ok: Bool) -> FinLib.Vec(Bool, nu):
  match ok:
    case False{}: Groups.vec_false(nu)
    case True{}:
      Semantics.vec_and(nu, FinLib.get(FinLib.Vec(Bool, nu), nu, dr_s, h), lv)

def slot_inh_deref(+nu: Nat, +hd_d: FinLib.Vec(Bool, nu),
    +lv: FinLib.Vec(Bool, nu), +dr_s: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  slot_inh_deref_head(nu, lv, dr_s, h,
    Bool.and(FinLib.get(Bool, nu, lv, h), FinLib.get(Bool, nu, hd_d, h)))

def slot_inh_targets_step(+nu: Nat, +hd_d: FinLib.Vec(Bool, nu),
    +lv: FinLib.Vec(Bool, nu), +dr_s: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: FinLib.At(nu), +flag: Bool, +rest: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match flag:
    case False{}: rest
    case True{}:
      Groups.vec_or(nu, slot_inh_deref(nu, hd_d, lv, dr_s, h), rest)

def slot_inh_targets_over(+nu: Nat, +hd_d: FinLib.Vec(Bool, nu),
    +lv: FinLib.Vec(Bool, nu), +dr_s: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +hmask: FinLib.Vec(Bool, nu), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          slot_inh_targets_step(nu, hd_d, lv, dr_s, h, FinLib.get(Bool, nu, hmask, h),
            slot_inh_targets_over(nu, hd_d, lv, dr_s, hmask, k, tl))

def slot_inh_targets_nonempty(+nu: Nat, +last: Nat,
    +hd_d: FinLib.Vec(Bool, nu), +lv: FinLib.Vec(Bool, nu),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +s: FinLib.At(1n+last), +hm: FinLib.Vec(Bool, nu), +any_hd: Bool) -> FinLib.Vec(Bool, nu):
  match any_hd:
    case False{}: Groups.vec_false(nu)
    case True{}:
      slot_inh_targets_over(nu, hd_d, lv,
        FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s),
        hm, nu, FinLib.indices(nu))

def slot_inh_targets(+nu: Nat, +last: Nat,
    +hd_d: FinLib.Vec(Bool, nu), +lv: FinLib.Vec(Bool, nu),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +s: FinLib.At(1n+last), +hm: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  slot_inh_targets_nonempty(nu, last, hd_d, lv, dr_ow, s, hm, FinLib.vec_any_true(nu, hm))

def inh_deref_mask_head(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +ow: FinLib.At(nc), +h: FinLib.At(nu), +in_hd: Bool) -> FinLib.Vec(Bool, nu):
  match in_hd:
    case False{}: Groups.vec_false(nu)
    case True{}:
      Semantics.vec_and(nu,
        Groups.deref_row(nc, nu, Refs.obs_rel(nc, nu, cfg), ow, h),
        Refs.obs_live(nc, nu, cfg))

def inh_deref_mask_live(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +h: FinLib.At(nu), +is_live: Bool) -> FinLib.Vec(Bool, nu):
  match is_live:
    case False{}: Groups.vec_false(nu)
    case True{}:
      inh_deref_mask_head(nc, nu, cfg, ow, h,
        Groups.in_head(nc, nu, Refs.obs_rel(nc, nu, cfg), d, h))

def inh_deref_mask_from(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +ow_res: Refs.OwnerResult<nc>) -> FinLib.Vec(Bool, nu):
  match ow_res:
    case Refs.NoOwner{}: Groups.vec_false(nu)
    case Refs.FoundOwner{ow, _, _}:
      inh_deref_mask_live(nc, nu, cfg, d, ow, h,
        FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h))

# [impl->req~behavioral-modifiers~1]
def inh_deref_mask(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  inh_deref_mask_from(nc, nu, cfg, d, h, Refs.lookup_owner(nc, fam, d))

def inh_targets_step(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>,
    +h: FinLib.At(nu), +flag: Bool, +rest: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  match flag:
    case False{}: rest
    case True{}:
      Groups.vec_or(nu, inh_deref_mask_from(nc, nu, cfg, d, h, ow_res), rest)

def inh_targets_over(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>,
    +hmask: FinLib.Vec(Bool, nu), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          inh_targets_step(nc, nu, cfg, d, ow_res, h, FinLib.get(Bool, nu, hmask, h),
            inh_targets_over(nc, nu, cfg, d, ow_res, hmask, k, tl))

def inh_targets_mask_from(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>, +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  match ow_res:
    case Refs.NoOwner{}: Groups.vec_false(nu)
    case Refs.FoundOwner{_, _, _}:
      inh_targets_over(nc, nu, cfg, d, ow_res, Refs.obs_heads(nc, nu, cfg, d, p), nu, FinLib.indices(nu))

# [impl->req~behavioral-modifiers~1]
def inh_targets_mask(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  inh_targets_mask_from(nc, nu, cfg, d, Refs.lookup_owner(nc, fam, d), p)

def holds_initial_started(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +s: FinLib.At(1n+last), +p: FinLib.At(nu), +started: Bool) -> Bool:
  match started:
    case False{}: True{}
    case True{}:
      +lv: FinLib.Vec(Bool, nu) =
        FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s)
      FinLib.vec_any_true(nu,
        slot_obs_heads_live(nu, lv, par_vec, hd_d, p, FinLib.get(Bool, nu, lv, p)))

def holds_initial_parent(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +t: Nat, +s: FinLib.At(1n+last), +p: FinLib.At(nu), +is_par: Bool) -> Bool:
  match is_par:
    case False{}: True{}
    case True{}:
      holds_initial_started(nc, nu, last, tr, hd_d, par_vec, s, p,
        Trace.starts_at(nc, nu, last, tr, t, p))

def holds_initial_at_time(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +par_hd: FinLib.Vec(Bool, nu),
    +t: Nat, +s: FinLib.At(1n+last), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(
            holds_initial_parent(nc, nu, last, tr, hd_d, par_vec, t, s, p,
              FinLib.get(Bool, nu, par_hd, p)),
            holds_initial_at_time(nc, nu, last, tr, hd_d, par_vec, par_hd, t, s, k, tl))

def holds_initial_from(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +par_hd: FinLib.Vec(Bool, nu),
    +steps: Nat, +t: Nat) -> Bool:
  match steps:
    case 0n: True{}
    case 1n+k:
      +s: FinLib.At(1n+last) = Trace.slot_at(last, Trace.trace_loop(nc, nu, last, tr), t)
      Bool.and(
        holds_initial_at_time(nc, nu, last, tr, hd_d, par_vec, par_hd, t, s, nu, FinLib.indices(nu)),
        holds_initial_from(nc, nu, last, tr, hd_d, par_vec, par_hd, k, 1n+t))

def holds_initial_opt(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +mp: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{c}:
      +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
      +hd_d: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d)
      +par_hd: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), c)
      holds_initial_from(nc, nu, last, tr, hd_d, Trace.ids_parent(nc, nu, ids), par_hd, 2n+last, 0n)

# [impl->req~behavioral-modifiers~1]
def holds_initial(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_initial_opt(nc, nu, last, tr, d, MCS.parent_of(nc, MCS.core_family(nc, core), d))

def heads_edge_ok_branch(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last), +both_live: Bool) -> Bool:
  match both_live:
    case False{}: True{}
    case True{}:
      +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
      +lv1: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s)
      +lv2: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2)
      Formula.vec_bool_eq(nu,
        slot_obs_heads_zip(nu, p, nu, hd_d, lv1, par_vec),
        slot_obs_heads_zip(nu, p, nu, hd_d, lv2, par_vec))

def heads_edge_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  heads_edge_ok_branch(nu, last, loop, live, hd_d, par_vec, p, s,
    edge_both_live_vec(nu, last, loop, live, s, p))

def heads_edges_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s),
            heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, k, tl))

def holds_final_heads_over(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, k, tl))

def holds_final_heads_par(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +mp: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{_}:
      +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
      +hd_d: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d)
      holds_final_heads_over(nu, last, Trace.trace_loop(nc, nu, last, tr),
        Trace.trace_live(nc, nu, last, tr), hd_d, Trace.ids_parent(nc, nu, ids),
        nu, FinLib.indices(nu))

# [impl->req~behavioral-modifiers~1]
def holds_final_heads(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_final_heads_par(nc, nu, last, tr, d, MCS.parent_of(nc, MCS.core_family(nc, core), d))

def ref_edge_ok_branch(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +h: FinLib.At(nu), +s: FinLib.At(1n+last), +both_live: Bool) -> Bool:
  match both_live:
    case False{}: True{}
    case True{}:
      +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
      Formula.vec_bool_eq(nu,
        slot_inh_deref(nu, hd_d,
          FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s),
          FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s), h),
        slot_inh_deref(nu, hd_d,
          FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2),
          FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s2), h))

def ref_edge_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +h: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  ref_edge_ok_branch(nu, last, loop, live, dr_ow, hd_d, h, s,
    edge_both_live_vec(nu, last, loop, live, s, h))

def ref_edges_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +h: FinLib.At(nu),
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, h, s),
            ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, h, k, tl))

def ref_head_ok_branch(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +h: FinLib.At(nu), +is_hd: Bool) -> Bool:
  match is_hd:
    case False{}: True{}
    case True{}:
      ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, h, 1n+last, FinLib.indices(1n+last))

def holds_final_ref_over(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          Bool.and(
            ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, h, FinLib.get(Bool, nu, hd_d, h)),
            holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, k, tl))

def holds_final_ref_ow(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +ow_res: Refs.OwnerResult<nc>) -> Bool:
  match ow_res:
    case Refs.NoOwner{}: True{}
    case Refs.FoundOwner{ow, _, _}:
      +hd_d: FinLib.Vec(Bool, nu) =
        FinLib.get(FinLib.Vec(Bool, nu), nc,
          Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d)
      +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last) =
        extract_deref_decl(nc, nu, 1n+last, Trace.trace_deref(nc, nu, last, tr), ow)
      holds_final_ref_over(nu, last, Trace.trace_loop(nc, nu, last, tr),
        Trace.trace_live(nc, nu, last, tr), dr_ow, hd_d, nu, FinLib.indices(nu))

# [impl->req~behavioral-modifiers~1]
def holds_final_ref(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_final_ref_ow(nc, nu, last, tr, d, Refs.lookup_owner(nc, MCS.core_family(nc, core), d))

def target_edge_ok_branch(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last), +both_live: Bool) -> Bool:
  match both_live:
    case False{}: True{}
    case True{}:
      +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
      +lv1: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s)
      +lv2: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2)
      Formula.vec_bool_eq(nu,
        slot_inh_targets(nu, last, hd_d, lv1, dr_ow, s,
          slot_obs_heads_zip(nu, p, nu, hd_d, lv1, par_vec)),
        slot_inh_targets(nu, last, hd_d, lv2, dr_ow, s2,
          slot_obs_heads_zip(nu, p, nu, hd_d, lv2, par_vec)))

def target_edge_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  target_edge_ok_branch(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s,
    edge_both_live_vec(nu, last, loop, live, s, p))

def target_edges_ok(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(target_edge_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s),
            target_edges_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, k, tl))

def holds_final_target_over(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(target_edges_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_target_over(nu, last, loop, live, dr_ow, hd_d, par_vec, k, tl))

def holds_final_target_par_ow(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +mp: Maybe<&2, FinLib.At(nc)>, +ow_res: Refs.OwnerResult<nc>) -> Bool:
  match mp ow_res:
    case None{} _: True{}
    case Some{_} Refs.NoOwner{}: True{}
    case Some{_} Refs.FoundOwner{ow, _, _}:
      +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
      +hd_d: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d)
      +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last) =
        extract_deref_decl(nc, nu, 1n+last, Trace.trace_deref(nc, nu, last, tr), ow)
      holds_final_target_over(nu, last, Trace.trace_loop(nc, nu, last, tr),
        Trace.trace_live(nc, nu, last, tr), dr_ow, hd_d, Trace.ids_parent(nc, nu, ids),
        nu, FinLib.indices(nu))

# [impl->req~behavioral-modifiers~1]
def holds_final_target(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  holds_final_target_par_ow(nc, nu, last, tr, d,
    MCS.parent_of(nc, fam, d), Refs.lookup_owner(nc, fam, d))

# [impl->req~behavioral-modifiers~1]
def holds_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  Bool.and(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d))

def mod_holds_if_initial(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +flag: Bool) -> Bool:
  match flag:
    case False{}: True{}
    case True{}: holds_initial(nc, nu, last, core, tr, d)

def mod_holds_if_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +flag: Bool) -> Bool:
  match flag:
    case False{}: True{}
    case True{}: holds_final(nc, nu, last, core, tr, d)

def mod_holds_if_final_ref(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +flag: Bool) -> Bool:
  match flag:
    case False{}: True{}
    case True{}: holds_final_ref(nc, nu, last, core, tr, d)

def mod_holds_if_final_target(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +flag: Bool) -> Bool:
  match flag:
    case False{}: True{}
    case True{}: holds_final_target(nc, nu, last, core, tr, d)

# [impl->req~behavioral-modifiers~1]
def modifiers_hold_set(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +ms: ModSet) -> Bool:
  Bool.and(mod_holds_if_initial(nc, nu, last, core, tr, d, mod_initial(ms)),
    Bool.and(mod_holds_if_final(nc, nu, last, core, tr, d, mod_final(ms)),
      Bool.and(mod_holds_if_final_ref(nc, nu, last, core, tr, d, mod_final_ref(ms)),
        mod_holds_if_final_target(nc, nu, last, core, tr, d, mod_final_target(ms)))))

def modifiers_hold_over(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +authored: FinLib.Vec(ModSet, nc), +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(
            modifiers_hold_set(nc, nu, last, core, tr, d,
              effective_mods(nc, MCS.core_family(nc, core), authored, d)),
            modifiers_hold_over(nc, nu, last, core, tr, authored, k, tl))

# [impl->req~behavioral-modifiers~1]
def modifiers_hold(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +authored: FinLib.Vec(ModSet, nc)) -> Bool:
  modifiers_hold_over(nc, nu, last, core, tr, authored, nc, FinLib.indices(nc))

# ---------------------------------------------------------------------------
# 5. Source-formula expansion of modifiers (FAlways / FNext / FLetSet / ADomEq)
# ---------------------------------------------------------------------------

def view_placement(-nc: Nat, +v: ModView<nc>) -> Placement<nc>:
  match v:
    case VHeads{_}: PAll{}
    case VRef{d}: PHeads{d}
    case VTargets{_}: PAll{}

# [impl->req~behavioral-modifiers~1]
def expand_initial_formula(+dom_id: Nat) -> Formula.SourceFormula:
  Formula.FInitially{Formula.FAtom{Formula.AInhabited{Formula.DInTable{dom_id}}}}

# [impl->req~behavioral-modifiers~1]
def expand_stable_step(+dom_id: Nat) -> Formula.SourceFormula:
  Formula.FLetSet{Formula.DInTable{dom_id},
    Formula.FNext{Formula.FAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DInTable{dom_id}}}}}

# [impl->req~behavioral-modifiers~1]
def expand_stable_formula(+dom_id: Nat) -> Formula.SourceFormula:
  Formula.FAlways{expand_stable_step(dom_id)}

# [impl->req~behavioral-modifiers~1]
def expand_modifier(+m: Modifier, +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) ->
    Formula.SourceFormula:
  match m:
    case MInitial{}: expand_initial_formula(heads_dom)
    case MFinal{}: Formula.FAnd{expand_stable_formula(heads_dom), expand_stable_formula(ref_dom)}
    case MFinalRef{}: expand_stable_formula(ref_dom)
    case MFinalTarget{}: expand_stable_formula(targets_dom)

# [impl->req~behavioral-modifiers~1]
def expand_placed(+nc: Nat, +d: FinLib.At(nc), +m: Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) -> List<&2, PlacedFormula<nc>>:
  match m:
    case MInitial{}: [PlacedFormula{PParents{d}, expand_initial_formula(heads_dom)}]
    case MFinal{}:
      [PlacedFormula{PAll{}, expand_stable_formula(heads_dom)},
       PlacedFormula{PHeads{d}, expand_stable_formula(ref_dom)}]
    case MFinalRef{}: [PlacedFormula{PHeads{d}, expand_stable_formula(ref_dom)}]
    case MFinalTarget{}: [PlacedFormula{PAll{}, expand_stable_formula(targets_dom)}]

# ---------------------------------------------------------------------------
# 6. Shared proof helpers
# ---------------------------------------------------------------------------

def bool_eq_comm(+a: Bool, +b: Bool) -> {Logic.bool_eq(a, b) == Logic.bool_eq(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def vec_bool_eq_refl(+m: Nat, +a: FinLib.Vec(Bool, m)) ->
    {Formula.vec_bool_eq(m, a, a) == True{} : Bool}:
  match m:
    case 0n:
      match a:
        case FinLib.VNil{}: {==}
    case 1n+mp:
      match a:
        case FinLib.Cell{ha, ta}:
          Logic.and_join(Logic.bool_eq(ha, ha), Formula.vec_bool_eq(mp, ta, ta),
            Logic.bool_eq_refl(ha), vec_bool_eq_refl(mp, ta))

def vec_bool_eq_sym(+m: Nat, +a: FinLib.Vec(Bool, m), +b: FinLib.Vec(Bool, m)) ->
    {Formula.vec_bool_eq(m, a, b) == Formula.vec_bool_eq(m, b, a) : Bool}:
  match m:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+mp:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Lifetime.bool_and_congr(Logic.bool_eq(ha, hb), Logic.bool_eq(hb, ha),
            Formula.vec_bool_eq(mp, ta, tb), Formula.vec_bool_eq(mp, tb, ta),
            bool_eq_comm(ha, hb), vec_bool_eq_sym(mp, ta, tb))

def vec_bool_eq_sound(+m: Nat, +a: FinLib.Vec(Bool, m), +b: FinLib.Vec(Bool, m),
    +h: {Formula.vec_bool_eq(m, a, b) == True{} : Bool}) -> {a == b : FinLib.Vec(Bool, m)}:
  match m:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+mp:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, mp), ha, hb, ta, tb,
            Logic.bool_eq_sound(ha, hb,
              Logic.and_left(Logic.bool_eq(ha, hb), Formula.vec_bool_eq(mp, ta, tb), h)),
            vec_bool_eq_sound(mp, ta, tb,
              Logic.and_right(Logic.bool_eq(ha, hb), Formula.vec_bool_eq(mp, ta, tb), h)))

def vec_bool_eq_complete(+m: Nat, +a: FinLib.Vec(Bool, m), +b: FinLib.Vec(Bool, m),
    h: {a == b : FinLib.Vec(Bool, m)}) -> {Formula.vec_bool_eq(m, a, b) == True{} : Bool}:
  %h : {Formula.vec_bool_eq(m, a, _) == True{} : Bool}
  vec_bool_eq_refl(m, a)

# ---------------------------------------------------------------------------
# 7. Law 1: stable_iff_adjacent
# ---------------------------------------------------------------------------

def through_within_prefix(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +f: Nat, +t: Nat,
    +h: {Lifetime.through_within(last, loop, P, 1n+f, t) == True{} : Bool}) ->
    {Lifetime.through_within(last, loop, P, f, t) == True{} : Bool}:
  match f:
    case 0n: Logic.and_left(Lifetime.sig_at(last, loop, P, t), Lifetime.sig_at(last, loop, P, 1n+t), h)
    case 1n+fp:
      Logic.and_join(Lifetime.sig_at(last, loop, P, t), Lifetime.through_within(last, loop, P, fp, 1n+t),
        Logic.and_left(Lifetime.sig_at(last, loop, P, t), Lifetime.through_within(last, loop, P, 1n+fp, 1n+t), h),
        through_within_prefix(last, loop, P, fp, 1n+t,
          Logic.and_right(Lifetime.sig_at(last, loop, P, t), Lifetime.through_within(last, loop, P, 1n+fp, 1n+t), h)))

def stable_within_endpoint(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +f: Nat, +t: Nat,
    +hs: {stable_within(nu, last, loop, P, obs, f, t) == True{} : Bool},
    +ht: {Lifetime.through_within(last, loop, P, f, t) == True{} : Bool}) ->
    {obs_at(nu, last, loop, obs, Nat.add(t, f)) == obs_at(nu, last, loop, obs, t) : FinLib.Vec(Bool, nu)}:
  match f:
    case 0n:
      %NatLib.add_zero_r(t) : {obs_at(nu, last, loop, obs, Nat.add(t, 0n)) == obs_at(nu, last, loop, obs, _) : FinLib.Vec(Bool, nu)}
      {==}
    case 1n+fp:
      vec_bool_eq_sound(nu, obs_at(nu, last, loop, obs, Nat.add(t, 1n+fp)), obs_at(nu, last, loop, obs, t),
        Logic.imp_sound(Lifetime.through_within(last, loop, P, 1n+fp, t),
          obs_eq(nu, last, loop, obs, Nat.add(t, 1n+fp), t),
          Logic.and_right(stable_within(nu, last, loop, P, obs, fp, t),
            Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+fp, t),
              obs_eq(nu, last, loop, obs, Nat.add(t, 1n+fp), t)), hs), ht))

def stable_iff_step(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +f: Nat, +t: Nat, +bp: Bool, +bt: Bool,
    +hsw: {stable_within(nu, last, loop, P, obs, f, t) == bp : Bool},
    +hthr: {Lifetime.through_within(last, loop, P, 1n+f, t) == bt : Bool}) ->
    {Bool.and(bp, Logic.imp_bool(bt, obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), t))) ==
     Bool.and(bp, Logic.imp_bool(bt, obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), Nat.add(t, f)))) : Bool}:
  match bp bt:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      %stable_within_endpoint(nu, last, loop, P, obs, f, t, hsw,
         through_within_prefix(last, loop, P, f, t, hthr)) :
        {Formula.vec_bool_eq(nu, obs_at(nu, last, loop, obs, Nat.add(t, 1n+f)), _) ==
         Formula.vec_bool_eq(nu, obs_at(nu, last, loop, obs, Nat.add(t, 1n+f)), obs_at(nu, last, loop, obs, Nat.add(t, f))) : Bool}
      {==}

# Law 1: uninterrupted-interval stability agrees identically with adjacent-step stability.
# [proof->req~behavioral-modifiers~1]
def stable_iff_adjacent(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +fuel: Nat, +t: Nat) ->
    {stable_within(nu, last, loop, P, obs, fuel, t) ==
     stable_adjacent_within(nu, last, loop, P, obs, fuel, t) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+f:
      %stable_iff_adjacent(nu, last, loop, P, obs, f, t) :
        {Bool.and(stable_within(nu, last, loop, P, obs, f, t),
           Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+f, t),
             obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), t))) ==
         Bool.and(_,
           Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+f, t),
             obs_eq(nu, last, loop, obs, Nat.add(t, 1n+f), Nat.add(t, f)))) : Bool}
      stable_iff_step(nu, last, loop, P, obs, f, t,
        stable_within(nu, last, loop, P, obs, f, t),
        Lifetime.through_within(last, loop, P, 1n+f, t), {==}, {==})

# [proof->req~behavioral-modifiers~1]
def stable_bool_iff_adjacent(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t: Nat) ->
    {stable_bool(nu, last, loop, P, obs, t) == stable_adjacent_bool(nu, last, loop, P, obs, t) : Bool}:
  stable_iff_adjacent(nu, last, loop, P, obs, 1n+last, t)

# ---------------------------------------------------------------------------
# 8. Law 2: effective_modifier_monotone (own, inherited super, dynamic/static enum)
# ---------------------------------------------------------------------------

def mod_set_has_or(+a: ModSet, +b: ModSet, +m: Modifier) ->
    {mod_set_has(mod_set_or(a, b), m) == Bool.or(mod_set_has(a, m), mod_set_has(b, m)) : Bool}:
  match a b:
    case ModSet{_, _, _, _} ModSet{_, _, _, _}:
      match m:
        case MInitial{}: {==}
        case MFinal{}: {==}
        case MFinalRef{}: {==}
        case MFinalTarget{}: {==}

def effective_mods_over_has(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +a: FinLib.At(nc), +m: Modifier,
    +hanc: {Groups.ancestor_bool(nc, fam, d, a) == True{} : Bool},
    +hhas: {mod_set_has(FinLib.get(ModSet, nc, authored, a), m) == True{} : Bool},
    +k: Nat, +ancs: FinLib.Vec(FinLib.At(nc), k),
    +hmem: {Span.vec_mem_fin(nc, k, a, ancs) == True{} : Bool}) ->
    {mod_set_has(effective_mods_over(nc, fam, authored, d, k, ancs), m) == True{} : Bool}:
  match k:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {mod_set_has(effective_mods_over(nc, fam, authored, d, 0n, ancs), m) == True{} : Bool})
    case 1n+kp:
      match ancs:
        case FinLib.Cell{hd, tl}:
          +cur: ModSet = select_mod_set(Groups.ancestor_bool(nc, fam, d, hd), FinLib.get(ModSet, nc, authored, hd))
          +rest: ModSet = effective_mods_over(nc, fam, authored, d, kp, tl)
          Span.or_split_use(FinLib.fin_eq(nc, a, hd), Span.vec_mem_fin(nc, kp, a, tl),
            {mod_set_has(mod_set_or(cur, rest), m) == True{} : Bool}, hmem,
            heq =>
              +hcur: {mod_set_has(cur, m) == True{} : Bool} =
                %FinLib.fin_eq_sound(nc, a, hd, heq) :
                  {mod_set_has(select_mod_set(Groups.ancestor_bool(nc, fam, d, _),
                     FinLib.get(ModSet, nc, authored, _)), m) == True{} : Bool}
                %Equal.sym(Bool, Groups.ancestor_bool(nc, fam, d, a), True{}, hanc) :
                  {mod_set_has(select_mod_set(_, FinLib.get(ModSet, nc, authored, a)), m) == True{} : Bool}
                hhas
              %Equal.sym(Bool, mod_set_has(mod_set_or(cur, rest), m),
                 Bool.or(mod_set_has(cur, m), mod_set_has(rest, m)), mod_set_has_or(cur, rest, m)) :
                {_ == True{} : Bool}
              Logic.or_left_true(mod_set_has(cur, m), mod_set_has(rest, m), hcur),
            hrest =>
              %Equal.sym(Bool, mod_set_has(mod_set_or(cur, rest), m),
                 Bool.or(mod_set_has(cur, m), mod_set_has(rest, m)), mod_set_has_or(cur, rest, m)) :
                {_ == True{} : Bool}
              Logic.or_right_true(mod_set_has(cur, m), mod_set_has(rest, m),
                effective_mods_over_has(nc, fam, authored, d, a, m, hanc, hhas, kp, tl, hrest)))

# [proof->req~behavioral-modifiers~1]
def effective_of_ancestor(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +a: FinLib.At(nc), +m: Modifier,
    +hanc: {Groups.ancestor_bool(nc, fam, d, a) == True{} : Bool},
    +hhas: {mod_set_has(FinLib.get(ModSet, nc, authored, a), m) == True{} : Bool}) ->
    {mod_set_has(effective_mods(nc, fam, authored, d), m) == True{} : Bool}:
  effective_mods_over_has(nc, fam, authored, d, a, m, hanc, hhas, nc, FinLib.indices(nc),
    Span.vec_mem_indices(nc, a))

def ancestor_of_super(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc), +s: FinLib.At(nc),
    +hsup: {MCS.super_of(nc, fam, d) == Some{s} : Maybe<&2, FinLib.At(nc)>}) ->
    {Groups.ancestor_bool(nc, fam, d, s) == True{} : Bool}:
  match nc:
    case 0n: Empty.absurd({Groups.ancestor_bool(0n, fam, d, s) == True{} : Bool}, d)
    case 1n+k:
      Logic.or_right_true(FinLib.fin_eq(1n+k, d, s),
        Groups.ancestor_step(1n+k, fam, k, MCS.super_of(1n+k, fam, d), s),
        %Equal.sym(Maybe<&2, FinLib.At(1n+k)>, MCS.super_of(1n+k, fam, d), Some{s}, hsup) :
          {Groups.ancestor_step(1n+k, fam, k, _, s) == True{} : Bool}
        Groups.ancestor_step_refl(1n+k, fam, k, s))

# [proof->req~behavioral-modifiers~1]
def effective_own(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +m: Modifier,
    +hhas: {mod_set_has(FinLib.get(ModSet, nc, authored, d), m) == True{} : Bool}) ->
    {mod_set_has(effective_mods(nc, fam, authored, d), m) == True{} : Bool}:
  effective_of_ancestor(nc, fam, authored, d, d, m, Groups.ancestor_refl(nc, fam, d), hhas)

# [proof->req~behavioral-modifiers~1]
def effective_super(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +s: FinLib.At(nc), +m: Modifier,
    +hsup: {MCS.super_of(nc, fam, d) == Some{s} : Maybe<&2, FinLib.At(nc)>},
    +hhas: {mod_set_has(FinLib.get(ModSet, nc, authored, s), m) == True{} : Bool}) ->
    {mod_set_has(effective_mods(nc, fam, authored, d), m) == True{} : Bool}:
  effective_of_ancestor(nc, fam, authored, d, s, m, ancestor_of_super(nc, fam, d, s, hsup), hhas)

def maybe_fin_eq_some_sound(+nc: Nat, +mx: Maybe<&2, FinLib.At(nc)>, +s: FinLib.At(nc),
    +h: {MCS.maybe_fin_eq(nc, mx, Some{s}) == True{} : Bool}) ->
    {mx == Some{s} : Maybe<&2, FinLib.At(nc)>}:
  match mx:
    case None{}: Logic.false_eq_true_absurd(h, {None{} == Some{s} : Maybe<&2, FinLib.At(nc)>})
    case Some{x}:
      %FinLib.fin_eq_sound(nc, x, s, h) : {Some{x} == Some{_} : Maybe<&2, FinLib.At(nc)>}
      {==}

def effective_super_conj(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +s: FinLib.At(nc), +m: Modifier,
    +h: {Bool.and(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
           mod_set_has(FinLib.get(ModSet, nc, authored, s), m)) == True{} : Bool}) ->
    {mod_set_has(effective_mods(nc, fam, authored, d), m) == True{} : Bool}:
  effective_super(nc, fam, authored, d, s, m,
    maybe_fin_eq_some_sound(nc, MCS.super_of(nc, fam, d), s,
      Logic.and_left(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
        mod_set_has(FinLib.get(ModSet, nc, authored, s), m), h)),
    Logic.and_right(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
      mod_set_has(FinLib.get(ModSet, nc, authored, s), m), h))

# Law 2: monotonicity of effective modifiers (own + super inheritance) and enum finality.
# [proof->req~behavioral-modifiers~1]
def effective_modifier_monotone(+nc: Nat, +fam: MCS.Family<nc>,
    +authored: FinLib.Vec(ModSet, nc), +d: FinLib.At(nc), +s: FinLib.At(nc), +m: Modifier) ->
    Logic.And(
      {Logic.imp_bool(mod_set_has(FinLib.get(ModSet, nc, authored, d), m),
         mod_set_has(effective_mods(nc, fam, authored, d), m)) == True{} : Bool},
      Logic.And(
        {Logic.imp_bool(
           Bool.and(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
             mod_set_has(FinLib.get(ModSet, nc, authored, s), m)),
           mod_set_has(effective_mods(nc, fam, authored, d), m)) == True{} : Bool},
        Logic.And(
          {mod_final(enum_literal_mods(True{})) == True{} : Bool},
          {mod_final(enum_literal_mods(False{})) == False{} : Bool}))):
  (Logic.imp_complete(mod_set_has(FinLib.get(ModSet, nc, authored, d), m),
     mod_set_has(effective_mods(nc, fam, authored, d), m),
     h => effective_own(nc, fam, authored, d, m, h)),
   (Logic.imp_complete(
      Bool.and(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
        mod_set_has(FinLib.get(ModSet, nc, authored, s), m)),
      mod_set_has(effective_mods(nc, fam, authored, d), m),
      h => effective_super_conj(nc, fam, authored, d, s, m, h)),
    ({==}, {==})))

# ---------------------------------------------------------------------------
# 9. Law 3: final_implies_final_target
# ---------------------------------------------------------------------------

def get_slot_obs_heads_zip(+nu: Nat, +p: FinLib.At(nu), +m: Nat,
    +hd: FinLib.Vec(Bool, m), +lv: FinLib.Vec(Bool, m),
    +pv: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m), +x: FinLib.At(m)) ->
    {FinLib.get(Bool, m, slot_obs_heads_zip(nu, p, m, hd, lv, pv), x) ==
     Bool.and(FinLib.get(Bool, m, hd, x),
       Bool.and(FinLib.get(Bool, m, lv, x),
         MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, m, pv, x), Some{p}))) : Bool}:
  match m:
    case 0n:
      Empty.absurd({FinLib.get(Bool, 0n, slot_obs_heads_zip(nu, p, 0n, hd, lv, pv), x) ==
                    Bool.and(FinLib.get(Bool, 0n, hd, x),
                      Bool.and(FinLib.get(Bool, 0n, lv, x),
                        MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, 0n, pv, x), Some{p}))) :
                    Bool}, x)
    case 1n+k:
      match hd lv pv:
        case FinLib.Cell{_, th} FinLib.Cell{_, tl} FinLib.Cell{_, tp}:
          match x:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_slot_obs_heads_zip(nu, p, k, th, tl, tp, j)

def slot_obs_heads_zip_props(+nu: Nat, +p: FinLib.At(nu),
    +hd_d: FinLib.Vec(Bool, nu), +lv: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu), +x: FinLib.At(nu),
    +hmem: {FinLib.get(Bool, nu, slot_obs_heads_zip(nu, p, nu, hd_d, lv, par_vec), x) == True{} : Bool}) ->
    Logic.And(
      {FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
      {FinLib.get(Bool, nu, lv, x) == True{} : Bool}):
  +h1: {Bool.and(FinLib.get(Bool, nu, hd_d, x),
          Bool.and(FinLib.get(Bool, nu, lv, x),
            MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p}))) ==
        True{} : Bool} =
    %get_slot_obs_heads_zip(nu, p, nu, hd_d, lv, par_vec, x) : {_ == True{} : Bool}
    hmem
  +hr: {Bool.and(FinLib.get(Bool, nu, lv, x),
          MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p})) ==
        True{} : Bool} =
    Logic.and_right(FinLib.get(Bool, nu, hd_d, x),
      Bool.and(FinLib.get(Bool, nu, lv, x),
        MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p})), h1)
  (Logic.and_left(FinLib.get(Bool, nu, hd_d, x),
     Bool.and(FinLib.get(Bool, nu, lv, x),
       MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p})), h1),
   Logic.and_left(FinLib.get(Bool, nu, lv, x),
     MCS.maybe_fin_eq(nu, FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, par_vec, x), Some{p}), hr))

def heads_edge_ok_sound(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +h: {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s) == True{} : Bool},
    +hlv: {edge_both_live_vec(nu, last, loop, live, s, p) == True{} : Bool}) ->
    {Formula.vec_bool_eq(nu,
       slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec),
       slot_obs_heads_zip(nu, p, nu, hd_d,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)), par_vec)) ==
     True{} : Bool}:
  %hlv : {heads_edge_ok_branch(nu, last, loop, live, hd_d, par_vec, p, s, _) == True{} : Bool}
  h

def ref_edge_ok_sound(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +x: FinLib.At(nu), +s: FinLib.At(1n+last),
    +h: {ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, s) == True{} : Bool},
    +hlv: {edge_both_live_vec(nu, last, loop, live, s, x) == True{} : Bool}) ->
    {Formula.vec_bool_eq(nu,
       slot_inh_deref(nu, hd_d,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s),
         FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s), x),
       slot_inh_deref(nu, hd_d,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
         FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, Lifetime.slot_step(last, loop, s)), x)) ==
     True{} : Bool}:
  %hlv : {ref_edge_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, s, _) == True{} : Bool}
  h

def ref_head_ok_sound(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +x: FinLib.At(nu),
    +h: {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, FinLib.get(Bool, nu, hd_d, x)) == True{} : Bool},
    +hids: {FinLib.get(Bool, nu, hd_d, x) == True{} : Bool}) ->
    {ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, x, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}:
  %hids : {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, _) == True{} : Bool}
  h

def target_edge_ok_branch_intro(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last), +b: Bool,
    f: {b == True{} : Bool} ->
       {Formula.vec_bool_eq(nu,
          slot_inh_targets(nu, last, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), dr_ow, s,
            slot_obs_heads_zip(nu, p, nu, hd_d,
              FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec)),
          slot_inh_targets(nu, last, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
            dr_ow, Lifetime.slot_step(last, loop, s),
            slot_obs_heads_zip(nu, p, nu, hd_d,
              FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
              par_vec))) == True{} : Bool}) ->
    {target_edge_ok_branch(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, b) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: f({==})

def heads_edges_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hm: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hm, {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(1n+last), s, hd, FinLib.fin_eq_sound(1n+last, s, hd, heq)) :
                {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, _) == True{} : Bool}
              Logic.and_left(heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, hd),
                heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, k, tl), h),
            hr =>
              heads_edges_at(nu, last, loop, live, hd_d, par_vec, p, k, tl,
                Logic.and_right(heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, hd),
                  heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, k, tl), h), s, hr))

def holds_final_heads_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +hd_d: FinLib.Vec(Bool, nu),
    +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    +h: {holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, m, ps) == True{} : Bool},
    +p: FinLib.At(nu), +hm: {Span.vec_mem_fin(nu, m, p, ps) == True{} : Bool}) ->
    {heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hm,
        {heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool})
    case 1n+k:
      match ps:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, p, hd), Span.vec_mem_fin(nu, k, p, tl),
            {heads_edges_ok(nu, last, loop, live, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(nu), p, hd, FinLib.fin_eq_sound(nu, p, hd, heq)) :
                {heads_edges_ok(nu, last, loop, live, hd_d, par_vec, _, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}
              Logic.and_left(heads_edges_ok(nu, last, loop, live, hd_d, par_vec, hd, 1n+last, FinLib.indices(1n+last)),
                holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, k, tl), h),
            hr =>
              holds_final_heads_at(nu, last, loop, live, hd_d, par_vec, k, tl,
                Logic.and_right(heads_edges_ok(nu, last, loop, live, hd_d, par_vec, hd, 1n+last, FinLib.indices(1n+last)),
                  holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, k, tl), h), p, hr))

def ref_edges_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +x: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, x, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hm: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, s) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hm, {ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, s) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, s) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(1n+last), s, hd, FinLib.fin_eq_sound(1n+last, s, hd, heq)) :
                {ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, _) == True{} : Bool}
              Logic.and_left(ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, hd),
                ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, x, k, tl), h),
            hr =>
              ref_edges_at(nu, last, loop, live, dr_ow, hd_d, x, k, tl,
                Logic.and_right(ref_edge_ok(nu, last, loop, live, dr_ow, hd_d, x, hd),
                  ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, x, k, tl), h), s, hr))

def holds_final_ref_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m),
    +h: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, m, hs) == True{} : Bool},
    +x: FinLib.At(nu), +hm: {Span.vec_mem_fin(nu, m, x, hs) == True{} : Bool}) ->
    {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, FinLib.get(Bool, nu, hd_d, x)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hm,
        {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, FinLib.get(Bool, nu, hd_d, x)) == True{} : Bool})
    case 1n+k:
      match hs:
        case FinLib.Cell{hd, tl}:
          +b_hd: Bool = ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, hd, FinLib.get(Bool, nu, hd_d, hd))
          Span.or_split_use(FinLib.fin_eq(nu, x, hd), Span.vec_mem_fin(nu, k, x, tl),
            {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, x, FinLib.get(Bool, nu, hd_d, x)) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(nu), x, hd, FinLib.fin_eq_sound(nu, x, hd, heq)) :
                {ref_head_ok_branch(nu, last, loop, live, dr_ow, hd_d, _, FinLib.get(Bool, nu, hd_d, _)) == True{} : Bool}
              Logic.and_left(b_hd, holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, k, tl), h),
            hr =>
              holds_final_ref_at(nu, last, loop, live, dr_ow, hd_d, k, tl,
                Logic.and_right(b_hd, holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, k, tl), h), x, hr))

def and_fst(-A: Data, -B: Data, p: Logic.And(A, B)) -> A:
  match p:
    case (a, _): a

def targets_step_eq(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last), +x: FinLib.At(nu),
    +href: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool},
    +eh: {slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec) ==
          slot_obs_heads_zip(nu, p, nu, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)), par_vec) :
          FinLib.Vec(Bool, nu)},
    +b: Bool,
    +hb: {FinLib.get(Bool, nu, slot_obs_heads_zip(nu, p, nu, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec), x) == b : Bool},
    +r1: FinLib.Vec(Bool, nu), +r2: FinLib.Vec(Bool, nu),
    +er: {r1 == r2 : FinLib.Vec(Bool, nu)}) ->
    {slot_inh_targets_step(nu, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s),
       FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s), x, b, r1) ==
     slot_inh_targets_step(nu, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
       FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, Lifetime.slot_step(last, loop, s)),
       x, b, r2) : FinLib.Vec(Bool, nu)}:
  match b:
    case False{}: er
    case True{}:
      +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
      +lv1: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s)
      +lv2: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2)
      +dr1: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s)
      +dr2: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s2)
      +pr1: Logic.And(
              {FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
              {FinLib.get(Bool, nu, lv1, x) == True{} : Bool}) =
        slot_obs_heads_zip_props(nu, p, hd_d, lv1, par_vec, x, hb)
      +hb2: {FinLib.get(Bool, nu, slot_obs_heads_zip(nu, p, nu, hd_d, lv2, par_vec), x) == True{} : Bool} =
        %eh : {FinLib.get(Bool, nu, _, x) == True{} : Bool}
        hb
      +pr2: Logic.And(
              {FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
              {FinLib.get(Bool, nu, lv2, x) == True{} : Bool}) =
        slot_obs_heads_zip_props(nu, p, hd_d, lv2, par_vec, x, hb2)
      +hids: {FinLib.get(Bool, nu, hd_d, x) == True{} : Bool} =
        and_fst({FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
          {FinLib.get(Bool, nu, lv1, x) == True{} : Bool}, pr1)
      +hlv1: {slot_live_at_vec(nu, last, live, s, x) == True{} : Bool} =
        Partial.and_snd({FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
          {FinLib.get(Bool, nu, lv1, x) == True{} : Bool}, pr1)
      +hlv2: {slot_live_at_vec(nu, last, live, s2, x) == True{} : Bool} =
        Partial.and_snd({FinLib.get(Bool, nu, hd_d, x) == True{} : Bool},
          {FinLib.get(Bool, nu, lv2, x) == True{} : Bool}, pr2)
      +href_x: {ref_edges_ok(nu, last, loop, live, dr_ow, hd_d, x, 1n+last, FinLib.indices(1n+last)) == True{} : Bool} =
        ref_head_ok_sound(nu, last, loop, live, dr_ow, hd_d, x,
          holds_final_ref_at(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu),
            href, x, Span.vec_mem_indices(nu, x)),
          hids)
      +ed: {slot_inh_deref(nu, hd_d, lv1, dr1, x) ==
            slot_inh_deref(nu, hd_d, lv2, dr2, x) : FinLib.Vec(Bool, nu)} =
        vec_bool_eq_sound(nu,
          slot_inh_deref(nu, hd_d, lv1, dr1, x),
          slot_inh_deref(nu, hd_d, lv2, dr2, x),
          ref_edge_ok_sound(nu, last, loop, live, dr_ow, hd_d, x, s,
            ref_edges_at(nu, last, loop, live, dr_ow, hd_d, x, 1n+last, FinLib.indices(1n+last),
              href_x, s, Span.vec_mem_indices(1n+last, s)),
            Logic.and_join(slot_live_at_vec(nu, last, live, s, x), slot_live_at_vec(nu, last, live, s2, x), hlv1, hlv2)))
      Groups.vec_or_congr(nu,
        slot_inh_deref(nu, hd_d, lv1, dr1, x),
        slot_inh_deref(nu, hd_d, lv2, dr2, x),
        r1, r2, ed, er)

def targets_over_eq(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +href: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool},
    +eh: {slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec) ==
          slot_obs_heads_zip(nu, p, nu, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)), par_vec) :
          FinLib.Vec(Bool, nu)},
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) ->
    {slot_inh_targets_over(nu, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s),
       FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s),
       slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec), m, hs) ==
     slot_inh_targets_over(nu, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
       FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, Lifetime.slot_step(last, loop, s)),
       slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec), m, hs) :
     FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match hs:
        case FinLib.Cell{x, tl}:
          +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
          +lv1: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s)
          +lv2: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2)
          +dr1: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s)
          +dr2: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, dr_ow, s2)
          +hm: FinLib.Vec(Bool, nu) = slot_obs_heads_zip(nu, p, nu, hd_d, lv1, par_vec)
          targets_step_eq(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, x, href, eh,
            FinLib.get(Bool, nu, hm, x), {==},
            slot_inh_targets_over(nu, hd_d, lv1, dr1, hm, k, tl),
            slot_inh_targets_over(nu, hd_d, lv2, dr2, hm, k, tl),
            targets_over_eq(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, href, eh, k, tl))

def targets_nonempty_eq(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +href: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool},
    +eh: {slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec) ==
          slot_obs_heads_zip(nu, p, nu, hd_d,
            FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)), par_vec) :
          FinLib.Vec(Bool, nu)},
    +any_hd: Bool) ->
    {slot_inh_targets_nonempty(nu, last, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), dr_ow, s,
       slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec), any_hd) ==
     slot_inh_targets_nonempty(nu, last, hd_d,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, Lifetime.slot_step(last, loop, s)),
       dr_ow, Lifetime.slot_step(last, loop, s),
       slot_obs_heads_zip(nu, p, nu, hd_d, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s), par_vec), any_hd) :
     FinLib.Vec(Bool, nu)}:
  match any_hd:
    case False{}: {==}
    case True{}:
      targets_over_eq(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, href, eh, nu, FinLib.indices(nu))

def target_edge_of_final(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +hheads: {holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, nu, FinLib.indices(nu)) == True{} : Bool},
    +href: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool}) ->
    {target_edge_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s) == True{} : Bool}:
  +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, loop, s)
  +lv1: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s)
  +lv2: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), 1n+last, live, s2)
  +hm1: FinLib.Vec(Bool, nu) = slot_obs_heads_zip(nu, p, nu, hd_d, lv1, par_vec)
  +hm2: FinLib.Vec(Bool, nu) = slot_obs_heads_zip(nu, p, nu, hd_d, lv2, par_vec)
  target_edge_ok_branch_intro(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s,
    edge_both_live_vec(nu, last, loop, live, s, p),
    hlv =>
      +hh_e: {heads_edge_ok(nu, last, loop, live, hd_d, par_vec, p, s) == True{} : Bool} =
        heads_edges_at(nu, last, loop, live, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last),
          holds_final_heads_at(nu, last, loop, live, hd_d, par_vec, nu, FinLib.indices(nu),
            hheads, p, Span.vec_mem_indices(nu, p)), s, Span.vec_mem_indices(1n+last, s))
      +eh: {hm1 == hm2 : FinLib.Vec(Bool, nu)} =
        vec_bool_eq_sound(nu, hm1, hm2,
          heads_edge_ok_sound(nu, last, loop, live, hd_d, par_vec, p, s, hh_e, hlv))
      vec_bool_eq_complete(nu,
        slot_inh_targets(nu, last, hd_d, lv1, dr_ow, s, hm1),
        slot_inh_targets(nu, last, hd_d, lv2, dr_ow, s2, hm2),
        %eh : {slot_inh_targets(nu, last, hd_d, lv1, dr_ow, s, hm1) ==
               slot_inh_targets(nu, last, hd_d, lv2, dr_ow, s2, _) : FinLib.Vec(Bool, nu)}
        targets_nonempty_eq(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, href, eh,
          FinLib.vec_any_true(nu, hm1))))

def target_edges_of_final(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +p: FinLib.At(nu),
    +hh: {holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, nu, FinLib.indices(nu)) == True{} : Bool},
    +hr: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) ->
    {target_edges_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, m, ss) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Logic.and_join(target_edge_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s),
            target_edges_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, k, tl),
            target_edge_of_final(nu, last, loop, live, dr_ow, hd_d, par_vec, p, s, hh, hr),
            target_edges_of_final(nu, last, loop, live, dr_ow, hd_d, par_vec, p, hh, hr, k, tl))

def target_over_of_final(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +hd_d: FinLib.Vec(Bool, nu), +par_vec: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu),
    +hh: {holds_final_heads_over(nu, last, loop, live, hd_d, par_vec, nu, FinLib.indices(nu)) == True{} : Bool},
    +hr: {holds_final_ref_over(nu, last, loop, live, dr_ow, hd_d, nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    {holds_final_target_over(nu, last, loop, live, dr_ow, hd_d, par_vec, m, ps) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Logic.and_join(target_edges_ok(nu, last, loop, live, dr_ow, hd_d, par_vec, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_target_over(nu, last, loop, live, dr_ow, hd_d, par_vec, k, tl),
            target_edges_of_final(nu, last, loop, live, dr_ow, hd_d, par_vec, p, hh, hr, 1n+last, FinLib.indices(1n+last)),
            target_over_of_final(nu, last, loop, live, dr_ow, hd_d, par_vec, hh, hr, k, tl))

def final_implies_target_par_ow(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +mp: Maybe<&2, FinLib.At(nc)>, +ow_res: Refs.OwnerResult<nc>,
    +hh: {holds_final_heads_par(nc, nu, last, tr, d, mp) == True{} : Bool},
    +hr: {holds_final_ref_ow(nc, nu, last, tr, d, ow_res) == True{} : Bool}) ->
    {holds_final_target_par_ow(nc, nu, last, tr, d, mp, ow_res) == True{} : Bool}:
  match mp ow_res:
    case None{} _: {==}
    case Some{_} Refs.NoOwner{}: {==}
    case Some{_} Refs.FoundOwner{ow, _, _}:
      +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
      +hd_d: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d)
      +dr_ow: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last) =
        extract_deref_decl(nc, nu, 1n+last, Trace.trace_deref(nc, nu, last, tr), ow)
      target_over_of_final(nu, last, Trace.trace_loop(nc, nu, last, tr),
        Trace.trace_live(nc, nu, last, tr), dr_ow, hd_d, Trace.ids_parent(nc, nu, ids),
        hh, hr, nu, FinLib.indices(nu))

# Law 3: head-and-reference finality implies set-image target stability.
# [proof->req~behavioral-modifiers~1]
def final_implies_final_target(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +hf: {holds_final(nc, nu, last, core, tr, d) == True{} : Bool}) ->
    {holds_final_target(nc, nu, last, core, tr, d) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  final_implies_target_par_ow(nc, nu, last, tr, d,
    MCS.parent_of(nc, fam, d), Refs.lookup_owner(nc, fam, d),
    Logic.and_left(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d), hf),
    Logic.and_right(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d), hf))

# ---------------------------------------------------------------------------
# 10. Law 4: modifier_expand_agrees (source expansion & NormLower.lower agree)
# ---------------------------------------------------------------------------

def get_vec_repeat(-A: Data, +m: Nat, +x: A, +i: FinLib.At(m)) ->
    {FinLib.get(A, m, Formula.vec_repeat(A, m, x), i) == x : A}:
  match m:
    case 0n: Empty.absurd({FinLib.get(A, 0n, Formula.vec_repeat(A, 0n, x), i) == x : A}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_repeat(A, mp, x, j)

def get_dom_eq_sig(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m), +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, Formula.dom_eq_sig(nu, m, xs, ys), i) ==
     Formula.vec_bool_eq(nu, FinLib.get(FinLib.Vec(Bool, nu), m, xs, i), FinLib.get(FinLib.Vec(Bool, nu), m, ys, i)) : Bool}:
  match m:
    case 0n:
      Empty.absurd({FinLib.get(Bool, 0n, Formula.dom_eq_sig(nu, 0n, xs, ys), i) ==
        Formula.vec_bool_eq(nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, xs, i), FinLib.get(FinLib.Vec(Bool, nu), 0n, ys, i)) : Bool}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_dom_eq_sig(nu, mp, tx, ty, j)

def imp_and_curry(+a: Bool, +b: Bool, +c: Bool) ->
    {Logic.imp_bool(Bool.and(a, b), c) == Logic.imp_bool(a, Logic.imp_bool(b, c)) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def imp_and_merge(+p: Bool, +a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(Logic.imp_bool(p, Bool.and(a, b)), Logic.imp_bool(p, c)) ==
     Logic.imp_bool(p, Bool.and(a, Bool.and(b, c))) : Bool}:
  match p a:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def stable_adjacent_unroll(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +f: Nat, +t: Nat) ->
    {stable_adjacent_within(nu, last, loop, P, obs, 1n+f, t) ==
     Logic.imp_bool(Lifetime.sig_at(last, loop, P, t),
       Bool.and(Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+t), obs_eq(nu, last, loop, obs, 1n+t, t)),
         stable_adjacent_within(nu, last, loop, P, obs, f, 1n+t))) : Bool}:
  match f:
    case 0n:
      +pt: Bool = Lifetime.sig_at(last, loop, P, t)
      +p1: Bool = Lifetime.sig_at(last, loop, P, 1n+t)
      +e1: {Nat.add(t, 1n) == 1n+t : Nat} =
        %NatLib.add_zero_r(t) : {Nat.add(t, 1n) == 1n+_ : Nat}
        NatLib.add_succ_r(t, 0n)
      %e1 : {Logic.imp_bool(Bool.and(pt, p1), obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))) ==
             Logic.imp_bool(pt, Bool.and(Logic.imp_bool(p1, obs_eq(nu, last, loop, obs, _, t)), True{})) : Bool}
      %NatLib.add_zero_r(t) :
        {Logic.imp_bool(Bool.and(pt, p1), obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))) ==
         Logic.imp_bool(pt, Bool.and(Logic.imp_bool(p1, obs_eq(nu, last, loop, obs, Nat.add(t, 1n), _)), True{})) : Bool}
      %Equal.sym(Bool,
         Bool.and(Logic.imp_bool(p1, obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))), True{}),
         Logic.imp_bool(p1, obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))),
         Lifetime.bool_and_true_r(Logic.imp_bool(p1, obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))))) :
        {Logic.imp_bool(Bool.and(pt, p1), obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n))) ==
         Logic.imp_bool(pt, _) : Bool}
      imp_and_curry(pt, p1, obs_eq(nu, last, loop, obs, Nat.add(t, 1n), Nat.add(t, 0n)))
    case 1n+fp:
      +pt: Bool = Lifetime.sig_at(last, loop, P, t)
      +st0: Bool = Logic.imp_bool(Lifetime.sig_at(last, loop, P, 1n+t), obs_eq(nu, last, loop, obs, 1n+t, t))
      +tail_o: Bool = stable_adjacent_within(nu, last, loop, P, obs, fp, 1n+t)
      +le: Bool = Logic.imp_bool(Lifetime.through_within(last, loop, P, 1n+fp, 1n+t),
        obs_eq(nu, last, loop, obs, Nat.add(1n+t, 1n+fp), Nat.add(1n+t, fp)))
      %Equal.sym(Bool, stable_adjacent_within(nu, last, loop, P, obs, 1n+fp, t),
         Logic.imp_bool(pt, Bool.and(st0, tail_o)), stable_adjacent_unroll(nu, last, loop, P, obs, fp, t)) :
        {Bool.and(_, Logic.imp_bool(Bool.and(pt, Lifetime.through_within(last, loop, P, 1n+fp, 1n+t)),
           obs_eq(nu, last, loop, obs, Nat.add(t, 1n+(1n+fp)), Nat.add(t, 1n+fp)))) ==
         Logic.imp_bool(pt, Bool.and(st0, Bool.and(tail_o, le))) : Bool}
      %Equal.sym(Nat, Nat.add(t, 1n+(1n+fp)), Nat.add(1n+t, 1n+fp), NatLib.add_succ_r(t, 1n+fp)) :
        {Bool.and(Logic.imp_bool(pt, Bool.and(st0, tail_o)),
           Logic.imp_bool(Bool.and(pt, Lifetime.through_within(last, loop, P, 1n+fp, 1n+t)),
             obs_eq(nu, last, loop, obs, _, Nat.add(t, 1n+fp)))) ==
         Logic.imp_bool(pt, Bool.and(st0, Bool.and(tail_o, le))) : Bool}
      %Equal.sym(Nat, Nat.add(t, 1n+fp), Nat.add(1n+t, fp), NatLib.add_succ_r(t, fp)) :
        {Bool.and(Logic.imp_bool(pt, Bool.and(st0, tail_o)),
           Logic.imp_bool(Bool.and(pt, Lifetime.through_within(last, loop, P, 1n+fp, 1n+t)),
             obs_eq(nu, last, loop, obs, Nat.add(1n+t, 1n+fp), _))) ==
         Logic.imp_bool(pt, Bool.and(st0, Bool.and(tail_o, le))) : Bool}
      %Equal.sym(Bool,
         Logic.imp_bool(Bool.and(pt, Lifetime.through_within(last, loop, P, 1n+fp, 1n+t)),
           obs_eq(nu, last, loop, obs, Nat.add(1n+t, 1n+fp), Nat.add(1n+t, fp))),
         Logic.imp_bool(pt, le),
         imp_and_curry(pt, Lifetime.through_within(last, loop, P, 1n+fp, 1n+t),
           obs_eq(nu, last, loop, obs, Nat.add(1n+t, 1n+fp), Nat.add(1n+t, fp)))) :
        {Bool.and(Logic.imp_bool(pt, Bool.and(st0, tail_o)), _) ==
         Logic.imp_bool(pt, Bool.and(st0, Bool.and(tail_o, le))) : Bool}
      imp_and_merge(pt, st0, tail_o, le)

def expand_stable_step_at(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +dom_id: Nat, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id), t) ==
     Logic.imp_bool(
       Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)), 1n+t),
       obs_eq(nu, last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id), 1n+t, t)) : Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
  +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) =
    Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
  +dm_t: FinLib.Vec(Bool, nu) = obs_at(nu, last, lp, obs, t)
  +es: Environment.ListEnv<nu> = Environment.push_list_env(nu, env, dm_t)
  +af: Formula.SourceFormula = Formula.FAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DInTable{dom_id}}}
  +s2: FinLib.At(1n+last) = Lifetime.slot_at(last, lp, 1n+t)
  %Equal.sym(Bool, Formula.eval_at(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id), t),
     Formula.eval_at(n, nu, last, ctx, True{}, es, Formula.FNext{af}, t),
     Partial.let_set_capture(n, nu, last, ctx, Formula.DInTable{dom_id}, Formula.FNext{af}, True{}, env, t)) :
    {_ == Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  %Equal.sym(Bool, Formula.eval_at(n, nu, last, ctx, True{}, es, Formula.FNext{af}, t),
     Logic.imp_bool(Lifetime.sig_at(last, lp,
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, es)), 1n+t),
       Formula.eval_at(n, nu, last, ctx, True{}, es, af, 1n+t)),
     Partial.eval_next_at(n, nu, last, ctx, True{}, es, af, t)) :
    {_ == Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  %Equal.sym(FinLib.At(nu), Environment.list_env_this(nu, es), Environment.list_env_this(nu, env),
     Partial.push_list_env_this(nu, env, dm_t)) :
    {Logic.imp_bool(Lifetime.sig_at(last, lp, Environment.parent_present_sig(n, nu, last, tr, _), 1n+t),
       Formula.eval_at(n, nu, last, ctx, True{}, es, af, 1n+t)) ==
     Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  %Equal.sym(Bool,
     FinLib.get(Bool, 1n+last, Formula.dom_eq_sig(nu, 1n+last,
       Formula.vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, es, 0n)), obs), s2),
     Formula.vec_bool_eq(nu,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
         Formula.vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, es, 0n)), s2),
       obs_at(nu, last, lp, obs, 1n+t)),
     get_dom_eq_sig(nu, 1n+last,
       Formula.vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, es, 0n)), obs, s2)) :
    {Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), _) ==
     Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  %Equal.sym(FinLib.Vec(Bool, nu),
     FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
       Formula.vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, es, 0n)), s2),
     Environment.lookup_list_env(nu, es, 0n),
     get_vec_repeat(FinLib.Vec(Bool, nu), 1n+last, Environment.lookup_list_env(nu, es, 0n), s2)) :
    {Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t),
       Formula.vec_bool_eq(nu, _, obs_at(nu, last, lp, obs, 1n+t))) ==
     Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  %Equal.sym(FinLib.Vec(Bool, nu), Environment.lookup_list_env(nu, es, 0n), dm_t,
     Partial.lookup_push_list_zero(nu, env, dm_t)) :
    {Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t),
       Formula.vec_bool_eq(nu, _, obs_at(nu, last, lp, obs, 1n+t))) ==
     Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t)) : Bool}
  Equal.cong(Bool, Bool, b => Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), b),
    Formula.vec_bool_eq(nu, dm_t, obs_at(nu, last, lp, obs, 1n+t)),
    obs_eq(nu, last, lp, obs, 1n+t, t),
    vec_bool_eq_sym(nu, dm_t, obs_at(nu, last, lp, obs, 1n+t)))

def expand_always_within_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +dom_id: Nat, +fuel: Nat, +t: Nat) ->
    {Lifetime.life_always_within(last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id)), fuel, t) ==
     stable_adjacent_within(nu, last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id), 1n+fuel, t) : Bool}:
  match fuel:
    case 0n:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) = Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
      +st: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id))
      +st0: Bool = Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t))
      %Equal.sym(Bool, stable_adjacent_within(nu, last, lp, P, obs, 1n, t),
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, True{})),
         stable_adjacent_unroll(nu, last, lp, P, obs, 0n, t)) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Lifetime.sig_at(last, lp, st, t)) == _ : Bool}
      %Equal.sym(Bool, Lifetime.sig_at(last, lp, st, t), st0, expand_stable_step_at(n, nu, last, ctx, env, dom_id, t)) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), _) ==
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, True{})) : Bool}
      %Lifetime.bool_and_true_r(st0) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), _) ==
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, True{})) : Bool}
      {==}
    case 1n+f:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) = Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
      +st: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id))
      +st0: Bool = Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), obs_eq(nu, last, lp, obs, 1n+t, t))
      %Equal.sym(Bool, stable_adjacent_within(nu, last, lp, P, obs, 1n+(1n+f), t),
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, stable_adjacent_within(nu, last, lp, P, obs, 1n+f, 1n+t))),
         stable_adjacent_unroll(nu, last, lp, P, obs, 1n+f, t)) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t),
           Bool.and(Lifetime.sig_at(last, lp, st, t), Lifetime.life_always_within(last, lp, P, st, f, 1n+t))) == _ : Bool}
      %Equal.sym(Bool, Lifetime.sig_at(last, lp, st, t), st0, expand_stable_step_at(n, nu, last, ctx, env, dom_id, t)) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t),
           Bool.and(_, Lifetime.life_always_within(last, lp, P, st, f, 1n+t))) ==
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, stable_adjacent_within(nu, last, lp, P, obs, 1n+f, 1n+t))) : Bool}
      %expand_always_within_agrees(n, nu, last, ctx, env, dom_id, f, 1n+t) :
        {Logic.imp_bool(Lifetime.sig_at(last, lp, P, t),
           Bool.and(st0, Lifetime.life_always_within(last, lp, P, st, f, 1n+t))) ==
         Logic.imp_bool(Lifetime.sig_at(last, lp, P, t), Bool.and(st0, _)) : Bool}
      {==}

def vec1_map_life_always(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>, +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_life_always_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     Lifetime.life_always_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def expand_sig_from_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +dom_id: Nat, +m: Nat, +t: Nat) ->
    {Lifetime.life_always_sig_from(last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id)), m, t) ==
     stable_adjacent_sig_from(nu, last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id), m, t) : FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) = Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
      +st: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id))
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, mp),
        Lifetime.life_always(last, lp, P, st, t), stable_adjacent_bool(nu, last, lp, P, obs, t),
        Lifetime.life_always_sig_from(last, lp, P, st, mp, 1n+t),
        stable_adjacent_sig_from(nu, last, lp, P, obs, mp, 1n+t),
        expand_always_within_agrees(n, nu, last, ctx, env, dom_id, last, t),
        expand_sig_from_agrees(n, nu, last, ctx, env, dom_id, mp, 1n+t))

# Law 4: expand_stable_formula agrees identically with stable_adjacent_sig (and NormLower.lower).
# [proof->req~behavioral-modifiers~1]
def modifier_expand_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +dom_id: Nat) ->
    Logic.And(
      {Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id)) ==
       stable_adjacent_sig(nu, last,
         Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)),
         Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)) : Lifetime.Sig(last)},
      {Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(expand_stable_formula(dom_id))) ==
       stable_adjacent_sig(nu, last,
         Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)),
         Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)) : Lifetime.Sig(last)}):
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
  +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) = Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
  +heval: {Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id)) ==
           stable_adjacent_sig(nu, last, lp, P, obs) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id)),
      Lifetime.life_always_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id))),
      stable_adjacent_sig(nu, last, lp, P, obs),
      vec1_map_life_always(n, nu, last, tr, env,
        Formula.eval_sig_vec(n, nu, last, ctx, expand_stable_step(dom_id), True{}, 1n, FinLib.Cell{env, FinLib.VNil{}})),
      expand_sig_from_agrees(n, nu, last, ctx, env, dom_id, 1n+last, 0n))
  (heval, Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(expand_stable_formula(dom_id))),
    Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id)),
    stable_adjacent_sig(nu, last, lp, P, obs),
    NormLower.lower_agrees(n, nu, last, ctx, env, expand_stable_formula(dom_id)), heval))

# Pointwise time-t corollary of Law 4 (agrees with both stable_adjacent_bool and stable_bool).
# [proof->req~behavioral-modifiers~1]
def modifier_expand_agrees_at(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>, +dom_id: Nat, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id), t) ==
     stable_adjacent_bool(nu, last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id), t) : Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
  +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) = Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)
  +st: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_step(dom_id))
  %Equal.sym(Lifetime.Sig(last),
     Formula.eval_sig(n, nu, last, ctx, True{}, env, expand_stable_formula(dom_id)),
     Lifetime.life_always_sig(last, lp, P, st),
     vec1_map_life_always(n, nu, last, tr, env,
       Formula.eval_sig_vec(n, nu, last, ctx, expand_stable_step(dom_id), True{}, 1n, FinLib.Cell{env, FinLib.VNil{}}))) :
    {Lifetime.sig_at(last, lp, _, t) == stable_adjacent_bool(nu, last, lp, P, obs, t) : Bool}
  %Equal.sym(Bool, Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, P, st), t),
     Lifetime.life_always(last, lp, P, st, t), Lifetime.sig_at_life_always_sig(last, lp, P, st, t)) :
    {_ == stable_adjacent_bool(nu, last, lp, P, obs, t) : Bool}
  expand_always_within_agrees(n, nu, last, ctx, env, dom_id, last, t)
