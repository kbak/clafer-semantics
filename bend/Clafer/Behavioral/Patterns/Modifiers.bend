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

def slot_live_at(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +s: FinLib.At(1n+last), +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s), x)

def edge_both_live(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +s: FinLib.At(1n+last), +x: FinLib.At(nu)) -> Bool:
  Bool.and(slot_live_at(nc, nu, last, tr, s, x),
    slot_live_at(nc, nu, last, tr, Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s), x))

def inh_deref_mask_from(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +ow_res: Refs.OwnerResult<nc>) -> FinLib.Vec(Bool, nu):
  match ow_res:
    case Refs.NoOwner{}: Groups.vec_false(nu)
    case Refs.FoundOwner{ow, _, _}:
      Groups.select_row(nu,
        Bool.and(FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h),
          Groups.in_head(nc, nu, Refs.obs_rel(nc, nu, cfg), d, h)),
        Semantics.vec_and(nu,
          Groups.deref_row(nc, nu, Refs.obs_rel(nc, nu, cfg), ow, h),
          Refs.obs_live(nc, nu, cfg)))

# [impl->req~behavioral-modifiers~1]
def inh_deref_mask(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  inh_deref_mask_from(nc, nu, cfg, d, h, Refs.lookup_owner(nc, fam, d))

def inh_targets_over(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc),
    +hmask: FinLib.Vec(Bool, nu), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          Groups.vec_or(nu,
            Groups.select_row(nu, FinLib.get(Bool, nu, hmask, h),
              inh_deref_mask(nc, nu, fam, cfg, d, h)),
            inh_targets_over(nc, nu, fam, cfg, d, hmask, k, tl))

# [impl->req~behavioral-modifiers~1]
def inh_targets_mask(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  inh_targets_over(nc, nu, fam, cfg, d, Refs.obs_heads(nc, nu, cfg, d, p), nu, FinLib.indices(nu))

def is_parent_decl_head_opt(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +mp: Maybe<&2, FinLib.At(nc)>, +p: FinLib.At(nu)) -> Bool:
  match mp:
    case None{}: False{}
    case Some{c}:
      FinLib.get(Bool, nu,
        FinLib.get(FinLib.Vec(Bool, nu), nc,
          Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), c), p)

def holds_initial_at_time(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +t: Nat, +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          +s: FinLib.At(1n+last) = Trace.slot_at(last, Trace.trace_loop(nc, nu, last, tr), t)
          Bool.and(
            Logic.imp_bool(
              Bool.and(
                is_parent_decl_head_opt(nc, nu, last, tr, MCS.parent_of(nc, MCS.core_family(nc, core), d), p),
                Trace.starts_at(nc, nu, last, tr, t, p)),
              FinLib.vec_any_true(nu, Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p))),
            holds_initial_at_time(nc, nu, last, core, tr, d, t, k, tl))

def holds_initial_from(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +steps: Nat, +t: Nat) -> Bool:
  match steps:
    case 0n: True{}
    case 1n+k:
      Bool.and(
        holds_initial_at_time(nc, nu, last, core, tr, d, t, nu, FinLib.indices(nu)),
        holds_initial_from(nc, nu, last, core, tr, d, k, 1n+t))

# [impl->req~behavioral-modifiers~1]
def holds_initial(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_initial_from(nc, nu, last, core, tr, d, 2n+last, 0n)

def heads_edge_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
  Logic.imp_bool(edge_both_live(nc, nu, last, tr, s, p),
    Formula.vec_bool_eq(nu,
      Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
      Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p)))

def heads_edges_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(heads_edge_ok(nc, nu, last, core, tr, d, p, s),
            heads_edges_ok(nc, nu, last, core, tr, d, p, k, tl))

def holds_final_heads_over(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(heads_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_heads_over(nc, nu, last, core, tr, d, k, tl))

# [impl->req~behavioral-modifiers~1]
def holds_final_heads(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_final_heads_over(nc, nu, last, core, tr, d, nu, FinLib.indices(nu))

def ref_edge_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  Logic.imp_bool(edge_both_live(nc, nu, last, tr, s, h),
    Formula.vec_bool_eq(nu,
      inh_deref_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, h),
      inh_deref_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, h)))

def ref_edges_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(ref_edge_ok(nc, nu, last, core, tr, d, h, s),
            ref_edges_ok(nc, nu, last, core, tr, d, h, k, tl))

def holds_final_ref_over(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          +is_hd: Bool = FinLib.get(Bool, nu,
            FinLib.get(FinLib.Vec(Bool, nu), nc,
              Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), h)
          Bool.and(
            Logic.imp_bool(is_hd,
              ref_edges_ok(nc, nu, last, core, tr, d, h, 1n+last, FinLib.indices(1n+last))),
            holds_final_ref_over(nc, nu, last, core, tr, d, k, tl))

# [impl->req~behavioral-modifiers~1]
def holds_final_ref(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_final_ref_over(nc, nu, last, core, tr, d, nu, FinLib.indices(nu))

def target_edge_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +s: FinLib.At(1n+last)) -> Bool:
  +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  Logic.imp_bool(edge_both_live(nc, nu, last, tr, s, p),
    Formula.vec_bool_eq(nu,
      inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
      inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p)))

def target_edges_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(target_edge_ok(nc, nu, last, core, tr, d, p, s),
            target_edges_ok(nc, nu, last, core, tr, d, p, k, tl))

def holds_final_target_over(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(target_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_target_over(nc, nu, last, core, tr, d, k, tl))

# [impl->req~behavioral-modifiers~1]
def holds_final_target(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  holds_final_target_over(nc, nu, last, core, tr, d, nu, FinLib.indices(nu))

# [impl->req~behavioral-modifiers~1]
def holds_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc)) -> Bool:
  Bool.and(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d))

# [impl->req~behavioral-modifiers~1]
def modifiers_hold_set(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +ms: ModSet) -> Bool:
  Bool.and(Logic.imp_bool(mod_initial(ms), holds_initial(nc, nu, last, core, tr, d)),
    Bool.and(Logic.imp_bool(mod_final(ms), holds_final(nc, nu, last, core, tr, d)),
      Bool.and(Logic.imp_bool(mod_final_ref(ms), holds_final_ref(nc, nu, last, core, tr, d)),
        Logic.imp_bool(mod_final_target(ms), holds_final_target(nc, nu, last, core, tr, d)))))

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

def get_vec_false(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, Groups.vec_false(n), i) == False{} : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, Groups.vec_false(0n), i) == False{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_false(p, j)

def get_sem_vec_and(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n), +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, Semantics.vec_and(n, a, b), i) ==
     Bool.and(FinLib.get(Bool, n, a, i), FinLib.get(Bool, n, b, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd({FinLib.get(Bool, 0n, Semantics.vec_and(0n, a, b), i) ==
        Bool.and(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool}, i)
    case 1n+p:
      match a b:
        case FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_sem_vec_and(p, ta, tb, j)

def get_select_row_true(+n: Nat, +c: Bool, +row: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    +h: {FinLib.get(Bool, n, Groups.select_row(n, c, row), i) == True{} : Bool}) ->
    {FinLib.get(Bool, n, row, i) == True{} : Bool}:
  match c:
    case True{}: h
    case False{}:
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, FinLib.get(Bool, n, Groups.vec_false(n), i), True{},
          Equal.sym(Bool, FinLib.get(Bool, n, Groups.vec_false(n), i), False{}, get_vec_false(n, i)), h),
        {FinLib.get(Bool, n, row, i) == True{} : Bool})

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

def heads_edges_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {heads_edges_ok(nc, nu, last, core, tr, d, p, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hm: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {heads_edge_ok(nc, nu, last, core, tr, d, p, s) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hm, {heads_edge_ok(nc, nu, last, core, tr, d, p, s) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {heads_edge_ok(nc, nu, last, core, tr, d, p, s) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(1n+last), s, hd, FinLib.fin_eq_sound(1n+last, s, hd, heq)) :
                {heads_edge_ok(nc, nu, last, core, tr, d, p, _) == True{} : Bool}
              Logic.and_left(heads_edge_ok(nc, nu, last, core, tr, d, p, hd),
                heads_edges_ok(nc, nu, last, core, tr, d, p, k, tl), h),
            hr =>
              heads_edges_at(nc, nu, last, core, tr, d, p, k, tl,
                Logic.and_right(heads_edge_ok(nc, nu, last, core, tr, d, p, hd),
                  heads_edges_ok(nc, nu, last, core, tr, d, p, k, tl), h), s, hr))

def holds_final_heads_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    +h: {holds_final_heads_over(nc, nu, last, core, tr, d, m, ps) == True{} : Bool},
    +p: FinLib.At(nu), +hm: {Span.vec_mem_fin(nu, m, p, ps) == True{} : Bool}) ->
    {heads_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hm,
        {heads_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool})
    case 1n+k:
      match ps:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, p, hd), Span.vec_mem_fin(nu, k, p, tl),
            {heads_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(nu), p, hd, FinLib.fin_eq_sound(nu, p, hd, heq)) :
                {heads_edges_ok(nc, nu, last, core, tr, d, _, 1n+last, FinLib.indices(1n+last)) == True{} : Bool}
              Logic.and_left(heads_edges_ok(nc, nu, last, core, tr, d, hd, 1n+last, FinLib.indices(1n+last)),
                holds_final_heads_over(nc, nu, last, core, tr, d, k, tl), h),
            hr =>
              holds_final_heads_at(nc, nu, last, core, tr, d, k, tl,
                Logic.and_right(heads_edges_ok(nc, nu, last, core, tr, d, hd, 1n+last, FinLib.indices(1n+last)),
                  holds_final_heads_over(nc, nu, last, core, tr, d, k, tl), h), p, hr))

def ref_edges_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +x: FinLib.At(nu), +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {ref_edges_ok(nc, nu, last, core, tr, d, x, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hm: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {ref_edge_ok(nc, nu, last, core, tr, d, x, s) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hm, {ref_edge_ok(nc, nu, last, core, tr, d, x, s) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {ref_edge_ok(nc, nu, last, core, tr, d, x, s) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(1n+last), s, hd, FinLib.fin_eq_sound(1n+last, s, hd, heq)) :
                {ref_edge_ok(nc, nu, last, core, tr, d, x, _) == True{} : Bool}
              Logic.and_left(ref_edge_ok(nc, nu, last, core, tr, d, x, hd),
                ref_edges_ok(nc, nu, last, core, tr, d, x, k, tl), h),
            hr =>
              ref_edges_at(nc, nu, last, core, tr, d, x, k, tl,
                Logic.and_right(ref_edge_ok(nc, nu, last, core, tr, d, x, hd),
                  ref_edges_ok(nc, nu, last, core, tr, d, x, k, tl), h), s, hr))

def holds_final_ref_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m),
    +h: {holds_final_ref_over(nc, nu, last, core, tr, d, m, hs) == True{} : Bool},
    +x: FinLib.At(nu), +hm: {Span.vec_mem_fin(nu, m, x, hs) == True{} : Bool}) ->
    {Logic.imp_bool(
       FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
         Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x),
       ref_edges_ok(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last))) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hm,
        {Logic.imp_bool(
           FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
             Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x),
           ref_edges_ok(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last))) == True{} : Bool})
    case 1n+k:
      match hs:
        case FinLib.Cell{hd, tl}:
          +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
          +b_hd: Bool = Logic.imp_bool(
            FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), hd),
            ref_edges_ok(nc, nu, last, core, tr, d, hd, 1n+last, FinLib.indices(1n+last)))
          Span.or_split_use(FinLib.fin_eq(nu, x, hd), Span.vec_mem_fin(nu, k, x, tl),
            {Logic.imp_bool(
               FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), x),
               ref_edges_ok(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last))) == True{} : Bool}, hm,
            heq =>
              %Equal.sym(FinLib.At(nu), x, hd, FinLib.fin_eq_sound(nu, x, hd, heq)) :
                {Logic.imp_bool(
                   FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), _),
                   ref_edges_ok(nc, nu, last, core, tr, d, _, 1n+last, FinLib.indices(1n+last))) == True{} : Bool}
              Logic.and_left(b_hd, holds_final_ref_over(nc, nu, last, core, tr, d, k, tl), h),
            hr =>
              holds_final_ref_at(nc, nu, last, core, tr, d, k, tl,
                Logic.and_right(b_hd, holds_final_ref_over(nc, nu, last, core, tr, d, k, tl), h), x, hr))

def obs_head_props(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +s: FinLib.At(1n+last), +d: FinLib.At(nc), +p: FinLib.At(nu), +x: FinLib.At(nu),
    +hmem: {FinLib.get(Bool, nu, Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p), x) ==
            True{} : Bool}) ->
    Logic.And(
      {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
         Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
      {slot_live_at(nc, nu, last, tr, s, x) == True{} : Bool}):
  +cfg: Refs.ObsConfig<nc, nu> = Refs.obs_of_slot(nc, nu, last, core, tr, s)
  +rel: Groups.RelConfig<nc, nu> = Refs.obs_rel(nc, nu, cfg)
  +lv: FinLib.Vec(Bool, nu) = Refs.obs_live(nc, nu, cfg)
  +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
  +h1: {FinLib.get(Bool, nu, Semantics.vec_and(nu, Groups.contains_row(nc, nu, rel, d, p),
          Semantics.vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv)), x) == True{} : Bool} =
    get_select_row_true(nu, FinLib.get(Bool, nu, lv, p),
      Semantics.vec_and(nu, Groups.contains_row(nc, nu, rel, d, p),
        Semantics.vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv)), x, hmem)
  +h2: {Bool.and(FinLib.get(Bool, nu, Groups.contains_row(nc, nu, rel, d, p), x),
          FinLib.get(Bool, nu, Semantics.vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv), x)) == True{} : Bool} =
    %get_sem_vec_and(nu, Groups.contains_row(nc, nu, rel, d, p),
       Semantics.vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv), x) : {_ == True{} : Bool}
    h1
  +h3: {Bool.and(FinLib.get(Bool, nu, Groups.head_mask(nc, nu, rel, d), x), FinLib.get(Bool, nu, lv, x)) == True{} : Bool} =
    %get_sem_vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv, x) : {_ == True{} : Bool}
    Logic.and_right(FinLib.get(Bool, nu, Groups.contains_row(nc, nu, rel, d, p), x),
      FinLib.get(Bool, nu, Semantics.vec_and(nu, Groups.head_mask(nc, nu, rel, d), lv), x), h2)
  +hhd: {FinLib.get(Bool, nu, Groups.head_mask(nc, nu, rel, d), x) == True{} : Bool} =
    Logic.and_left(FinLib.get(Bool, nu, Groups.head_mask(nc, nu, rel, d), x), FinLib.get(Bool, nu, lv, x), h3)
  +hlv: {FinLib.get(Bool, nu, lv, x) == True{} : Bool} =
    Logic.and_right(FinLib.get(Bool, nu, Groups.head_mask(nc, nu, rel, d), x), FinLib.get(Bool, nu, lv, x), h3)
  +hih: {Bool.and(FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), x),
           FinLib.get(Bool, nu, lv, x)) == True{} : Bool} =
    %get_sem_vec_and(nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), lv, x) : {_ == True{} : Bool}
    %Trace.get_intersect_heads(nc, nu, Trace.ids_head(nc, nu, ids), lv, d) : {FinLib.get(Bool, nu, _, x) == True{} : Bool}
    hhd
  (Logic.and_left(FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), d), x),
     FinLib.get(Bool, nu, lv, x), hih), hlv)

def and_fst(-A: Data, -B: Data, p: Logic.And(A, B)) -> A:
  match p:
    case (a, _): a

def select_deref_eq_step(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +s: FinLib.At(1n+last), +x: FinLib.At(nu),
    +href: {holds_final_ref(nc, nu, last, core, tr, d) == True{} : Bool},
    +eh: {Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p) ==
          Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr,
            Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)), d, p) : FinLib.Vec(Bool, nu)},
    +b: Bool,
    +hb: {FinLib.get(Bool, nu, Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p), x) == b : Bool}) ->
    {Groups.select_row(nu, b,
       inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s), d, x)) ==
     Groups.select_row(nu, b,
       inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr,
         Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)), d, x)) : FinLib.Vec(Bool, nu)}:
  match b:
    case False{}: {==}
    case True{}:
      +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
      +pr1: Logic.And(
              {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                 Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
              {slot_live_at(nc, nu, last, tr, s, x) == True{} : Bool}) =
        obs_head_props(nc, nu, last, core, tr, s, d, p, x, hb)
      +hb2: {FinLib.get(Bool, nu, Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p), x) == True{} : Bool} =
        %eh : {FinLib.get(Bool, nu, _, x) == True{} : Bool}
        hb
      +pr2: Logic.And(
              {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                 Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
              {slot_live_at(nc, nu, last, tr, s2, x) == True{} : Bool}) =
        obs_head_props(nc, nu, last, core, tr, s2, d, p, x, hb2)
      +hids: {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool} =
        and_fst({FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                   Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
          {slot_live_at(nc, nu, last, tr, s, x) == True{} : Bool}, pr1)
      +hlv1: {slot_live_at(nc, nu, last, tr, s, x) == True{} : Bool} =
        Partial.and_snd({FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                   Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
          {slot_live_at(nc, nu, last, tr, s, x) == True{} : Bool}, pr1)
      +hlv2: {slot_live_at(nc, nu, last, tr, s2, x) == True{} : Bool} =
        Partial.and_snd({FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
                   Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x) == True{} : Bool},
          {slot_live_at(nc, nu, last, tr, s2, x) == True{} : Bool}, pr2)
      +href_x: {ref_edges_ok(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last)) == True{} : Bool} =
        Logic.imp_sound(
          FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
            Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, tr)), d), x),
          ref_edges_ok(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last)),
          holds_final_ref_at(nc, nu, last, core, tr, d, nu, FinLib.indices(nu), href, x, Span.vec_mem_indices(nu, x)),
          hids)
      vec_bool_eq_sound(nu,
        inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s), d, x),
        inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, x),
        Logic.imp_sound(edge_both_live(nc, nu, last, tr, s, x),
          Formula.vec_bool_eq(nu,
            inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s), d, x),
            inh_deref_mask(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, x)),
          ref_edges_at(nc, nu, last, core, tr, d, x, 1n+last, FinLib.indices(1n+last),
            href_x, s, Span.vec_mem_indices(1n+last, s)),
          Logic.and_join(slot_live_at(nc, nu, last, tr, s, x), slot_live_at(nc, nu, last, tr, s2, x), hlv1, hlv2)))

def targets_over_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +href: {holds_final_ref(nc, nu, last, core, tr, d) == True{} : Bool},
    +eh: {Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p) ==
          Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr,
            Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)), d, p) : FinLib.Vec(Bool, nu)},
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) ->
    {inh_targets_over(nc, nu, MCS.core_family(nc, core), Refs.obs_of_slot(nc, nu, last, core, tr, s), d,
       Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p), m, hs) ==
     inh_targets_over(nc, nu, MCS.core_family(nc, core),
       Refs.obs_of_slot(nc, nu, last, core, tr, Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)), d,
       Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p), m, hs) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match hs:
        case FinLib.Cell{x, tl}:
          +fam: MCS.Family<nc> = MCS.core_family(nc, core)
          +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
          +hm: FinLib.Vec(Bool, nu) = Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p)
          Groups.vec_or_congr(nu,
            Groups.select_row(nu, FinLib.get(Bool, nu, hm, x),
              inh_deref_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, x)),
            Groups.select_row(nu, FinLib.get(Bool, nu, hm, x),
              inh_deref_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, x)),
            inh_targets_over(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, hm, k, tl),
            inh_targets_over(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, hm, k, tl),
            select_deref_eq_step(nc, nu, last, core, tr, d, p, s, x, href, eh, FinLib.get(Bool, nu, hm, x), {==}),
            targets_over_eq(nc, nu, last, core, tr, d, p, s, href, eh, k, tl))

def target_edge_of_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +s: FinLib.At(1n+last),
    +hheads: {holds_final_heads(nc, nu, last, core, tr, d) == True{} : Bool},
    +href: {holds_final_ref(nc, nu, last, core, tr, d) == True{} : Bool}) ->
    {target_edge_ok(nc, nu, last, core, tr, d, p, s) == True{} : Bool}:
  +s2: FinLib.At(1n+last) = Lifetime.slot_step(last, Trace.trace_loop(nc, nu, last, tr), s)
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  Logic.imp_complete(edge_both_live(nc, nu, last, tr, s, p),
    Formula.vec_bool_eq(nu,
      inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
      inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p)),
    hlv =>
      +hh_e: {heads_edge_ok(nc, nu, last, core, tr, d, p, s) == True{} : Bool} =
        heads_edges_at(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last),
          holds_final_heads_at(nc, nu, last, core, tr, d, nu, FinLib.indices(nu),
            hheads, p, Span.vec_mem_indices(nu, p)), s, Span.vec_mem_indices(1n+last, s))
      +eh: {Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p) ==
            Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p) : FinLib.Vec(Bool, nu)} =
        vec_bool_eq_sound(nu,
          Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
          Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p),
          Logic.imp_sound(edge_both_live(nc, nu, last, tr, s, p),
            Formula.vec_bool_eq(nu,
              Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
              Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p)), hh_e, hlv))
      vec_bool_eq_complete(nu,
        inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p),
        inh_targets_mask(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, p),
        %eh : {inh_targets_over(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s), d,
                 Refs.obs_heads(nc, nu, Refs.obs_of_slot(nc, nu, last, core, tr, s), d, p), nu, FinLib.indices(nu)) ==
               inh_targets_over(nc, nu, fam, Refs.obs_of_slot(nc, nu, last, core, tr, s2), d, _, nu, FinLib.indices(nu)) :
               FinLib.Vec(Bool, nu)}
        targets_over_eq(nc, nu, last, core, tr, d, p, s, href, eh, nu, FinLib.indices(nu))))

def target_edges_of_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +p: FinLib.At(nu),
    +hh: {holds_final_heads(nc, nu, last, core, tr, d) == True{} : Bool},
    +hr: {holds_final_ref(nc, nu, last, core, tr, d) == True{} : Bool},
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) ->
    {target_edges_ok(nc, nu, last, core, tr, d, p, m, ss) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Logic.and_join(target_edge_ok(nc, nu, last, core, tr, d, p, s),
            target_edges_ok(nc, nu, last, core, tr, d, p, k, tl),
            target_edge_of_final(nc, nu, last, core, tr, d, p, s, hh, hr),
            target_edges_of_final(nc, nu, last, core, tr, d, p, hh, hr, k, tl))

def target_over_of_final(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +hh: {holds_final_heads(nc, nu, last, core, tr, d) == True{} : Bool},
    +hr: {holds_final_ref(nc, nu, last, core, tr, d) == True{} : Bool},
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    {holds_final_target_over(nc, nu, last, core, tr, d, m, ps) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Logic.and_join(target_edges_ok(nc, nu, last, core, tr, d, p, 1n+last, FinLib.indices(1n+last)),
            holds_final_target_over(nc, nu, last, core, tr, d, k, tl),
            target_edges_of_final(nc, nu, last, core, tr, d, p, hh, hr, 1n+last, FinLib.indices(1n+last)),
            target_over_of_final(nc, nu, last, core, tr, d, hh, hr, k, tl))

# Law 3: head-and-reference finality implies set-image target stability.
# [proof->req~behavioral-modifiers~1]
def final_implies_final_target(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +d: FinLib.At(nc),
    +hf: {holds_final(nc, nu, last, core, tr, d) == True{} : Bool}) ->
    {holds_final_target(nc, nu, last, core, tr, d) == True{} : Bool}:
  target_over_of_final(nc, nu, last, core, tr, d,
    Logic.and_left(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d), hf),
    Logic.and_right(holds_final_heads(nc, nu, last, core, tr, d), holds_final_ref(nc, nu, last, core, tr, d), hf),
    nu, FinLib.indices(nu))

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
