import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../Patterns/Modifiers.bend as Modifiers
import ./Classification.bend as Classification

# Finite-lasso initializer obligation semantics, obligation bundle conjunction,
# single-state static compatibility, and anchor-free temporal core lowering
# for both initializers and modifiers
# (Juodisius et al. §5 Definitions 3–5 / §6.1, T2/T7–T9, accepted #169–#172/#194).
# Canonical Lean references:
#   Clafer/Behavioral/{Initializers,InitializerStatic,InitializerLowering,
#                      ExplicitAnchors,ModifierLowering}.lean.

# ---------------------------------------------------------------------------
# 1. Pure-Data finite-lasso view and modifier core obligation types
# ---------------------------------------------------------------------------

# Purely tabular finite-lasso initializer view (matches Initializers.View + RHS table).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~behavioral-structural-compatibility~1]
type FinView<-nu: Nat, -last: Nat> is Data:
  FinView{
    +contexts: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +heads: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last),
    +instances: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +target: FinLib.Vec(FinLib.Vec(FinLib.At(nu), nu), 1n+last),
    +rhs_tbl: List<&2, FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last)>
  }

def view_contexts(-nu: Nat, -last: Nat, v: FinView<nu, last>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match v:
    case FinView{ctxs, _, _, _, _}: ctxs

def view_heads(-nu: Nat, -last: Nat, v: FinView<nu, last>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last):
  match v:
    case FinView{_, hds, _, _, _}: hds

def view_instances(-nu: Nat, -last: Nat, v: FinView<nu, last>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last):
  match v:
    case FinView{_, _, insts, _, _}: insts

def view_target(-nu: Nat, -last: Nat, v: FinView<nu, last>) ->
    FinLib.Vec(FinLib.Vec(FinLib.At(nu), nu), 1n+last):
  match v:
    case FinView{_, _, _, tgts, _}: tgts

def view_rhs_tbl(-nu: Nat, -last: Nat, v: FinView<nu, last>) ->
    List<&2, FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last)>:
  match v:
    case FinView{_, _, _, _, tbl}: tbl

# Lowered modifier obligation in ordinary anchor-free temporal core (ModifierLowering.CoreObligation).
# [impl->req~behavioral-modifiers~1]
# [impl->req~behavioral-past-formulas~1]
type CoreModOblig<-nc: Nat> is Data:
  CoreModOblig{
    +place: Modifiers.Placement<nc>,
    +body: Formula.CoreFormula
  }

def core_mod_place(-nc: Nat, o: CoreModOblig<nc>) -> Modifiers.Placement<nc>:
  match o:
    case CoreModOblig{pl, _}: pl

def core_mod_body(-nc: Nat, o: CoreModOblig<nc>) -> Formula.CoreFormula:
  match o:
    case CoreModOblig{_, bd}: bd

# ---------------------------------------------------------------------------
# 2. Target-image, declaration presence guard, and obligation/bundle checkers
# ---------------------------------------------------------------------------

def lookup_rhs(+nu: Nat, +last: Nat,
    +tbl: List<&2, FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last)>,
    +rhs_id: Nat) -> FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last):
  match tbl rhs_id:
    case Nil{} _: Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last, None{})
    case h <> _ 0n: h
    case _ <> t 1n+p: lookup_rhs(nu, last, t, p)

def rhs_at_slot(+nu: Nat, +last: Nat, +v: FinView<nu, last>,
    +rhs_id: Nat, +s: FinLib.At(1n+last)) -> Maybe<&2, FinLib.Vec(Bool, nu)>:
  FinLib.get(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last,
    lookup_rhs(nu, last, view_rhs_tbl(nu, last, v), rhs_id), s)

def targets_image_go(+nu: Nat, +k: Nat, +hm: FinLib.Vec(Bool, k),
    +tgts: FinLib.Vec(FinLib.At(nu), k)) -> FinLib.Vec(Bool, nu):
  match k:
    case 0n: Lifetime.vec_const(nu, False{})
    case 1n+kp:
      match hm tgts:
        case FinLib.Cell{True{}, th} FinLib.Cell{y, tt}:
          Lifetime.vec_or(nu, Environment.singleton_mask(nu, y),
            targets_image_go(nu, kp, th, tt))
        case FinLib.Cell{False{}, th} FinLib.Cell{_, tt}:
          targets_image_go(nu, kp, th, tt)

# Set image `v.target s '' heads_m` (bag repetition naturally merges to target set).
# [impl->req~behavioral-initializer-contract~1]
def targets_mask(+nu: Nat, +hm: FinLib.Vec(Bool, nu),
    +tgts: FinLib.Vec(FinLib.At(nu), nu)) -> FinLib.Vec(Bool, nu):
  targets_image_go(nu, nu, hm, tgts)

def guarded_nonempty(+nu: Nat, +nonempty: Bool,
    +targets_m: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match nonempty rhs:
    case False{} _: True{}
    case True{} None{}: False{}
    case True{} Some{s}: Formula.vec_bool_eq(nu, s, targets_m)

# Declaration-level presence guard (Candidate.Guarded): empty heads vacuously pass
# even when RHS is None{}; nonempty heads require Some{targets_m}.
# [impl->req~behavioral-structural-compatibility~1]
# [impl->req~behavioral-initializer-contract~1]
def guarded_mask(+nu: Nat, +heads_m: FinLib.Vec(Bool, nu),
    +targets_m: FinLib.Vec(Bool, nu), +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  guarded_nonempty(nu, FinLib.vec_any_true(nu, heads_m), targets_m, rhs)

# Per-instance singleton equation `rhs == Some{{y}}` (Candidate.SingleBirths).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def rhs_eq_singleton(+nu: Nat, +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +y: FinLib.At(nu)) -> Bool:
  match rhs:
    case None{}: False{}
    case Some{s}: Formula.vec_bool_eq(nu, s, Environment.singleton_mask(nu, y))

def check_aggregate_over(+nu: Nat, +k: Nat,
    +act_ctx: FinLib.Vec(Bool, k),
    +hds_s: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +tgt_s: FinLib.Vec(FinLib.At(nu), nu),
    +rhs_s: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+kp:
      match act_ctx hds_s:
        case FinLib.Cell{act, ta} FinLib.Cell{hm, th}:
          Bool.and(
            Logic.imp_bool(act,
              guarded_mask(nu, hm, targets_mask(nu, hm, tgt_s), rhs_s)),
            check_aggregate_over(nu, kp, ta, th, tgt_s, rhs_s))

def check_aggregate_slot(+nu: Nat, +last: Nat, +v: FinView<nu, last>,
    +s: FinLib.At(1n+last), +rhs_id: Nat) -> Bool:
  check_aggregate_over(nu, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, view_contexts(nu, last, v), s),
    FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, view_heads(nu, last, v), s),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n+last, view_target(nu, last, v), s),
    rhs_at_slot(nu, last, v, rhs_id, s))

def check_single_over(+nu: Nat, +k: Nat,
    +act_inst: FinLib.Vec(Bool, k),
    +tgt_s: FinLib.Vec(FinLib.At(nu), k),
    +rhs_s: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+kp:
      match act_inst tgt_s:
        case FinLib.Cell{act, ta} FinLib.Cell{y, ty}:
          Bool.and(
            Logic.imp_bool(act, rhs_eq_singleton(nu, rhs_s, y)),
            check_single_over(nu, kp, ta, ty, rhs_s))

def check_single_slot(+nu: Nat, +last: Nat, +v: FinView<nu, last>,
    +s: FinLib.At(1n+last), +rhs_id: Nat) -> Bool:
  check_single_over(nu, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, view_instances(nu, last, v), s),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n+last, view_target(nu, last, v), s),
    rhs_at_slot(nu, last, v, rhs_id, s))

# Birth edge mask for a slot-indexed presence vector over the lasso unfolding.
def mask_starts_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +masks: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), +t: Nat) -> FinLib.Vec(Bool, nu):
  match t:
    case 0n: FinLib.get(FinLib.Vec(Bool, nu), 1n+last, masks, FinLib.ZeroIndex{})
    case 1n+p:
      Lifetime.vec_and(nu,
        FinLib.get(FinLib.Vec(Bool, nu), 1n+last, masks, Trace.slot_at(last, loop, 1n+p)),
        Lifetime.vec_not(nu,
          FinLib.get(FinLib.Vec(Bool, nu), 1n+last, masks, Trace.slot_at(last, loop, p))))

def check_every_live_over(+nu: Nat, +last: Nat, +v: FinView<nu, last>, +rhs_id: Nat,
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+kp:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(check_aggregate_slot(nu, last, v, s, rhs_id),
            check_every_live_over(nu, last, v, rhs_id, kp, tl))

def check_every_live(+nu: Nat, +last: Nat, +v: FinView<nu, last>, +rhs_id: Nat) -> Bool:
  check_every_live_over(nu, last, v, rhs_id, 1n+last, FinLib.indices(1n+last))

def check_global_zero(+nu: Nat, +last: Nat, +v: FinView<nu, last>, +rhs_id: Nat) -> Bool:
  check_aggregate_slot(nu, last, v, FinLib.ZeroIndex{}, rhs_id)

def check_parent_birth_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat, +t: Nat) -> Bool:
  +s: FinLib.At(1n+last) = Trace.slot_at(last, loop, t)
  check_aggregate_over(nu, nu,
    mask_starts_at(nu, last, loop, view_contexts(nu, last, v), t),
    FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n+last, view_heads(nu, last, v), s),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n+last, view_target(nu, last, v), s),
    rhs_at_slot(nu, last, v, rhs_id, s))

def check_parent_birth_from(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat, +steps: Nat, +t: Nat) -> Bool:
  match steps:
    case 0n: True{}
    case 1n+k:
      Bool.and(check_parent_birth_at(nu, last, loop, v, rhs_id, t),
        check_parent_birth_from(nu, last, loop, v, rhs_id, k, 1n+t))

def check_parent_birth(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat) -> Bool:
  check_parent_birth_from(nu, last, loop, v, rhs_id, 2n+last, 0n)

def check_instance_birth_at(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat, +t: Nat) -> Bool:
  +s: FinLib.At(1n+last) = Trace.slot_at(last, loop, t)
  check_single_over(nu, nu,
    mask_starts_at(nu, last, loop, view_instances(nu, last, v), t),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n+last, view_target(nu, last, v), s),
    rhs_at_slot(nu, last, v, rhs_id, s))

def check_instance_birth_from(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat, +steps: Nat, +t: Nat) -> Bool:
  match steps:
    case 0n: True{}
    case 1n+k:
      Bool.and(check_instance_birth_at(nu, last, loop, v, rhs_id, t),
        check_instance_birth_from(nu, last, loop, v, rhs_id, k, 1n+t))

def check_instance_birth(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +v: FinView<nu, last>, +rhs_id: Nat) -> Bool:
  check_instance_birth_from(nu, last, loop, v, rhs_id, 2n+last, 0n)

# Evaluates a single resolved initializer obligation on a finite lasso view
# (matches Clafer.Behavioral.Initializers.Meaning).
# [impl->req~behavioral-initializer-contract~1]
# [impl->req~initializer-clock-selection~1]
def check_obligation(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +view: FinView<nu, last>, +o: Classification.Obligation) -> Bool:
  match o:
    case Classification.Oblig{_, _, clk, rhs_id}:
      match clk:
        case Classification.ICEveryLive{}:
          check_every_live(nu, last, view, rhs_id)
        case Classification.ICInstanceBirth{}:
          check_instance_birth(nu, last, loop, view, rhs_id)
        case Classification.ICParentBirth{}:
          check_parent_birth(nu, last, loop, view, rhs_id)
        case Classification.ICGlobalZero{}:
          check_global_zero(nu, last, view, rhs_id)

# List append specialization for obligation bundles (definitionally Base.List.append).
def list_append(+xs: List<&2, Classification.Obligation>,
    +ys: List<&2, Classification.Obligation>) -> List<&2, Classification.Obligation>:
  List.append(&2, Classification.Obligation, xs, ys)

# Conjunctive bundle checker (matches Clafer.Behavioral.Initializers.Bundle).
# [impl->req~behavioral-initializer-contract~1]
def check_bundle(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +view: FinView<nu, last>, +obs: List<&2, Classification.Obligation>) -> Bool:
  match obs:
    case Nil{}: True{}
    case o <> rest:
      Bool.and(check_obligation(nu, last, loop, view, o),
        check_bundle(nu, last, loop, view, rest))

# Single-state t = 0 static semantics (matches Compatibility.single_constant,
# Compatibility.collection_constant, Compatibility.global_static).
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~behavioral-structural-compatibility~1]
def check_static_view(+nu: Nat, +view: FinView<nu, 0n>,
    +o: Classification.Obligation) -> Bool:
  match o:
    case Classification.Oblig{_, _, clk, rhs_id}:
      match clk:
        case Classification.ICEveryLive{}:
          check_aggregate_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id)
        case Classification.ICInstanceBirth{}:
          check_single_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id)
        case Classification.ICParentBirth{}:
          check_aggregate_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id)
        case Classification.ICGlobalZero{}:
          check_aggregate_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id)

# ---------------------------------------------------------------------------
# 3. Anchor-free source & core lowering (ExplicitAnchors, InitializerLowering, ModifierLowering)
# ---------------------------------------------------------------------------

# True iff `f` contains neither FInitially nor FFinally.
# [impl->req~behavioral-past-formulas~1]
def anchor_free_source(+f: Formula.SourceFormula) -> Bool:
  match f:
    case Formula.FAtom{_}: True{}
    case Formula.FTruth{}: True{}
    case Formula.FNot{p}: anchor_free_source(p)
    case Formula.FAnd{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FOr{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FImplies{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FIff{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FXor{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FIte{c, p, q}:
      Bool.and(anchor_free_source(c), Bool.and(anchor_free_source(p), anchor_free_source(q)))
    case Formula.FNext{p}: anchor_free_source(p)
    case Formula.FEventually{p}: anchor_free_source(p)
    case Formula.FAlways{p}: anchor_free_source(p)
    case Formula.FUntil{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FWeakUntil{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FPrevious{p}: anchor_free_source(p)
    case Formula.FWeakPrevious{p}: anchor_free_source(p)
    case Formula.FOnce{p}: anchor_free_source(p)
    case Formula.FHistorically{p}: anchor_free_source(p)
    case Formula.FSince{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FTriggered{p, q}: Bool.and(anchor_free_source(p), anchor_free_source(q))
    case Formula.FInitially{_}: False{}
    case Formula.FFinally{_}: False{}
    case Formula.FQuant{_, _, body}: anchor_free_source(body)
    case Formula.FLetSet{_, body}: anchor_free_source(body)

# True iff an atom is neither AStartsThis nor AEndsThis (InitializerLowering.Core.AnchorFree).
# [impl->req~behavioral-past-formulas~1]
def atom_anchor_free(+a: Formula.AtomRef) -> Bool:
  match a:
    case Formula.AStartsThis{}: False{}
    case Formula.AEndsThis{}: False{}
    case _: True{}

# True iff a CoreFormula contains no AStartsThis or AEndsThis anchor atoms.
# [impl->req~behavioral-past-formulas~1]
def core_anchor_free(+c: Formula.CoreFormula) -> Bool:
  match c:
    case Formula.CAtom{a}: atom_anchor_free(a)
    case Formula.CTruth{}: True{}
    case Formula.CNot{p}: core_anchor_free(p)
    case Formula.CAnd{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.COr{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CNext{p}: core_anchor_free(p)
    case Formula.CUntil{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CWeakUntil{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CPrevious{p}: core_anchor_free(p)
    case Formula.CSince{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CQuant{_, _, body}: core_anchor_free(body)
    case Formula.CLetSet{_, body}: core_anchor_free(body)

# Anchor-free birth test using strong FPrevious (ExplicitAnchors.lean).
# [impl->req~behavioral-past-formulas~1]
def core_birth_formula() -> Formula.SourceFormula:
  Formula.FAnd{
    Formula.FAtom{Formula.AIsLiveThis{}},
    Formula.FNot{Formula.FPrevious{Formula.FAtom{Formula.AIsLiveThis{}}}}}

# Anchor-free death test using FNext (ExplicitAnchors.lean; self-dual under signed lowering).
# [impl->req~behavioral-past-formulas~1]
def core_death_formula() -> Formula.SourceFormula:
  Formula.FAnd{
    Formula.FAtom{Formula.AIsLiveThis{}},
    Formula.FNot{Formula.FNext{Formula.FAtom{Formula.AIsLiveThis{}}}}}

# Replaces FInitially and FFinally with explicit birth/death guards (Formula.explicitAnchors).
# [impl->req~behavioral-past-formulas~1]
def expand_anchors(+f: Formula.SourceFormula) -> Formula.SourceFormula:
  match f:
    case Formula.FAtom{a}: Formula.FAtom{a}
    case Formula.FTruth{}: Formula.FTruth{}
    case Formula.FNot{p}: Formula.FNot{expand_anchors(p)}
    case Formula.FAnd{p, q}: Formula.FAnd{expand_anchors(p), expand_anchors(q)}
    case Formula.FOr{p, q}: Formula.FOr{expand_anchors(p), expand_anchors(q)}
    case Formula.FImplies{p, q}: Formula.FImplies{expand_anchors(p), expand_anchors(q)}
    case Formula.FIff{p, q}: Formula.FIff{expand_anchors(p), expand_anchors(q)}
    case Formula.FXor{p, q}: Formula.FXor{expand_anchors(p), expand_anchors(q)}
    case Formula.FIte{c, p, q}:
      Formula.FIte{expand_anchors(c), expand_anchors(p), expand_anchors(q)}
    case Formula.FNext{p}: Formula.FNext{expand_anchors(p)}
    case Formula.FEventually{p}: Formula.FEventually{expand_anchors(p)}
    case Formula.FAlways{p}: Formula.FAlways{expand_anchors(p)}
    case Formula.FUntil{p, q}: Formula.FUntil{expand_anchors(p), expand_anchors(q)}
    case Formula.FWeakUntil{p, q}: Formula.FWeakUntil{expand_anchors(p), expand_anchors(q)}
    case Formula.FPrevious{p}: Formula.FPrevious{expand_anchors(p)}
    case Formula.FWeakPrevious{p}: Formula.FWeakPrevious{expand_anchors(p)}
    case Formula.FOnce{p}: Formula.FOnce{expand_anchors(p)}
    case Formula.FHistorically{p}: Formula.FHistorically{expand_anchors(p)}
    case Formula.FSince{p, q}: Formula.FSince{expand_anchors(p), expand_anchors(q)}
    case Formula.FTriggered{p, q}: Formula.FTriggered{expand_anchors(p), expand_anchors(q)}
    case Formula.FInitially{p}: Formula.FImplies{core_birth_formula(), expand_anchors(p)}
    case Formula.FFinally{p}: Formula.FImplies{core_death_formula(), expand_anchors(p)}
    case Formula.FQuant{q, dom, body}: Formula.FQuant{q, dom, expand_anchors(body)}
    case Formula.FLetSet{dom, body}: Formula.FLetSet{dom, expand_anchors(body)}

# Lowers a source formula with anchors eliminated into ordinary temporal core.
# [impl->req~behavioral-past-formulas~1]
# [impl->req~behavioral-qualification~1]
def lower_init_core(+f: Formula.SourceFormula) -> Formula.CoreFormula:
  NormLower.lower(expand_anchors(f))

# Ordinary core birth/death tests matching InitializerLowering.Core.{birth,death}.
# [impl->req~behavioral-past-formulas~1]
def core_birth_core() -> Formula.CoreFormula:
  Formula.CAnd{
    Formula.CAtom{Formula.AIsLiveThis{}},
    Formula.CNot{Formula.CPrevious{Formula.CAtom{Formula.AIsLiveThis{}}}}}

def core_death_core() -> Formula.CoreFormula:
  Formula.CAnd{
    Formula.CAtom{Formula.AIsLiveThis{}},
    Formula.CNot{Formula.CNext{Formula.CAtom{Formula.AIsLiveThis{}}}}}

def expand_core_atom(+a: Formula.AtomRef) -> Formula.CoreFormula:
  match a:
    case Formula.AStartsThis{}: core_birth_core()
    case Formula.AEndsThis{}: core_death_core()
    case _: Formula.CAtom{a}

# Eliminates AStartsThis/AEndsThis atoms in CoreFormula (InitializerLowering.Core.expandAnchors).
# [impl->req~behavioral-past-formulas~1]
def expand_core_anchors(+c: Formula.CoreFormula) -> Formula.CoreFormula:
  match c:
    case Formula.CAtom{a}: expand_core_atom(a)
    case Formula.CTruth{}: Formula.CTruth{}
    case Formula.CNot{p}: Formula.CNot{expand_core_anchors(p)}
    case Formula.CAnd{p, q}: Formula.CAnd{expand_core_anchors(p), expand_core_anchors(q)}
    case Formula.COr{p, q}: Formula.COr{expand_core_anchors(p), expand_core_anchors(q)}
    case Formula.CNext{p}: Formula.CNext{expand_core_anchors(p)}
    case Formula.CUntil{p, q}: Formula.CUntil{expand_core_anchors(p), expand_core_anchors(q)}
    case Formula.CWeakUntil{p, q}:
      Formula.CWeakUntil{expand_core_anchors(p), expand_core_anchors(q)}
    case Formula.CPrevious{p}: Formula.CPrevious{expand_core_anchors(p)}
    case Formula.CSince{p, q}: Formula.CSince{expand_core_anchors(p), expand_core_anchors(q)}
    case Formula.CQuant{q, dom, body}: Formula.CQuant{q, dom, expand_core_anchors(body)}
    case Formula.CLetSet{dom, body}: Formula.CLetSet{dom, expand_core_anchors(body)}

# Anchor-free source expansion of a modifier (ModifierLowering.lean).
# [impl->req~behavioral-modifiers~1]
# [impl->req~behavioral-past-formulas~1]
def lower_modifier_source(+m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) -> Formula.SourceFormula:
  expand_anchors(Modifiers.expand_modifier(m, heads_dom, ref_dom, targets_dom))

# Ordinary anchor-free core lowering of a modifier (ModifierLowering.lean).
# [impl->req~behavioral-modifiers~1]
# [impl->req~behavioral-past-formulas~1]
# [impl->req~behavioral-qualification~1]
def lower_modifier_core(+m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) -> Formula.CoreFormula:
  NormLower.lower(lower_modifier_source(m, heads_dom, ref_dom, targets_dom))

def lower_placed_item(-nc: Nat, +pf: Modifiers.PlacedFormula<nc>) -> CoreModOblig<nc>:
  match pf:
    case Modifiers.PlacedFormula{pl, f}: CoreModOblig{pl, lower_init_core(f)}

def lower_placed_list(-nc: Nat, +xs: List<&2, Modifiers.PlacedFormula<nc>>) ->
    List<&2, CoreModOblig<nc>>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: lower_placed_item(nc, h) <> lower_placed_list(nc, t)

# Placement-preserving core modifier lowering (ModifierLowering.lowerCore).
# [impl->req~behavioral-modifiers~1]
# [impl->req~behavioral-past-formulas~1]
def lower_placed_modifier(+nc: Nat, +d: FinLib.At(nc), +m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) -> List<&2, CoreModOblig<nc>>:
  lower_placed_list(nc, Modifiers.expand_placed(nc, d, m, heads_dom, ref_dom, targets_dom))

def all_core_mod_anchor_free(-nc: Nat, +xs: List<&2, CoreModOblig<nc>>) -> Bool:
  match xs:
    case Nil{}: True{}
    case o <> rest:
      Bool.and(core_anchor_free(core_mod_body(nc, o)), all_core_mod_anchor_free(nc, rest))

# ---------------------------------------------------------------------------
# 4. Law 17: bundle_append_iff (and adjacent order invariance)
# ---------------------------------------------------------------------------

def bool_and_assoc(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bool_and_swap_head(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(a, Bool.and(b, c)) == Bool.and(b, Bool.and(a, c)) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# Law 17: appending two obligation bundles conjoins their meanings
# (matches Clafer.Behavioral.Initializers.bundle_append).
# [proof->req~behavioral-initializer-contract~1]
def bundle_append_iff(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +view: FinView<nu, last>,
    +xs: List<&2, Classification.Obligation>,
    +ys: List<&2, Classification.Obligation>) ->
    {check_bundle(nu, last, loop, view, list_append(xs, ys)) ==
     Bool.and(check_bundle(nu, last, loop, view, xs),
       check_bundle(nu, last, loop, view, ys)) : Bool}:
  match xs:
    case Nil{}: {==}
    case o <> rest:
      Equal.trans(Bool,
        Bool.and(check_obligation(nu, last, loop, view, o),
          check_bundle(nu, last, loop, view, list_append(rest, ys))),
        Bool.and(check_obligation(nu, last, loop, view, o),
          Bool.and(check_bundle(nu, last, loop, view, rest),
            check_bundle(nu, last, loop, view, ys))),
        Bool.and(
          Bool.and(check_obligation(nu, last, loop, view, o),
            check_bundle(nu, last, loop, view, rest)),
          check_bundle(nu, last, loop, view, ys)),
        Equal.cong(Bool, Bool,
          r => Bool.and(check_obligation(nu, last, loop, view, o), r),
          check_bundle(nu, last, loop, view, list_append(rest, ys)),
          Bool.and(check_bundle(nu, last, loop, view, rest),
            check_bundle(nu, last, loop, view, ys)),
          bundle_append_iff(nu, last, loop, view, rest, ys)),
        bool_and_assoc(
          check_obligation(nu, last, loop, view, o),
          check_bundle(nu, last, loop, view, rest),
          check_bundle(nu, last, loop, view, ys)))

# Adjacent obligation order does not affect bundle satisfaction (Initializers.bundle_order).
# [proof->req~behavioral-initializer-contract~1]
def bundle_swap_iff(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +view: FinView<nu, last>,
    +a: Classification.Obligation, +b: Classification.Obligation,
    +rest: List<&2, Classification.Obligation>) ->
    {check_bundle(nu, last, loop, view, a <> (b <> rest)) ==
     check_bundle(nu, last, loop, view, b <> (a <> rest)) : Bool}:
  bool_and_swap_head(
    check_obligation(nu, last, loop, view, a),
    check_obligation(nu, last, loop, view, b),
    check_bundle(nu, last, loop, view, rest))

# ---------------------------------------------------------------------------
# 5. Law 18: constant_trace_compatibility (1-slot constant FinView<nu, 0n>)
# ---------------------------------------------------------------------------

def bool_and_not_self_r(+b: Bool) -> {Bool.and(b, Bool.not(b)) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def aggregate_over_self_diff_true(+nu: Nat, +k: Nat,
    +ctx: FinLib.Vec(Bool, k),
    +hds_s: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +tgt_s: FinLib.Vec(FinLib.At(nu), nu),
    +rhs_s: Maybe<&2, FinLib.Vec(Bool, nu)>) ->
    {check_aggregate_over(nu, k, Lifetime.vec_and(k, ctx, Lifetime.vec_not(k, ctx)),
       hds_s, tgt_s, rhs_s) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ctx hds_s:
        case FinLib.Cell{b, tc} FinLib.Cell{hm, th}:
          %Equal.sym(Bool, Bool.and(b, Bool.not(b)), False{}, bool_and_not_self_r(b)) :
            {Bool.and(Logic.imp_bool(_, guarded_mask(nu, hm, targets_mask(nu, hm, tgt_s), rhs_s)),
               check_aggregate_over(nu, kp, Lifetime.vec_and(kp, tc, Lifetime.vec_not(kp, tc)),
                 th, tgt_s, rhs_s)) == True{} : Bool}
          aggregate_over_self_diff_true(nu, kp, tc, th, tgt_s, rhs_s)

def single_over_self_diff_true(+nu: Nat, +k: Nat,
    +inst: FinLib.Vec(Bool, k),
    +tgt_s: FinLib.Vec(FinLib.At(nu), k),
    +rhs_s: Maybe<&2, FinLib.Vec(Bool, nu)>) ->
    {check_single_over(nu, k, Lifetime.vec_and(k, inst, Lifetime.vec_not(k, inst)),
       tgt_s, rhs_s) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match inst tgt_s:
        case FinLib.Cell{b, ti} FinLib.Cell{y, ty}:
          %Equal.sym(Bool, Bool.and(b, Bool.not(b)), False{}, bool_and_not_self_r(b)) :
            {Bool.and(Logic.imp_bool(_, rhs_eq_singleton(nu, rhs_s, y)),
               check_single_over(nu, kp, Lifetime.vec_and(kp, ti, Lifetime.vec_not(kp, ti)),
                 ty, rhs_s)) == True{} : Bool}
          single_over_self_diff_true(nu, kp, ti, ty, rhs_s)

def parent_birth_const_step1_true(+nu: Nat, +view: FinView<nu, 0n>, +rhs_id: Nat) ->
    {check_parent_birth_at(nu, 0n, FinLib.ZeroIndex{}, view, rhs_id, 1n) == True{} : Bool}:
  aggregate_over_self_diff_true(nu, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n, view_contexts(nu, 0n, view), FinLib.ZeroIndex{}),
    FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 1n, view_heads(nu, 0n, view), FinLib.ZeroIndex{}),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n, view_target(nu, 0n, view), FinLib.ZeroIndex{}),
    rhs_at_slot(nu, 0n, view, rhs_id, FinLib.ZeroIndex{}))

def instance_birth_const_step1_true(+nu: Nat, +view: FinView<nu, 0n>, +rhs_id: Nat) ->
    {check_instance_birth_at(nu, 0n, FinLib.ZeroIndex{}, view, rhs_id, 1n) == True{} : Bool}:
  single_over_self_diff_true(nu, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n, view_instances(nu, 0n, view), FinLib.ZeroIndex{}),
    FinLib.get(FinLib.Vec(FinLib.At(nu), nu), 1n, view_target(nu, 0n, view), FinLib.ZeroIndex{}),
    rhs_at_slot(nu, 0n, view, rhs_id, FinLib.ZeroIndex{}))

def bool_and_true_true(+a: Bool, +b: Bool, hb: {b == True{} : Bool}) ->
    {Bool.and(a, Bool.and(b, True{})) == a : Bool}:
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(a, Bool.and(_, True{})) == a : Bool}
  Lifetime.bool_and_true_r(a)

# Law 18: on a 1-slot constant trace (last = 0n, loop = ZeroIndex{}), every
# obligation clock collapses cleanly to its t = 0 static semantics
# (matches Compatibility.{single_constant,collection_constant,global_static}).
# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~behavioral-structural-compatibility~1]
# [proof->req~initializer-clock-selection~1]
def constant_trace_compatibility(+nu: Nat, +view: FinView<nu, 0n>,
    +o: Classification.Obligation) ->
    {check_obligation(nu, 0n, FinLib.ZeroIndex{}, view, o) ==
     check_static_view(nu, view, o) : Bool}:
  match o:
    case Classification.Oblig{_, _, clk, rhs_id}:
      match clk:
        case Classification.ICEveryLive{}:
          Lifetime.bool_and_true_r(
            check_aggregate_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id))
        case Classification.ICInstanceBirth{}:
          bool_and_true_true(
            check_single_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id),
            check_instance_birth_at(nu, 0n, FinLib.ZeroIndex{}, view, rhs_id, 1n),
            instance_birth_const_step1_true(nu, view, rhs_id))
        case Classification.ICParentBirth{}:
          bool_and_true_true(
            check_aggregate_slot(nu, 0n, view, FinLib.ZeroIndex{}, rhs_id),
            check_parent_birth_at(nu, 0n, FinLib.ZeroIndex{}, view, rhs_id, 1n),
            parent_birth_const_step1_true(nu, view, rhs_id))
        case Classification.ICGlobalZero{}: {==}

# ---------------------------------------------------------------------------
# 6. Law 20: anchor_and_modifier_lowering_free (and Core anchor expansion agreement)
# ---------------------------------------------------------------------------

def and_true_2(+a: Bool, +b: Bool,
    ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  Logic.and_join(a, b, ha, hb)

# Expanding anchors removes all FInitially and FFinally from any SourceFormula
# (matches Clafer.Behavioral.Formula.explicitAnchors_free).
# [proof->req~behavioral-past-formulas~1]
def expand_anchors_free(+f: Formula.SourceFormula) ->
    {anchor_free_source(expand_anchors(f)) == True{} : Bool}:
  match f:
    case Formula.FAtom{_}: {==}
    case Formula.FTruth{}: {==}
    case Formula.FNot{p}: expand_anchors_free(p)
    case Formula.FAnd{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FOr{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FImplies{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FIff{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FXor{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FIte{c, p, q}:
      and_true_2(anchor_free_source(expand_anchors(c)),
        Bool.and(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q))),
        expand_anchors_free(c),
        and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
          expand_anchors_free(p), expand_anchors_free(q)))
    case Formula.FNext{p}: expand_anchors_free(p)
    case Formula.FEventually{p}: expand_anchors_free(p)
    case Formula.FAlways{p}: expand_anchors_free(p)
    case Formula.FUntil{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FWeakUntil{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FPrevious{p}: expand_anchors_free(p)
    case Formula.FWeakPrevious{p}: expand_anchors_free(p)
    case Formula.FOnce{p}: expand_anchors_free(p)
    case Formula.FHistorically{p}: expand_anchors_free(p)
    case Formula.FSince{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FTriggered{p, q}:
      and_true_2(anchor_free_source(expand_anchors(p)), anchor_free_source(expand_anchors(q)),
        expand_anchors_free(p), expand_anchors_free(q))
    case Formula.FInitially{p}: expand_anchors_free(p)
    case Formula.FFinally{p}: expand_anchors_free(p)
    case Formula.FQuant{_, _, body}: expand_anchors_free(body)
    case Formula.FLetSet{_, body}: expand_anchors_free(body)

# Anchor-free source lowering of every modifier (initial, final, finalref, finaltarget).
# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-past-formulas~1]
def lower_modifier_source_free(+m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) ->
    {anchor_free_source(lower_modifier_source(m, heads_dom, ref_dom, targets_dom)) == True{} : Bool}:
  expand_anchors_free(Modifiers.expand_modifier(m, heads_dom, ref_dom, targets_dom))

# Lowered core formula of every modifier is free of AStartsThis/AEndsThis anchor atoms
# (matches Clafer.Behavioral.Modifiers.lowerCore_anchorFree).
# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-past-formulas~1]
def lower_modifier_core_free(+m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) ->
    {core_anchor_free(lower_modifier_core(m, heads_dom, ref_dom, targets_dom)) == True{} : Bool}:
  match m:
    case Modifiers.MInitial{}: {==}
    case Modifiers.MFinal{}: {==}
    case Modifiers.MFinalRef{}: {==}
    case Modifiers.MFinalTarget{}: {==}

# Every placed core modifier obligation is anchor-free (ModifierLowering.lowerCore_anchorFree).
# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-past-formulas~1]
def lower_placed_modifier_free(+nc: Nat, +d: FinLib.At(nc), +m: Modifiers.Modifier,
    +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) ->
    {all_core_mod_anchor_free(nc,
       lower_placed_modifier(nc, d, m, heads_dom, ref_dom, targets_dom)) == True{} : Bool}:
  match m:
    case Modifiers.MInitial{}: {==}
    case Modifiers.MFinal{}: {==}
    case Modifiers.MFinalRef{}: {==}
    case Modifiers.MFinalTarget{}: {==}

# Law 20: anchor elimination on any source formula and modifier lowering are both anchor-free.
# [proof->req~behavioral-past-formulas~1]
# [proof->req~behavioral-modifiers~1]
def anchor_and_modifier_lowering_free(+f: Formula.SourceFormula,
    +m: Modifiers.Modifier, +heads_dom: Nat, +ref_dom: Nat, +targets_dom: Nat) ->
    Logic.And(
      {anchor_free_source(expand_anchors(f)) == True{} : Bool},
      Logic.And(
        {anchor_free_source(lower_modifier_source(m, heads_dom, ref_dom, targets_dom)) == True{} : Bool},
        {core_anchor_free(lower_modifier_core(m, heads_dom, ref_dom, targets_dom)) == True{} : Bool})):
  (expand_anchors_free(f),
   (lower_modifier_source_free(m, heads_dom, ref_dom, targets_dom),
    lower_modifier_core_free(m, heads_dom, ref_dom, targets_dom)))

# Core-level anchor expansion removes all AStartsThis/AEndsThis atoms (Core.expandAnchors_free).
# [proof->req~behavioral-past-formulas~1]
def expand_core_atom_free(+a: Formula.AtomRef) ->
    {core_anchor_free(expand_core_atom(a)) == True{} : Bool}:
  match a:
    case Formula.AConstFalse{}: {==}
    case Formula.AConstTrue{}: {==}
    case Formula.AInTable{_}: {==}
    case Formula.AIsLiveThis{}: {==}
    case Formula.AIsLiveLocal{_}: {==}
    case Formula.AStartsThis{}: {==}
    case Formula.AEndsThis{}: {==}
    case Formula.AParentPresent{}: {==}
    case Formula.ALocalHasObj{_, _}: {==}
    case Formula.AInhabited{_}: {==}
    case Formula.ADomEq{_, _}: {==}
    case Formula.ADomSubset{_, _}: {==}

# [proof->req~behavioral-past-formulas~1]
def expand_core_anchors_free(+c: Formula.CoreFormula) ->
    {core_anchor_free(expand_core_anchors(c)) == True{} : Bool}:
  match c:
    case Formula.CAtom{a}: expand_core_atom_free(a)
    case Formula.CTruth{}: {==}
    case Formula.CNot{p}: expand_core_anchors_free(p)
    case Formula.CAnd{p, q}:
      Logic.and_join(core_anchor_free(expand_core_anchors(p)),
        core_anchor_free(expand_core_anchors(q)),
        expand_core_anchors_free(p), expand_core_anchors_free(q))
    case Formula.COr{p, q}:
      Logic.and_join(core_anchor_free(expand_core_anchors(p)),
        core_anchor_free(expand_core_anchors(q)),
        expand_core_anchors_free(p), expand_core_anchors_free(q))
    case Formula.CNext{p}: expand_core_anchors_free(p)
    case Formula.CUntil{p, q}:
      Logic.and_join(core_anchor_free(expand_core_anchors(p)),
        core_anchor_free(expand_core_anchors(q)),
        expand_core_anchors_free(p), expand_core_anchors_free(q))
    case Formula.CWeakUntil{p, q}:
      Logic.and_join(core_anchor_free(expand_core_anchors(p)),
        core_anchor_free(expand_core_anchors(q)),
        expand_core_anchors_free(p), expand_core_anchors_free(q))
    case Formula.CPrevious{p}: expand_core_anchors_free(p)
    case Formula.CSince{p, q}:
      Logic.and_join(core_anchor_free(expand_core_anchors(p)),
        core_anchor_free(expand_core_anchors(q)),
        expand_core_anchors_free(p), expand_core_anchors_free(q))
    case Formula.CQuant{_, _, body}: expand_core_anchors_free(body)
    case Formula.CLetSet{_, body}: expand_core_anchors_free(body)

# Core-level anchor expansion preserves exact core evaluation (Core.expandAnchors_agrees).
def map_starts_vec_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.zip_sig_and(last, m,
       Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AIsLiveThis{}),
       Formula.map_sig_not(last, m,
         Formula.map_previous_sig(last,
           Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AIsLiveThis{})))) ==
     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{}) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          Equal.cong(FinLib.Vec(Lifetime.Sig(last), mp), FinLib.Vec(Lifetime.Sig(last), 1n+mp),
            tl => FinLib.Cell{
              Formula.starts_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), tl},
            Formula.zip_sig_and(last, mp,
              Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AIsLiveThis{}),
              Formula.map_sig_not(last, mp,
                Formula.map_previous_sig(last,
                  Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AIsLiveThis{})))),
            Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AStartsThis{}),
            map_starts_vec_agrees(n, nu, last, ctx, mp, te))

def map_ends_vec_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.zip_sig_and(last, m,
       Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AIsLiveThis{}),
       Formula.map_sig_not(last, m,
         Formula.map_next_sig(last,
           Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AIsLiveThis{})))) ==
     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{}) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          Equal.cong(FinLib.Vec(Lifetime.Sig(last), mp), FinLib.Vec(Lifetime.Sig(last), 1n+mp),
            tl => FinLib.Cell{
              Formula.ends_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), tl},
            Formula.zip_sig_and(last, mp,
              Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AIsLiveThis{}),
              Formula.map_sig_not(last, mp,
                Formula.map_next_sig(last,
                  Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AIsLiveThis{})))),
            Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AEndsThis{}),
            map_ends_vec_agrees(n, nu, last, ctx, mp, te))

def expand_core_atom_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +a: Formula.AtomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_atom(a), m, envs) ==
     Formula.map_atom_sig(n, nu, last, ctx, m, envs, a) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match a:
    case Formula.AConstFalse{}: {==}
    case Formula.AConstTrue{}: {==}
    case Formula.AInTable{_}: {==}
    case Formula.AIsLiveThis{}: {==}
    case Formula.AIsLiveLocal{_}: {==}
    case Formula.AStartsThis{}: map_starts_vec_agrees(n, nu, last, ctx, m, envs)
    case Formula.AEndsThis{}: map_ends_vec_agrees(n, nu, last, ctx, m, envs)
    case Formula.AParentPresent{}: {==}
    case Formula.ALocalHasObj{_, _}: {==}
    case Formula.AInhabited{_}: {==}
    case Formula.ADomEq{_, _}: {==}
    case Formula.ADomSubset{_, _}: {==}

def core_un_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +p: Formula.CoreFormula,
    +m: Nat, +k: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    ep: {Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs) ==
         Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs) :
         FinLib.Vec(Lifetime.Sig(last), m)},
    -f: FinLib.Vec(Lifetime.Sig(last), m) -> FinLib.Vec(Lifetime.Sig(last), k)) ->
    {f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs)) ==
     f(Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)) :
     FinLib.Vec(Lifetime.Sig(last), k)}:
  %ep : {f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs)) == f(_) :
         FinLib.Vec(Lifetime.Sig(last), k)}
  {==}

def core_bin_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +p: Formula.CoreFormula, +q: Formula.CoreFormula,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    ep: {Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs) ==
         Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs) :
         FinLib.Vec(Lifetime.Sig(last), m)},
    eq: {Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(q), m, envs) ==
         Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs) :
         FinLib.Vec(Lifetime.Sig(last), m)},
    -f: FinLib.Vec(Lifetime.Sig(last), m) -> FinLib.Vec(Lifetime.Sig(last), m) ->
        FinLib.Vec(Lifetime.Sig(last), m)) ->
    {f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs),
       Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(q), m, envs)) ==
     f(Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs),
       Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  %ep : {f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs),
           Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(q), m, envs)) ==
         f(_, Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)) :
         FinLib.Vec(Lifetime.Sig(last), m)}
  %eq : {f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs),
           Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(q), m, envs)) ==
         f(Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(p), m, envs), _) :
         FinLib.Vec(Lifetime.Sig(last), m)}
  {==}

def expand_core_anchors_vec_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +c: Formula.CoreFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(c), m, envs) ==
     Formula.core_eval_sig_vec(n, nu, last, ctx, c, m, envs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match c:
    case Formula.CAtom{a}: expand_core_atom_agrees(n, nu, last, ctx, a, m, envs)
    case Formula.CTruth{}: {==}
    case Formula.CNot{p}:
      core_un_agrees(n, nu, last, ctx, p, m, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        xs => Formula.map_sig_not(last, m, xs))
    case Formula.CAnd{p, q}:
      core_bin_agrees(n, nu, last, ctx, p, q, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, q, m, envs),
        xs => ys => Formula.zip_sig_and(last, m, xs, ys))
    case Formula.COr{p, q}:
      core_bin_agrees(n, nu, last, ctx, p, q, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, q, m, envs),
        xs => ys => Formula.zip_sig_or(last, m, xs, ys))
    case Formula.CNext{p}:
      core_un_agrees(n, nu, last, ctx, p, m, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        xs => Formula.map_next_sig(last,
          Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m, xs))
    case Formula.CUntil{p, q}:
      core_bin_agrees(n, nu, last, ctx, p, q, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, q, m, envs),
        xs => ys => Formula.zip_until_sig(last,
          Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m, xs, ys))
    case Formula.CWeakUntil{p, q}:
      core_bin_agrees(n, nu, last, ctx, p, q, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, q, m, envs),
        xs => ys => Formula.zip_weak_until_sig(last,
          Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m, xs, ys))
    case Formula.CPrevious{p}:
      core_un_agrees(n, nu, last, ctx, p, m, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        xs => Formula.map_previous_sig(last,
          Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m, xs))
    case Formula.CSince{p, q}:
      core_bin_agrees(n, nu, last, ctx, p, q, m, envs,
        expand_core_anchors_vec_agrees(n, nu, last, ctx, p, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, q, m, envs),
        xs => ys => Formula.zip_since_sig(last,
          Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m, xs, ys))
    case Formula.CQuant{q, dom, body}:
      core_un_agrees(n, nu, last, ctx, body, Nat.mul(m, nu), m,
        Formula.flat_quant_envs(nu, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, body, Nat.mul(m, nu),
          Formula.flat_quant_envs(nu, m, envs)),
        xs => Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, xs))
    case Formula.CLetSet{dom, body}:
      core_un_agrees(n, nu, last, ctx, body, Nat.mul(m, 1n+last), m,
        Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs),
        expand_core_anchors_vec_agrees(n, nu, last, ctx, body, Nat.mul(m, 1n+last),
          Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)),
        xs => Formula.unflat_let_sigs(last, m, xs))

# [proof->req~behavioral-past-formulas~1]
def expand_core_anchors_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, expand_core_anchors(c)) ==
     Formula.core_eval_sig(n, nu, last, ctx, env, c) : Lifetime.Sig(last)}:
  Equal.cong(FinLib.Vec(Lifetime.Sig(last), 1n), Lifetime.Sig(last),
    xs => Formula.vec1_head(Lifetime.Sig(last), xs),
    Formula.core_eval_sig_vec(n, nu, last, ctx, expand_core_anchors(c), 1n,
      FinLib.Cell{env, FinLib.VNil{}}),
    Formula.core_eval_sig_vec(n, nu, last, ctx, c, 1n,
      FinLib.Cell{env, FinLib.VNil{}}),
    expand_core_anchors_vec_agrees(n, nu, last, ctx, c, 1n,
      FinLib.Cell{env, FinLib.VNil{}}))
