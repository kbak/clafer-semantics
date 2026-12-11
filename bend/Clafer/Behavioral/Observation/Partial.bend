import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower

# Strict partial observations, signed temporal satisfaction, checked core
# lowering, let-set capture stability, and lifetime birth/death anchors
# (Juodisius et al. §§4.1, 5 Definition 4, 6.1; adopted D1/D3, T2/T7/T9).
# Canonical Lean references:
#   Clafer/Behavioral/{PartialObservation,PartialCompatibility,PartialLowering,
#                      LetCapture,Anchors}.lean.

# ---------------------------------------------------------------------------
# 1. Pure Data partial observation contexts and partial formula AST
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def PartAtomSig(last: Nat) -> Data:
  FinLib.Vec(Maybe<&2, Bool>, 1n+last)

# [impl->req~behavioral-reference-atoms~1]
def PartDomSig(nu: Nat, last: Nat) -> Data:
  FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last)

# [impl->req~behavioral-reference-atoms~1]
type PartCtx<-n: Nat, -nu: Nat, -last: Nat> is Data:
  PartCtx{
    +tr: Trace.LassoTrace<n, nu, last>,
    +atoms: List<&2, PartAtomSig(last)>,
    +doms: List<&2, PartDomSig(nu, last)>
  }

def part_trace(-n: Nat, -nu: Nat, -last: Nat, pctx: PartCtx<n, nu, last>) ->
    Trace.LassoTrace<n, nu, last>:
  match pctx:
    case PartCtx{tr, _, _}: tr

def part_atoms(-n: Nat, -nu: Nat, -last: Nat, pctx: PartCtx<n, nu, last>) ->
    List<&2, PartAtomSig(last)>:
  match pctx:
    case PartCtx{_, atoms, _}: atoms

def part_doms(-n: Nat, -nu: Nat, -last: Nat, pctx: PartCtx<n, nu, last>) ->
    List<&2, PartDomSig(nu, last)>:
  match pctx:
    case PartCtx{_, _, doms}: doms

# Pure Data source formula with partial atom and domain table IDs.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-past-formulas~1]
type PFormula is Data:
  PAtom{+id: Nat}
  PTruth{}
  PNot{+p: PFormula}
  PAnd{+p: PFormula, +q: PFormula}
  POr{+p: PFormula, +q: PFormula}
  PImplies{+p: PFormula, +q: PFormula}
  PIte{+c: PFormula, +p: PFormula, +q: PFormula}
  PNext{+p: PFormula}
  PEventually{+p: PFormula}
  PAlways{+p: PFormula}
  PUntil{+p: PFormula, +q: PFormula}
  PWeakUntil{+p: PFormula, +q: PFormula}
  PPrevious{+p: PFormula}
  PWeakPrevious{+p: PFormula}
  POnce{+p: PFormula}
  PHistorically{+p: PFormula}
  PSince{+p: PFormula, +q: PFormula}
  PTriggered{+p: PFormula, +q: PFormula}
  PInitially{+p: PFormula}
  PFinally{+p: PFormula}
  PQuant{+q: Formula.QuantKind, +dom_id: Nat, +body: PFormula}
  PLetSet{+dom_id: Nat, +body: PFormula}

# ---------------------------------------------------------------------------
# 2. Total embedding, completion, definedness signals, and checked context
# ---------------------------------------------------------------------------

def maybe_is_some(-A: Data, +m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def maybe_get_d(-A: Data, +m: Maybe<&2, A>, +d: A) -> A:
  match m:
    case None{}: d
    case Some{v}: v

def lift_some_vec(-A: Data, +m: Nat, +xs: FinLib.Vec(A, m)) ->
    FinLib.Vec(Maybe<&2, A>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{Some{hd}, lift_some_vec(A, mp, tl)}

def lift_some_atoms(+last: Nat, +xs: List<&2, Lifetime.Sig(last)>) ->
    List<&2, PartAtomSig(last)>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: lift_some_vec(Bool, 1n+last, h) <> lift_some_atoms(last, t)

def lift_some_doms(+nu: Nat, +last: Nat,
    +xs: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>) ->
    List<&2, PartDomSig(nu, last)>:
  match xs:
    case Nil{}: Nil{}
    case h <> t:
      lift_some_vec(FinLib.Vec(Bool, nu), 1n+last, h) <> lift_some_doms(nu, last, t)

# [impl->req~behavioral-reference-atoms~1]
def of_total_ctx(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>) -> PartCtx<n, nu, last>:
  PartCtx{
    Formula.obs_trace(n, nu, last, ctx),
    lift_some_atoms(last, Formula.obs_atom_tbl(n, nu, last, ctx)),
    lift_some_doms(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx))
  }

def complete_atom_vec(+m: Nat, +fallback: Bool,
    +xs: FinLib.Vec(Maybe<&2, Bool>, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{maybe_get_d(Bool, hd, fallback), complete_atom_vec(mp, fallback, tl)}

def complete_atom_list(+last: Nat, +fallback: Bool,
    +xs: List<&2, PartAtomSig(last)>) -> List<&2, Lifetime.Sig(last)>:
  match xs:
    case Nil{}: Nil{}
    case h <> t:
      complete_atom_vec(1n+last, fallback, h) <> complete_atom_list(last, fallback, t)

def complete_dom_vec(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, m)) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{maybe_get_d(FinLib.Vec(Bool, nu), hd, Lifetime.vec_const(nu, False{})),
            complete_dom_vec(nu, mp, tl)}

def complete_dom_list(+nu: Nat, +last: Nat,
    +xs: List<&2, PartDomSig(nu, last)>) ->
    List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>:
  match xs:
    case Nil{}: Nil{}
    case h <> t:
      complete_dom_vec(nu, 1n+last, h) <> complete_dom_list(nu, last, t)

# Replaces None{} atoms with `fallback` and None{} domains with the empty mask.
# [impl->req~behavioral-reference-atoms~1]
def complete_ctx(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +fallback: Bool) -> Formula.ObsCtx<n, nu, last>:
  Formula.ObsCtx{
    part_trace(n, nu, last, pctx),
    complete_atom_list(last, fallback, part_atoms(n, nu, last, pctx)),
    complete_dom_list(nu, last, part_doms(n, nu, last, pctx))
  }

def atom_def_vec(+m: Nat, +xs: FinLib.Vec(Maybe<&2, Bool>, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{maybe_is_some(Bool, hd), atom_def_vec(mp, tl)}

def dom_def_vec(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(Maybe<&2, FinLib.Vec(Bool, nu)>, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{maybe_is_some(FinLib.Vec(Bool, nu), hd), dom_def_vec(nu, mp, tl)}

# Out-of-bounds table entries match Formula.nth_sig / Formula.nth_dom (total default).
def nth_part_atom(+last: Nat, +xs: List<&2, PartAtomSig(last)>, +idx: Nat) ->
    PartAtomSig(last):
  match xs idx:
    case Nil{} _: Formula.vec_repeat(Maybe<&2, Bool>, 1n+last, Some{False{}})
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_part_atom(last, t, p)

def nth_part_dom(+nu: Nat, +last: Nat,
    +xs: List<&2, PartDomSig(nu, last)>, +idx: Nat) -> PartDomSig(nu, last):
  match xs idx:
    case Nil{} _:
      Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last,
        Some{Lifetime.vec_const(nu, False{})})
    case h <> _ 0n: h
    case _ <> t 1n+p: nth_part_dom(nu, last, t, p)

def atom_def_of(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +id: Nat) -> Lifetime.Sig(last):
  atom_def_vec(1n+last, nth_part_atom(last, part_atoms(n, nu, last, pctx), id))

def dom_def_of(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +dom_id: Nat) -> Lifetime.Sig(last):
  dom_def_vec(nu, 1n+last, nth_part_dom(nu, last, part_doms(n, nu, last, pctx), dom_id))

# 3-lane checked atom table encoding:
#   3*id   -> canonical atom value (False{} fallback)
#   3*id+1 -> negated atom definedness (False{} out-of-bounds matches total default)
#   3*d+2  -> negated domain definedness (False{} out-of-bounds matches total default)
def triple(+k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+kp: 1n+(1n+(1n+triple(kp)))

def build_checked_doms_only(+nu: Nat, +last: Nat,
    +doms: List<&2, PartDomSig(nu, last)>) -> List<&2, Lifetime.Sig(last)>:
  match doms:
    case Nil{}: Nil{}
    case d <> dt:
      Lifetime.sig_const(last, False{}) <>
        (Lifetime.sig_const(last, False{}) <>
          (Lifetime.sig_not(last, dom_def_vec(nu, 1n+last, d)) <>
            build_checked_doms_only(nu, last, dt)))

def build_checked_atoms(+nu: Nat, +last: Nat,
    +atoms: List<&2, PartAtomSig(last)>,
    +doms: List<&2, PartDomSig(nu, last)>) -> List<&2, Lifetime.Sig(last)>:
  match atoms:
    case Nil{}: build_checked_doms_only(nu, last, doms)
    case a <> at:
      match doms:
        case Nil{}:
          complete_atom_vec(1n+last, False{}, a) <>
            (Lifetime.sig_not(last, atom_def_vec(1n+last, a)) <>
              (Lifetime.sig_const(last, False{}) <>
                build_checked_atoms(nu, last, at, Nil{})))
        case d <> dt:
          complete_atom_vec(1n+last, False{}, a) <>
            (Lifetime.sig_not(last, atom_def_vec(1n+last, a)) <>
              (Lifetime.sig_not(last, dom_def_vec(nu, 1n+last, d)) <>
                build_checked_atoms(nu, last, at, dt)))

# [impl->req~behavioral-qualification~1]
def checked_ctx(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>) -> Formula.ObsCtx<n, nu, last>:
  Formula.ObsCtx{
    part_trace(n, nu, last, pctx),
    build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
    complete_dom_list(nu, last, part_doms(n, nu, last, pctx))
  }

# ---------------------------------------------------------------------------
# 3. Source translation, strict definedness, mutant, checked lowering, anchors
# ---------------------------------------------------------------------------

def to_source_formula(+f: PFormula) -> Formula.SourceFormula:
  match f:
    case PAtom{id}: Formula.FAtom{Formula.AInTable{id}}
    case PTruth{}: Formula.FTruth{}
    case PNot{p}: Formula.FNot{to_source_formula(p)}
    case PAnd{p, q}: Formula.FAnd{to_source_formula(p), to_source_formula(q)}
    case POr{p, q}: Formula.FOr{to_source_formula(p), to_source_formula(q)}
    case PImplies{p, q}: Formula.FImplies{to_source_formula(p), to_source_formula(q)}
    case PIte{c, p, q}:
      Formula.FIte{to_source_formula(c), to_source_formula(p), to_source_formula(q)}
    case PNext{p}: Formula.FNext{to_source_formula(p)}
    case PEventually{p}: Formula.FEventually{to_source_formula(p)}
    case PAlways{p}: Formula.FAlways{to_source_formula(p)}
    case PUntil{p, q}: Formula.FUntil{to_source_formula(p), to_source_formula(q)}
    case PWeakUntil{p, q}: Formula.FWeakUntil{to_source_formula(p), to_source_formula(q)}
    case PPrevious{p}: Formula.FPrevious{to_source_formula(p)}
    case PWeakPrevious{p}: Formula.FWeakPrevious{to_source_formula(p)}
    case POnce{p}: Formula.FOnce{to_source_formula(p)}
    case PHistorically{p}: Formula.FHistorically{to_source_formula(p)}
    case PSince{p, q}: Formula.FSince{to_source_formula(p), to_source_formula(q)}
    case PTriggered{p, q}: Formula.FTriggered{to_source_formula(p), to_source_formula(q)}
    case PInitially{p}: Formula.FInitially{to_source_formula(p)}
    case PFinally{p}: Formula.FFinally{to_source_formula(p)}
    case PQuant{q, dom_id, body}:
      Formula.FQuant{q, Formula.DInTable{dom_id}, to_source_formula(body)}
    case PLetSet{dom_id, body}:
      Formula.FLetSet{Formula.DInTable{dom_id}, to_source_formula(body)}

# [impl->req~behavioral-formula-denotation~1]
def eval_total_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula) -> Lifetime.Sig(last):
  Formula.eval_sig(n, nu, last, ctx, sign, env, to_source_formula(f))

def eval_total_at(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
    eval_total_sig(n, nu, last, ctx, sign, env, f), t)

def eval_on_completed_sig(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +fallback: Bool, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula) -> Lifetime.Sig(last):
  eval_total_sig(n, nu, last, complete_ctx(n, nu, last, pctx, fallback), sign, env, f)

def eval_on_completed(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +fallback: Bool, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
    eval_on_completed_sig(n, nu, last, pctx, fallback, sign, env, f), t)

# Unified strict (sc = False{}) vs short-circuit mutant (sc = True{}) definedness.
def or_defined_comb(+n: Nat, +nu: Nat, +last: Nat, +sc: Bool,
    +pctx: PartCtx<n, nu, last>, +p: PFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +dp: NormLower.SigVec(last, m), +dq: NormLower.SigVec(last, m)) ->
    NormLower.SigVec(last, m):
  match sc:
    case False{}: Formula.zip_sig_and(last, m, dp, dq)
    case True{}:
      +vp: NormLower.SigVec(last, m) =
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          to_source_formula(p), True{}, m, envs)
      Formula.zip_sig_and(last, m, dp, Formula.zip_sig_or(last, m, vp, dq))

# Adopted D3 strict definedness when sc = False{} (Clafer/Behavioral/PartialObservation.lean).
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-past-formulas~1]
def defined_sig_vec_go(+sc: Bool, +n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +f: PFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) -> NormLower.SigVec(last, m):
  match f:
    case PAtom{id}:
      Formula.vec_repeat(Lifetime.Sig(last), m, atom_def_of(n, nu, last, pctx, id))
    case PTruth{}:
      Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))
    case PNot{p}:
      defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs)
    case PAnd{p, q}:
      Formula.zip_sig_and(last, m,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
        defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs))
    case POr{p, q}:
      or_defined_comb(n, nu, last, sc, pctx, p, m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
        defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs))
    case PImplies{p, q}:
      Formula.zip_sig_and(last, m,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
        defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs))
    case PIte{c, p, q}:
      Formula.zip_sig_and(last, m,
        defined_sig_vec_go(sc, n, nu, last, pctx, c, m, envs),
        Formula.zip_sig_and(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
          defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs)))
    case PNext{p}:
      Formula.map_life_next_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PEventually{p}:
      Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PAlways{p}:
      Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PUntil{p, q}:
      Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
          defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs)))
    case PWeakUntil{p, q}:
      Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
          defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs)))
    case PPrevious{p}:
      Formula.map_life_weak_previous_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PWeakPrevious{p}:
      Formula.map_life_weak_previous_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case POnce{p}:
      Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PHistorically{p}:
      Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PSince{p, q}:
      Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
          defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs)))
    case PTriggered{p, q}:
      Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs),
          defined_sig_vec_go(sc, n, nu, last, pctx, q, m, envs)))
    case PInitially{p}:
      Formula.map_initially_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PFinally{p}:
      Formula.map_finally_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec_go(sc, n, nu, last, pctx, p, m, envs))
    case PQuant{_, dom_id, body}:
      Formula.zip_sig_and(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
          defined_sig_vec_go(sc, n, nu, last, pctx, body, Nat.mul(m, nu),
            Formula.flat_quant_envs(nu, m, envs))))
    case PLetSet{dom_id, body}:
      Formula.zip_sig_and(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_let_sigs(last, m,
          defined_sig_vec_go(sc, n, nu, last, pctx, body, Nat.mul(m, 1n+last),
            Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
              Formula.DInTable{dom_id}, m, envs))))

def defined_sig_vec(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +f: PFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) -> NormLower.SigVec(last, m):
  defined_sig_vec_go(False{}, n, nu, last, pctx, f, m, envs)

# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-past-formulas~1]
def defined_sig(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula) -> Lifetime.Sig(last):
  Formula.vec1_head(Lifetime.Sig(last),
    defined_sig_vec(n, nu, last, pctx, f, 1n, FinLib.Cell{env, FinLib.VNil{}}))

def defined_at(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
    defined_sig(n, nu, last, pctx, env, f), t)

# [impl->req~behavioral-reference-atoms~1]
def satisfies_partial_sig(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula) -> Lifetime.Sig(last):
  Lifetime.sig_and(last,
    defined_sig(n, nu, last, pctx, env, f),
    eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, f))

# [impl->req~behavioral-reference-atoms~1]
def satisfies_partial_at(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula, +t: Nat) -> Bool:
  Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
    satisfies_partial_sig(n, nu, last, pctx, sign, env, f), t)

# Buggy short-circuit definedness for Candidate.bend mutation gate.
def short_circuit_defined_sig(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula) -> Lifetime.Sig(last):
  Formula.vec1_head(Lifetime.Sig(last),
    defined_sig_vec_go(True{}, n, nu, last, pctx, f, 1n, FinLib.Cell{env, FinLib.VNil{}}))

def short_circuit_satisfies_sig(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula) -> Lifetime.Sig(last):
  Lifetime.sig_and(last,
    short_circuit_defined_sig(n, nu, last, pctx, env, f),
    eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, f))

# Checked core lowering (matches Clafer/Behavioral/PartialLowering.lean).
def map_atom_val(+a: Formula.AtomRef) -> Formula.AtomRef:
  match a:
    case Formula.AInTable{id}: Formula.AInTable{triple(id)}
    case Formula.AConstFalse{}: Formula.AConstFalse{}
    case Formula.AConstTrue{}: Formula.AConstTrue{}
    case Formula.AIsLiveThis{}: Formula.AIsLiveThis{}
    case Formula.AIsLiveLocal{idx}: Formula.AIsLiveLocal{idx}
    case Formula.AStartsThis{}: Formula.AStartsThis{}
    case Formula.AEndsThis{}: Formula.AEndsThis{}
    case Formula.AParentPresent{}: Formula.AParentPresent{}
    case Formula.ALocalHasObj{idx, obj}: Formula.ALocalHasObj{idx, obj}
    case Formula.AInhabited{d}: Formula.AInhabited{d}
    case Formula.ADomEq{da, db}: Formula.ADomEq{da, db}
    case Formula.ADomSubset{da, db}: Formula.ADomSubset{da, db}

# [impl->req~behavioral-qualification~1]
def map_core_val(+c: Formula.CoreFormula) -> Formula.CoreFormula:
  match c:
    case Formula.CAtom{a}: Formula.CAtom{map_atom_val(a)}
    case Formula.CTruth{}: Formula.CTruth{}
    case Formula.CNot{p}: Formula.CNot{map_core_val(p)}
    case Formula.CAnd{p, q}: Formula.CAnd{map_core_val(p), map_core_val(q)}
    case Formula.COr{p, q}: Formula.COr{map_core_val(p), map_core_val(q)}
    case Formula.CNext{p}: Formula.CNext{map_core_val(p)}
    case Formula.CUntil{p, q}: Formula.CUntil{map_core_val(p), map_core_val(q)}
    case Formula.CWeakUntil{p, q}: Formula.CWeakUntil{map_core_val(p), map_core_val(q)}
    case Formula.CPrevious{p}: Formula.CPrevious{map_core_val(p)}
    case Formula.CSince{p, q}: Formula.CSince{map_core_val(p), map_core_val(q)}
    case Formula.CQuant{q, dom, body}: Formula.CQuant{q, dom, map_core_val(body)}
    case Formula.CLetSet{dom, body}: Formula.CLetSet{dom, map_core_val(body)}

# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-formulas~1]
def domain_source(+f: PFormula) -> Formula.SourceFormula:
  match f:
    case PAtom{id}: Formula.FNot{Formula.FAtom{Formula.AInTable{1n+triple(id)}}}
    case PTruth{}: Formula.FTruth{}
    case PNot{p}: domain_source(p)
    case PAnd{p, q}: Formula.FAnd{domain_source(p), domain_source(q)}
    case POr{p, q}: Formula.FAnd{domain_source(p), domain_source(q)}
    case PImplies{p, q}: Formula.FAnd{domain_source(p), domain_source(q)}
    case PIte{c, p, q}:
      Formula.FAnd{domain_source(c), Formula.FAnd{domain_source(p), domain_source(q)}}
    case PNext{p}: Formula.FNext{domain_source(p)}
    case PEventually{p}: Formula.FAlways{domain_source(p)}
    case PAlways{p}: Formula.FAlways{domain_source(p)}
    case PUntil{p, q}: Formula.FAlways{Formula.FAnd{domain_source(p), domain_source(q)}}
    case PWeakUntil{p, q}: Formula.FAlways{Formula.FAnd{domain_source(p), domain_source(q)}}
    case PPrevious{p}: Formula.FWeakPrevious{domain_source(p)}
    case PWeakPrevious{p}: Formula.FWeakPrevious{domain_source(p)}
    case POnce{p}: Formula.FHistorically{domain_source(p)}
    case PHistorically{p}: Formula.FHistorically{domain_source(p)}
    case PSince{p, q}: Formula.FHistorically{Formula.FAnd{domain_source(p), domain_source(q)}}
    case PTriggered{p, q}: Formula.FHistorically{Formula.FAnd{domain_source(p), domain_source(q)}}
    case PInitially{p}: Formula.FInitially{domain_source(p)}
    case PFinally{p}: Formula.FFinally{domain_source(p)}
    case PQuant{_, dom_id, body}:
      Formula.FAnd{
        Formula.FNot{Formula.FAtom{Formula.AInTable{2n+triple(dom_id)}}},
        Formula.FQuant{Formula.QAll{}, Formula.DInTable{dom_id}, domain_source(body)}}
    case PLetSet{dom_id, body}:
      Formula.FAnd{
        Formula.FNot{Formula.FAtom{Formula.AInTable{2n+triple(dom_id)}}},
        Formula.FLetSet{Formula.DInTable{dom_id}, domain_source(body)}}

# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-formulas~1]
def domain_core(+f: PFormula) -> Formula.CoreFormula:
  NormLower.lower(domain_source(f))

# [impl->req~behavioral-qualification~1]
def lowered_value_core(+f: PFormula) -> Formula.CoreFormula:
  map_core_val(NormLower.lower(to_source_formula(f)))

# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-formulas~1]
def checked_core(+f: PFormula) -> Formula.CoreFormula:
  Formula.CAnd{domain_core(f), lowered_value_core(f)}

# Birth and death anchor combinators (matches Clafer/Behavioral/Anchors.lean).
# [impl->req~behavioral-modifiers~1]
def at_births_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu),
    +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  Lifetime.sig_imp(last, Formula.starts_sig_of(n, nu, last, tr, x), a)

# [impl->req~behavioral-modifiers~1]
def at_deaths_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu),
    +a: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  Lifetime.sig_imp(last, Formula.ends_sig_of(n, nu, last, tr, x), a)

# ---------------------------------------------------------------------------
# 4. Theorem 15: undefined_neither_sign
# ---------------------------------------------------------------------------

def satisfies_partial_false_of_undef(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula, +t: Nat,
    hundef: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
               defined_sig(n, nu, last, pctx, env, f), t) == False{} : Bool}) ->
    {satisfies_partial_at(n, nu, last, pctx, sign, env, f, t) == False{} : Bool}:
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
  +ds: Lifetime.Sig(last) = defined_sig(n, nu, last, pctx, env, f)
  +vs: Lifetime.Sig(last) = eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, f)
  %Equal.sym(Bool, Lifetime.sig_at(last, lp, Lifetime.sig_and(last, ds, vs), t),
     Bool.and(Lifetime.sig_at(last, lp, ds, t), Lifetime.sig_at(last, lp, vs, t)),
     Lifetime.sig_at_and(last, lp, ds, vs, t)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Lifetime.sig_at(last, lp, ds, t), False{}, hundef) :
    {Bool.and(_, Lifetime.sig_at(last, lp, vs, t)) == False{} : Bool}
  {==}

# [proof->req~behavioral-reference-atoms~1]
def undefined_neither_sign(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula, +t: Nat,
    +hundef: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
                defined_sig(n, nu, last, pctx, env, f), t) == False{} : Bool}) ->
    Logic.And(
      {satisfies_partial_at(n, nu, last, pctx, True{}, env, f, t) == False{} : Bool},
      {satisfies_partial_at(n, nu, last, pctx, False{}, env, f, t) == False{} : Bool}):
  (satisfies_partial_false_of_undef(n, nu, last, pctx, True{}, env, f, t, hundef),
   satisfies_partial_false_of_undef(n, nu, last, pctx, False{}, env, f, t, hundef))

# ---------------------------------------------------------------------------
# 5. Theorem 16: total_agrees_partial
# ---------------------------------------------------------------------------

def imp_true_r(+b: Bool) -> {Logic.imp_bool(b, True{}) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def imp_of_true(+p: Bool, -q: Bool, hq: {q == True{} : Bool}) ->
    {Logic.imp_bool(p, q) == True{} : Bool}:
  %Equal.sym(Bool, q, True{}, hq) : {Logic.imp_bool(p, _) == True{} : Bool}
  imp_true_r(p)

def vec_and_true_l(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_and(k, Lifetime.vec_const(k, True{}), xs) == xs : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{hx, tx}:
          Equal.cong(FinLib.Vec(Bool, kp), FinLib.Vec(Bool, 1n+kp), r => FinLib.Cell{hx, r},
            Lifetime.vec_and(kp, Lifetime.vec_const(kp, True{}), tx), tx, vec_and_true_l(kp, tx))

def vec_and_true_r(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_and(k, xs, Lifetime.vec_const(k, True{})) == xs : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Bool.and(hx, True{}), hx,
            Lifetime.vec_and(kp, tx, Lifetime.vec_const(kp, True{})), tx,
            Lifetime.bool_and_true_r(hx), vec_and_true_r(kp, tx))

def vec_not_not(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_not(k, Lifetime.vec_not(k, xs)) == xs : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Bool.not(Bool.not(hx)), hx,
            Lifetime.vec_not(kp, Lifetime.vec_not(kp, tx)), tx,
            Lifetime.bool_not_not(hx), vec_not_not(kp, tx))

def vec_imp_true_r(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_imp(k, xs, Lifetime.vec_const(k, True{})) == Lifetime.vec_const(k, True{}) :
     FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Logic.imp_bool(hx, True{}), True{},
            Lifetime.vec_imp(kp, tx, Lifetime.vec_const(kp, True{})),
            Lifetime.vec_const(kp, True{}), imp_true_r(hx), vec_imp_true_r(kp, tx))

def vec_all_true_const(+k: Nat) ->
    {FinLib.vec_all_true(k, Lifetime.vec_const(k, True{})) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp: vec_all_true_const(kp)

def complete_lift_atom_vec(+m: Nat, +fb: Bool, +xs: FinLib.Vec(Bool, m)) ->
    {complete_atom_vec(m, fb, lift_some_vec(Bool, m, xs)) == xs : FinLib.Vec(Bool, m)}:
  match m:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(Bool, mp), FinLib.Vec(Bool, 1n+mp), r => FinLib.Cell{hd, r},
            complete_atom_vec(mp, fb, lift_some_vec(Bool, mp, tl)), tl,
            complete_lift_atom_vec(mp, fb, tl))

def complete_lift_atoms(+last: Nat, +fb: Bool, +xs: List<&2, Lifetime.Sig(last)>) ->
    {complete_atom_list(last, fb, lift_some_atoms(last, xs)) == xs :
     List<&2, Lifetime.Sig(last)>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      NormLower.bin_congr(Lifetime.Sig(last), List<&2, Lifetime.Sig(last)>,
        List<&2, Lifetime.Sig(last)>,
        complete_atom_vec(1n+last, fb, lift_some_vec(Bool, 1n+last, h)), h,
        complete_atom_list(last, fb, lift_some_atoms(last, t)), t,
        complete_lift_atom_vec(1n+last, fb, h), complete_lift_atoms(last, fb, t),
        a => b => a <> b)

def complete_lift_dom_vec(+nu: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {complete_dom_vec(nu, m, lift_some_vec(FinLib.Vec(Bool, nu), m, xs)) == xs :
     FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), mp), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+mp),
            r => FinLib.Cell{hd, r},
            complete_dom_vec(nu, mp, lift_some_vec(FinLib.Vec(Bool, nu), mp, tl)), tl,
            complete_lift_dom_vec(nu, mp, tl))

def complete_lift_doms(+nu: Nat, +last: Nat,
    +xs: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>) ->
    {complete_dom_list(nu, last, lift_some_doms(nu, last, xs)) == xs :
     List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
        List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
        complete_dom_vec(nu, 1n+last, lift_some_vec(FinLib.Vec(Bool, nu), 1n+last, h)), h,
        complete_dom_list(nu, last, lift_some_doms(nu, last, t)), t,
        complete_lift_dom_vec(nu, 1n+last, h), complete_lift_doms(nu, last, t),
        a => b => a <> b)

def complete_of_total_ctx(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +fb: Bool) ->
    {complete_ctx(n, nu, last, of_total_ctx(n, nu, last, ctx), fb) == ctx :
     Formula.ObsCtx<n, nu, last>}:
  match ctx:
    case Formula.ObsCtx{tr, atbl, dtbl}:
      NormLower.bin_congr(List<&2, Lifetime.Sig(last)>,
        List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
        Formula.ObsCtx<n, nu, last>,
        complete_atom_list(last, fb, lift_some_atoms(last, atbl)), atbl,
        complete_dom_list(nu, last, lift_some_doms(nu, last, dtbl)), dtbl,
        complete_lift_atoms(last, fb, atbl), complete_lift_doms(nu, last, dtbl),
        a => d => Formula.ObsCtx{tr, a, d})

def atom_def_lift_vec(+m: Nat, +xs: FinLib.Vec(Bool, m)) ->
    {atom_def_vec(m, lift_some_vec(Bool, m, xs)) == Lifetime.vec_const(m, True{}) :
     FinLib.Vec(Bool, m)}:
  match m:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, tl}:
          Equal.cong(FinLib.Vec(Bool, mp), FinLib.Vec(Bool, 1n+mp), r => FinLib.Cell{True{}, r},
            atom_def_vec(mp, lift_some_vec(Bool, mp, tl)), Lifetime.vec_const(mp, True{}),
            atom_def_lift_vec(mp, tl))

def atom_def_repeat_some(+m: Nat, +b: Bool) ->
    {atom_def_vec(m, Formula.vec_repeat(Maybe<&2, Bool>, m, Some{b})) ==
     Lifetime.vec_const(m, True{}) : FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(FinLib.Vec(Bool, mp), FinLib.Vec(Bool, 1n+mp), r => FinLib.Cell{True{}, r},
        atom_def_vec(mp, Formula.vec_repeat(Maybe<&2, Bool>, mp, Some{b})),
        Lifetime.vec_const(mp, True{}), atom_def_repeat_some(mp, b))

def atom_def_of_total(+last: Nat, +xs: List<&2, Lifetime.Sig(last)>, +id: Nat) ->
    {atom_def_vec(1n+last, nth_part_atom(last, lift_some_atoms(last, xs), id)) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  match xs id:
    case Nil{} _: atom_def_repeat_some(1n+last, False{})
    case h <> _ 0n: atom_def_lift_vec(1n+last, h)
    case _ <> t 1n+p: atom_def_of_total(last, t, p)

def dom_def_lift_vec(+nu: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {dom_def_vec(nu, m, lift_some_vec(FinLib.Vec(Bool, nu), m, xs)) ==
     Lifetime.vec_const(m, True{}) : FinLib.Vec(Bool, m)}:
  match m:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, tl}:
          Equal.cong(FinLib.Vec(Bool, mp), FinLib.Vec(Bool, 1n+mp), r => FinLib.Cell{True{}, r},
            dom_def_vec(nu, mp, lift_some_vec(FinLib.Vec(Bool, nu), mp, tl)),
            Lifetime.vec_const(mp, True{}), dom_def_lift_vec(nu, mp, tl))

def dom_def_repeat_some(+nu: Nat, +m: Nat, +v: FinLib.Vec(Bool, nu)) ->
    {dom_def_vec(nu, m, Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, m, Some{v})) ==
     Lifetime.vec_const(m, True{}) : FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Equal.cong(FinLib.Vec(Bool, mp), FinLib.Vec(Bool, 1n+mp), r => FinLib.Cell{True{}, r},
        dom_def_vec(nu, mp, Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, mp, Some{v})),
        Lifetime.vec_const(mp, True{}), dom_def_repeat_some(nu, mp, v))

def dom_def_of_total(+nu: Nat, +last: Nat,
    +xs: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>, +id: Nat) ->
    {dom_def_vec(nu, 1n+last, nth_part_dom(nu, last, lift_some_doms(nu, last, xs), id)) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  match xs id:
    case Nil{} _: dom_def_repeat_some(nu, 1n+last, Lifetime.vec_const(nu, False{}))
    case h <> _ 0n: dom_def_lift_vec(nu, 1n+last, h)
    case _ <> t 1n+p: dom_def_of_total(nu, last, t, p)

def life_next_const_true(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Lifetime.life_next_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), k, t) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.life_next(last, lp, P, Lifetime.sig_const(last, True{}), t), True{},
        Lifetime.life_next_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), kp, 1n+t),
        Lifetime.vec_const(kp, True{}),
        imp_of_true(Lifetime.sig_at(last, lp, P, 1n+t),
          Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), 1n+t),
          Lifetime.sig_at_const(last, lp, True{}, 1n+t)),
        life_next_const_true(last, lp, P, kp, 1n+t))

def life_always_within_true(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +fuel: Nat, +t: Nat) ->
    {Lifetime.life_always_within(last, lp, P, Lifetime.sig_const(last, True{}), fuel, t) ==
     True{} : Bool}:
  match fuel:
    case 0n:
      imp_of_true(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), t),
        Lifetime.sig_at_const(last, lp, True{}, t))
    case 1n+f:
      imp_of_true(Lifetime.sig_at(last, lp, P, t),
        Bool.and(Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), t),
          Lifetime.life_always_within(last, lp, P, Lifetime.sig_const(last, True{}), f, 1n+t)),
        Logic.and_join(
          Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), t),
          Lifetime.life_always_within(last, lp, P, Lifetime.sig_const(last, True{}), f, 1n+t),
          Lifetime.sig_at_const(last, lp, True{}, t),
          life_always_within_true(last, lp, P, f, 1n+t)))

def life_always_const_true(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Lifetime.life_always_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), k, t) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.life_always(last, lp, P, Lifetime.sig_const(last, True{}), t), True{},
        Lifetime.life_always_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), kp, 1n+t),
        Lifetime.vec_const(kp, True{}),
        life_always_within_true(last, lp, P, last, t),
        life_always_const_true(last, lp, P, kp, 1n+t))

def life_weak_prev_true_at(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last), +t: Nat) ->
    {Past.life_weak_previous(last, lp, P, Lifetime.sig_const(last, True{}), t) == True{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      imp_of_true(Lifetime.sig_at(last, lp, P, p),
        Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), p),
        Lifetime.sig_at_const(last, lp, True{}, p))

def life_weak_prev_const_true(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Formula.life_weak_previous_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), k, t) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Past.life_weak_previous(last, lp, P, Lifetime.sig_const(last, True{}), t), True{},
        Formula.life_weak_previous_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), kp, 1n+t),
        Lifetime.vec_const(kp, True{}),
        life_weak_prev_true_at(last, lp, P, t),
        life_weak_prev_const_true(last, lp, P, kp, 1n+t))

def life_hist_true_at(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last), +t: Nat) ->
    {Past.life_historically(last, lp, P, Lifetime.sig_const(last, True{}), t) == True{} : Bool}:
  match t:
    case 0n:
      imp_of_true(Lifetime.sig_at(last, lp, P, 0n),
        Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), 0n),
        Lifetime.sig_at_const(last, lp, True{}, 0n))
    case 1n+p:
      imp_of_true(Lifetime.sig_at(last, lp, P, 1n+p),
        Bool.and(Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), 1n+p),
          Past.life_historically(last, lp, P, Lifetime.sig_const(last, True{}), p)),
        Logic.and_join(
          Lifetime.sig_at(last, lp, Lifetime.sig_const(last, True{}), 1n+p),
          Past.life_historically(last, lp, P, Lifetime.sig_const(last, True{}), p),
          Lifetime.sig_at_const(last, lp, True{}, 1n+p),
          life_hist_true_at(last, lp, P, p)))

def life_hist_const_true(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Formula.life_historically_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), k, t) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Past.life_historically(last, lp, P, Lifetime.sig_const(last, True{}), t), True{},
        Formula.life_historically_sig_from(last, lp, P, Lifetime.sig_const(last, True{}), kp, 1n+t),
        Lifetime.vec_const(kp, True{}),
        life_hist_true_at(last, lp, P, t),
        life_hist_const_true(last, lp, P, kp, 1n+t))

def zip_and_repeat_true(+last: Nat, +m: Nat) ->
    {Formula.zip_sig_and(last, m,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
        Lifetime.sig_and(last, Lifetime.sig_const(last, True{}), Lifetime.sig_const(last, True{})),
        Lifetime.sig_const(last, True{}),
        Formula.zip_sig_and(last, mp,
          Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
          Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
        Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
        vec_and_true_l(1n+last, Lifetime.sig_const(last, True{})),
        zip_and_repeat_true(last, mp))

def map_life_next_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_life_next_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_life_next_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            life_next_const_true(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              1n+last, 0n),
            map_life_next_repeat_true(n, nu, last, tr, mp, te))

def map_life_always_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_life_always_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Lifetime.life_always_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_life_always_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            life_always_const_true(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              1n+last, 0n),
            map_life_always_repeat_true(n, nu, last, tr, mp, te))

def map_life_weak_prev_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_life_weak_previous_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Formula.life_weak_previous_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_life_weak_previous_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            life_weak_prev_const_true(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              1n+last, 0n),
            map_life_weak_prev_repeat_true(n, nu, last, tr, mp, te))

def map_life_hist_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_life_historically_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Formula.life_historically_sig(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_life_historically_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            life_hist_const_true(last, Trace.trace_loop(n, nu, last, tr),
              Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e)),
              1n+last, 0n),
            map_life_hist_repeat_true(n, nu, last, tr, mp, te))

def map_initially_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_initially_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Lifetime.sig_imp(last,
              Formula.starts_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_initially_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            vec_imp_true_r(1n+last,
              Formula.starts_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e))),
            map_initially_repeat_true(n, nu, last, tr, mp, te))

def map_finally_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.map_finally_sig(n, nu, last, tr, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Lifetime.sig_imp(last,
              Formula.ends_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e)),
              Lifetime.sig_const(last, True{})),
            Lifetime.sig_const(last, True{}),
            Formula.map_finally_sig(n, nu, last, tr, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            vec_imp_true_r(1n+last,
              Formula.ends_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e))),
            map_finally_repeat_true(n, nu, last, tr, mp, te))

def vec_take_repeat(-A: Data, +a: Nat, +b: Nat, +x: A) ->
    {Formula.vec_take(A, a, b, Formula.vec_repeat(A, Nat.add(a, b), x)) ==
     Formula.vec_repeat(A, a, x) : FinLib.Vec(A, a)}:
  match a:
    case 0n: {==}
    case 1n+ap:
      Equal.cong(FinLib.Vec(A, ap), FinLib.Vec(A, 1n+ap), r => FinLib.Cell{x, r},
        Formula.vec_take(A, ap, b, Formula.vec_repeat(A, Nat.add(ap, b), x)),
        Formula.vec_repeat(A, ap, x), vec_take_repeat(A, ap, b, x))

def vec_drop_repeat(-A: Data, +a: Nat, +b: Nat, +x: A) ->
    {Formula.vec_drop(A, a, b, Formula.vec_repeat(A, Nat.add(a, b), x)) ==
     Formula.vec_repeat(A, b, x) : FinLib.Vec(A, b)}:
  match a:
    case 0n: {==}
    case 1n+ap: vec_drop_repeat(A, ap, b, x)

def col_at_slot_repeat_true(+last: Nat, +k: Nat, +s: FinLib.At(1n+last)) ->
    {Formula.col_at_slot(last, k,
       Formula.vec_repeat(Lifetime.Sig(last), k, Lifetime.sig_const(last, True{})), s) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        FinLib.get(Bool, 1n+last, Lifetime.sig_const(last, True{}), s), True{},
        Formula.col_at_slot(last, kp,
          Formula.vec_repeat(Lifetime.Sig(last), kp, Lifetime.sig_const(last, True{})), s),
        Lifetime.vec_const(kp, True{}),
        Lifetime.get_vec_const(1n+last, True{}, s), col_at_slot_repeat_true(last, kp, s))

def reduce_qall_repeat_true(+nu: Nat, +last: Nat, +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k)) ->
    {Formula.reduce_quant_go(nu, last, Formula.QAll{},
       Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})), k, dms, idxs) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match dms idxs:
        case FinLib.Cell{dm, t_dm} FinLib.Cell{ix, t_ix}:
          +hd: {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm,
                  Formula.col_at_slot(last, nu,
                    Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})), ix))) ==
                True{} : Bool} =
            %Equal.sym(FinLib.Vec(Bool, nu),
               Formula.col_at_slot(last, nu,
                 Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})), ix),
               Lifetime.vec_const(nu, True{}),
               col_at_slot_repeat_true(last, nu, ix)) :
              {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, _)) == True{} : Bool}
            %Equal.sym(FinLib.Vec(Bool, nu),
               Lifetime.vec_imp(nu, dm, Lifetime.vec_const(nu, True{})),
               Lifetime.vec_const(nu, True{}), vec_imp_true_r(nu, dm)) :
              {FinLib.vec_all_true(nu, _) == True{} : Bool}
            vec_all_true_const(nu)
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Formula.quant_eval_mask(nu, Formula.QAll{}, dm,
              Formula.col_at_slot(last, nu,
                Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})), ix)),
            True{},
            Formula.reduce_quant_go(nu, last, Formula.QAll{},
              Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})),
              kp, t_dm, t_ix),
            Lifetime.vec_const(kp, True{}), hd,
            reduce_qall_repeat_true(nu, last, kp, t_dm, t_ix))

def unflat_qall_repeat_true(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +dom: Formula.DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, m, envs,
       Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(m, nu), Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          %Equal.sym(NormLower.SigVec(last, nu),
             Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu),
               Formula.vec_repeat(Lifetime.Sig(last), Nat.add(nu, Nat.mul(mp, nu)),
                 Lifetime.sig_const(last, True{}))),
             Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})),
             vec_take_repeat(Lifetime.Sig(last), nu, Nat.mul(mp, nu),
               Lifetime.sig_const(last, True{}))) :
            {FinLib.Cell{
               Formula.reduce_quant_go(nu, last, Formula.QAll{}, _, 1n+last,
                 Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
               Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, mp, te,
                 Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu),
                   Formula.vec_repeat(Lifetime.Sig(last), Nat.add(nu, Nat.mul(mp, nu)),
                     Lifetime.sig_const(last, True{}))))} ==
             Formula.vec_repeat(Lifetime.Sig(last), 1n+mp, Lifetime.sig_const(last, True{})) :
             NormLower.SigVec(last, 1n+mp)}
          %Equal.sym(NormLower.SigVec(last, Nat.mul(mp, nu)),
             Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu),
               Formula.vec_repeat(Lifetime.Sig(last), Nat.add(nu, Nat.mul(mp, nu)),
                 Lifetime.sig_const(last, True{}))),
             Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(mp, nu),
               Lifetime.sig_const(last, True{})),
             vec_drop_repeat(Lifetime.Sig(last), nu, Nat.mul(mp, nu),
               Lifetime.sig_const(last, True{}))) :
            {FinLib.Cell{
               Formula.reduce_quant_go(nu, last, Formula.QAll{},
                 Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})),
                 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
               Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, mp, te, _)} ==
             Formula.vec_repeat(Lifetime.Sig(last), 1n+mp, Lifetime.sig_const(last, True{})) :
             NormLower.SigVec(last, 1n+mp)}
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Formula.reduce_quant_go(nu, last, Formula.QAll{},
              Formula.vec_repeat(Lifetime.Sig(last), nu, Lifetime.sig_const(last, True{})),
              1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
            Lifetime.sig_const(last, True{}),
            Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, mp, te,
              Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(mp, nu),
                Lifetime.sig_const(last, True{}))),
            Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
            reduce_qall_repeat_true(nu, last, 1n+last,
              Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
            unflat_qall_repeat_true(n, nu, last, ctx, dom, mp, te))

def diag_sig_go_repeat_true(+last: Nat, +k: Nat, +idxs: FinLib.Vec(FinLib.At(1n+last), k)) ->
    {Formula.diag_sig_go(last, k,
       Formula.vec_repeat(Lifetime.Sig(last), k, Lifetime.sig_const(last, True{})), idxs) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match idxs:
        case FinLib.Cell{ix, t_ix}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            FinLib.get(Bool, 1n+last, Lifetime.sig_const(last, True{}), ix), True{},
            Formula.diag_sig_go(last, kp,
              Formula.vec_repeat(Lifetime.Sig(last), kp, Lifetime.sig_const(last, True{})), t_ix),
            Lifetime.vec_const(kp, True{}),
            Lifetime.get_vec_const(1n+last, True{}, ix),
            diag_sig_go_repeat_true(last, kp, t_ix))

def unflat_let_repeat_true(+last: Nat, +m: Nat) ->
    {Formula.unflat_let_sigs(last, m,
       Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(m, 1n+last),
         Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      %Equal.sym(NormLower.SigVec(last, 1n+last),
         Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last),
           Formula.vec_repeat(Lifetime.Sig(last), Nat.add(1n+last, Nat.mul(mp, 1n+last)),
             Lifetime.sig_const(last, True{}))),
         Formula.vec_repeat(Lifetime.Sig(last), 1n+last, Lifetime.sig_const(last, True{})),
         vec_take_repeat(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last),
           Lifetime.sig_const(last, True{}))) :
        {FinLib.Cell{
           Formula.diag_sig(last, _),
           Formula.unflat_let_sigs(last, mp,
             Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last),
               Formula.vec_repeat(Lifetime.Sig(last), Nat.add(1n+last, Nat.mul(mp, 1n+last)),
                 Lifetime.sig_const(last, True{}))))} ==
         Formula.vec_repeat(Lifetime.Sig(last), 1n+mp, Lifetime.sig_const(last, True{})) :
         NormLower.SigVec(last, 1n+mp)}
      %Equal.sym(NormLower.SigVec(last, Nat.mul(mp, 1n+last)),
         Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last),
           Formula.vec_repeat(Lifetime.Sig(last), Nat.add(1n+last, Nat.mul(mp, 1n+last)),
             Lifetime.sig_const(last, True{}))),
         Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(mp, 1n+last),
           Lifetime.sig_const(last, True{})),
         vec_drop_repeat(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last),
           Lifetime.sig_const(last, True{}))) :
        {FinLib.Cell{
           Formula.diag_sig(last,
             Formula.vec_repeat(Lifetime.Sig(last), 1n+last, Lifetime.sig_const(last, True{}))),
           Formula.unflat_let_sigs(last, mp, _)} ==
         Formula.vec_repeat(Lifetime.Sig(last), 1n+mp, Lifetime.sig_const(last, True{})) :
         NormLower.SigVec(last, 1n+mp)}
      FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
        Formula.diag_sig(last,
          Formula.vec_repeat(Lifetime.Sig(last), 1n+last, Lifetime.sig_const(last, True{}))),
        Lifetime.sig_const(last, True{}),
        Formula.unflat_let_sigs(last, mp,
          Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(mp, 1n+last),
            Lifetime.sig_const(last, True{}))),
        Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{})),
        diag_sig_go_repeat_true(last, 1n+last, FinLib.indices(1n+last)),
        unflat_let_repeat_true(last, mp))

def zip_and_true_step(+last: Nat, +m: Nat,
    -xs: NormLower.SigVec(last, m), -ys: NormLower.SigVec(last, m),
    hx: {xs == Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
         NormLower.SigVec(last, m)},
    hy: {ys == Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
         NormLower.SigVec(last, m)}) ->
    {Formula.zip_sig_and(last, m, xs, ys) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  %Equal.sym(NormLower.SigVec(last, m), xs,
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})), hx) :
    {Formula.zip_sig_and(last, m, _, ys) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}
  %Equal.sym(NormLower.SigVec(last, m), ys,
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})), hy) :
    {Formula.zip_sig_and(last, m,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})), _) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}
  zip_and_repeat_true(last, m)

def unary_true_step(-A: Data, -B: Data, -op: A -> B, -x: A, -y: A, -z: B,
    hx: {x == y : A}, hop: {op(y) == z : B}) -> {op(x) == z : B}:
  %Equal.sym(A, x, y, hx) : {op(_) == z : B}
  hop

def total_defined_vec(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +f: PFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), f, m, envs) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})) :
     NormLower.SigVec(last, m)}:
  match f:
    case PAtom{id}:
      Equal.cong(Lifetime.Sig(last), NormLower.SigVec(last, m),
        s => Formula.vec_repeat(Lifetime.Sig(last), m, s),
        atom_def_of(n, nu, last, of_total_ctx(n, nu, last, ctx), id),
        Lifetime.sig_const(last, True{}),
        atom_def_of_total(last, Formula.obs_atom_tbl(n, nu, last, ctx), id))
    case PTruth{}: {==}
    case PNot{p}: total_defined_vec(n, nu, last, ctx, p, m, envs)
    case PAnd{p, q}:
      zip_and_true_step(last, m,
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        total_defined_vec(n, nu, last, ctx, q, m, envs))
    case POr{p, q}:
      zip_and_true_step(last, m,
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        total_defined_vec(n, nu, last, ctx, q, m, envs))
    case PImplies{p, q}:
      zip_and_true_step(last, m,
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        total_defined_vec(n, nu, last, ctx, q, m, envs))
    case PIte{c, p, q}:
      zip_and_true_step(last, m,
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), c, m, envs),
        Formula.zip_sig_and(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs)),
        total_defined_vec(n, nu, last, ctx, c, m, envs),
        zip_and_true_step(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
          total_defined_vec(n, nu, last, ctx, p, m, envs),
          total_defined_vec(n, nu, last, ctx, q, m, envs)))
    case PNext{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_next_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PEventually{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_always_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PAlways{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_always_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PUntil{p, q}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        Formula.zip_sig_and(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs)),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        zip_and_true_step(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
          total_defined_vec(n, nu, last, ctx, p, m, envs),
          total_defined_vec(n, nu, last, ctx, q, m, envs)),
        map_life_always_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PWeakUntil{p, q}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        Formula.zip_sig_and(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs)),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        zip_and_true_step(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
          total_defined_vec(n, nu, last, ctx, p, m, envs),
          total_defined_vec(n, nu, last, ctx, q, m, envs)),
        map_life_always_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PPrevious{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_weak_prev_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PWeakPrevious{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_weak_prev_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case POnce{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_hist_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PHistorically{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_life_hist_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PSince{p, q}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        Formula.zip_sig_and(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs)),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        zip_and_true_step(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
          total_defined_vec(n, nu, last, ctx, p, m, envs),
          total_defined_vec(n, nu, last, ctx, q, m, envs)),
        map_life_hist_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PTriggered{p, q}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        Formula.zip_sig_and(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs)),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        zip_and_true_step(last, m,
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
          defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), q, m, envs),
          total_defined_vec(n, nu, last, ctx, p, m, envs),
          total_defined_vec(n, nu, last, ctx, q, m, envs)),
        map_life_hist_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PInitially{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_initially_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PFinally{p}:
      unary_true_step(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), p, m, envs),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        total_defined_vec(n, nu, last, ctx, p, m, envs),
        map_finally_repeat_true(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs))
    case PQuant{_, dom_id, body}:
      +pt: PartCtx<n, nu, last> = of_total_ctx(n, nu, last, ctx)
      +cctx: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pt, False{})
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      zip_and_true_step(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pt, dom_id)),
        Formula.unflat_quant_sigs(n, nu, last, cctx, Formula.QAll{}, Formula.DInTable{dom_id},
          m, envs, defined_sig_vec(n, nu, last, pt, body, Nat.mul(m, nu), qenvs)),
        Equal.cong(Lifetime.Sig(last), NormLower.SigVec(last, m),
          s => Formula.vec_repeat(Lifetime.Sig(last), m, s),
          dom_def_of(n, nu, last, pt, dom_id), Lifetime.sig_const(last, True{}),
          dom_def_of_total(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)),
        unary_true_step(NormLower.SigVec(last, Nat.mul(m, nu)), NormLower.SigVec(last, m),
          xs => Formula.unflat_quant_sigs(n, nu, last, cctx, Formula.QAll{},
                  Formula.DInTable{dom_id}, m, envs, xs),
          defined_sig_vec(n, nu, last, pt, body, Nat.mul(m, nu), qenvs),
          Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(m, nu), Lifetime.sig_const(last, True{})),
          Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
          total_defined_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs),
          unflat_qall_repeat_true(n, nu, last, cctx, Formula.DInTable{dom_id}, m, envs)))
    case PLetSet{dom_id, body}:
      +pt: PartCtx<n, nu, last> = of_total_ctx(n, nu, last, ctx)
      +cctx: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pt, False{})
      +lenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, cctx, Formula.DInTable{dom_id}, m, envs)
      zip_and_true_step(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pt, dom_id)),
        Formula.unflat_let_sigs(last, m,
          defined_sig_vec(n, nu, last, pt, body, Nat.mul(m, 1n+last), lenvs)),
        Equal.cong(Lifetime.Sig(last), NormLower.SigVec(last, m),
          s => Formula.vec_repeat(Lifetime.Sig(last), m, s),
          dom_def_of(n, nu, last, pt, dom_id), Lifetime.sig_const(last, True{}),
          dom_def_of_total(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)),
        unary_true_step(NormLower.SigVec(last, Nat.mul(m, 1n+last)), NormLower.SigVec(last, m),
          xs => Formula.unflat_let_sigs(last, m, xs),
          defined_sig_vec(n, nu, last, pt, body, Nat.mul(m, 1n+last), lenvs),
          Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(m, 1n+last),
            Lifetime.sig_const(last, True{})),
          Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
          total_defined_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs),
          unflat_let_repeat_true(last, m)))

# [proof->req~behavioral-reference-atoms~1]
def total_defined(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula) ->
    {defined_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), env, f) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  Equal.cong(NormLower.SigVec(last, 1n), Lifetime.Sig(last),
    v => Formula.vec1_head(Lifetime.Sig(last), v),
    defined_sig_vec(n, nu, last, of_total_ctx(n, nu, last, ctx), f, 1n,
      FinLib.Cell{env, FinLib.VNil{}}),
    Formula.vec_repeat(Lifetime.Sig(last), 1n, Lifetime.sig_const(last, True{})),
    total_defined_vec(n, nu, last, ctx, f, 1n, FinLib.Cell{env, FinLib.VNil{}}))

# [proof->req~behavioral-reference-atoms~1]
def total_agrees_partial(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula) ->
    Logic.And(
      {defined_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), env, f) ==
       Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
      {satisfies_partial_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), sign, env, f) ==
       eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}):
  +hdef: {defined_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), env, f) ==
          Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)} =
    total_defined(n, nu, last, ctx, env, f)
  +hval: {eval_on_completed_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), False{}, sign, env, f) ==
          eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)} =
    Equal.cong(Formula.ObsCtx<n, nu, last>, Lifetime.Sig(last),
      c => eval_total_sig(n, nu, last, c, sign, env, f),
      complete_ctx(n, nu, last, of_total_ctx(n, nu, last, ctx), False{}), ctx,
      complete_of_total_ctx(n, nu, last, ctx, False{}))
  +hsat: {satisfies_partial_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), sign, env, f) ==
          eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)} =
    %Equal.sym(Lifetime.Sig(last),
       defined_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), env, f),
       Lifetime.sig_const(last, True{}), hdef) :
      {Lifetime.sig_and(last, _,
         eval_on_completed_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), False{}, sign, env, f)) ==
       eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}
    %Equal.sym(Lifetime.Sig(last),
       eval_on_completed_sig(n, nu, last, of_total_ctx(n, nu, last, ctx), False{}, sign, env, f),
       eval_total_sig(n, nu, last, ctx, sign, env, f), hval) :
      {Lifetime.sig_and(last, Lifetime.sig_const(last, True{}), _) ==
       eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}
    vec_and_true_l(1n+last, eval_total_sig(n, nu, last, ctx, sign, env, f))
  (hdef, hsat)

# ---------------------------------------------------------------------------
# 6. Theorem 18: checked_core_agrees
# ---------------------------------------------------------------------------

def nth_doms_only_lane0(+nu: Nat, +last: Nat,
    +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_doms_only(nu, last, doms), triple(id)) ==
     Lifetime.sig_const(last, False{}) : Lifetime.Sig(last)}:
  match doms id:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case _ <> dt 1n+kp: nth_doms_only_lane0(nu, last, dt, kp)

def nth_checked_val(+nu: Nat, +last: Nat,
    +atoms: List<&2, PartAtomSig(last)>, +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_atoms(nu, last, atoms, doms), triple(id)) ==
     Formula.nth_sig(last, complete_atom_list(last, False{}, atoms), id) : Lifetime.Sig(last)}:
  match atoms:
    case Nil{}: nth_doms_only_lane0(nu, last, doms, id)
    case _ <> at:
      match doms id:
        case Nil{} 0n: {==}
        case Nil{} 1n+kp: nth_checked_val(nu, last, at, Nil{}, kp)
        case _ <> _ 0n: {==}
        case _ <> dt 1n+kp: nth_checked_val(nu, last, at, dt, kp)

def nth_doms_only_lane1(+nu: Nat, +last: Nat,
    +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_doms_only(nu, last, doms), 1n+triple(id)) ==
     Lifetime.sig_const(last, False{}) : Lifetime.Sig(last)}:
  match doms id:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case _ <> dt 1n+kp: nth_doms_only_lane1(nu, last, dt, kp)

def sig_not_repeat_some_atom(+last: Nat) ->
    {Lifetime.sig_const(last, False{}) ==
     Lifetime.sig_not(last,
       atom_def_vec(1n+last, Formula.vec_repeat(Maybe<&2, Bool>, 1n+last, Some{False{}}))) :
     Lifetime.Sig(last)}:
  %Equal.sym(Lifetime.Sig(last),
     atom_def_vec(1n+last, Formula.vec_repeat(Maybe<&2, Bool>, 1n+last, Some{False{}})),
     Lifetime.sig_const(last, True{}), atom_def_repeat_some(1n+last, False{})) :
    {Lifetime.sig_const(last, False{}) == Lifetime.sig_not(last, _) : Lifetime.Sig(last)}
  Equal.sym(Lifetime.Sig(last), Lifetime.sig_not(last, Lifetime.sig_const(last, True{})),
    Lifetime.sig_const(last, False{}), NormLower.vec_not_const_true(1n+last))

def nth_checked_atom_undef(+nu: Nat, +last: Nat,
    +atoms: List<&2, PartAtomSig(last)>, +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_atoms(nu, last, atoms, doms), 1n+triple(id)) ==
     Lifetime.sig_not(last, atom_def_vec(1n+last, nth_part_atom(last, atoms, id))) :
     Lifetime.Sig(last)}:
  match atoms:
    case Nil{}:
      Equal.trans(Lifetime.Sig(last),
        Formula.nth_sig(last, build_checked_doms_only(nu, last, doms), 1n+triple(id)),
        Lifetime.sig_const(last, False{}),
        Lifetime.sig_not(last,
          atom_def_vec(1n+last, Formula.vec_repeat(Maybe<&2, Bool>, 1n+last, Some{False{}}))),
        nth_doms_only_lane1(nu, last, doms, id),
        sig_not_repeat_some_atom(last))
    case _ <> at:
      match doms id:
        case Nil{} 0n: {==}
        case Nil{} 1n+kp: nth_checked_atom_undef(nu, last, at, Nil{}, kp)
        case _ <> _ 0n: {==}
        case _ <> dt 1n+kp: nth_checked_atom_undef(nu, last, at, dt, kp)

def sig_not_repeat_some_dom(+nu: Nat, +last: Nat) ->
    {Lifetime.sig_const(last, False{}) ==
     Lifetime.sig_not(last,
       dom_def_vec(nu, 1n+last,
         Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last,
           Some{Lifetime.vec_const(nu, False{})}))) : Lifetime.Sig(last)}:
  %Equal.sym(Lifetime.Sig(last),
     dom_def_vec(nu, 1n+last,
       Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last,
         Some{Lifetime.vec_const(nu, False{})})),
     Lifetime.sig_const(last, True{}),
     dom_def_repeat_some(nu, 1n+last, Lifetime.vec_const(nu, False{}))) :
    {Lifetime.sig_const(last, False{}) == Lifetime.sig_not(last, _) : Lifetime.Sig(last)}
  Equal.sym(Lifetime.Sig(last), Lifetime.sig_not(last, Lifetime.sig_const(last, True{})),
    Lifetime.sig_const(last, False{}), NormLower.vec_not_const_true(1n+last))

def nth_doms_only_lane2(+nu: Nat, +last: Nat,
    +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_doms_only(nu, last, doms), 2n+triple(id)) ==
     Lifetime.sig_not(last, dom_def_vec(nu, 1n+last, nth_part_dom(nu, last, doms, id))) :
     Lifetime.Sig(last)}:
  match doms id:
    case Nil{} _: sig_not_repeat_some_dom(nu, last)
    case _ <> _ 0n: {==}
    case _ <> dt 1n+kp: nth_doms_only_lane2(nu, last, dt, kp)

def nth_atoms_nil_dom_lane2(+nu: Nat, +last: Nat,
    +atoms: List<&2, PartAtomSig(last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_atoms(nu, last, atoms, Nil{}), 2n+triple(id)) ==
     Lifetime.sig_const(last, False{}) : Lifetime.Sig(last)}:
  match atoms id:
    case Nil{} _: {==}
    case _ <> _ 0n: {==}
    case _ <> at 1n+kp: nth_atoms_nil_dom_lane2(nu, last, at, kp)

def nth_checked_dom_undef(+nu: Nat, +last: Nat,
    +atoms: List<&2, PartAtomSig(last)>, +doms: List<&2, PartDomSig(nu, last)>, +id: Nat) ->
    {Formula.nth_sig(last, build_checked_atoms(nu, last, atoms, doms), 2n+triple(id)) ==
     Lifetime.sig_not(last, dom_def_vec(nu, 1n+last, nth_part_dom(nu, last, doms, id))) :
     Lifetime.Sig(last)}:
  match atoms:
    case Nil{}: nth_doms_only_lane2(nu, last, doms, id)
    case a <> at:
      match doms:
        case Nil{}:
          Equal.trans(Lifetime.Sig(last),
            Formula.nth_sig(last, build_checked_atoms(nu, last, a <> at, Nil{}), 2n+triple(id)),
            Lifetime.sig_const(last, False{}),
            Lifetime.sig_not(last,
              dom_def_vec(nu, 1n+last,
                Formula.vec_repeat(Maybe<&2, FinLib.Vec(Bool, nu)>, 1n+last,
                  Some{Lifetime.vec_const(nu, False{})}))),
            nth_atoms_nil_dom_lane2(nu, last, a <> at, id),
            sig_not_repeat_some_dom(nu, last))
        case _ <> dt:
          match id:
            case 0n: {==}
            case 1n+kp: nth_checked_dom_undef(nu, last, at, dt, kp)

def eval_dom_ctx_eq(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>,
    +a1: List<&2, Lifetime.Sig(last)>, +a2: List<&2, Lifetime.Sig(last)>,
    +dtbl: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
    +e: Environment.ListEnv<nu>, +d: Formula.DomRef) ->
    {Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, d) ==
     Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, d) :
     FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)}:
  match d:
    case Formula.DEmpty{}: {==}
    case Formula.DInTable{_}: {==}
    case Formula.DThisSingleton{}: {==}
    case Formula.DThisLive{}: {==}
    case Formula.DThisParent{}: {==}
    case Formula.DLocal{_}: {==}
    case Formula.DDeclLive{_}: {==}
    case Formula.DCurrentDeref{_, _}: {==}
    case Formula.DParentOf{sub}:
      Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        xs => Formula.parent_of_dom_go(nu, Trace.ids_parent(n, nu, Trace.trace_ids(n, nu, last, tr)),
                1n+last, xs, Trace.trace_live(n, nu, last, tr)),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, sub),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, sub),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, sub))
    case Formula.DDerefOf{decl, sub}:
      Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        xs => Formula.eval_deref_of_opt(n, nu, last, tr, Formula.nat_to_at(n, decl), xs),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, sub),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, sub),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, sub))
    case Formula.DUnion{da, db}:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, db),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, db),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, da),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, db),
        x => y => Formula.zip_dom_or(nu, 1n+last, x, y))
    case Formula.DInter{da, db}:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, db),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, db),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, da),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, db),
        x => y => Formula.zip_dom_and(nu, 1n+last, x, y))
    case Formula.DDiff{da, db}:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, da),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, db),
        Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, db),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, da),
        eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, db),
        x => y => Formula.zip_dom_diff(nu, 1n+last, x, y))

def unflat_quant_ctx_eq(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>,
    +a1: List<&2, Lifetime.Sig(last)>, +a2: List<&2, Lifetime.Sig(last)>,
    +dtbl: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
    +q: Formula.QuantKind, +dom: Formula.DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +sigs: NormLower.SigVec(last, Nat.mul(m, nu))) ->
    {Formula.unflat_quant_sigs(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, q, dom, m, envs, sigs) ==
     Formula.unflat_quant_sigs(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, q, dom, m, envs, sigs) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Formula.reduce_quant_go(nu, last, q,
              Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs), 1n+last,
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, dom),
              FinLib.indices(1n+last)),
            Formula.reduce_quant_go(nu, last, q,
              Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs), 1n+last,
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, dom),
              FinLib.indices(1n+last)),
            Formula.unflat_quant_sigs(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, q, dom, mp, tl,
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs)),
            Formula.unflat_quant_sigs(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, q, dom, mp, tl,
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs)),
            Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), Lifetime.Sig(last),
              ds => Formula.reduce_quant_go(nu, last, q,
                      Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs),
                      1n+last, ds, FinLib.indices(1n+last)),
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, dom),
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, dom),
              eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, dom)),
            unflat_quant_ctx_eq(n, nu, last, tr, a1, a2, dtbl, q, dom, mp, tl,
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs)))

def flat_let_ctx_eq(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>,
    +a1: List<&2, Lifetime.Sig(last)>, +a2: List<&2, Lifetime.Sig(last)>,
    +dtbl: List<&2, FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)>,
    +dom: Formula.DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.flat_let_envs(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, dom, m, envs) ==
     Formula.flat_let_envs(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, dom, m, envs) :
     FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          NormLower.bin_congr(FinLib.Vec(Environment.ListEnv<nu>, 1n+last),
            FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(mp, 1n+last)),
            FinLib.Vec(Environment.ListEnv<nu>, Nat.add(1n+last, Nat.mul(mp, 1n+last))),
            Formula.let_envs_one(nu, e, 1n+last,
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, dom)),
            Formula.let_envs_one(nu, e, 1n+last,
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, dom)),
            Formula.flat_let_envs(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, dom, mp, tl),
            Formula.flat_let_envs(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, dom, mp, tl),
            Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
              FinLib.Vec(Environment.ListEnv<nu>, 1n+last),
              ds => Formula.let_envs_one(nu, e, 1n+last, ds),
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a1, dtbl}, e, dom),
              Formula.eval_dom_sig(n, nu, last, Formula.ObsCtx{tr, a2, dtbl}, e, dom),
              eval_dom_ctx_eq(n, nu, last, tr, a1, a2, dtbl, e, dom)),
            flat_let_ctx_eq(n, nu, last, tr, a1, a2, dtbl, dom, mp, tl),
            x => y => Formula.vec_append(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last), x, y))

def eval_atom_val_eq(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +e: Environment.ListEnv<nu>, +a: Formula.AtomRef) ->
    {Formula.eval_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, map_atom_val(a)) ==
     Formula.eval_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, a) :
     Lifetime.Sig(last)}:
  match a:
    case Formula.AInTable{id}:
      nth_checked_val(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx), id)
    case Formula.AConstFalse{}: {==}
    case Formula.AConstTrue{}: {==}
    case Formula.AIsLiveThis{}: {==}
    case Formula.AIsLiveLocal{_}: {==}
    case Formula.AStartsThis{}: {==}
    case Formula.AEndsThis{}: {==}
    case Formula.AParentPresent{}: {==}
    case Formula.ALocalHasObj{_, _}: {==}
    case Formula.AInhabited{d}:
      Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), Lifetime.Sig(last),
        ds => Formula.dom_inhabited_sig(nu, 1n+last, ds),
        Formula.eval_dom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, d),
        Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, d),
        eval_dom_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), e, d))
    case Formula.ADomEq{da, db}:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), Lifetime.Sig(last),
        Formula.eval_dom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, da),
        Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, da),
        Formula.eval_dom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, db),
        Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, db),
        eval_dom_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), e, da),
        eval_dom_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), e, db),
        x => y => Formula.dom_eq_sig(nu, 1n+last, x, y))
    case Formula.ADomSubset{da, db}:
      NormLower.bin_congr(FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
        FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last), Lifetime.Sig(last),
        Formula.eval_dom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, da),
        Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, da),
        Formula.eval_dom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, db),
        Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, db),
        eval_dom_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), e, da),
        eval_dom_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), e, db),
        x => y => Formula.dom_subset_sig(nu, 1n+last, x, y))

def map_atom_val_eq(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m), +a: Formula.AtomRef) ->
    {Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs, map_atom_val(a)) ==
     Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), m, envs, a) :
     NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Formula.eval_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), e, map_atom_val(a)),
            Formula.eval_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), e, a),
            Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), mp, tl, map_atom_val(a)),
            Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), mp, tl, a),
            eval_atom_val_eq(n, nu, last, pctx, e, a),
            map_atom_val_eq(n, nu, last, pctx, mp, tl, a))

def map_core_val_agrees_vec(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +c: Formula.CoreFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(c), m, envs) ==
     Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), c, m, envs) :
     NormLower.SigVec(last, m)}:
  match c:
    case Formula.CAtom{a}: map_atom_val_eq(n, nu, last, pctx, m, envs, a)
    case Formula.CTruth{}: {==}
    case Formula.CNot{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_sig_not(last, m, x),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs))
    case Formula.CAnd{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(q), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case Formula.COr{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(q), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_sig_or(last, m, x, y))
    case Formula.CNext{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_next_sig(last, lp, m, x),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs))
    case Formula.CUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(q), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_until_sig(last, lp, m, x, y))
    case Formula.CWeakUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(q), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_weak_until_sig(last, lp, m, x, y))
    case Formula.CPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_previous_sig(last, lp, m, x),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs))
    case Formula.CSince{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(p), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), map_core_val(q), m, envs),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, p, m, envs),
        map_core_val_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_since_sig(last, lp, m, x, y))
    case Formula.CQuant{q, dom, body}:
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      Equal.trans(NormLower.SigVec(last, m),
        Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx), q, dom, m, envs,
          Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
            map_core_val(body), Nat.mul(m, nu), qenvs)),
        Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx), q, dom, m, envs,
          Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
            body, Nat.mul(m, nu), qenvs)),
        Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), q, dom, m, envs,
          Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
            body, Nat.mul(m, nu), qenvs)),
        Equal.cong(NormLower.SigVec(last, Nat.mul(m, nu)), NormLower.SigVec(last, m),
          xs => Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx), q, dom, m, envs, xs),
          Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
            map_core_val(body), Nat.mul(m, nu), qenvs),
          Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
            body, Nat.mul(m, nu), qenvs),
          map_core_val_agrees_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)),
        unflat_quant_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), q, dom, m, envs,
          Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
            body, Nat.mul(m, nu), qenvs)))
    case Formula.CLetSet{dom, body}:
      +l1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, checked_ctx(n, nu, last, pctx), dom, m, envs)
      +l2: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), dom, m, envs)
      +hl: {l1 == l2 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), dom, m, envs)
      %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l1, l2, hl) :
        {Formula.unflat_let_sigs(last, m,
           Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
             map_core_val(body), Nat.mul(m, 1n+last), _)) ==
         Formula.unflat_let_sigs(last, m,
           Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
             body, Nat.mul(m, 1n+last), l2)) : NormLower.SigVec(last, m)}
      Equal.cong(NormLower.SigVec(last, Nat.mul(m, 1n+last)), NormLower.SigVec(last, m),
        xs => Formula.unflat_let_sigs(last, m, xs),
        Formula.core_eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
          map_core_val(body), Nat.mul(m, 1n+last), l2),
        Formula.core_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          body, Nat.mul(m, 1n+last), l2),
        map_core_val_agrees_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2))

def map_not_table_eq(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +k: Nat, +s: Lifetime.Sig(last),
    +hs: {Formula.nth_sig(last, Formula.obs_atom_tbl(n, nu, last, ctx), k) ==
         Lifetime.sig_not(last, s) : Lifetime.Sig(last)}) ->
    {Formula.map_sig_not(last, m,
       Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AInTable{k})) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, s) : NormLower.SigVec(last, m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{_, tl}:
          +hd: {Lifetime.sig_not(last, Formula.nth_sig(last, Formula.obs_atom_tbl(n, nu, last, ctx), k)) ==
                s : Lifetime.Sig(last)} =
            %Equal.sym(Lifetime.Sig(last),
               Formula.nth_sig(last, Formula.obs_atom_tbl(n, nu, last, ctx), k),
               Lifetime.sig_not(last, s), hs) :
              {Lifetime.sig_not(last, _) == s : Lifetime.Sig(last)}
            vec_not_not(1n+last, s)
          FinLib.cell_congr(Lifetime.Sig(last), NormLower.SigVec(last, mp),
            Lifetime.sig_not(last, Formula.nth_sig(last, Formula.obs_atom_tbl(n, nu, last, ctx), k)), s,
            Formula.map_sig_not(last, mp,
              Formula.map_atom_sig(n, nu, last, ctx, mp, tl, Formula.AInTable{k})),
            Formula.vec_repeat(Lifetime.Sig(last), mp, s),
            hd, map_not_table_eq(n, nu, last, ctx, mp, tl, k, s, hs))

def domain_source_agrees_vec(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +f: PFormula, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
       domain_source(f), True{}, m, envs) ==
     defined_sig_vec(n, nu, last, pctx, f, m, envs) : NormLower.SigVec(last, m)}:
  match f:
    case PAtom{id}:
      map_not_table_eq(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs, 1n+triple(id),
        atom_def_of(n, nu, last, pctx, id),
        nth_checked_atom_undef(nu, last, part_atoms(n, nu, last, pctx),
          part_doms(n, nu, last, pctx), id))
    case PTruth{}: {==}
    case PNot{p}: domain_source_agrees_vec(n, nu, last, pctx, p, m, envs)
    case PAnd{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case POr{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case PImplies{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case PIte{c, p, q}:
      NormLower.tri_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(c), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, c, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, c, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        sc => sp => sq => Formula.zip_sig_and(last, m, sc, Formula.zip_sig_and(last, m, sp, sq)))
    case PNext{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_next_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PEventually{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PAlways{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PUntil{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
          Formula.zip_sig_and(last, m, x, y)))
    case PWeakUntil{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.map_life_always_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
          Formula.zip_sig_and(last, m, x, y)))
    case PPrevious{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_weak_previous_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PWeakPrevious{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_weak_previous_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case POnce{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PHistorically{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PSince{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
          Formula.zip_sig_and(last, m, x, y)))
    case PTriggered{p, q}:
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(q), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, q, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, q, m, envs),
        x => y => Formula.map_life_historically_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
          Formula.zip_sig_and(last, m, x, y)))
    case PInitially{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_initially_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PFinally{p}:
      Equal.cong(NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        x => Formula.map_finally_sig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, x),
        Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx), domain_source(p), True{}, m, envs),
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        domain_source_agrees_vec(n, nu, last, pctx, p, m, envs))
    case PQuant{_, dom_id, body}:
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      +hdom: {Formula.map_sig_not(last, m,
                Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs,
                  Formula.AInTable{2n+triple(dom_id)})) ==
              Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)) :
              NormLower.SigVec(last, m)} =
        map_not_table_eq(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs, 2n+triple(dom_id),
          dom_def_of(n, nu, last, pctx, dom_id),
          nth_checked_dom_undef(nu, last, part_atoms(n, nu, last, pctx),
            part_doms(n, nu, last, pctx), dom_id))
      +hbody: {Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx),
                 Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
                 Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
                   domain_source(body), True{}, Nat.mul(m, nu), qenvs)) ==
               Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
                 Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
                 defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)) :
               NormLower.SigVec(last, m)} =
        Equal.trans(NormLower.SigVec(last, m),
          Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx),
            Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
            Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
              domain_source(body), True{}, Nat.mul(m, nu), qenvs)),
          Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx),
            Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
            defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)),
          Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
            Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
            defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)),
          Equal.cong(NormLower.SigVec(last, Nat.mul(m, nu)), NormLower.SigVec(last, m),
            xs => Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx),
                    Formula.QAll{}, Formula.DInTable{dom_id}, m, envs, xs),
            Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
              domain_source(body), True{}, Nat.mul(m, nu), qenvs),
            defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
            domain_source_agrees_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)),
          unflat_quant_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
            build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
            complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
            complete_dom_list(nu, last, part_doms(n, nu, last, pctx)),
            Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
            defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)))
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs,
            Formula.AInTable{2n+triple(dom_id)})),
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_quant_sigs(n, nu, last, checked_ctx(n, nu, last, pctx),
          Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
          Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
            domain_source(body), True{}, Nat.mul(m, nu), qenvs)),
        Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
          defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs)),
        hdom, hbody, x => y => Formula.zip_sig_and(last, m, x, y))
    case PLetSet{dom_id, body}:
      +l1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, checked_ctx(n, nu, last, pctx),
          Formula.DInTable{dom_id}, m, envs)
      +l2: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          Formula.DInTable{dom_id}, m, envs)
      +hdom: {Formula.map_sig_not(last, m,
                Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs,
                  Formula.AInTable{2n+triple(dom_id)})) ==
              Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)) :
              NormLower.SigVec(last, m)} =
        map_not_table_eq(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs, 2n+triple(dom_id),
          dom_def_of(n, nu, last, pctx, dom_id),
          nth_checked_dom_undef(nu, last, part_atoms(n, nu, last, pctx),
            part_doms(n, nu, last, pctx), dom_id))
      +hl: {l1 == l2 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          build_checked_atoms(nu, last, part_atoms(n, nu, last, pctx), part_doms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)),
          Formula.DInTable{dom_id}, m, envs)
      +hbody: {Formula.unflat_let_sigs(last, m,
                 Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
                   domain_source(body), True{}, Nat.mul(m, 1n+last), l1)) ==
               Formula.unflat_let_sigs(last, m,
                 defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2)) :
               NormLower.SigVec(last, m)} =
        %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l1, l2, hl) :
          {Formula.unflat_let_sigs(last, m,
             Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
               domain_source(body), True{}, Nat.mul(m, 1n+last), _)) ==
           Formula.unflat_let_sigs(last, m,
             defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2)) :
           NormLower.SigVec(last, m)}
        Equal.cong(NormLower.SigVec(last, Nat.mul(m, 1n+last)), NormLower.SigVec(last, m),
          xs => Formula.unflat_let_sigs(last, m, xs),
          Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
            domain_source(body), True{}, Nat.mul(m, 1n+last), l2),
          defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2),
          domain_source_agrees_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2))
      NormLower.bin_congr(NormLower.SigVec(last, m), NormLower.SigVec(last, m), NormLower.SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.map_atom_sig(n, nu, last, checked_ctx(n, nu, last, pctx), m, envs,
            Formula.AInTable{2n+triple(dom_id)})),
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_let_sigs(last, m,
          Formula.eval_sig_vec(n, nu, last, checked_ctx(n, nu, last, pctx),
            domain_source(body), True{}, Nat.mul(m, 1n+last), l1)),
        Formula.unflat_let_sigs(last, m,
          defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l2)),
        hdom, hbody, x => y => Formula.zip_sig_and(last, m, x, y))

def vec1_zip_and(+last: Nat, +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, xs, ys)) ==
     Lifetime.sig_and(last, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

# [proof->req~behavioral-qualification~1]
# [proof->req~behavioral-past-formulas~1]
def checked_core_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +f: PFormula) ->
    {Formula.core_eval_sig(n, nu, last, checked_ctx(n, nu, last, pctx), env, checked_core(f)) ==
     satisfies_partial_sig(n, nu, last, pctx, True{}, env, f) : Lifetime.Sig(last)}:
  +ch: Formula.ObsCtx<n, nu, last> = checked_ctx(n, nu, last, pctx)
  +cm: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pctx, False{})
  +e1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
  +hdom: {Formula.core_eval_sig(n, nu, last, ch, env, domain_core(f)) ==
          defined_sig(n, nu, last, pctx, env, f) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.core_eval_sig(n, nu, last, ch, env, NormLower.lower(domain_source(f))),
      Formula.eval_sig(n, nu, last, ch, True{}, env, domain_source(f)),
      defined_sig(n, nu, last, pctx, env, f),
      NormLower.lower_agrees(n, nu, last, ch, env, domain_source(f)),
      Equal.cong(NormLower.SigVec(last, 1n), Lifetime.Sig(last),
        v => Formula.vec1_head(Lifetime.Sig(last), v),
        Formula.eval_sig_vec(n, nu, last, ch, domain_source(f), True{}, 1n, e1),
        defined_sig_vec(n, nu, last, pctx, f, 1n, e1),
        domain_source_agrees_vec(n, nu, last, pctx, f, 1n, e1)))
  +hval: {Formula.core_eval_sig(n, nu, last, ch, env, lowered_value_core(f)) ==
          eval_on_completed_sig(n, nu, last, pctx, False{}, True{}, env, f) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.core_eval_sig(n, nu, last, ch, env, map_core_val(NormLower.lower(to_source_formula(f)))),
      Formula.core_eval_sig(n, nu, last, cm, env, NormLower.lower(to_source_formula(f))),
      eval_total_sig(n, nu, last, cm, True{}, env, f),
      Equal.cong(NormLower.SigVec(last, 1n), Lifetime.Sig(last),
        v => Formula.vec1_head(Lifetime.Sig(last), v),
        Formula.core_eval_sig_vec(n, nu, last, ch, map_core_val(NormLower.lower(to_source_formula(f))), 1n, e1),
        Formula.core_eval_sig_vec(n, nu, last, cm, NormLower.lower(to_source_formula(f)), 1n, e1),
        map_core_val_agrees_vec(n, nu, last, pctx, NormLower.lower(to_source_formula(f)), 1n, e1)),
      NormLower.lower_agrees(n, nu, last, cm, env, to_source_formula(f)))
  Equal.trans(Lifetime.Sig(last),
    Formula.vec1_head(Lifetime.Sig(last),
      Formula.zip_sig_and(last, 1n,
        Formula.core_eval_sig_vec(n, nu, last, ch, domain_core(f), 1n, e1),
        Formula.core_eval_sig_vec(n, nu, last, ch, lowered_value_core(f), 1n, e1))),
    Lifetime.sig_and(last,
      Formula.core_eval_sig(n, nu, last, ch, env, domain_core(f)),
      Formula.core_eval_sig(n, nu, last, ch, env, lowered_value_core(f))),
    satisfies_partial_sig(n, nu, last, pctx, True{}, env, f),
    vec1_zip_and(last,
      Formula.core_eval_sig_vec(n, nu, last, ch, domain_core(f), 1n, e1),
      Formula.core_eval_sig_vec(n, nu, last, ch, lowered_value_core(f), 1n, e1)),
    NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
      Formula.core_eval_sig(n, nu, last, ch, env, domain_core(f)),
      defined_sig(n, nu, last, pctx, env, f),
      Formula.core_eval_sig(n, nu, last, ch, env, lowered_value_core(f)),
      eval_on_completed_sig(n, nu, last, pctx, False{}, True{}, env, f),
      hdom, hval, x => y => Lifetime.sig_and(last, x, y)))

# ---------------------------------------------------------------------------
# 7. Theorem 17: completion_independence (strict domain, all operators & signs)
# ---------------------------------------------------------------------------

def agrees_b(+d: Bool, +a: Bool, +b: Bool) -> Bool:
  Logic.imp_bool(d, Logic.bool_eq(a, b))

def agrees_b_sound(+d: Bool, +a: Bool, +b: Bool,
    +h: {agrees_b(d, a, b) == True{} : Bool}, hd: {d == True{} : Bool}) -> {a == b : Bool}:
  Logic.bool_eq_sound(a, b, Logic.imp_sound(d, Logic.bool_eq(a, b), h, hd))

def agrees_b_weaken_l(+d1: Bool, +d2: Bool, +a: Bool, +b: Bool,
    +h: {agrees_b(d1, a, b) == True{} : Bool}) ->
    {agrees_b(Bool.and(d1, d2), a, b) == True{} : Bool}:
  match d1 d2:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: h

def agrees_b_weaken_r(+d1: Bool, +d2: Bool, +a: Bool, +b: Bool,
    +h: {agrees_b(d2, a, b) == True{} : Bool}) ->
    {agrees_b(Bool.and(d1, d2), a, b) == True{} : Bool}:
  match d1 d2:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: h

def agrees_b_not(+d: Bool, +a: Bool, +b: Bool,
    +h: {agrees_b(d, a, b) == True{} : Bool}) ->
    {agrees_b(d, Bool.not(a), Bool.not(b)) == True{} : Bool}:
  match d:
    case False{}: {==}
    case True{}:
      Logic.bool_eq_complete(Bool.not(a), Bool.not(b),
        Equal.cong(Bool, Bool, Bool.not, a, b, Logic.bool_eq_sound(a, b, h)))

def agrees_b_and(+d1: Bool, +d2: Bool, +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    +ha: {agrees_b(d1, a1, a2) == True{} : Bool},
    +hb: {agrees_b(d2, b1, b2) == True{} : Bool}) ->
    {agrees_b(Bool.and(d1, d2), Bool.and(a1, b1), Bool.and(a2, b2)) == True{} : Bool}:
  match d1 d2:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Logic.bool_eq_complete(Bool.and(a1, b1), Bool.and(a2, b2),
        Lifetime.bool_and_congr(a1, a2, b1, b2,
          Logic.bool_eq_sound(a1, a2, ha), Logic.bool_eq_sound(b1, b2, hb)))

def agrees_b_or(+d1: Bool, +d2: Bool, +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    +ha: {agrees_b(d1, a1, a2) == True{} : Bool},
    +hb: {agrees_b(d2, b1, b2) == True{} : Bool}) ->
    {agrees_b(Bool.and(d1, d2), Bool.or(a1, b1), Bool.or(a2, b2)) == True{} : Bool}:
  match d1 d2:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Logic.bool_eq_complete(Bool.or(a1, b1), Bool.or(a2, b2),
        Lifetime.bool_or_congr(a1, a2, b1, b2,
          Logic.bool_eq_sound(a1, a2, ha), Logic.bool_eq_sound(b1, b2, hb)))

def agrees_b_same_and(+d: Bool, +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    +ha: {agrees_b(d, a1, a2) == True{} : Bool},
    +hb: {agrees_b(d, b1, b2) == True{} : Bool}) ->
    {agrees_b(d, Bool.and(a1, b1), Bool.and(a2, b2)) == True{} : Bool}:
  match d:
    case False{}: {==}
    case True{}:
      Logic.bool_eq_complete(Bool.and(a1, b1), Bool.and(a2, b2),
        Lifetime.bool_and_congr(a1, a2, b1, b2,
          Logic.bool_eq_sound(a1, a2, ha), Logic.bool_eq_sound(b1, b2, hb)))

def agrees_b_same_or(+d: Bool, +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    +ha: {agrees_b(d, a1, a2) == True{} : Bool},
    +hb: {agrees_b(d, b1, b2) == True{} : Bool}) ->
    {agrees_b(d, Bool.or(a1, b1), Bool.or(a2, b2)) == True{} : Bool}:
  match d:
    case False{}: {==}
    case True{}:
      Logic.bool_eq_complete(Bool.or(a1, b1), Bool.or(a2, b2),
        Lifetime.bool_or_congr(a1, a2, b1, b2,
          Logic.bool_eq_sound(a1, a2, ha), Logic.bool_eq_sound(b1, b2, hb)))

def agrees_b_imp_anc(+anc: Bool, +d: Bool, +a: Bool, +b: Bool,
    +h: {agrees_b(d, a, b) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(anc, d), Logic.imp_bool(anc, a), Logic.imp_bool(anc, b)) ==
     True{} : Bool}:
  match anc:
    case False{}: {==}
    case True{}: h

def vec_bool_eq_vec(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) ->
    FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Logic.bool_eq(ha, hb), vec_bool_eq_vec(kp, ta, tb)}

def vec_agrees_on(+k: Nat, +d: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) -> Bool:
  FinLib.vec_all_true(k, Lifetime.vec_imp(k, d, vec_bool_eq_vec(k, a, b)))

def sig_agrees_on_def(+last: Nat, +d: Lifetime.Sig(last),
    +a: Lifetime.Sig(last), +b: Lifetime.Sig(last)) -> Bool:
  vec_agrees_on(1n+last, d, a, b)

def all_sigs_agree_on_def(+last: Nat, +m: Nat,
    +ds: NormLower.SigVec(last, m),
    +xs: NormLower.SigVec(last, m),
    +ys: NormLower.SigVec(last, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+mp:
      match ds xs ys:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Bool.and(sig_agrees_on_def(last, hd, hx, hy),
            all_sigs_agree_on_def(last, mp, td, tx, ty))

def vec_agrees_get(+k: Nat, +d: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_agrees_on(k, d, a, b) == True{} : Bool}, +i: FinLib.At(k)) ->
    {agrees_b(FinLib.get(Bool, k, d, i), FinLib.get(Bool, k, a, i), FinLib.get(Bool, k, b, i)) ==
     True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {agrees_b(FinLib.get(Bool, 0n, d, i), FinLib.get(Bool, 0n, a, i),
           FinLib.get(Bool, 0n, b, i)) == True{} : Bool}, i)
    case 1n+kp:
      match d a b:
        case FinLib.Cell{hd, td} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.and_left(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h)
            case FinLib.NextIndex{j}:
              vec_agrees_get(kp, td, ta, tb,
                Logic.and_right(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h), j)

def sig_agrees_at_imp(+last: Nat, +lp: FinLib.At(1n+last),
    +d: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a, b) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Lifetime.sig_at(last, lp, d, t),
       Lifetime.sig_at(last, lp, a, t), Lifetime.sig_at(last, lp, b, t)) == True{} : Bool}:
  vec_agrees_get(1n+last, d, a, b, h, Lifetime.slot_at(last, lp, t))

def vec_agrees_refl(+k: Nat, +d: FinLib.Vec(Bool, k), +a: FinLib.Vec(Bool, k)) ->
    {vec_agrees_on(k, d, a, a) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d a:
        case FinLib.Cell{hd, td} FinLib.Cell{ha, ta}:
          Logic.and_join(agrees_b(hd, ha, ha), vec_agrees_on(kp, td, ta, ta),
            imp_of_true(hd, Logic.bool_eq(ha, ha), Logic.bool_eq_refl(ha)),
            vec_agrees_refl(kp, td, ta))

def all_sigs_agree_refl(+last: Nat, +m: Nat,
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m)) ->
    {all_sigs_agree_on_def(last, m, ds, xs, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match ds xs:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx}:
          Logic.and_join(sig_agrees_on_def(last, hd, hx, hx),
            all_sigs_agree_on_def(last, mp, td, tx, tx),
            vec_agrees_refl(1n+last, hd, hx), all_sigs_agree_refl(last, mp, td, tx))

def atom_complete_agrees_vec(+m: Nat, +b1: Bool, +b2: Bool,
    +xs: FinLib.Vec(Maybe<&2, Bool>, m)) ->
    {vec_agrees_on(m, atom_def_vec(m, xs),
       complete_atom_vec(m, b1, xs), complete_atom_vec(m, b2, xs)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match xs:
        case FinLib.Cell{hd, tl}:
          match hd:
            case None{}: atom_complete_agrees_vec(mp, b1, b2, tl)
            case Some{v}:
              Logic.and_join(Logic.bool_eq(v, v),
                vec_agrees_on(mp, atom_def_vec(mp, tl),
                  complete_atom_vec(mp, b1, tl), complete_atom_vec(mp, b2, tl)),
                Logic.bool_eq_refl(v), atom_complete_agrees_vec(mp, b1, b2, tl))

def atom_complete_agrees(+last: Nat, +b1: Bool, +b2: Bool,
    +atoms: List<&2, PartAtomSig(last)>, +id: Nat) ->
    {sig_agrees_on_def(last,
       atom_def_vec(1n+last, nth_part_atom(last, atoms, id)),
       Formula.nth_sig(last, complete_atom_list(last, b1, atoms), id),
       Formula.nth_sig(last, complete_atom_list(last, b2, atoms), id)) == True{} : Bool}:
  match atoms id:
    case Nil{} _:
      vec_agrees_refl(1n+last,
        atom_def_vec(1n+last, Formula.vec_repeat(Maybe<&2, Bool>, 1n+last, Some{False{}})),
        Lifetime.sig_const(last, False{}))
    case h <> _ 0n: atom_complete_agrees_vec(1n+last, b1, b2, h)
    case _ <> t 1n+p: atom_complete_agrees(last, b1, b2, t, p)

def map_atom_complete_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +b1: Bool, +b2: Bool, +id: Nat,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {all_sigs_agree_on_def(last, m,
       Formula.vec_repeat(Lifetime.Sig(last), m, atom_def_of(n, nu, last, pctx, id)),
       Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b1), m, envs, Formula.AInTable{id}),
       Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b2), m, envs, Formula.AInTable{id})) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{_, tl}:
          Logic.and_join(
            sig_agrees_on_def(last, atom_def_of(n, nu, last, pctx, id),
              Formula.nth_sig(last, complete_atom_list(last, b1, part_atoms(n, nu, last, pctx)), id),
              Formula.nth_sig(last, complete_atom_list(last, b2, part_atoms(n, nu, last, pctx)), id)),
            all_sigs_agree_on_def(last, mp,
              Formula.vec_repeat(Lifetime.Sig(last), mp, atom_def_of(n, nu, last, pctx, id)),
              Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b1), mp, tl, Formula.AInTable{id}),
              Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b2), mp, tl, Formula.AInTable{id})),
            atom_complete_agrees(last, b1, b2, part_atoms(n, nu, last, pctx), id),
            map_atom_complete_agrees(n, nu, last, pctx, b1, b2, id, mp, tl))

def vec_agrees_weaken_l(+k: Nat, +d1: FinLib.Vec(Bool, k), +d2: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_agrees_on(k, d1, a, b) == True{} : Bool}) ->
    {vec_agrees_on(k, Lifetime.vec_and(k, d1, d2), a, b) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d1 d2 a b:
        case FinLib.Cell{h1, t1} FinLib.Cell{h2, t2} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Logic.and_join(agrees_b(Bool.and(h1, h2), ha, hb),
            vec_agrees_on(kp, Lifetime.vec_and(kp, t1, t2), ta, tb),
            agrees_b_weaken_l(h1, h2, ha, hb,
              Logic.and_left(agrees_b(h1, ha, hb), vec_agrees_on(kp, t1, ta, tb), h)),
            vec_agrees_weaken_l(kp, t1, t2, ta, tb,
              Logic.and_right(agrees_b(h1, ha, hb), vec_agrees_on(kp, t1, ta, tb), h)))

def vec_agrees_weaken_r(+k: Nat, +d1: FinLib.Vec(Bool, k), +d2: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_agrees_on(k, d2, a, b) == True{} : Bool}) ->
    {vec_agrees_on(k, Lifetime.vec_and(k, d1, d2), a, b) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d1 d2 a b:
        case FinLib.Cell{h1, t1} FinLib.Cell{h2, t2} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Logic.and_join(agrees_b(Bool.and(h1, h2), ha, hb),
            vec_agrees_on(kp, Lifetime.vec_and(kp, t1, t2), ta, tb),
            agrees_b_weaken_r(h1, h2, ha, hb,
              Logic.and_left(agrees_b(h2, ha, hb), vec_agrees_on(kp, t2, ta, tb), h)),
            vec_agrees_weaken_r(kp, t1, t2, ta, tb,
              Logic.and_right(agrees_b(h2, ha, hb), vec_agrees_on(kp, t2, ta, tb), h)))

def vec_agrees_not(+k: Nat, +d: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_agrees_on(k, d, a, b) == True{} : Bool}) ->
    {vec_agrees_on(k, d, Lifetime.vec_not(k, a), Lifetime.vec_not(k, b)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d a b:
        case FinLib.Cell{hd, td} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Logic.and_join(agrees_b(hd, Bool.not(ha), Bool.not(hb)),
            vec_agrees_on(kp, td, Lifetime.vec_not(kp, ta), Lifetime.vec_not(kp, tb)),
            agrees_b_not(hd, ha, hb,
              Logic.and_left(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h)),
            vec_agrees_not(kp, td, ta, tb,
              Logic.and_right(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h)))

def vec_agrees_and(+k: Nat, +d1: FinLib.Vec(Bool, k), +d2: FinLib.Vec(Bool, k),
    +a1: FinLib.Vec(Bool, k), +a2: FinLib.Vec(Bool, k),
    +b1: FinLib.Vec(Bool, k), +b2: FinLib.Vec(Bool, k),
    +ha: {vec_agrees_on(k, d1, a1, a2) == True{} : Bool},
    +hb: {vec_agrees_on(k, d2, b1, b2) == True{} : Bool}) ->
    {vec_agrees_on(k, Lifetime.vec_and(k, d1, d2),
       Lifetime.vec_and(k, a1, b1), Lifetime.vec_and(k, a2, b2)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d1 d2 a1 a2 b1 b2:
        case FinLib.Cell{hd1, td1} FinLib.Cell{hd2, td2} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(agrees_b(Bool.and(hd1, hd2), Bool.and(ha1, hb1), Bool.and(ha2, hb2)),
            vec_agrees_on(kp, Lifetime.vec_and(kp, td1, td2),
              Lifetime.vec_and(kp, ta1, tb1), Lifetime.vec_and(kp, ta2, tb2)),
            agrees_b_and(hd1, hd2, ha1, ha2, hb1, hb2,
              Logic.and_left(agrees_b(hd1, ha1, ha2), vec_agrees_on(kp, td1, ta1, ta2), ha),
              Logic.and_left(agrees_b(hd2, hb1, hb2), vec_agrees_on(kp, td2, tb1, tb2), hb)),
            vec_agrees_and(kp, td1, td2, ta1, ta2, tb1, tb2,
              Logic.and_right(agrees_b(hd1, ha1, ha2), vec_agrees_on(kp, td1, ta1, ta2), ha),
              Logic.and_right(agrees_b(hd2, hb1, hb2), vec_agrees_on(kp, td2, tb1, tb2), hb)))

def vec_agrees_or(+k: Nat, +d1: FinLib.Vec(Bool, k), +d2: FinLib.Vec(Bool, k),
    +a1: FinLib.Vec(Bool, k), +a2: FinLib.Vec(Bool, k),
    +b1: FinLib.Vec(Bool, k), +b2: FinLib.Vec(Bool, k),
    +ha: {vec_agrees_on(k, d1, a1, a2) == True{} : Bool},
    +hb: {vec_agrees_on(k, d2, b1, b2) == True{} : Bool}) ->
    {vec_agrees_on(k, Lifetime.vec_and(k, d1, d2),
       Lifetime.vec_or(k, a1, b1), Lifetime.vec_or(k, a2, b2)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d1 d2 a1 a2 b1 b2:
        case FinLib.Cell{hd1, td1} FinLib.Cell{hd2, td2} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(agrees_b(Bool.and(hd1, hd2), Bool.or(ha1, hb1), Bool.or(ha2, hb2)),
            vec_agrees_on(kp, Lifetime.vec_and(kp, td1, td2),
              Lifetime.vec_or(kp, ta1, tb1), Lifetime.vec_or(kp, ta2, tb2)),
            agrees_b_or(hd1, hd2, ha1, ha2, hb1, hb2,
              Logic.and_left(agrees_b(hd1, ha1, ha2), vec_agrees_on(kp, td1, ta1, ta2), ha),
              Logic.and_left(agrees_b(hd2, hb1, hb2), vec_agrees_on(kp, td2, tb1, tb2), hb)),
            vec_agrees_or(kp, td1, td2, ta1, ta2, tb1, tb2,
              Logic.and_right(agrees_b(hd1, ha1, ha2), vec_agrees_on(kp, td1, ta1, ta2), ha),
              Logic.and_right(agrees_b(hd2, hb1, hb2), vec_agrees_on(kp, td2, tb1, tb2), hb)))

def vec_agrees_same_and(+k: Nat, +d: FinLib.Vec(Bool, k),
    +a1: FinLib.Vec(Bool, k), +a2: FinLib.Vec(Bool, k),
    +b1: FinLib.Vec(Bool, k), +b2: FinLib.Vec(Bool, k),
    +ha: {vec_agrees_on(k, d, a1, a2) == True{} : Bool},
    +hb: {vec_agrees_on(k, d, b1, b2) == True{} : Bool}) ->
    {vec_agrees_on(k, d, Lifetime.vec_and(k, a1, b1), Lifetime.vec_and(k, a2, b2)) ==
     True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d a1 a2 b1 b2:
        case FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1} FinLib.Cell{ha2, ta2}
             FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(agrees_b(hd, Bool.and(ha1, hb1), Bool.and(ha2, hb2)),
            vec_agrees_on(kp, td, Lifetime.vec_and(kp, ta1, tb1), Lifetime.vec_and(kp, ta2, tb2)),
            agrees_b_same_and(hd, ha1, ha2, hb1, hb2,
              Logic.and_left(agrees_b(hd, ha1, ha2), vec_agrees_on(kp, td, ta1, ta2), ha),
              Logic.and_left(agrees_b(hd, hb1, hb2), vec_agrees_on(kp, td, tb1, tb2), hb)),
            vec_agrees_same_and(kp, td, ta1, ta2, tb1, tb2,
              Logic.and_right(agrees_b(hd, ha1, ha2), vec_agrees_on(kp, td, ta1, ta2), ha),
              Logic.and_right(agrees_b(hd, hb1, hb2), vec_agrees_on(kp, td, tb1, tb2), hb)))

def vec_agrees_same_or(+k: Nat, +d: FinLib.Vec(Bool, k),
    +a1: FinLib.Vec(Bool, k), +a2: FinLib.Vec(Bool, k),
    +b1: FinLib.Vec(Bool, k), +b2: FinLib.Vec(Bool, k),
    +ha: {vec_agrees_on(k, d, a1, a2) == True{} : Bool},
    +hb: {vec_agrees_on(k, d, b1, b2) == True{} : Bool}) ->
    {vec_agrees_on(k, d, Lifetime.vec_or(k, a1, b1), Lifetime.vec_or(k, a2, b2)) ==
     True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match d a1 a2 b1 b2:
        case FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1} FinLib.Cell{ha2, ta2}
             FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(agrees_b(hd, Bool.or(ha1, hb1), Bool.or(ha2, hb2)),
            vec_agrees_on(kp, td, Lifetime.vec_or(kp, ta1, tb1), Lifetime.vec_or(kp, ta2, tb2)),
            agrees_b_same_or(hd, ha1, ha2, hb1, hb2,
              Logic.and_left(agrees_b(hd, ha1, ha2), vec_agrees_on(kp, td, ta1, ta2), ha),
              Logic.and_left(agrees_b(hd, hb1, hb2), vec_agrees_on(kp, td, tb1, tb2), hb)),
            vec_agrees_same_or(kp, td, ta1, ta2, tb1, tb2,
              Logic.and_right(agrees_b(hd, ha1, ha2), vec_agrees_on(kp, td, ta1, ta2), ha),
              Logic.and_right(agrees_b(hd, hb1, hb2), vec_agrees_on(kp, td, tb1, tb2), hb)))

def vec_agrees_imp_anc(+k: Nat, +anc: FinLib.Vec(Bool, k), +d: FinLib.Vec(Bool, k),
    +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k),
    +h: {vec_agrees_on(k, d, a, b) == True{} : Bool}) ->
    {vec_agrees_on(k, Lifetime.vec_imp(k, anc, d),
       Lifetime.vec_imp(k, anc, a), Lifetime.vec_imp(k, anc, b)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match anc d a b:
        case FinLib.Cell{hs, ts} FinLib.Cell{hd, td} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Logic.and_join(agrees_b(Logic.imp_bool(hs, hd), Logic.imp_bool(hs, ha), Logic.imp_bool(hs, hb)),
            vec_agrees_on(kp, Lifetime.vec_imp(kp, ts, td),
              Lifetime.vec_imp(kp, ts, ta), Lifetime.vec_imp(kp, ts, tb)),
            agrees_b_imp_anc(hs, hd, ha, hb,
              Logic.and_left(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h)),
            vec_agrees_imp_anc(kp, ts, td, ta, tb,
              Logic.and_right(agrees_b(hd, ha, hb), vec_agrees_on(kp, td, ta, tb), h)))

# Batch-vector liftings of Boolean & anchor agreement combinators.
def all_agree_not(+last: Nat, +m: Nat,
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, ds, Formula.map_sig_not(last, m, xs),
       Formula.map_sig_not(last, m, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match ds xs ys:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Logic.and_join(sig_agrees_on_def(last, hd, Lifetime.sig_not(last, hx), Lifetime.sig_not(last, hy)),
            all_sigs_agree_on_def(last, mp, td, Formula.map_sig_not(last, mp, tx),
              Formula.map_sig_not(last, mp, ty)),
            vec_agrees_not(1n+last, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)),
            all_agree_not(last, mp, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_apply_sign(+last: Nat, +sign: Bool, +m: Nat,
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, ds, Formula.apply_sign_vec(last, sign, m, xs),
       Formula.apply_sign_vec(last, sign, m, ys)) == True{} : Bool}:
  match sign:
    case True{}: h
    case False{}: all_agree_not(last, m, ds, xs, ys, h)

def all_agree_weaken_l(+last: Nat, +m: Nat,
    +d1: NormLower.SigVec(last, m), +d2: NormLower.SigVec(last, m),
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, d1, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, Formula.zip_sig_and(last, m, d1, d2), xs, ys) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match d1 d2 xs ys:
        case FinLib.Cell{h1, t1} FinLib.Cell{h2, t2} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Logic.and_join(sig_agrees_on_def(last, Lifetime.sig_and(last, h1, h2), hx, hy),
            all_sigs_agree_on_def(last, mp, Formula.zip_sig_and(last, mp, t1, t2), tx, ty),
            vec_agrees_weaken_l(1n+last, h1, h2, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, h1, hx, hy),
                all_sigs_agree_on_def(last, mp, t1, tx, ty), h)),
            all_agree_weaken_l(last, mp, t1, t2, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, h1, hx, hy),
                all_sigs_agree_on_def(last, mp, t1, tx, ty), h)))

def all_agree_weaken_r(+last: Nat, +m: Nat,
    +d1: NormLower.SigVec(last, m), +d2: NormLower.SigVec(last, m),
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, d2, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, Formula.zip_sig_and(last, m, d1, d2), xs, ys) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match d1 d2 xs ys:
        case FinLib.Cell{h1, t1} FinLib.Cell{h2, t2} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Logic.and_join(sig_agrees_on_def(last, Lifetime.sig_and(last, h1, h2), hx, hy),
            all_sigs_agree_on_def(last, mp, Formula.zip_sig_and(last, mp, t1, t2), tx, ty),
            vec_agrees_weaken_r(1n+last, h1, h2, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, h2, hx, hy),
                all_sigs_agree_on_def(last, mp, t2, tx, ty), h)),
            all_agree_weaken_r(last, mp, t1, t2, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, h2, hx, hy),
                all_sigs_agree_on_def(last, mp, t2, tx, ty), h)))

def all_agree_and(+last: Nat, +m: Nat,
    +d1: NormLower.SigVec(last, m), +d2: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, d1, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, d2, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, Formula.zip_sig_and(last, m, d1, d2),
       Formula.zip_sig_and(last, m, a1, b1), Formula.zip_sig_and(last, m, a2, b2)) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match d1 d2 a1 a2 b1 b2:
        case FinLib.Cell{hd1, td1} FinLib.Cell{hd2, td2} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.sig_and(last, hd1, hd2),
              Lifetime.sig_and(last, ha1, hb1), Lifetime.sig_and(last, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.zip_sig_and(last, mp, td1, td2),
              Formula.zip_sig_and(last, mp, ta1, tb1), Formula.zip_sig_and(last, mp, ta2, tb2)),
            vec_agrees_and(1n+last, hd1, hd2, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd1, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td1, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd2, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td2, tb1, tb2), hb)),
            all_agree_and(last, mp, td1, td2, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd1, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td1, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd2, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td2, tb1, tb2), hb)))

def all_agree_or(+last: Nat, +m: Nat,
    +d1: NormLower.SigVec(last, m), +d2: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, d1, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, d2, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, Formula.zip_sig_and(last, m, d1, d2),
       Formula.zip_sig_or(last, m, a1, b1), Formula.zip_sig_or(last, m, a2, b2)) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match d1 d2 a1 a2 b1 b2:
        case FinLib.Cell{hd1, td1} FinLib.Cell{hd2, td2} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.sig_and(last, hd1, hd2),
              Lifetime.sig_or(last, ha1, hb1), Lifetime.sig_or(last, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.zip_sig_and(last, mp, td1, td2),
              Formula.zip_sig_or(last, mp, ta1, tb1), Formula.zip_sig_or(last, mp, ta2, tb2)),
            vec_agrees_or(1n+last, hd1, hd2, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd1, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td1, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd2, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td2, tb1, tb2), hb)),
            all_agree_or(last, mp, td1, td2, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd1, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td1, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd2, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td2, tb1, tb2), hb)))

def all_agree_same_and(+last: Nat, +m: Nat, +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, ds,
       Formula.zip_sig_and(last, m, a1, b1), Formula.zip_sig_and(last, m, a2, b2)) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match ds a1 a2 b1 b2:
        case FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1} FinLib.Cell{ha2, ta2}
             FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(
            sig_agrees_on_def(last, hd, Lifetime.sig_and(last, ha1, hb1), Lifetime.sig_and(last, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, td,
              Formula.zip_sig_and(last, mp, ta1, tb1), Formula.zip_sig_and(last, mp, ta2, tb2)),
            vec_agrees_same_and(1n+last, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)),
            all_agree_same_and(last, mp, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

def all_agree_same_or(+last: Nat, +m: Nat, +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m, ds,
       Formula.zip_sig_or(last, m, a1, b1), Formula.zip_sig_or(last, m, a2, b2)) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match ds a1 a2 b1 b2:
        case FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1} FinLib.Cell{ha2, ta2}
             FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          Logic.and_join(
            sig_agrees_on_def(last, hd, Lifetime.sig_or(last, ha1, hb1), Lifetime.sig_or(last, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, td,
              Formula.zip_sig_or(last, mp, ta1, tb1), Formula.zip_sig_or(last, mp, ta2, tb2)),
            vec_agrees_same_or(1n+last, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)),
            all_agree_same_or(last, mp, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

# Pointwise temporal congruence step lemmas (all 11 parent-bounded operators).
def opt_not_p_agrees(+p: Bool, +d: Bool, +a1: Bool, +a2: Bool,
    +ha: {agrees_b(d, a1, a2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, d),
       Bool.or(Bool.not(p), a1), Bool.or(Bool.not(p), a2)) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: ha

def opt_and_p_agrees(+p: Bool, +d: Bool, +a1: Bool, +a2: Bool,
    +ha: {agrees_b(d, a1, a2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, d),
       Bool.and(p, a1), Bool.and(p, a2)) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: ha

def life_always_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Logic.imp_bool(p, Bool.and(a1, r1)),
       Logic.imp_bool(p, Bool.and(a2, r2))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: agrees_b_and(dt, rd, a1, a2, r1, r2, ha, hr)

def life_ev_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Bool.or(Bool.not(p), Bool.or(a1, r1)),
       Bool.or(Bool.not(p), Bool.or(a2, r2))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: agrees_b_or(dt, rd, a1, a2, r1, r2, ha, hr)

def life_until_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    +hb: {agrees_b(dt, b1, b2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Bool.or(Bool.not(p), Bool.or(b1, Bool.and(a1, r1))),
       Bool.or(Bool.not(p), Bool.or(b2, Bool.and(a2, r2)))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}:
      agrees_b_same_or(Bool.and(dt, rd), b1, b2, Bool.and(a1, r1), Bool.and(a2, r2),
        agrees_b_weaken_l(dt, rd, b1, b2, hb),
        agrees_b_and(dt, rd, a1, a2, r1, r2, ha, hr))

def life_wuntil_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    +hb: {agrees_b(dt, b1, b2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Logic.imp_bool(p, Bool.or(b1, Bool.and(a1, r1))),
       Logic.imp_bool(p, Bool.or(b2, Bool.and(a2, r2)))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}:
      agrees_b_same_or(Bool.and(dt, rd), b1, b2, Bool.and(a1, r1), Bool.and(a2, r2),
        agrees_b_weaken_l(dt, rd, b1, b2, hb),
        agrees_b_and(dt, rd, a1, a2, r1, r2, ha, hr))

def life_once_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Bool.and(p, Bool.or(a1, r1)),
       Bool.and(p, Bool.or(a2, r2))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: agrees_b_or(dt, rd, a1, a2, r1, r2, ha, hr)

def life_since_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    +hb: {agrees_b(dt, b1, b2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Bool.and(p, Bool.or(b1, Bool.and(a1, r1))),
       Bool.and(p, Bool.or(b2, Bool.and(a2, r2)))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}:
      agrees_b_same_or(Bool.and(dt, rd), b1, b2, Bool.and(a1, r1), Bool.and(a2, r2),
        agrees_b_weaken_l(dt, rd, b1, b2, hb),
        agrees_b_and(dt, rd, a1, a2, r1, r2, ha, hr))

def life_trig_step_agrees(+p: Bool, +dt: Bool, +rd: Bool,
    +a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, +r1: Bool, +r2: Bool,
    +ha: {agrees_b(dt, a1, a2) == True{} : Bool},
    +hb: {agrees_b(dt, b1, b2) == True{} : Bool},
    hr: {agrees_b(rd, r1, r2) == True{} : Bool}) ->
    {agrees_b(Logic.imp_bool(p, Bool.and(dt, rd)),
       Logic.imp_bool(p, Bool.and(b1, Bool.or(a1, r1))),
       Logic.imp_bool(p, Bool.and(b2, Bool.or(a2, r2)))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}:
      agrees_b_same_and(Bool.and(dt, rd), b1, b2, Bool.or(a1, r1), Bool.or(a2, r2),
        agrees_b_weaken_l(dt, rd, b1, b2, hb),
        agrees_b_or(dt, rd, a1, a2, r1, r2, ha, hr))

def life_next_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Lifetime.life_next_sig_from(last, lp, P, d, k, t),
       Lifetime.life_next_sig_from(last, lp, P, a1, k, t),
       Lifetime.life_next_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Lifetime.life_next(last, lp, P, d, t),
          Lifetime.life_next(last, lp, P, a1, t), Lifetime.life_next(last, lp, P, a2, t)),
        vec_agrees_on(kp, Lifetime.life_next_sig_from(last, lp, P, d, kp, 1n+t),
          Lifetime.life_next_sig_from(last, lp, P, a1, kp, 1n+t),
          Lifetime.life_next_sig_from(last, lp, P, a2, kp, 1n+t)),
        agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, 1n+t),
          Lifetime.sig_at(last, lp, d, 1n+t),
          Lifetime.sig_at(last, lp, a1, 1n+t), Lifetime.sig_at(last, lp, a2, 1n+t),
          sig_agrees_at_imp(last, lp, d, a1, a2, h, 1n+t)),
        life_next_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_always_within_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +fuel: Nat, +t: Nat) ->
    {agrees_b(Lifetime.life_always_within(last, lp, P, d, fuel, t),
       Lifetime.life_always_within(last, lp, P, a1, fuel, t),
       Lifetime.life_always_within(last, lp, P, a2, fuel, t)) == True{} : Bool}:
  match fuel:
    case 0n:
      agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, t))
    case 1n+f:
      life_always_step_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t), Lifetime.life_always_within(last, lp, P, d, f, 1n+t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        Lifetime.life_always_within(last, lp, P, a1, f, 1n+t),
        Lifetime.life_always_within(last, lp, P, a2, f, 1n+t),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, t),
        life_always_within_agrees(last, lp, P, d, a1, a2, h, f, 1n+t))

def life_always_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Lifetime.life_always_sig_from(last, lp, P, d, k, t),
       Lifetime.life_always_sig_from(last, lp, P, a1, k, t),
       Lifetime.life_always_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Lifetime.life_always(last, lp, P, d, t),
          Lifetime.life_always(last, lp, P, a1, t), Lifetime.life_always(last, lp, P, a2, t)),
        vec_agrees_on(kp, Lifetime.life_always_sig_from(last, lp, P, d, kp, 1n+t),
          Lifetime.life_always_sig_from(last, lp, P, a1, kp, 1n+t),
          Lifetime.life_always_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_always_within_agrees(last, lp, P, d, a1, a2, h, last, t),
        life_always_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_ev_within_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +fuel: Nat, +t: Nat) ->
    {agrees_b(Lifetime.life_always_within(last, lp, P, d, fuel, t),
       Lifetime.life_eventually_within(last, lp, P, a1, fuel, t),
       Lifetime.life_eventually_within(last, lp, P, a2, fuel, t)) == True{} : Bool}:
  match fuel:
    case 0n:
      opt_not_p_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, t))
    case 1n+f:
      life_ev_step_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t), Lifetime.life_always_within(last, lp, P, d, f, 1n+t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        Lifetime.life_eventually_within(last, lp, P, a1, f, 1n+t),
        Lifetime.life_eventually_within(last, lp, P, a2, f, 1n+t),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, t),
        life_ev_within_agrees(last, lp, P, d, a1, a2, h, f, 1n+t))

def life_ev_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Lifetime.life_always_sig_from(last, lp, P, d, k, t),
       Lifetime.life_eventually_sig_from(last, lp, P, a1, k, t),
       Lifetime.life_eventually_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Lifetime.life_always(last, lp, P, d, t),
          Lifetime.life_eventually(last, lp, P, a1, t), Lifetime.life_eventually(last, lp, P, a2, t)),
        vec_agrees_on(kp, Lifetime.life_always_sig_from(last, lp, P, d, kp, 1n+t),
          Lifetime.life_eventually_sig_from(last, lp, P, a1, kp, 1n+t),
          Lifetime.life_eventually_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_ev_within_agrees(last, lp, P, d, a1, a2, h, last, t),
        life_ev_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_until_within_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +fuel: Nat, +t: Nat) ->
    {agrees_b(Lifetime.life_always_within(last, lp, P, d, fuel, t),
       Lifetime.life_until_within(last, lp, P, a1, b1, fuel, t),
       Lifetime.life_until_within(last, lp, P, a2, b2, fuel, t)) == True{} : Bool}:
  match fuel:
    case 0n:
      opt_not_p_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t),
        Lifetime.sig_at(last, lp, b1, t), Lifetime.sig_at(last, lp, b2, t),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, t))
    case 1n+f:
      life_until_step_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t), Lifetime.life_always_within(last, lp, P, d, f, 1n+t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        Lifetime.sig_at(last, lp, b1, t), Lifetime.sig_at(last, lp, b2, t),
        Lifetime.life_until_within(last, lp, P, a1, b1, f, 1n+t),
        Lifetime.life_until_within(last, lp, P, a2, b2, f, 1n+t),
        sig_agrees_at_imp(last, lp, d, a1, a2, ha, t),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, t),
        life_until_within_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, f, 1n+t))

def life_until_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Lifetime.life_always_sig_from(last, lp, P, d, k, t),
       Lifetime.life_until_sig_from(last, lp, P, a1, b1, k, t),
       Lifetime.life_until_sig_from(last, lp, P, a2, b2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Lifetime.life_always(last, lp, P, d, t),
          Lifetime.life_until(last, lp, P, a1, b1, t), Lifetime.life_until(last, lp, P, a2, b2, t)),
        vec_agrees_on(kp, Lifetime.life_always_sig_from(last, lp, P, d, kp, 1n+t),
          Lifetime.life_until_sig_from(last, lp, P, a1, b1, kp, 1n+t),
          Lifetime.life_until_sig_from(last, lp, P, a2, b2, kp, 1n+t)),
        life_until_within_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, last, t),
        life_until_from_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, kp, 1n+t))

def life_wuntil_within_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +fuel: Nat, +t: Nat) ->
    {agrees_b(Lifetime.life_always_within(last, lp, P, d, fuel, t),
       Lifetime.life_weak_until_within(last, lp, P, a1, b1, fuel, t),
       Lifetime.life_weak_until_within(last, lp, P, a2, b2, fuel, t)) == True{} : Bool}:
  match fuel:
    case 0n:
      agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t),
        Bool.or(Lifetime.sig_at(last, lp, b1, t), Lifetime.sig_at(last, lp, a1, t)),
        Bool.or(Lifetime.sig_at(last, lp, b2, t), Lifetime.sig_at(last, lp, a2, t)),
        agrees_b_same_or(Lifetime.sig_at(last, lp, d, t),
          Lifetime.sig_at(last, lp, b1, t), Lifetime.sig_at(last, lp, b2, t),
          Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
          sig_agrees_at_imp(last, lp, d, b1, b2, hb, t),
          sig_agrees_at_imp(last, lp, d, a1, a2, ha, t)))
    case 1n+f:
      life_wuntil_step_agrees(Lifetime.sig_at(last, lp, P, t),
        Lifetime.sig_at(last, lp, d, t), Lifetime.life_always_within(last, lp, P, d, f, 1n+t),
        Lifetime.sig_at(last, lp, a1, t), Lifetime.sig_at(last, lp, a2, t),
        Lifetime.sig_at(last, lp, b1, t), Lifetime.sig_at(last, lp, b2, t),
        Lifetime.life_weak_until_within(last, lp, P, a1, b1, f, 1n+t),
        Lifetime.life_weak_until_within(last, lp, P, a2, b2, f, 1n+t),
        sig_agrees_at_imp(last, lp, d, a1, a2, ha, t),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, t),
        life_wuntil_within_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, f, 1n+t))

def life_wuntil_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Lifetime.life_always_sig_from(last, lp, P, d, k, t),
       Lifetime.life_weak_until_sig_from(last, lp, P, a1, b1, k, t),
       Lifetime.life_weak_until_sig_from(last, lp, P, a2, b2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Lifetime.life_always(last, lp, P, d, t),
          Lifetime.life_weak_until(last, lp, P, a1, b1, t),
          Lifetime.life_weak_until(last, lp, P, a2, b2, t)),
        vec_agrees_on(kp, Lifetime.life_always_sig_from(last, lp, P, d, kp, 1n+t),
          Lifetime.life_weak_until_sig_from(last, lp, P, a1, b1, kp, 1n+t),
          Lifetime.life_weak_until_sig_from(last, lp, P, a2, b2, kp, 1n+t)),
        life_wuntil_within_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, last, t),
        life_wuntil_from_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, kp, 1n+t))

def life_prev_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_weak_previous(last, lp, P, d, t),
       Past.life_previous(last, lp, P, a1, t),
       Past.life_previous(last, lp, P, a2, t)) == True{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      opt_and_p_agrees(Lifetime.sig_at(last, lp, P, p),
        Lifetime.sig_at(last, lp, d, p),
        Lifetime.sig_at(last, lp, a1, p), Lifetime.sig_at(last, lp, a2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, p))

def life_prev_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_weak_previous_sig_from(last, lp, P, d, k, t),
       Formula.life_previous_sig_from(last, lp, P, a1, k, t),
       Formula.life_previous_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_weak_previous(last, lp, P, d, t),
          Past.life_previous(last, lp, P, a1, t), Past.life_previous(last, lp, P, a2, t)),
        vec_agrees_on(kp, Formula.life_weak_previous_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_previous_sig_from(last, lp, P, a1, kp, 1n+t),
          Formula.life_previous_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_prev_at_agrees(last, lp, P, d, a1, a2, h, t),
        life_prev_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_wprev_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_weak_previous(last, lp, P, d, t),
       Past.life_weak_previous(last, lp, P, a1, t),
       Past.life_weak_previous(last, lp, P, a2, t)) == True{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, p),
        Lifetime.sig_at(last, lp, d, p),
        Lifetime.sig_at(last, lp, a1, p), Lifetime.sig_at(last, lp, a2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, p))

def life_wprev_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_weak_previous_sig_from(last, lp, P, d, k, t),
       Formula.life_weak_previous_sig_from(last, lp, P, a1, k, t),
       Formula.life_weak_previous_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_weak_previous(last, lp, P, d, t),
          Past.life_weak_previous(last, lp, P, a1, t), Past.life_weak_previous(last, lp, P, a2, t)),
        vec_agrees_on(kp, Formula.life_weak_previous_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_weak_previous_sig_from(last, lp, P, a1, kp, 1n+t),
          Formula.life_weak_previous_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_wprev_at_agrees(last, lp, P, d, a1, a2, h, t),
        life_wprev_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_once_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_historically(last, lp, P, d, t),
       Past.life_once(last, lp, P, a1, t),
       Past.life_once(last, lp, P, a2, t)) == True{} : Bool}:
  match t:
    case 0n:
      opt_and_p_agrees(Lifetime.sig_at(last, lp, P, 0n),
        Lifetime.sig_at(last, lp, d, 0n),
        Lifetime.sig_at(last, lp, a1, 0n), Lifetime.sig_at(last, lp, a2, 0n),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, 0n))
    case 1n+p:
      life_once_step_agrees(Lifetime.sig_at(last, lp, P, 1n+p),
        Lifetime.sig_at(last, lp, d, 1n+p), Past.life_historically(last, lp, P, d, p),
        Lifetime.sig_at(last, lp, a1, 1n+p), Lifetime.sig_at(last, lp, a2, 1n+p),
        Past.life_once(last, lp, P, a1, p), Past.life_once(last, lp, P, a2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, 1n+p),
        life_once_at_agrees(last, lp, P, d, a1, a2, h, p))

def life_once_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_historically_sig_from(last, lp, P, d, k, t),
       Formula.life_once_sig_from(last, lp, P, a1, k, t),
       Formula.life_once_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_historically(last, lp, P, d, t),
          Past.life_once(last, lp, P, a1, t), Past.life_once(last, lp, P, a2, t)),
        vec_agrees_on(kp, Formula.life_historically_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_once_sig_from(last, lp, P, a1, kp, 1n+t),
          Formula.life_once_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_once_at_agrees(last, lp, P, d, a1, a2, h, t),
        life_once_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_hist_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_historically(last, lp, P, d, t),
       Past.life_historically(last, lp, P, a1, t),
       Past.life_historically(last, lp, P, a2, t)) == True{} : Bool}:
  match t:
    case 0n:
      agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, 0n),
        Lifetime.sig_at(last, lp, d, 0n),
        Lifetime.sig_at(last, lp, a1, 0n), Lifetime.sig_at(last, lp, a2, 0n),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, 0n))
    case 1n+p:
      life_always_step_agrees(Lifetime.sig_at(last, lp, P, 1n+p),
        Lifetime.sig_at(last, lp, d, 1n+p), Past.life_historically(last, lp, P, d, p),
        Lifetime.sig_at(last, lp, a1, 1n+p), Lifetime.sig_at(last, lp, a2, 1n+p),
        Past.life_historically(last, lp, P, a1, p), Past.life_historically(last, lp, P, a2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, h, 1n+p),
        life_hist_at_agrees(last, lp, P, d, a1, a2, h, p))

def life_hist_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +h: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_historically_sig_from(last, lp, P, d, k, t),
       Formula.life_historically_sig_from(last, lp, P, a1, k, t),
       Formula.life_historically_sig_from(last, lp, P, a2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_historically(last, lp, P, d, t),
          Past.life_historically(last, lp, P, a1, t), Past.life_historically(last, lp, P, a2, t)),
        vec_agrees_on(kp, Formula.life_historically_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_historically_sig_from(last, lp, P, a1, kp, 1n+t),
          Formula.life_historically_sig_from(last, lp, P, a2, kp, 1n+t)),
        life_hist_at_agrees(last, lp, P, d, a1, a2, h, t),
        life_hist_from_agrees(last, lp, P, d, a1, a2, h, kp, 1n+t))

def life_since_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_historically(last, lp, P, d, t),
       Past.life_since(last, lp, P, a1, b1, t),
       Past.life_since(last, lp, P, a2, b2, t)) == True{} : Bool}:
  match t:
    case 0n:
      opt_and_p_agrees(Lifetime.sig_at(last, lp, P, 0n),
        Lifetime.sig_at(last, lp, d, 0n),
        Lifetime.sig_at(last, lp, b1, 0n), Lifetime.sig_at(last, lp, b2, 0n),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, 0n))
    case 1n+p:
      life_since_step_agrees(Lifetime.sig_at(last, lp, P, 1n+p),
        Lifetime.sig_at(last, lp, d, 1n+p), Past.life_historically(last, lp, P, d, p),
        Lifetime.sig_at(last, lp, a1, 1n+p), Lifetime.sig_at(last, lp, a2, 1n+p),
        Lifetime.sig_at(last, lp, b1, 1n+p), Lifetime.sig_at(last, lp, b2, 1n+p),
        Past.life_since(last, lp, P, a1, b1, p), Past.life_since(last, lp, P, a2, b2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, ha, 1n+p),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, 1n+p),
        life_since_at_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, p))

def life_since_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_historically_sig_from(last, lp, P, d, k, t),
       Formula.life_since_sig_from(last, lp, P, a1, b1, k, t),
       Formula.life_since_sig_from(last, lp, P, a2, b2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_historically(last, lp, P, d, t),
          Past.life_since(last, lp, P, a1, b1, t), Past.life_since(last, lp, P, a2, b2, t)),
        vec_agrees_on(kp, Formula.life_historically_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_since_sig_from(last, lp, P, a1, b1, kp, 1n+t),
          Formula.life_since_sig_from(last, lp, P, a2, b2, kp, 1n+t)),
        life_since_at_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, t),
        life_since_from_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, kp, 1n+t))

def life_trig_at_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +t: Nat) ->
    {agrees_b(Past.life_historically(last, lp, P, d, t),
       Past.life_triggered(last, lp, P, a1, b1, t),
       Past.life_triggered(last, lp, P, a2, b2, t)) == True{} : Bool}:
  match t:
    case 0n:
      agrees_b_imp_anc(Lifetime.sig_at(last, lp, P, 0n),
        Lifetime.sig_at(last, lp, d, 0n),
        Lifetime.sig_at(last, lp, b1, 0n), Lifetime.sig_at(last, lp, b2, 0n),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, 0n))
    case 1n+p:
      life_trig_step_agrees(Lifetime.sig_at(last, lp, P, 1n+p),
        Lifetime.sig_at(last, lp, d, 1n+p), Past.life_historically(last, lp, P, d, p),
        Lifetime.sig_at(last, lp, a1, 1n+p), Lifetime.sig_at(last, lp, a2, 1n+p),
        Lifetime.sig_at(last, lp, b1, 1n+p), Lifetime.sig_at(last, lp, b2, 1n+p),
        Past.life_triggered(last, lp, P, a1, b1, p), Past.life_triggered(last, lp, P, a2, b2, p),
        sig_agrees_at_imp(last, lp, d, a1, a2, ha, 1n+p),
        sig_agrees_at_imp(last, lp, d, b1, b2, hb, 1n+p),
        life_trig_at_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, p))

def life_trig_from_agrees(+last: Nat, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +d: Lifetime.Sig(last), +a1: Lifetime.Sig(last), +a2: Lifetime.Sig(last),
    +b1: Lifetime.Sig(last), +b2: Lifetime.Sig(last),
    +ha: {sig_agrees_on_def(last, d, a1, a2) == True{} : Bool},
    +hb: {sig_agrees_on_def(last, d, b1, b2) == True{} : Bool}, +k: Nat, +t: Nat) ->
    {vec_agrees_on(k, Formula.life_historically_sig_from(last, lp, P, d, k, t),
       Formula.life_triggered_sig_from(last, lp, P, a1, b1, k, t),
       Formula.life_triggered_sig_from(last, lp, P, a2, b2, k, t)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Logic.and_join(
        agrees_b(Past.life_historically(last, lp, P, d, t),
          Past.life_triggered(last, lp, P, a1, b1, t), Past.life_triggered(last, lp, P, a2, b2, t)),
        vec_agrees_on(kp, Formula.life_historically_sig_from(last, lp, P, d, kp, 1n+t),
          Formula.life_triggered_sig_from(last, lp, P, a1, b1, kp, 1n+t),
          Formula.life_triggered_sig_from(last, lp, P, a2, b2, kp, 1n+t)),
        life_trig_at_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, t),
        life_trig_from_agrees(last, lp, P, d, a1, a2, b1, b2, ha, hb, kp, 1n+t))

# Batch liftings for all 13 temporal & anchor operators.
def all_agree_life_next(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_next_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_next_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_next_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.life_next_sig(last, lp, P, hd),
              Lifetime.life_next_sig(last, lp, P, hx), Lifetime.life_next_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_next_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_next_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_next_sig(n, nu, last, tr, mp, te, ty)),
            life_next_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_next(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_always(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.life_always_sig(last, lp, P, hd),
              Lifetime.life_always_sig(last, lp, P, hx), Lifetime.life_always_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_always_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_always_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_always_sig(n, nu, last, tr, mp, te, ty)),
            life_always_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_always(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_ev(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_eventually_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_eventually_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.life_always_sig(last, lp, P, hd),
              Lifetime.life_eventually_sig(last, lp, P, hx),
              Lifetime.life_eventually_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_always_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_eventually_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_eventually_sig(n, nu, last, tr, mp, te, ty)),
            life_ev_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_ev(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_until(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, ds),
       Formula.zip_life_until_sig(n, nu, last, tr, m, envs, a1, b1),
       Formula.zip_life_until_sig(n, nu, last, tr, m, envs, a2, b2)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds a1 a2 b1 b2:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.life_always_sig(last, lp, P, hd),
              Lifetime.life_until_sig(last, lp, P, ha1, hb1),
              Lifetime.life_until_sig(last, lp, P, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_always_sig(n, nu, last, tr, mp, te, td),
              Formula.zip_life_until_sig(n, nu, last, tr, mp, te, ta1, tb1),
              Formula.zip_life_until_sig(n, nu, last, tr, mp, te, ta2, tb2)),
            life_until_from_agrees(last, lp, P, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb), 1n+last, 0n),
            all_agree_life_until(n, nu, last, tr, mp, te, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

def all_agree_life_wuntil(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_always_sig(n, nu, last, tr, m, envs, ds),
       Formula.zip_life_weak_until_sig(n, nu, last, tr, m, envs, a1, b1),
       Formula.zip_life_weak_until_sig(n, nu, last, tr, m, envs, a2, b2)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds a1 a2 b1 b2:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.life_always_sig(last, lp, P, hd),
              Lifetime.life_weak_until_sig(last, lp, P, ha1, hb1),
              Lifetime.life_weak_until_sig(last, lp, P, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_always_sig(n, nu, last, tr, mp, te, td),
              Formula.zip_life_weak_until_sig(n, nu, last, tr, mp, te, ta1, tb1),
              Formula.zip_life_weak_until_sig(n, nu, last, tr, mp, te, ta2, tb2)),
            life_wuntil_from_agrees(last, lp, P, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb), 1n+last, 0n),
            all_agree_life_wuntil(n, nu, last, tr, mp, te, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

def all_agree_life_prev(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_weak_previous_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_previous_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_previous_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_weak_previous_sig(last, lp, P, hd),
              Formula.life_previous_sig(last, lp, P, hx), Formula.life_previous_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_weak_previous_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_previous_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_previous_sig(n, nu, last, tr, mp, te, ty)),
            life_prev_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_prev(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_wprev(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_weak_previous_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_weak_previous_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_weak_previous_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_weak_previous_sig(last, lp, P, hd),
              Formula.life_weak_previous_sig(last, lp, P, hx),
              Formula.life_weak_previous_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_weak_previous_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_weak_previous_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_weak_previous_sig(n, nu, last, tr, mp, te, ty)),
            life_wprev_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_wprev(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_once(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_once_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_once_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_historically_sig(last, lp, P, hd),
              Formula.life_once_sig(last, lp, P, hx), Formula.life_once_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_historically_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_once_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_once_sig(n, nu, last, tr, mp, te, ty)),
            life_once_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_once(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_hist(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_historically_sig(last, lp, P, hd),
              Formula.life_historically_sig(last, lp, P, hx),
              Formula.life_historically_sig(last, lp, P, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_historically_sig(n, nu, last, tr, mp, te, td),
              Formula.map_life_historically_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_life_historically_sig(n, nu, last, tr, mp, te, ty)),
            life_hist_from_agrees(last, lp, P, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h), 1n+last, 0n),
            all_agree_life_hist(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_life_since(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, ds),
       Formula.zip_life_since_sig(n, nu, last, tr, m, envs, a1, b1),
       Formula.zip_life_since_sig(n, nu, last, tr, m, envs, a2, b2)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds a1 a2 b1 b2:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_historically_sig(last, lp, P, hd),
              Formula.life_since_sig(last, lp, P, ha1, hb1),
              Formula.life_since_sig(last, lp, P, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_historically_sig(n, nu, last, tr, mp, te, td),
              Formula.zip_life_since_sig(n, nu, last, tr, mp, te, ta1, tb1),
              Formula.zip_life_since_sig(n, nu, last, tr, mp, te, ta2, tb2)),
            life_since_from_agrees(last, lp, P, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb), 1n+last, 0n),
            all_agree_life_since(n, nu, last, tr, mp, te, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

def all_agree_life_trig(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m),
    +a1: NormLower.SigVec(last, m), +a2: NormLower.SigVec(last, m),
    +b1: NormLower.SigVec(last, m), +b2: NormLower.SigVec(last, m),
    +ha: {all_sigs_agree_on_def(last, m, ds, a1, a2) == True{} : Bool},
    +hb: {all_sigs_agree_on_def(last, m, ds, b1, b2) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_life_historically_sig(n, nu, last, tr, m, envs, ds),
       Formula.zip_life_triggered_sig(n, nu, last, tr, m, envs, a1, b1),
       Formula.zip_life_triggered_sig(n, nu, last, tr, m, envs, a2, b2)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds a1 a2 b1 b2:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{ha1, ta1}
             FinLib.Cell{ha2, ta2} FinLib.Cell{hb1, tb1} FinLib.Cell{hb2, tb2}:
          +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
          +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Formula.life_historically_sig(last, lp, P, hd),
              Formula.life_triggered_sig(last, lp, P, ha1, hb1),
              Formula.life_triggered_sig(last, lp, P, ha2, hb2)),
            all_sigs_agree_on_def(last, mp, Formula.map_life_historically_sig(n, nu, last, tr, mp, te, td),
              Formula.zip_life_triggered_sig(n, nu, last, tr, mp, te, ta1, tb1),
              Formula.zip_life_triggered_sig(n, nu, last, tr, mp, te, ta2, tb2)),
            life_trig_from_agrees(last, lp, P, hd, ha1, ha2, hb1, hb2,
              Logic.and_left(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_left(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb), 1n+last, 0n),
            all_agree_life_trig(n, nu, last, tr, mp, te, td, ta1, ta2, tb1, tb2,
              Logic.and_right(sig_agrees_on_def(last, hd, ha1, ha2),
                all_sigs_agree_on_def(last, mp, td, ta1, ta2), ha),
              Logic.and_right(sig_agrees_on_def(last, hd, hb1, hb2),
                all_sigs_agree_on_def(last, mp, td, tb1, tb2), hb)))

def all_agree_initially(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_initially_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_initially_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_initially_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +st: Lifetime.Sig(last) = Formula.starts_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.sig_imp(last, st, hd),
              Lifetime.sig_imp(last, st, hx), Lifetime.sig_imp(last, st, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_initially_sig(n, nu, last, tr, mp, te, td),
              Formula.map_initially_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_initially_sig(n, nu, last, tr, mp, te, ty)),
            vec_agrees_imp_anc(1n+last, st, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)),
            all_agree_initially(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

def all_agree_finally(+n: Nat, +nu: Nat, +last: Nat, +tr: Trace.LassoTrace<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, m), +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m),
    +h: {all_sigs_agree_on_def(last, m, ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.map_finally_sig(n, nu, last, tr, m, envs, ds),
       Formula.map_finally_sig(n, nu, last, tr, m, envs, xs),
       Formula.map_finally_sig(n, nu, last, tr, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs ds xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          +en: Lifetime.Sig(last) = Formula.ends_sig_of(n, nu, last, tr, Environment.list_env_this(nu, e))
          Logic.and_join(
            sig_agrees_on_def(last, Lifetime.sig_imp(last, en, hd),
              Lifetime.sig_imp(last, en, hx), Lifetime.sig_imp(last, en, hy)),
            all_sigs_agree_on_def(last, mp, Formula.map_finally_sig(n, nu, last, tr, mp, te, td),
              Formula.map_finally_sig(n, nu, last, tr, mp, te, tx),
              Formula.map_finally_sig(n, nu, last, tr, mp, te, ty)),
            vec_agrees_imp_anc(1n+last, en, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)),
            all_agree_finally(n, nu, last, tr, mp, te, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, mp, td, tx, ty), h)))

# Quantifier and LetSet agreement combinators.
def all_agree_take(+last: Nat, +a: Nat, +b: Nat,
    +ds: NormLower.SigVec(last, Nat.add(a, b)),
    +xs: NormLower.SigVec(last, Nat.add(a, b)),
    +ys: NormLower.SigVec(last, Nat.add(a, b)),
    +h: {all_sigs_agree_on_def(last, Nat.add(a, b), ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, a,
       Formula.vec_take(Lifetime.Sig(last), a, b, ds),
       Formula.vec_take(Lifetime.Sig(last), a, b, xs),
       Formula.vec_take(Lifetime.Sig(last), a, b, ys)) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+ap:
      match ds xs ys:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Logic.and_join(sig_agrees_on_def(last, hd, hx, hy),
            all_sigs_agree_on_def(last, ap,
              Formula.vec_take(Lifetime.Sig(last), ap, b, td),
              Formula.vec_take(Lifetime.Sig(last), ap, b, tx),
              Formula.vec_take(Lifetime.Sig(last), ap, b, ty)),
            Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
              all_sigs_agree_on_def(last, Nat.add(ap, b), td, tx, ty), h),
            all_agree_take(last, ap, b, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, Nat.add(ap, b), td, tx, ty), h)))

def all_agree_drop(+last: Nat, +a: Nat, +b: Nat,
    +ds: NormLower.SigVec(last, Nat.add(a, b)),
    +xs: NormLower.SigVec(last, Nat.add(a, b)),
    +ys: NormLower.SigVec(last, Nat.add(a, b)),
    +h: {all_sigs_agree_on_def(last, Nat.add(a, b), ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, b,
       Formula.vec_drop(Lifetime.Sig(last), a, b, ds),
       Formula.vec_drop(Lifetime.Sig(last), a, b, xs),
       Formula.vec_drop(Lifetime.Sig(last), a, b, ys)) == True{} : Bool}:
  match a:
    case 0n: h
    case 1n+ap:
      match ds xs ys:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          all_agree_drop(last, ap, b, td, tx, ty,
            Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
              all_sigs_agree_on_def(last, Nat.add(ap, b), td, tx, ty), h))

def col_at_slot_agrees(+last: Nat, +k: Nat,
    +ds: NormLower.SigVec(last, k), +xs: NormLower.SigVec(last, k), +ys: NormLower.SigVec(last, k),
    +h: {all_sigs_agree_on_def(last, k, ds, xs, ys) == True{} : Bool},
    +s: FinLib.At(1n+last)) ->
    {vec_agrees_on(k, Formula.col_at_slot(last, k, ds, s),
       Formula.col_at_slot(last, k, xs, s), Formula.col_at_slot(last, k, ys, s)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ds xs ys:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Logic.and_join(
            agrees_b(FinLib.get(Bool, 1n+last, hd, s),
              FinLib.get(Bool, 1n+last, hx, s), FinLib.get(Bool, 1n+last, hy, s)),
            vec_agrees_on(kp, Formula.col_at_slot(last, kp, td, s),
              Formula.col_at_slot(last, kp, tx, s), Formula.col_at_slot(last, kp, ty, s)),
            vec_agrees_get(1n+last, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, kp, td, tx, ty), h), s),
            col_at_slot_agrees(last, kp, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, kp, td, tx, ty), h), s))

def quant_and_bit_eq(+hm: Bool, +hbd: Bool, +h1: Bool, +h2: Bool,
    +ha: {agrees_b(hbd, h1, h2) == True{} : Bool},
    +hd: {Logic.imp_bool(hm, hbd) == True{} : Bool}) ->
    {Bool.and(hm, h1) == Bool.and(hm, h2) : Bool}:
  match hm:
    case False{}: {==}
    case True{}: agrees_b_sound(hbd, h1, h2, ha, hd)

def quant_imp_bit_eq(+hm: Bool, +hbd: Bool, +h1: Bool, +h2: Bool,
    +ha: {agrees_b(hbd, h1, h2) == True{} : Bool},
    +hd: {Logic.imp_bool(hm, hbd) == True{} : Bool}) ->
    {Logic.imp_bool(hm, h1) == Logic.imp_bool(hm, h2) : Bool}:
  match hm:
    case False{}: {==}
    case True{}: agrees_b_sound(hbd, h1, h2, ha, hd)

def quant_mask_and_eq(+nu: Nat, +dm: FinLib.Vec(Bool, nu), +bd: FinLib.Vec(Bool, nu),
    +b1: FinLib.Vec(Bool, nu), +b2: FinLib.Vec(Bool, nu),
    +ha: {vec_agrees_on(nu, bd, b1, b2) == True{} : Bool},
    +hd: {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)) == True{} : Bool}) ->
    {Lifetime.vec_and(nu, dm, b1) == Lifetime.vec_and(nu, dm, b2) : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match dm b1 b2:
        case FinLib.VNil{} FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+kp:
      match dm bd b1 b2:
        case FinLib.Cell{hm, tm} FinLib.Cell{hbd, tbd} FinLib.Cell{h1, t1} FinLib.Cell{h2, t2}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Bool.and(hm, h1), Bool.and(hm, h2),
            Lifetime.vec_and(kp, tm, t1), Lifetime.vec_and(kp, tm, t2),
            quant_and_bit_eq(hm, hbd, h1, h2,
              Logic.and_left(agrees_b(hbd, h1, h2), vec_agrees_on(kp, tbd, t1, t2), ha),
              Logic.and_left(Logic.imp_bool(hm, hbd),
                FinLib.vec_all_true(kp, Lifetime.vec_imp(kp, tm, tbd)), hd)),
            quant_mask_and_eq(kp, tm, tbd, t1, t2,
              Logic.and_right(agrees_b(hbd, h1, h2), vec_agrees_on(kp, tbd, t1, t2), ha),
              Logic.and_right(Logic.imp_bool(hm, hbd),
                FinLib.vec_all_true(kp, Lifetime.vec_imp(kp, tm, tbd)), hd)))

def quant_mask_imp_eq(+nu: Nat, +dm: FinLib.Vec(Bool, nu), +bd: FinLib.Vec(Bool, nu),
    +b1: FinLib.Vec(Bool, nu), +b2: FinLib.Vec(Bool, nu),
    +ha: {vec_agrees_on(nu, bd, b1, b2) == True{} : Bool},
    +hd: {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)) == True{} : Bool}) ->
    {Lifetime.vec_imp(nu, dm, b1) == Lifetime.vec_imp(nu, dm, b2) : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match dm b1 b2:
        case FinLib.VNil{} FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+kp:
      match dm bd b1 b2:
        case FinLib.Cell{hm, tm} FinLib.Cell{hbd, tbd} FinLib.Cell{h1, t1} FinLib.Cell{h2, t2}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Logic.imp_bool(hm, h1), Logic.imp_bool(hm, h2),
            Lifetime.vec_imp(kp, tm, t1), Lifetime.vec_imp(kp, tm, t2),
            quant_imp_bit_eq(hm, hbd, h1, h2,
              Logic.and_left(agrees_b(hbd, h1, h2), vec_agrees_on(kp, tbd, t1, t2), ha),
              Logic.and_left(Logic.imp_bool(hm, hbd),
                FinLib.vec_all_true(kp, Lifetime.vec_imp(kp, tm, tbd)), hd)),
            quant_mask_imp_eq(kp, tm, tbd, t1, t2,
              Logic.and_right(agrees_b(hbd, h1, h2), vec_agrees_on(kp, tbd, t1, t2), ha),
              Logic.and_right(Logic.imp_bool(hm, hbd),
                FinLib.vec_all_true(kp, Lifetime.vec_imp(kp, tm, tbd)), hd)))

def quant_eval_mask_eq(+nu: Nat, +q: Formula.QuantKind, +dm: FinLib.Vec(Bool, nu),
    +bd: FinLib.Vec(Bool, nu), +b1: FinLib.Vec(Bool, nu), +b2: FinLib.Vec(Bool, nu),
    +ha: {vec_agrees_on(nu, bd, b1, b2) == True{} : Bool},
    +hd: {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)) == True{} : Bool}) ->
    {Formula.quant_eval_mask(nu, q, dm, b1) == Formula.quant_eval_mask(nu, q, dm, b2) : Bool}:
  match q:
    case Formula.QAll{}:
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.vec_all_true(nu, v),
        Lifetime.vec_imp(nu, dm, b1), Lifetime.vec_imp(nu, dm, b2),
        quant_mask_imp_eq(nu, dm, bd, b1, b2, ha, hd))
    case Formula.QSome{}:
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => FinLib.vec_any_true(nu, v),
        Lifetime.vec_and(nu, dm, b1), Lifetime.vec_and(nu, dm, b2),
        quant_mask_and_eq(nu, dm, bd, b1, b2, ha, hd))
    case Formula.QNo{}:
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => Bool.not(FinLib.vec_any_true(nu, v)),
        Lifetime.vec_and(nu, dm, b1), Lifetime.vec_and(nu, dm, b2),
        quant_mask_and_eq(nu, dm, bd, b1, b2, ha, hd))
    case Formula.QOne{}:
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => NatLib.nat_eq(FinLib.count_true(nu, v), 1n),
        Lifetime.vec_and(nu, dm, b1), Lifetime.vec_and(nu, dm, b2),
        quant_mask_and_eq(nu, dm, bd, b1, b2, ha, hd))
    case Formula.QLone{}:
      Equal.cong(FinLib.Vec(Bool, nu), Bool, v => NatLib.is_le(FinLib.count_true(nu, v), 1n),
        Lifetime.vec_and(nu, dm, b1), Lifetime.vec_and(nu, dm, b2),
        quant_mask_and_eq(nu, dm, bd, b1, b2, ha, hd))

def quant_eval_mask_agrees_step(+nu: Nat, +q: Formula.QuantKind, +dm: FinLib.Vec(Bool, nu),
    +bd: FinLib.Vec(Bool, nu), +b1: FinLib.Vec(Bool, nu), +b2: FinLib.Vec(Bool, nu),
    +ha: {vec_agrees_on(nu, bd, b1, b2) == True{} : Bool},
    +d_val: Bool, hd: {FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)) == d_val : Bool}) ->
    {agrees_b(d_val, Formula.quant_eval_mask(nu, q, dm, b1),
       Formula.quant_eval_mask(nu, q, dm, b2)) == True{} : Bool}:
  match d_val:
    case False{}: {==}
    case True{}:
      Logic.bool_eq_complete(
        Formula.quant_eval_mask(nu, q, dm, b1), Formula.quant_eval_mask(nu, q, dm, b2),
        quant_eval_mask_eq(nu, q, dm, bd, b1, b2, ha, hd))

def reduce_quant_agrees_go(+nu: Nat, +last: Nat, +q: Formula.QuantKind,
    +bds: NormLower.SigVec(last, nu), +bx: NormLower.SigVec(last, nu), +by: NormLower.SigVec(last, nu),
    +h: {all_sigs_agree_on_def(last, nu, bds, bx, by) == True{} : Bool},
    +k: Nat, +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k)) ->
    {vec_agrees_on(k,
       Formula.reduce_quant_go(nu, last, Formula.QAll{}, bds, k, dms, idxs),
       Formula.reduce_quant_go(nu, last, q, bx, k, dms, idxs),
       Formula.reduce_quant_go(nu, last, q, by, k, dms, idxs)) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match dms idxs:
        case FinLib.Cell{dm, t_dm} FinLib.Cell{ix, t_ix}:
          +bd: FinLib.Vec(Bool, nu) = Formula.col_at_slot(last, nu, bds, ix)
          +b1: FinLib.Vec(Bool, nu) = Formula.col_at_slot(last, nu, bx, ix)
          +b2: FinLib.Vec(Bool, nu) = Formula.col_at_slot(last, nu, by, ix)
          Logic.and_join(
            agrees_b(FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)),
              Formula.quant_eval_mask(nu, q, dm, b1), Formula.quant_eval_mask(nu, q, dm, b2)),
            vec_agrees_on(kp,
              Formula.reduce_quant_go(nu, last, Formula.QAll{}, bds, kp, t_dm, t_ix),
              Formula.reduce_quant_go(nu, last, q, bx, kp, t_dm, t_ix),
              Formula.reduce_quant_go(nu, last, q, by, kp, t_dm, t_ix)),
            quant_eval_mask_agrees_step(nu, q, dm, bd, b1, b2,
              col_at_slot_agrees(last, nu, bds, bx, by, h, ix),
              FinLib.vec_all_true(nu, Lifetime.vec_imp(nu, dm, bd)), {==}),
            reduce_quant_agrees_go(nu, last, q, bds, bx, by, h, kp, t_dm, t_ix))

def unflat_quant_agrees_same_ctx(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, Nat.mul(m, nu)),
    +xs: NormLower.SigVec(last, Nat.mul(m, nu)),
    +ys: NormLower.SigVec(last, Nat.mul(m, nu)),
    +h: {all_sigs_agree_on_def(last, Nat.mul(m, nu), ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, m, envs, ds),
       Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, xs),
       Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, te}:
          Logic.and_join(
            sig_agrees_on_def(last,
              Formula.reduce_quant_go(nu, last, Formula.QAll{},
                Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ds),
                1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
              Formula.reduce_quant_go(nu, last, q,
                Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), xs),
                1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
              Formula.reduce_quant_go(nu, last, q,
                Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ys),
                1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last))),
            all_sigs_agree_on_def(last, mp,
              Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, mp, te,
                Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ds)),
              Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, mp, te,
                Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), xs)),
              Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, mp, te,
                Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ys))),
            reduce_quant_agrees_go(nu, last, q,
              Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ds),
              Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), xs),
              Formula.vec_take(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ys),
              all_agree_take(last, nu, Nat.mul(mp, nu), ds, xs, ys, h),
              1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), FinLib.indices(1n+last)),
            unflat_quant_agrees_same_ctx(n, nu, last, ctx, q, dom, mp, te,
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ds),
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), xs),
              Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), ys),
              all_agree_drop(last, nu, Nat.mul(mp, nu), ds, xs, ys, h)))

def all_agree_quant_pctx(+n: Nat, +nu: Nat, +last: Nat, +pctx: PartCtx<n, nu, last>,
    +b1: Bool, +b2: Bool, +q: Formula.QuantKind, +dom_id: Nat,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +ds: NormLower.SigVec(last, Nat.mul(m, nu)),
    +xs: NormLower.SigVec(last, Nat.mul(m, nu)),
    +ys: NormLower.SigVec(last, Nat.mul(m, nu)),
    +h: {all_sigs_agree_on_def(last, Nat.mul(m, nu), ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.zip_sig_and(last, m,
         Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
         Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
           Formula.QAll{}, Formula.DInTable{dom_id}, m, envs, ds)),
       Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
         q, Formula.DInTable{dom_id}, m, envs, xs),
       Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
         q, Formula.DInTable{dom_id}, m, envs, ys)) == True{} : Bool}:
  +c0: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pctx, False{})
  +c1: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pctx, b1)
  +c2: Formula.ObsCtx<n, nu, last> = complete_ctx(n, nu, last, pctx, b2)
  +h1: {Formula.unflat_quant_sigs(n, nu, last, c1, q, Formula.DInTable{dom_id}, m, envs, xs) ==
        Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, xs) :
        NormLower.SigVec(last, m)} =
    unflat_quant_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
      complete_atom_list(last, b1, part_atoms(n, nu, last, pctx)),
      complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
      complete_dom_list(nu, last, part_doms(n, nu, last, pctx)),
      q, Formula.DInTable{dom_id}, m, envs, xs)
  +h2: {Formula.unflat_quant_sigs(n, nu, last, c2, q, Formula.DInTable{dom_id}, m, envs, ys) ==
        Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, ys) :
        NormLower.SigVec(last, m)} =
    unflat_quant_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
      complete_atom_list(last, b2, part_atoms(n, nu, last, pctx)),
      complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
      complete_dom_list(nu, last, part_doms(n, nu, last, pctx)),
      q, Formula.DInTable{dom_id}, m, envs, ys)
  %Equal.sym(NormLower.SigVec(last, m),
     Formula.unflat_quant_sigs(n, nu, last, c1, q, Formula.DInTable{dom_id}, m, envs, xs),
     Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, xs), h1) :
    {all_sigs_agree_on_def(last, m,
       Formula.zip_sig_and(last, m,
         Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
         Formula.unflat_quant_sigs(n, nu, last, c0, Formula.QAll{}, Formula.DInTable{dom_id}, m, envs, ds)),
       _, Formula.unflat_quant_sigs(n, nu, last, c2, q, Formula.DInTable{dom_id}, m, envs, ys)) == True{} : Bool}
  %Equal.sym(NormLower.SigVec(last, m),
     Formula.unflat_quant_sigs(n, nu, last, c2, q, Formula.DInTable{dom_id}, m, envs, ys),
     Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, ys), h2) :
    {all_sigs_agree_on_def(last, m,
       Formula.zip_sig_and(last, m,
         Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
         Formula.unflat_quant_sigs(n, nu, last, c0, Formula.QAll{}, Formula.DInTable{dom_id}, m, envs, ds)),
       Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, xs), _) == True{} : Bool}
  all_agree_weaken_r(last, m,
    Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
    Formula.unflat_quant_sigs(n, nu, last, c0, Formula.QAll{}, Formula.DInTable{dom_id}, m, envs, ds),
    Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, xs),
    Formula.unflat_quant_sigs(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, ys),
    unflat_quant_agrees_same_ctx(n, nu, last, c0, q, Formula.DInTable{dom_id}, m, envs, ds, xs, ys, h))

def diag_sig_agrees_go(+last: Nat, +k: Nat,
    +ds: NormLower.SigVec(last, k), +xs: NormLower.SigVec(last, k), +ys: NormLower.SigVec(last, k),
    +h: {all_sigs_agree_on_def(last, k, ds, xs, ys) == True{} : Bool},
    +idxs: FinLib.Vec(FinLib.At(1n+last), k)) ->
    {vec_agrees_on(k, Formula.diag_sig_go(last, k, ds, idxs),
       Formula.diag_sig_go(last, k, xs, idxs), Formula.diag_sig_go(last, k, ys, idxs)) ==
     True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ds xs ys idxs:
        case FinLib.Cell{hd, td} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty} FinLib.Cell{ix, t_ix}:
          Logic.and_join(
            agrees_b(FinLib.get(Bool, 1n+last, hd, ix),
              FinLib.get(Bool, 1n+last, hx, ix), FinLib.get(Bool, 1n+last, hy, ix)),
            vec_agrees_on(kp, Formula.diag_sig_go(last, kp, td, t_ix),
              Formula.diag_sig_go(last, kp, tx, t_ix), Formula.diag_sig_go(last, kp, ty, t_ix)),
            vec_agrees_get(1n+last, hd, hx, hy,
              Logic.and_left(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, kp, td, tx, ty), h), ix),
            diag_sig_agrees_go(last, kp, td, tx, ty,
              Logic.and_right(sig_agrees_on_def(last, hd, hx, hy),
                all_sigs_agree_on_def(last, kp, td, tx, ty), h), t_ix))

def unflat_let_agrees_on_def(+last: Nat, +m: Nat,
    +ds: NormLower.SigVec(last, Nat.mul(m, 1n+last)),
    +xs: NormLower.SigVec(last, Nat.mul(m, 1n+last)),
    +ys: NormLower.SigVec(last, Nat.mul(m, 1n+last)),
    +h: {all_sigs_agree_on_def(last, Nat.mul(m, 1n+last), ds, xs, ys) == True{} : Bool}) ->
    {all_sigs_agree_on_def(last, m,
       Formula.unflat_let_sigs(last, m, ds),
       Formula.unflat_let_sigs(last, m, xs),
       Formula.unflat_let_sigs(last, m, ys)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+mp:
      Logic.and_join(
        sig_agrees_on_def(last,
          Formula.diag_sig(last, Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ds)),
          Formula.diag_sig(last, Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), xs)),
          Formula.diag_sig(last, Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ys))),
        all_sigs_agree_on_def(last, mp,
          Formula.unflat_let_sigs(last, mp, Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ds)),
          Formula.unflat_let_sigs(last, mp, Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), xs)),
          Formula.unflat_let_sigs(last, mp, Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ys))),
        diag_sig_agrees_go(last, 1n+last,
          Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ds),
          Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), xs),
          Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ys),
          all_agree_take(last, 1n+last, Nat.mul(mp, 1n+last), ds, xs, ys, h),
          FinLib.indices(1n+last)),
        unflat_let_agrees_on_def(last, mp,
          Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ds),
          Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), xs),
          Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), ys),
          all_agree_drop(last, 1n+last, Nat.mul(mp, 1n+last), ds, xs, ys, h)))

# Raw completion independence (needed inside one/lone counting barriers).
def raw_completion_indep_vec(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +b1: Bool, +b2: Bool,
    +f: PFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {all_sigs_agree_on_def(last, m,
       defined_sig_vec(n, nu, last, pctx, f, m, envs),
       Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
         to_source_formula(f), m, envs),
       Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
         to_source_formula(f), m, envs)) == True{} : Bool}:
  match f:
    case PAtom{id}: map_atom_complete_agrees(n, nu, last, pctx, b1, b2, id, m, envs)
    case PTruth{}:
      all_sigs_agree_refl(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})))
    case PNot{p}:
      all_agree_not(last, m,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PAnd{p, q}:
      all_agree_and(last, m,
        defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs))
    case POr{p, q}:
      all_agree_or(last, m,
        defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs))
    case PImplies{p, q}:
      all_agree_or(last, m,
        defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
        Formula.map_sig_not(last, m,
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)),
        Formula.map_sig_not(last, m,
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs),
        all_agree_not(last, m, defined_sig_vec(n, nu, last, pctx, p, m, envs),
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
          raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs))
    case PIte{c, p, q}:
      +dc: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, c, m, envs)
      +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
      +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
      +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
      +dall: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dc, dpq)
      +c1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(c), m, envs)
      +c2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(c), m, envs)
      +p1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)
      +p2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)
      +q1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs)
      +q2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs)
      +hc: {all_sigs_agree_on_def(last, m, dall, c1, c2) == True{} : Bool} =
        all_agree_weaken_l(last, m, dc, dpq, c1, c2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, c, m, envs))
      +hp: {all_sigs_agree_on_def(last, m, dall, p1, p2) == True{} : Bool} =
        all_agree_weaken_r(last, m, dc, dpq, p1, p2,
          all_agree_weaken_l(last, m, dp, dq, p1, p2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)))
      +hq: {all_sigs_agree_on_def(last, m, dall, q1, q2) == True{} : Bool} =
        all_agree_weaken_r(last, m, dc, dpq, q1, q2,
          all_agree_weaken_r(last, m, dp, dq, q1, q2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs)))
      all_agree_same_and(last, m, dall,
        Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, c1), p1),
        Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, c2), p2),
        Formula.zip_sig_or(last, m, c1, q1), Formula.zip_sig_or(last, m, c2, q2),
        all_agree_same_or(last, m, dall, Formula.map_sig_not(last, m, c1), Formula.map_sig_not(last, m, c2),
          p1, p2, all_agree_not(last, m, dall, c1, c2, hc), hp),
        all_agree_same_or(last, m, dall, c1, c2, q1, q2, hc, hq))
    case PNext{p}:
      all_agree_life_next(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PEventually{p}:
      all_agree_life_ev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PAlways{p}:
      all_agree_life_always(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PUntil{p, q}:
      +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
      +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
      +p1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)
      +p2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)
      +q1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs)
      +q2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs)
      all_agree_life_until(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m, dp, dq), p1, p2, q1, q2,
        all_agree_weaken_l(last, m, dp, dq, p1, p2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)),
        all_agree_weaken_r(last, m, dp, dq, q1, q2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs)))
    case PWeakUntil{p, q}:
      +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
      +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
      +p1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)
      +p2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)
      +q1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs)
      +q2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs)
      all_agree_life_wuntil(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m, dp, dq), p1, p2, q1, q2,
        all_agree_weaken_l(last, m, dp, dq, p1, p2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)),
        all_agree_weaken_r(last, m, dp, dq, q1, q2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs)))
    case PPrevious{p}:
      all_agree_life_prev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PWeakPrevious{p}:
      all_agree_life_wprev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case POnce{p}:
      all_agree_life_once(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PHistorically{p}:
      all_agree_life_hist(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PSince{p, q}:
      +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
      +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
      +p1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)
      +p2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)
      +q1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs)
      +q2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs)
      all_agree_life_since(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m, dp, dq), p1, p2, q1, q2,
        all_agree_weaken_l(last, m, dp, dq, p1, p2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)),
        all_agree_weaken_r(last, m, dp, dq, q1, q2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs)))
    case PTriggered{p, q}:
      +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
      +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
      +p1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs)
      +p2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs)
      +q1: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), m, envs)
      +q2: NormLower.SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), m, envs)
      all_agree_life_trig(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        Formula.zip_sig_and(last, m, dp, dq), p1, p2, q1, q2,
        all_agree_weaken_l(last, m, dp, dq, p1, p2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs)),
        all_agree_weaken_r(last, m, dp, dq, q1, q2, raw_completion_indep_vec(n, nu, last, pctx, b1, b2, q, m, envs)))
    case PInitially{p}:
      all_agree_initially(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PFinally{p}:
      all_agree_finally(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), m, envs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, p, m, envs))
    case PQuant{q, dom_id, body}:
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
      all_agree_quant_pctx(n, nu, last, pctx, b1, b2, q, dom_id, m, envs,
        defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), Nat.mul(m, nu), qenvs),
        Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), Nat.mul(m, nu), qenvs),
        raw_completion_indep_vec(n, nu, last, pctx, b1, b2, body, Nat.mul(m, nu), qenvs))
    case PLetSet{dom_id, body}:
      +l0: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), Formula.DInTable{dom_id}, m, envs)
      +l1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, b1), Formula.DInTable{dom_id}, m, envs)
      +l2: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, b2), Formula.DInTable{dom_id}, m, envs)
      +hl1: {l1 == l0 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          complete_atom_list(last, b1, part_atoms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), Formula.DInTable{dom_id}, m, envs)
      +hl2: {l2 == l0 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          complete_atom_list(last, b2, part_atoms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), Formula.DInTable{dom_id}, m, envs)
      %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l1, l0, hl1) :
        {all_sigs_agree_on_def(last, m,
           Formula.zip_sig_and(last, m,
             Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
             Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0))),
           Formula.unflat_let_sigs(last, m,
             Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
               to_source_formula(body), Nat.mul(m, 1n+last), _)),
           Formula.unflat_let_sigs(last, m,
             Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
               to_source_formula(body), Nat.mul(m, 1n+last), l2))) == True{} : Bool}
      %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l2, l0, hl2) :
        {all_sigs_agree_on_def(last, m,
           Formula.zip_sig_and(last, m,
             Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
             Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0))),
           Formula.unflat_let_sigs(last, m,
             Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
               to_source_formula(body), Nat.mul(m, 1n+last), l0)),
           Formula.unflat_let_sigs(last, m,
             Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
               to_source_formula(body), Nat.mul(m, 1n+last), _))) == True{} : Bool}
      all_agree_weaken_r(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0)),
        Formula.unflat_let_sigs(last, m,
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
            to_source_formula(body), Nat.mul(m, 1n+last), l0)),
        Formula.unflat_let_sigs(last, m,
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
            to_source_formula(body), Nat.mul(m, 1n+last), l0)),
        unflat_let_agrees_on_def(last, m,
          defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0),
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
            to_source_formula(body), Nat.mul(m, 1n+last), l0),
          Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
            to_source_formula(body), Nat.mul(m, 1n+last), l0),
          raw_completion_indep_vec(n, nu, last, pctx, b1, b2, body, Nat.mul(m, 1n+last), l0)))

# Signed completion independence (both polarities, all 22 constructors).
def completion_indep_vec(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +b1: Bool, +b2: Bool,
    +f: PFormula, +sign: Bool, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {all_sigs_agree_on_def(last, m,
       defined_sig_vec(n, nu, last, pctx, f, m, envs),
       Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
         to_source_formula(f), sign, m, envs),
       Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
         to_source_formula(f), sign, m, envs)) == True{} : Bool}:
  match f:
    case PAtom{id}:
      all_agree_apply_sign(last, sign, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, atom_def_of(n, nu, last, pctx, id)),
        Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b1), m, envs, Formula.AInTable{id}),
        Formula.map_atom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, b2), m, envs, Formula.AInTable{id}),
        map_atom_complete_agrees(n, nu, last, pctx, b1, b2, id, m, envs))
    case PTruth{}:
      all_sigs_agree_refl(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{})),
        Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, sign)))
    case PNot{p}:
      completion_indep_vec(n, nu, last, pctx, b1, b2, p, Bool.not(sign), m, envs)
    case PAnd{p, q}:
      match sign:
        case True{}:
          all_agree_and(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs))
        case False{}:
          all_agree_or(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs))
    case POr{p, q}:
      match sign:
        case True{}:
          all_agree_or(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs))
        case False{}:
          all_agree_and(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs))
    case PImplies{p, q}:
      match sign:
        case True{}:
          all_agree_or(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs))
        case False{}:
          all_agree_and(last, m,
            defined_sig_vec(n, nu, last, pctx, p, m, envs), defined_sig_vec(n, nu, last, pctx, q, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs))
    case PIte{c, p, q}:
      match sign:
        case True{}:
          +dc: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, c, m, envs)
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +dall: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dc, dpq)
          +cf1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(c), False{}, m, envs)
          +cf2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(c), False{}, m, envs)
          +ct1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(c), True{}, m, envs)
          +ct2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(c), True{}, m, envs)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs)
          all_agree_same_and(last, m, dall,
            Formula.zip_sig_or(last, m, cf1, p1), Formula.zip_sig_or(last, m, cf2, p2),
            Formula.zip_sig_or(last, m, ct1, q1), Formula.zip_sig_or(last, m, ct2, q2),
            all_agree_same_or(last, m, dall, cf1, cf2, p1, p2,
              all_agree_weaken_l(last, m, dc, dpq, cf1, cf2, completion_indep_vec(n, nu, last, pctx, b1, b2, c, False{}, m, envs)),
              all_agree_weaken_r(last, m, dc, dpq, p1, p2,
                all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs)))),
            all_agree_same_or(last, m, dall, ct1, ct2, q1, q2,
              all_agree_weaken_l(last, m, dc, dpq, ct1, ct2, completion_indep_vec(n, nu, last, pctx, b1, b2, c, True{}, m, envs)),
              all_agree_weaken_r(last, m, dc, dpq, q1, q2,
                all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs)))))
        case False{}:
          +dc: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, c, m, envs)
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +dall: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dc, dpq)
          +ct1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(c), True{}, m, envs)
          +ct2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(c), True{}, m, envs)
          +cf1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(c), False{}, m, envs)
          +cf2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(c), False{}, m, envs)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs)
          all_agree_same_or(last, m, dall,
            Formula.zip_sig_and(last, m, ct1, p1), Formula.zip_sig_and(last, m, ct2, p2),
            Formula.zip_sig_and(last, m, cf1, q1), Formula.zip_sig_and(last, m, cf2, q2),
            all_agree_same_and(last, m, dall, ct1, ct2, p1, p2,
              all_agree_weaken_l(last, m, dc, dpq, ct1, ct2, completion_indep_vec(n, nu, last, pctx, b1, b2, c, True{}, m, envs)),
              all_agree_weaken_r(last, m, dc, dpq, p1, p2,
                all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs)))),
            all_agree_same_and(last, m, dall, cf1, cf2, q1, q2,
              all_agree_weaken_l(last, m, dc, dpq, cf1, cf2, completion_indep_vec(n, nu, last, pctx, b1, b2, c, False{}, m, envs)),
              all_agree_weaken_r(last, m, dc, dpq, q1, q2,
                all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs)))))
    case PNext{p}:
      all_agree_life_next(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), sign, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), sign, m, envs),
        completion_indep_vec(n, nu, last, pctx, b1, b2, p, sign, m, envs))
    case PEventually{p}:
      match sign:
        case True{}:
          all_agree_life_ev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_always(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case PAlways{p}:
      match sign:
        case True{}:
          all_agree_life_always(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_ev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case PUntil{p, q}:
      match sign:
        case True{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs)
          all_agree_life_until(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs)))
        case False{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs)
          +hq: {all_sigs_agree_on_def(last, m, dpq, q1, q2) == True{} : Bool} =
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs))
          all_agree_life_wuntil(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq,
            q1, q2, Formula.zip_sig_and(last, m, p1, q1), Formula.zip_sig_and(last, m, p2, q2), hq,
            all_agree_and(last, m, dp, dq, p1, p2, q1, q2,
              completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs),
              completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs)))
    case PWeakUntil{p, q}:
      match sign:
        case True{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs)
          all_agree_life_wuntil(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs)))
        case False{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs)
          +hq: {all_sigs_agree_on_def(last, m, dpq, q1, q2) == True{} : Bool} =
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs))
          all_agree_life_until(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq,
            q1, q2, Formula.zip_sig_and(last, m, p1, q1), Formula.zip_sig_and(last, m, p2, q2), hq,
            all_agree_and(last, m, dp, dq, p1, p2, q1, q2,
              completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs),
              completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs)))
    case PPrevious{p}:
      match sign:
        case True{}:
          all_agree_life_prev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_wprev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case PWeakPrevious{p}:
      match sign:
        case True{}:
          all_agree_life_wprev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_prev(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case POnce{p}:
      match sign:
        case True{}:
          all_agree_life_once(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_hist(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case PHistorically{p}:
      match sign:
        case True{}:
          all_agree_life_hist(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs))
        case False{}:
          all_agree_life_once(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
            defined_sig_vec(n, nu, last, pctx, p, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs),
            Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs),
            completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs))
    case PSince{p, q}:
      match sign:
        case True{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs)
          all_agree_life_since(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs)))
        case False{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs)
          all_agree_life_trig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs)))
    case PTriggered{p, q}:
      match sign:
        case True{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), True{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), True{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), True{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), True{}, m, envs)
          all_agree_life_trig(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, True{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, True{}, m, envs)))
        case False{}:
          +dp: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, p, m, envs)
          +dq: NormLower.SigVec(last, m) = defined_sig_vec(n, nu, last, pctx, q, m, envs)
          +dpq: NormLower.SigVec(last, m) = Formula.zip_sig_and(last, m, dp, dq)
          +p1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), False{}, m, envs)
          +p2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), False{}, m, envs)
          +q1: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(q), False{}, m, envs)
          +q2: NormLower.SigVec(last, m) = Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(q), False{}, m, envs)
          all_agree_life_since(n, nu, last, part_trace(n, nu, last, pctx), m, envs, dpq, p1, p2, q1, q2,
            all_agree_weaken_l(last, m, dp, dq, p1, p2, completion_indep_vec(n, nu, last, pctx, b1, b2, p, False{}, m, envs)),
            all_agree_weaken_r(last, m, dp, dq, q1, q2, completion_indep_vec(n, nu, last, pctx, b1, b2, q, False{}, m, envs)))
    case PInitially{p}:
      all_agree_initially(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), sign, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), sign, m, envs),
        completion_indep_vec(n, nu, last, pctx, b1, b2, p, sign, m, envs))
    case PFinally{p}:
      all_agree_finally(n, nu, last, part_trace(n, nu, last, pctx), m, envs,
        defined_sig_vec(n, nu, last, pctx, p, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(p), sign, m, envs),
        Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(p), sign, m, envs),
        completion_indep_vec(n, nu, last, pctx, b1, b2, p, sign, m, envs))
    case PQuant{q, dom_id, body}:
      match q:
        case Formula.QAll{}:
          match sign:
            case True{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QAll{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, True{}, Nat.mul(m, nu), qenvs))
            case False{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QSome{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, False{}, Nat.mul(m, nu), qenvs))
        case Formula.QSome{}:
          match sign:
            case True{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QSome{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, True{}, Nat.mul(m, nu), qenvs))
            case False{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QAll{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, False{}, Nat.mul(m, nu), qenvs))
        case Formula.QNo{}:
          match sign:
            case True{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QAll{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), False{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, False{}, Nat.mul(m, nu), qenvs))
            case False{}:
              +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
              all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QSome{}, dom_id, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), True{}, Nat.mul(m, nu), qenvs),
                completion_indep_vec(n, nu, last, pctx, b1, b2, body, True{}, Nat.mul(m, nu), qenvs))
        case Formula.QOne{}:
          +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
          all_agree_apply_sign(last, sign, m,
            Formula.zip_sig_and(last, m,
              Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
              Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
                Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs))),
            Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
              Formula.QOne{}, Formula.DInTable{dom_id}, m, envs,
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), Nat.mul(m, nu), qenvs)),
            Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
              Formula.QOne{}, Formula.DInTable{dom_id}, m, envs,
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), Nat.mul(m, nu), qenvs)),
            all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QOne{}, dom_id, m, envs,
              defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), Nat.mul(m, nu), qenvs),
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), Nat.mul(m, nu), qenvs),
              raw_completion_indep_vec(n, nu, last, pctx, b1, b2, body, Nat.mul(m, nu), qenvs)))
        case Formula.QLone{}:
          +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) = Formula.flat_quant_envs(nu, m, envs)
          all_agree_apply_sign(last, sign, m,
            Formula.zip_sig_and(last, m,
              Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
              Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
                Formula.QAll{}, Formula.DInTable{dom_id}, m, envs,
                defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs))),
            Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
              Formula.QLone{}, Formula.DInTable{dom_id}, m, envs,
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), Nat.mul(m, nu), qenvs)),
            Formula.unflat_quant_sigs(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
              Formula.QLone{}, Formula.DInTable{dom_id}, m, envs,
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), Nat.mul(m, nu), qenvs)),
            all_agree_quant_pctx(n, nu, last, pctx, b1, b2, Formula.QLone{}, dom_id, m, envs,
              defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, nu), qenvs),
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(body), Nat.mul(m, nu), qenvs),
              Formula.raw_eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(body), Nat.mul(m, nu), qenvs),
              raw_completion_indep_vec(n, nu, last, pctx, b1, b2, body, Nat.mul(m, nu), qenvs)))
    case PLetSet{dom_id, body}:
      +l0: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}), Formula.DInTable{dom_id}, m, envs)
      +l1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, b1), Formula.DInTable{dom_id}, m, envs)
      +l2: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, b2), Formula.DInTable{dom_id}, m, envs)
      +hl1: {l1 == l0 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          complete_atom_list(last, b1, part_atoms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), Formula.DInTable{dom_id}, m, envs)
      +hl2: {l2 == l0 : FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last))} =
        flat_let_ctx_eq(n, nu, last, part_trace(n, nu, last, pctx),
          complete_atom_list(last, b2, part_atoms(n, nu, last, pctx)),
          complete_atom_list(last, False{}, part_atoms(n, nu, last, pctx)),
          complete_dom_list(nu, last, part_doms(n, nu, last, pctx)), Formula.DInTable{dom_id}, m, envs)
      %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l1, l0, hl1) :
        {all_sigs_agree_on_def(last, m,
           Formula.zip_sig_and(last, m,
             Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
             Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0))),
           Formula.unflat_let_sigs(last, m,
             Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
               to_source_formula(body), sign, Nat.mul(m, 1n+last), _)),
           Formula.unflat_let_sigs(last, m,
             Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
               to_source_formula(body), sign, Nat.mul(m, 1n+last), l2))) == True{} : Bool}
      %Equal.sym(FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)), l2, l0, hl2) :
        {all_sigs_agree_on_def(last, m,
           Formula.zip_sig_and(last, m,
             Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
             Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0))),
           Formula.unflat_let_sigs(last, m,
             Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
               to_source_formula(body), sign, Nat.mul(m, 1n+last), l0)),
           Formula.unflat_let_sigs(last, m,
             Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
               to_source_formula(body), sign, Nat.mul(m, 1n+last), _))) == True{} : Bool}
      all_agree_weaken_r(last, m,
        Formula.vec_repeat(Lifetime.Sig(last), m, dom_def_of(n, nu, last, pctx, dom_id)),
        Formula.unflat_let_sigs(last, m, defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0)),
        Formula.unflat_let_sigs(last, m,
          Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
            to_source_formula(body), sign, Nat.mul(m, 1n+last), l0)),
        Formula.unflat_let_sigs(last, m,
          Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
            to_source_formula(body), sign, Nat.mul(m, 1n+last), l0)),
        unflat_let_agrees_on_def(last, m,
          defined_sig_vec(n, nu, last, pctx, body, Nat.mul(m, 1n+last), l0),
          Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1),
            to_source_formula(body), sign, Nat.mul(m, 1n+last), l0),
          Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2),
            to_source_formula(body), sign, Nat.mul(m, 1n+last), l0),
          completion_indep_vec(n, nu, last, pctx, b1, b2, body, sign, Nat.mul(m, 1n+last), l0)))

def all_agree_vec1(+last: Nat,
    +ds: NormLower.SigVec(last, 1n), +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n),
    +h: {all_sigs_agree_on_def(last, 1n, ds, xs, ys) == True{} : Bool}) ->
    {sig_agrees_on_def(last, Formula.vec1_head(Lifetime.Sig(last), ds),
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) == True{} : Bool}:
  match ds xs ys:
    case FinLib.Cell{hd, _} FinLib.Cell{hx, _} FinLib.Cell{hy, _}:
      Logic.and_left(sig_agrees_on_def(last, hd, hx, hy), True{}, h)

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-past-formulas~1]
def completion_independence(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +b1: Bool, +b2: Bool, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: PFormula, +t: Nat,
    hdef: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
             defined_sig(n, nu, last, pctx, env, f), t) == True{} : Bool}) ->
    {eval_on_completed(n, nu, last, pctx, b1, sign, env, f, t) ==
     eval_on_completed(n, nu, last, pctx, b2, sign, env, f, t) : Bool}:
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
  +e1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
  +hsig: {sig_agrees_on_def(last, defined_sig(n, nu, last, pctx, env, f),
            eval_on_completed_sig(n, nu, last, pctx, b1, sign, env, f),
            eval_on_completed_sig(n, nu, last, pctx, b2, sign, env, f)) == True{} : Bool} =
    all_agree_vec1(last,
      defined_sig_vec(n, nu, last, pctx, f, 1n, e1),
      Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b1), to_source_formula(f), sign, 1n, e1),
      Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, b2), to_source_formula(f), sign, 1n, e1),
      completion_indep_vec(n, nu, last, pctx, b1, b2, f, sign, 1n, e1))
  agrees_b_sound(
    Lifetime.sig_at(last, lp, defined_sig(n, nu, last, pctx, env, f), t),
    eval_on_completed(n, nu, last, pctx, b1, sign, env, f, t),
    eval_on_completed(n, nu, last, pctx, b2, sign, env, f, t),
    sig_agrees_at_imp(last, lp,
      defined_sig(n, nu, last, pctx, env, f),
      eval_on_completed_sig(n, nu, last, pctx, b1, sign, env, f),
      eval_on_completed_sig(n, nu, last, pctx, b2, sign, env, f), hsig, t),
    hdef)


# ---------------------------------------------------------------------------
# 8. Theorem 19: let_set_next_of_stable (capture, stability, strictness)
# ---------------------------------------------------------------------------

def get_indices(+k: Nat, +j: FinLib.At(k)) ->
    {FinLib.get(FinLib.At(k), k, FinLib.indices(k), j) == j : FinLib.At(k)}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.At(0n), 0n, FinLib.indices(0n), j) == j : FinLib.At(0n)}, j)
    case 1n+kp:
      match j:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{jp}:
          Equal.trans(FinLib.At(1n+kp),
            FinLib.get(FinLib.At(1n+kp), kp, FinLib.vec_map_next(kp, kp, FinLib.indices(kp)), jp),
            FinLib.NextIndex{FinLib.get(FinLib.At(kp), kp, FinLib.indices(kp), jp)},
            FinLib.NextIndex{jp},
            FinLib.get_vec_map_next(kp, kp, FinLib.indices(kp), jp),
            Equal.cong(FinLib.At(kp), FinLib.At(1n+kp), x => FinLib.NextIndex{x},
              FinLib.get(FinLib.At(kp), kp, FinLib.indices(kp), jp), jp,
              get_indices(kp, jp)))

def in_left(+a: Nat, +b: Nat, +j: FinLib.At(a)) -> FinLib.At(Nat.add(a, b)):
  match a:
    case 0n: Empty.absurd(FinLib.At(b), j)
    case 1n+ap:
      match j:
        case FinLib.ZeroIndex{}: FinLib.ZeroIndex{}
        case FinLib.NextIndex{jp}: FinLib.NextIndex{in_left(ap, b, jp)}

def in_right(+a: Nat, +b: Nat, +j: FinLib.At(b)) -> FinLib.At(Nat.add(a, b)):
  match a:
    case 0n: j
    case 1n+ap: FinLib.NextIndex{in_right(ap, b, j)}

def block_idx(+m: Nat, +k: Nat, +i: FinLib.At(m), +j: FinLib.At(k)) ->
    FinLib.At(Nat.mul(m, k)):
  match m:
    case 0n: Empty.absurd(FinLib.At(0n), i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}: in_left(k, Nat.mul(mp, k), j)
        case FinLib.NextIndex{ip}: in_right(k, Nat.mul(mp, k), block_idx(mp, k, ip, j))

def slice_mul(-A: Data, +m: Nat, +k: Nat,
    +xs: FinLib.Vec(A, Nat.mul(m, k)), +i: FinLib.At(m)) -> FinLib.Vec(A, k):
  match m:
    case 0n: Empty.absurd(FinLib.Vec(A, k), i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}: Formula.vec_take(A, k, Nat.mul(mp, k), xs)
        case FinLib.NextIndex{ip}:
          slice_mul(A, mp, k, Formula.vec_drop(A, k, Nat.mul(mp, k), xs), ip)

def get_vec_take(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, Nat.add(a, b)), +j: FinLib.At(a)) ->
    {FinLib.get(A, a, Formula.vec_take(A, a, b, xs), j) ==
     FinLib.get(A, Nat.add(a, b), xs, in_left(a, b, j)) : A}:
  match a:
    case 0n:
      Empty.absurd(
        {FinLib.get(A, 0n, Formula.vec_take(A, 0n, b, xs), j) ==
         FinLib.get(A, b, xs, in_left(0n, b, j)) : A}, j)
    case 1n+ap:
      match xs:
        case FinLib.Cell{_, tl}:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}: get_vec_take(A, ap, b, tl, jp)

def get_vec_drop(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, Nat.add(a, b)), +j: FinLib.At(b)) ->
    {FinLib.get(A, b, Formula.vec_drop(A, a, b, xs), j) ==
     FinLib.get(A, Nat.add(a, b), xs, in_right(a, b, j)) : A}:
  match a:
    case 0n: {==}
    case 1n+ap:
      match xs:
        case FinLib.Cell{_, tl}: get_vec_drop(A, ap, b, tl, j)

def get_vec_append_l(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, a), +ys: FinLib.Vec(A, b), +j: FinLib.At(a)) ->
    {FinLib.get(A, Nat.add(a, b), Formula.vec_append(A, a, b, xs, ys), in_left(a, b, j)) ==
     FinLib.get(A, a, xs, j) : A}:
  match a:
    case 0n:
      Empty.absurd(
        {FinLib.get(A, b, Formula.vec_append(A, 0n, b, xs, ys), in_left(0n, b, j)) ==
         FinLib.get(A, 0n, xs, j) : A}, j)
    case 1n+ap:
      match xs:
        case FinLib.Cell{_, tl}:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}: get_vec_append_l(A, ap, b, tl, ys, jp)

def get_vec_append_r(-A: Data, +a: Nat, +b: Nat,
    +xs: FinLib.Vec(A, a), +ys: FinLib.Vec(A, b), +j: FinLib.At(b)) ->
    {FinLib.get(A, Nat.add(a, b), Formula.vec_append(A, a, b, xs, ys), in_right(a, b, j)) ==
     FinLib.get(A, b, ys, j) : A}:
  match a:
    case 0n: {==}
    case 1n+ap:
      match xs:
        case FinLib.Cell{_, tl}: get_vec_append_r(A, ap, b, tl, ys, j)

def get_slice_mul(-A: Data, +m: Nat, +k: Nat,
    +xs: FinLib.Vec(A, Nat.mul(m, k)), +i: FinLib.At(m), +u: FinLib.At(k)) ->
    {FinLib.get(A, k, slice_mul(A, m, k, xs, i), u) ==
     FinLib.get(A, Nat.mul(m, k), xs, block_idx(m, k, i, u)) : A}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(A, k, slice_mul(A, 0n, k, xs, i), u) ==
         FinLib.get(A, 0n, xs, block_idx(0n, k, i, u)) : A}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}: get_vec_take(A, k, Nat.mul(mp, k), xs, u)
        case FinLib.NextIndex{ip}:
          Equal.trans(A,
            FinLib.get(A, k, slice_mul(A, mp, k, Formula.vec_drop(A, k, Nat.mul(mp, k), xs), ip), u),
            FinLib.get(A, Nat.mul(mp, k), Formula.vec_drop(A, k, Nat.mul(mp, k), xs),
              block_idx(mp, k, ip, u)),
            FinLib.get(A, Nat.mul(1n+mp, k), xs,
              in_right(k, Nat.mul(mp, k), block_idx(mp, k, ip, u))),
            get_slice_mul(A, mp, k, Formula.vec_drop(A, k, Nat.mul(mp, k), xs), ip, u),
            get_vec_drop(A, k, Nat.mul(mp, k), xs, block_idx(mp, k, ip, u)))

def get_vec_repeat(-A: Data, +m: Nat, +x: A, +i: FinLib.At(m)) ->
    {FinLib.get(A, m, Formula.vec_repeat(A, m, x), i) == x : A}:
  match m:
    case 0n:
      Empty.absurd({FinLib.get(A, 0n, Formula.vec_repeat(A, 0n, x), i) == x : A}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{ip}: get_vec_repeat(A, mp, x, ip)

def get_map_atom_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m), +a: Formula.AtomRef, +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, a), i) ==
     Formula.eval_atom_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, m, envs, i), a) :
     Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.map_atom_sig(n, nu, last, ctx, 0n, envs, a), i) ==
         Formula.eval_atom_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, 0n, envs, i), a) :
         Lifetime.Sig(last)}, i)
    case 1n+mp:
      match envs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_map_atom_sig(n, nu, last, ctx, mp, tl, a, ip)

def get_map_sig_not(+last: Nat, +m: Nat, +xs: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.map_sig_not(last, m, xs), i) ==
     Lifetime.sig_not(last, FinLib.get(Lifetime.Sig(last), m, xs, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.map_sig_not(last, 0n, xs), i) ==
         Lifetime.sig_not(last, FinLib.get(Lifetime.Sig(last), 0n, xs, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_map_sig_not(last, mp, tl, ip)

def get_zip_sig_and(+last: Nat, +m: Nat,
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.zip_sig_and(last, m, xs, ys), i) ==
     Lifetime.sig_and(last, FinLib.get(Lifetime.Sig(last), m, xs, i),
       FinLib.get(Lifetime.Sig(last), m, ys, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.zip_sig_and(last, 0n, xs, ys), i) ==
         Lifetime.sig_and(last, FinLib.get(Lifetime.Sig(last), 0n, xs, i),
           FinLib.get(Lifetime.Sig(last), 0n, ys, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_zip_sig_and(last, mp, tx, ty, ip)

def get_zip_sig_or(+last: Nat, +m: Nat,
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.zip_sig_or(last, m, xs, ys), i) ==
     Lifetime.sig_or(last, FinLib.get(Lifetime.Sig(last), m, xs, i),
       FinLib.get(Lifetime.Sig(last), m, ys, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.zip_sig_or(last, 0n, xs, ys), i) ==
         Lifetime.sig_or(last, FinLib.get(Lifetime.Sig(last), 0n, xs, i),
           FinLib.get(Lifetime.Sig(last), 0n, ys, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_zip_sig_or(last, mp, tx, ty, ip)

def get_map_next_sig(+last: Nat, +lp: FinLib.At(1n+last), +m: Nat,
    +xs: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.map_next_sig(last, lp, m, xs), i) ==
     Lifetime.next_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xs, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.map_next_sig(last, lp, 0n, xs), i) ==
         Lifetime.next_sig(last, lp, FinLib.get(Lifetime.Sig(last), 0n, xs, i)) :
         Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_map_next_sig(last, lp, mp, tl, ip)

def get_zip_until_sig(+last: Nat, +lp: FinLib.At(1n+last), +m: Nat,
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.zip_until_sig(last, lp, m, xs, ys), i) ==
     Lifetime.until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xs, i),
       FinLib.get(Lifetime.Sig(last), m, ys, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.zip_until_sig(last, lp, 0n, xs, ys), i) ==
         Lifetime.until_sig(last, lp, FinLib.get(Lifetime.Sig(last), 0n, xs, i),
           FinLib.get(Lifetime.Sig(last), 0n, ys, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_zip_until_sig(last, lp, mp, tx, ty, ip)

def get_zip_weak_until_sig(+last: Nat, +lp: FinLib.At(1n+last), +m: Nat,
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.zip_weak_until_sig(last, lp, m, xs, ys), i) ==
     Lifetime.weak_until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xs, i),
       FinLib.get(Lifetime.Sig(last), m, ys, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.zip_weak_until_sig(last, lp, 0n, xs, ys), i) ==
         Lifetime.weak_until_sig(last, lp, FinLib.get(Lifetime.Sig(last), 0n, xs, i),
           FinLib.get(Lifetime.Sig(last), 0n, ys, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_zip_weak_until_sig(last, lp, mp, tx, ty, ip)

def get_map_previous_sig(+last: Nat, +lp: FinLib.At(1n+last), +m: Nat,
    +xs: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.map_previous_sig(last, lp, m, xs), i) ==
     Formula.previous_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xs, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.map_previous_sig(last, lp, 0n, xs), i) ==
         Formula.previous_sig(last, lp, FinLib.get(Lifetime.Sig(last), 0n, xs, i)) :
         Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_map_previous_sig(last, lp, mp, tl, ip)

def get_zip_since_sig(+last: Nat, +lp: FinLib.At(1n+last), +m: Nat,
    +xs: NormLower.SigVec(last, m), +ys: NormLower.SigVec(last, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m, Formula.zip_since_sig(last, lp, m, xs, ys), i) ==
     Formula.since_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xs, i),
       FinLib.get(Lifetime.Sig(last), m, ys, i)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n, Formula.zip_since_sig(last, lp, 0n, xs, ys), i) ==
         Formula.since_sig(last, lp, FinLib.get(Lifetime.Sig(last), 0n, xs, i),
           FinLib.get(Lifetime.Sig(last), 0n, ys, i)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match xs ys:
        case FinLib.Cell{_, tx} FinLib.Cell{_, ty}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_zip_since_sig(last, lp, mp, tx, ty, ip)

def vec1_map_not(+last: Nat, +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.map_sig_not(last, 1n, xs)) ==
     Lifetime.sig_not(last, Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_zip_or(+last: Nat, +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xs, ys)) ==
     Lifetime.sig_or(last, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_map_next(+last: Nat, +lp: FinLib.At(1n+last), +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.map_next_sig(last, lp, 1n, xs)) ==
     Lifetime.next_sig(last, lp, Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_zip_until(+last: Nat, +lp: FinLib.At(1n+last),
    +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_until_sig(last, lp, 1n, xs, ys)) ==
     Lifetime.until_sig(last, lp, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_zip_weak_until(+last: Nat, +lp: FinLib.At(1n+last),
    +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_weak_until_sig(last, lp, 1n, xs, ys)) ==
     Lifetime.weak_until_sig(last, lp, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_map_previous(+last: Nat, +lp: FinLib.At(1n+last), +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.map_previous_sig(last, lp, 1n, xs)) ==
     Formula.previous_sig(last, lp, Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_zip_since(+last: Nat, +lp: FinLib.At(1n+last),
    +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_since_sig(last, lp, 1n, xs, ys)) ==
     Formula.since_sig(last, lp, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def get_let_envs_one(+nu: Nat, +e: Environment.ListEnv<nu>, +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k), +s: FinLib.At(k)) ->
    {FinLib.get(Environment.ListEnv<nu>, k, Formula.let_envs_one(nu, e, k, dms), s) ==
     Environment.push_list_env(nu, e, FinLib.get(FinLib.Vec(Bool, nu), k, dms, s)) :
     Environment.ListEnv<nu>}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Environment.ListEnv<nu>, 0n, Formula.let_envs_one(nu, e, 0n, dms), s) ==
         Environment.push_list_env(nu, e, FinLib.get(FinLib.Vec(Bool, nu), 0n, dms, s)) :
         Environment.ListEnv<nu>}, s)
    case 1n+kp:
      match dms:
        case FinLib.Cell{_, tl}:
          match s:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{sp}: get_let_envs_one(nu, e, kp, tl, sp)

def get_flat_let_envs(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +dom: Formula.DomRef, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +i: FinLib.At(m), +s: FinLib.At(1n+last)) ->
    {FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, 1n+last),
       Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs), block_idx(m, 1n+last, i, s)) ==
     Environment.push_list_env(nu, FinLib.get(Environment.ListEnv<nu>, m, envs, i),
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
         Formula.eval_dom_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, m, envs, i), dom),
         s)) : Environment.ListEnv<nu>}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Environment.ListEnv<nu>, 0n,
           Formula.flat_let_envs(n, nu, last, ctx, dom, 0n, envs), block_idx(0n, 1n+last, i, s)) ==
         Environment.push_list_env(nu, FinLib.get(Environment.ListEnv<nu>, 0n, envs, i),
           FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
             Formula.eval_dom_sig(n, nu, last, ctx,
               FinLib.get(Environment.ListEnv<nu>, 0n, envs, i), dom), s)) :
         Environment.ListEnv<nu>}, i)
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              Equal.trans(Environment.ListEnv<nu>,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n+mp, 1n+last),
                  Formula.vec_append(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last),
                    Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom)),
                    Formula.flat_let_envs(n, nu, last, ctx, dom, mp, tl)),
                  in_left(1n+last, Nat.mul(mp, 1n+last), s)),
                FinLib.get(Environment.ListEnv<nu>, 1n+last,
                  Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom)),
                  s),
                Environment.push_list_env(nu, e,
                  FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                    Formula.eval_dom_sig(n, nu, last, ctx, e, dom), s)),
                get_vec_append_l(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last),
                  Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom)),
                  Formula.flat_let_envs(n, nu, last, ctx, dom, mp, tl), s),
                get_let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom), s))
            case FinLib.NextIndex{ip}:
              Equal.trans(Environment.ListEnv<nu>,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n+mp, 1n+last),
                  Formula.vec_append(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last),
                    Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom)),
                    Formula.flat_let_envs(n, nu, last, ctx, dom, mp, tl)),
                  in_right(1n+last, Nat.mul(mp, 1n+last), block_idx(mp, 1n+last, ip, s))),
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(mp, 1n+last),
                  Formula.flat_let_envs(n, nu, last, ctx, dom, mp, tl),
                  block_idx(mp, 1n+last, ip, s)),
                Environment.push_list_env(nu, FinLib.get(Environment.ListEnv<nu>, mp, tl, ip),
                  FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                    Formula.eval_dom_sig(n, nu, last, ctx,
                      FinLib.get(Environment.ListEnv<nu>, mp, tl, ip), dom), s)),
                get_vec_append_r(Environment.ListEnv<nu>, 1n+last, Nat.mul(mp, 1n+last),
                  Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, e, dom)),
                  Formula.flat_let_envs(n, nu, last, ctx, dom, mp, tl),
                  block_idx(mp, 1n+last, ip, s)),
                get_flat_let_envs(n, nu, last, ctx, dom, mp, tl, ip, s))

def get_diag_sig_go(+last: Nat, +k: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k), +j: FinLib.At(k)) ->
    {FinLib.get(Bool, k, Formula.diag_sig_go(last, k, sigs, idxs), j) ==
     FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), k, sigs, j),
       FinLib.get(FinLib.At(1n+last), k, idxs, j)) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Formula.diag_sig_go(last, 0n, sigs, idxs), j) ==
         FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 0n, sigs, j),
           FinLib.get(FinLib.At(1n+last), 0n, idxs, j)) : Bool}, j)
    case 1n+kp:
      match sigs idxs:
        case FinLib.Cell{_, ts} FinLib.Cell{_, ti}:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}: get_diag_sig_go(last, kp, ts, ti, jp)

def get_diag_sig(+last: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), 1n+last), +s: FinLib.At(1n+last)) ->
    {FinLib.get(Bool, 1n+last, Formula.diag_sig(last, sigs), s) ==
     FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 1n+last, sigs, s), s) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, Formula.diag_sig(last, sigs), s),
    FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 1n+last, sigs, s),
      FinLib.get(FinLib.At(1n+last), 1n+last, FinLib.indices(1n+last), s)),
    FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 1n+last, sigs, s), s),
    get_diag_sig_go(last, 1n+last, sigs, FinLib.indices(1n+last), s),
    Equal.cong(FinLib.At(1n+last), Bool,
      ix => FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 1n+last, sigs, s), ix),
      FinLib.get(FinLib.At(1n+last), 1n+last, FinLib.indices(1n+last), s), s,
      get_indices(1n+last, s)))

def get_unflat_let_sigs(+last: Nat, +m: Nat,
    +sigs: NormLower.SigVec(last, Nat.mul(m, 1n+last)),
    +i: FinLib.At(m), +s: FinLib.At(1n+last)) ->
    {FinLib.get(Bool, 1n+last,
       FinLib.get(Lifetime.Sig(last), m, Formula.unflat_let_sigs(last, m, sigs), i), s) ==
     FinLib.get(Bool, 1n+last,
       FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), sigs, block_idx(m, 1n+last, i, s)),
       s) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 1n+last,
           FinLib.get(Lifetime.Sig(last), 0n, Formula.unflat_let_sigs(last, 0n, sigs), i), s) ==
         FinLib.get(Bool, 1n+last,
           FinLib.get(Lifetime.Sig(last), 0n, sigs, block_idx(0n, 1n+last, i, s)), s) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.trans(Bool,
            FinLib.get(Bool, 1n+last,
              Formula.diag_sig(last,
                Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs)), s),
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), 1n+last,
                Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs), s), s),
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), Nat.mul(1n+mp, 1n+last), sigs,
                in_left(1n+last, Nat.mul(mp, 1n+last), s)), s),
            get_diag_sig(last,
              Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs), s),
            Equal.cong(Lifetime.Sig(last), Bool, sg => FinLib.get(Bool, 1n+last, sg, s),
              FinLib.get(Lifetime.Sig(last), 1n+last,
                Formula.vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs), s),
              FinLib.get(Lifetime.Sig(last), Nat.mul(1n+mp, 1n+last), sigs,
                in_left(1n+last, Nat.mul(mp, 1n+last), s)),
              get_vec_take(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs, s)))
        case FinLib.NextIndex{ip}:
          Equal.trans(Bool,
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), mp,
                Formula.unflat_let_sigs(last, mp,
                  Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs)),
                ip), s),
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), Nat.mul(mp, 1n+last),
                Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs),
                block_idx(mp, 1n+last, ip, s)), s),
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), Nat.mul(1n+mp, 1n+last), sigs,
                in_right(1n+last, Nat.mul(mp, 1n+last), block_idx(mp, 1n+last, ip, s))), s),
            get_unflat_let_sigs(last, mp,
              Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs), ip, s),
            Equal.cong(Lifetime.Sig(last), Bool, sg => FinLib.get(Bool, 1n+last, sg, s),
              FinLib.get(Lifetime.Sig(last), Nat.mul(mp, 1n+last),
                Formula.vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs),
                block_idx(mp, 1n+last, ip, s)),
              FinLib.get(Lifetime.Sig(last), Nat.mul(1n+mp, 1n+last), sigs,
                in_right(1n+last, Nat.mul(mp, 1n+last), block_idx(mp, 1n+last, ip, s))),
              get_vec_drop(Lifetime.Sig(last), 1n+last, Nat.mul(mp, 1n+last), sigs,
                block_idx(mp, 1n+last, ip, s))))

def get_quant_envs_one(+nu: Nat, +e: Environment.ListEnv<nu>, +k: Nat,
    +us: FinLib.Vec(FinLib.At(nu), k), +u: FinLib.At(k)) ->
    {FinLib.get(Environment.ListEnv<nu>, k, Formula.quant_envs_one(nu, e, k, us), u) ==
     Environment.push_list_singleton(nu, e, FinLib.get(FinLib.At(nu), k, us, u)) :
     Environment.ListEnv<nu>}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Environment.ListEnv<nu>, 0n, Formula.quant_envs_one(nu, e, 0n, us), u) ==
         Environment.push_list_singleton(nu, e, FinLib.get(FinLib.At(nu), 0n, us, u)) :
         Environment.ListEnv<nu>}, u)
    case 1n+kp:
      match us:
        case FinLib.Cell{_, tl}:
          match u:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{up}: get_quant_envs_one(nu, e, kp, tl, up)

def get_flat_quant_envs(+nu: Nat, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +i: FinLib.At(m), +u: FinLib.At(nu)) ->
    {FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, nu),
       Formula.flat_quant_envs(nu, m, envs), block_idx(m, nu, i, u)) ==
     Environment.push_list_singleton(nu, FinLib.get(Environment.ListEnv<nu>, m, envs, i), u) :
     Environment.ListEnv<nu>}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Environment.ListEnv<nu>, 0n,
           Formula.flat_quant_envs(nu, 0n, envs), block_idx(0n, nu, i, u)) ==
         Environment.push_list_singleton(nu, FinLib.get(Environment.ListEnv<nu>, 0n, envs, i), u) :
         Environment.ListEnv<nu>}, i)
    case 1n+mp:
      match envs:
        case FinLib.Cell{e, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              Equal.trans(Environment.ListEnv<nu>,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n+mp, nu),
                  Formula.vec_append(Environment.ListEnv<nu>, nu, Nat.mul(mp, nu),
                    Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)),
                    Formula.flat_quant_envs(nu, mp, tl)),
                  in_left(nu, Nat.mul(mp, nu), u)),
                FinLib.get(Environment.ListEnv<nu>, nu,
                  Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)), u),
                Environment.push_list_singleton(nu, e, u),
                get_vec_append_l(Environment.ListEnv<nu>, nu, Nat.mul(mp, nu),
                  Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)),
                  Formula.flat_quant_envs(nu, mp, tl), u),
                Equal.trans(Environment.ListEnv<nu>,
                  FinLib.get(Environment.ListEnv<nu>, nu,
                    Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)), u),
                  Environment.push_list_singleton(nu, e,
                    FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u)),
                  Environment.push_list_singleton(nu, e, u),
                  get_quant_envs_one(nu, e, nu, FinLib.indices(nu), u),
                  Equal.cong(FinLib.At(nu), Environment.ListEnv<nu>,
                    x => Environment.push_list_singleton(nu, e, x),
                    FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), u,
                    get_indices(nu, u))))
            case FinLib.NextIndex{ip}:
              Equal.trans(Environment.ListEnv<nu>,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n+mp, nu),
                  Formula.vec_append(Environment.ListEnv<nu>, nu, Nat.mul(mp, nu),
                    Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)),
                    Formula.flat_quant_envs(nu, mp, tl)),
                  in_right(nu, Nat.mul(mp, nu), block_idx(mp, nu, ip, u))),
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(mp, nu),
                  Formula.flat_quant_envs(nu, mp, tl), block_idx(mp, nu, ip, u)),
                Environment.push_list_singleton(nu, FinLib.get(Environment.ListEnv<nu>, mp, tl, ip), u),
                get_vec_append_r(Environment.ListEnv<nu>, nu, Nat.mul(mp, nu),
                  Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)),
                  Formula.flat_quant_envs(nu, mp, tl), block_idx(mp, nu, ip, u)),
                get_flat_quant_envs(nu, mp, tl, ip, u))

def get_col_at_slot(+last: Nat, +k: Nat,
    +sigs: FinLib.Vec(Lifetime.Sig(last), k), +s: FinLib.At(1n+last), +u: FinLib.At(k)) ->
    {FinLib.get(Bool, k, Formula.col_at_slot(last, k, sigs, s), u) ==
     FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), k, sigs, u), s) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Formula.col_at_slot(last, 0n, sigs, s), u) ==
         FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), 0n, sigs, u), s) : Bool}, u)
    case 1n+kp:
      match sigs:
        case FinLib.Cell{_, tl}:
          match u:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{up}: get_col_at_slot(last, kp, tl, s, up)

def get_reduce_quant_go(+nu: Nat, +last: Nat, +q: Formula.QuantKind,
    +body_sigs: FinLib.Vec(Lifetime.Sig(last), nu), +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k),
    +idxs: FinLib.Vec(FinLib.At(1n+last), k), +j: FinLib.At(k)) ->
    {FinLib.get(Bool, k, Formula.reduce_quant_go(nu, last, q, body_sigs, k, dms, idxs), j) ==
     Formula.quant_eval_mask(nu, q,
       FinLib.get(FinLib.Vec(Bool, nu), k, dms, j),
       Formula.col_at_slot(last, nu, body_sigs, FinLib.get(FinLib.At(1n+last), k, idxs, j))) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Formula.reduce_quant_go(nu, last, q, body_sigs, 0n, dms, idxs), j) ==
         Formula.quant_eval_mask(nu, q,
           FinLib.get(FinLib.Vec(Bool, nu), 0n, dms, j),
           Formula.col_at_slot(last, nu, body_sigs,
             FinLib.get(FinLib.At(1n+last), 0n, idxs, j))) : Bool}, j)
    case 1n+kp:
      match dms idxs:
        case FinLib.Cell{_, td} FinLib.Cell{_, ti}:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}:
              get_reduce_quant_go(nu, last, q, body_sigs, kp, td, ti, jp)

def get_unflat_quant_sigs(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +sigs: NormLower.SigVec(last, Nat.mul(m, nu)), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m,
       Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, sigs), i) ==
     Formula.reduce_quant_go(nu, last, q, slice_mul(Lifetime.Sig(last), m, nu, sigs, i),
       1n+last, Formula.eval_dom_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, m, envs, i), dom),
       FinLib.indices(1n+last)) : Lifetime.Sig(last)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Lifetime.Sig(last), 0n,
           Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, 0n, envs, sigs), i) ==
         Formula.reduce_quant_go(nu, last, q, slice_mul(Lifetime.Sig(last), 0n, nu, sigs, i),
           1n+last,
           Formula.eval_dom_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, 0n, envs, i), dom),
           FinLib.indices(1n+last)) : Lifetime.Sig(last)}, i)
    case 1n+mp:
      match envs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}:
              get_unflat_quant_sigs(n, nu, last, ctx, q, dom, mp, tl,
                Formula.vec_drop(Lifetime.Sig(last), nu, Nat.mul(mp, nu), sigs), ip)

# Core batch evaluation evaluates each environment independently.
def core_eval_sig_vec_get(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +c: Formula.CoreFormula,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m,
       Formula.core_eval_sig_vec(n, nu, last, ctx, c, m, envs), i) ==
     Formula.core_eval_sig(n, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, m, envs, i), c) :
     Lifetime.Sig(last)}:
  match c:
    case Formula.CAtom{a}:
      get_map_atom_sig(n, nu, last, ctx, m, envs, a, i)
    case Formula.CTruth{}:
      get_vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}), i)
    case Formula.CNot{p}:
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.map_sig_not(last, m, xp), i),
        Lifetime.sig_not(last, FinLib.get(Lifetime.Sig(last), m, xp, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.map_sig_not(last, 1n, xp1)),
        get_map_sig_not(last, m, xp, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.sig_not(last, FinLib.get(Lifetime.Sig(last), m, xp, i)),
          Lifetime.sig_not(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.map_sig_not(last, 1n, xp1)),
          Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last), x => Lifetime.sig_not(last, x),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.map_sig_not(last, 1n, xp1)),
            Lifetime.sig_not(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
            vec1_map_not(last, xp1))))
    case Formula.CAnd{p, q}:
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xq: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +xq1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, q, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.zip_sig_and(last, m, xp, xq), i),
        Lifetime.sig_and(last, FinLib.get(Lifetime.Sig(last), m, xp, i),
          FinLib.get(Lifetime.Sig(last), m, xq, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, xp1, xq1)),
        get_zip_sig_and(last, m, xp, xq, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.sig_and(last, FinLib.get(Lifetime.Sig(last), m, xp, i),
            FinLib.get(Lifetime.Sig(last), m, xq, i)),
          Lifetime.sig_and(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, xp1, xq1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            FinLib.get(Lifetime.Sig(last), m, xq, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i),
            core_eval_sig_vec_get(n, nu, last, ctx, q, m, envs, i),
            a => b => Lifetime.sig_and(last, a, b)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, xp1, xq1)),
            Lifetime.sig_and(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
              Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
            vec1_zip_and(last, xp1, xq1))))
    case Formula.COr{p, q}:
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xq: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +xq1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, q, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.zip_sig_or(last, m, xp, xq), i),
        Lifetime.sig_or(last, FinLib.get(Lifetime.Sig(last), m, xp, i),
          FinLib.get(Lifetime.Sig(last), m, xq, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xp1, xq1)),
        get_zip_sig_or(last, m, xp, xq, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.sig_or(last, FinLib.get(Lifetime.Sig(last), m, xp, i),
            FinLib.get(Lifetime.Sig(last), m, xq, i)),
          Lifetime.sig_or(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xp1, xq1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            FinLib.get(Lifetime.Sig(last), m, xq, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i),
            core_eval_sig_vec_get(n, nu, last, ctx, q, m, envs, i),
            a => b => Lifetime.sig_or(last, a, b)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xp1, xq1)),
            Lifetime.sig_or(last, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
              Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
            vec1_zip_or(last, xp1, xq1))))
    case Formula.CNext{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.map_next_sig(last, lp, m, xp), i),
        Lifetime.next_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.map_next_sig(last, lp, 1n, xp1)),
        get_map_next_sig(last, lp, m, xp, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.next_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i)),
          Lifetime.next_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.map_next_sig(last, lp, 1n, xp1)),
          Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last), x => Lifetime.next_sig(last, lp, x),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.map_next_sig(last, lp, 1n, xp1)),
            Lifetime.next_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
            vec1_map_next(last, lp, xp1))))
    case Formula.CUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xq: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +xq1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, q, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.zip_until_sig(last, lp, m, xp, xq), i),
        Lifetime.until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
          FinLib.get(Lifetime.Sig(last), m, xq, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.zip_until_sig(last, lp, 1n, xp1, xq1)),
        get_zip_until_sig(last, lp, m, xp, xq, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
            FinLib.get(Lifetime.Sig(last), m, xq, i)),
          Lifetime.until_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_until_sig(last, lp, 1n, xp1, xq1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            FinLib.get(Lifetime.Sig(last), m, xq, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i),
            core_eval_sig_vec_get(n, nu, last, ctx, q, m, envs, i),
            a => b => Lifetime.until_sig(last, lp, a, b)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.zip_until_sig(last, lp, 1n, xp1, xq1)),
            Lifetime.until_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
              Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
            vec1_zip_until(last, lp, xp1, xq1))))
    case Formula.CWeakUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xq: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +xq1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, q, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.zip_weak_until_sig(last, lp, m, xp, xq), i),
        Lifetime.weak_until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
          FinLib.get(Lifetime.Sig(last), m, xq, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.zip_weak_until_sig(last, lp, 1n, xp1, xq1)),
        get_zip_weak_until_sig(last, lp, m, xp, xq, i),
        Equal.trans(Lifetime.Sig(last),
          Lifetime.weak_until_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
            FinLib.get(Lifetime.Sig(last), m, xq, i)),
          Lifetime.weak_until_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_weak_until_sig(last, lp, 1n, xp1, xq1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            FinLib.get(Lifetime.Sig(last), m, xq, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i),
            core_eval_sig_vec_get(n, nu, last, ctx, q, m, envs, i),
            a => b => Lifetime.weak_until_sig(last, lp, a, b)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.zip_weak_until_sig(last, lp, 1n, xp1, xq1)),
            Lifetime.weak_until_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
              Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
            vec1_zip_weak_until(last, lp, xp1, xq1))))
    case Formula.CPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.map_previous_sig(last, lp, m, xp), i),
        Formula.previous_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.map_previous_sig(last, lp, 1n, xp1)),
        get_map_previous_sig(last, lp, m, xp, i),
        Equal.trans(Lifetime.Sig(last),
          Formula.previous_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i)),
          Formula.previous_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.map_previous_sig(last, lp, 1n, xp1)),
          Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last), x => Formula.previous_sig(last, lp, x),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.map_previous_sig(last, lp, 1n, xp1)),
            Formula.previous_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p)),
            vec1_map_previous(last, lp, xp1))))
    case Formula.CSince{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +xp: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +xq: NormLower.SigVec(last, m) = Formula.core_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      +xp1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, p, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +xq1: NormLower.SigVec(last, 1n) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, q, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), m, Formula.zip_since_sig(last, lp, m, xp, xq), i),
        Formula.since_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
          FinLib.get(Lifetime.Sig(last), m, xq, i)),
        Formula.vec1_head(Lifetime.Sig(last), Formula.zip_since_sig(last, lp, 1n, xp1, xq1)),
        get_zip_since_sig(last, lp, m, xp, xq, i),
        Equal.trans(Lifetime.Sig(last),
          Formula.since_sig(last, lp, FinLib.get(Lifetime.Sig(last), m, xp, i),
            FinLib.get(Lifetime.Sig(last), m, xq, i)),
          Formula.since_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_since_sig(last, lp, 1n, xp1, xq1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            FinLib.get(Lifetime.Sig(last), m, xp, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, p),
            FinLib.get(Lifetime.Sig(last), m, xq, i),
            Formula.core_eval_sig(n, nu, last, ctx, ei, q),
            core_eval_sig_vec_get(n, nu, last, ctx, p, m, envs, i),
            core_eval_sig_vec_get(n, nu, last, ctx, q, m, envs, i),
            a => b => Formula.since_sig(last, lp, a, b)),
          Equal.sym(Lifetime.Sig(last),
            Formula.vec1_head(Lifetime.Sig(last), Formula.zip_since_sig(last, lp, 1n, xp1, xq1)),
            Formula.since_sig(last, lp, Formula.core_eval_sig(n, nu, last, ctx, ei, p),
              Formula.core_eval_sig(n, nu, last, ctx, ei, q)),
            vec1_zip_since(last, lp, xp1, xq1))))
    case Formula.CQuant{q, dom, body}:
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      +qenvs1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(1n, nu)) =
        Formula.flat_quant_envs(nu, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +bs: NormLower.SigVec(last, Nat.mul(m, nu)) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs)
      +bs1: NormLower.SigVec(last, Nat.mul(1n, nu)) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(1n, nu), qenvs1)
      +lhs: Lifetime.Sig(last) =
        FinLib.get(Lifetime.Sig(last), m,
          Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, bs), i)
      +rhs: Lifetime.Sig(last) =
        Formula.core_eval_sig(n, nu, last, ctx, ei, Formula.CQuant{q, dom, body})
      +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last) =
        Formula.eval_dom_sig(n, nu, last, ctx, ei, dom)
      +sl_m: FinLib.Vec(Lifetime.Sig(last), nu) = slice_mul(Lifetime.Sig(last), m, nu, bs, i)
      +sl_1: FinLib.Vec(Lifetime.Sig(last), nu) =
        slice_mul(Lifetime.Sig(last), 1n, nu, bs1, FinLib.ZeroIndex{})
      Equal.trans(Lifetime.Sig(last), lhs,
        Formula.reduce_quant_go(nu, last, q, sl_m, 1n+last, dms, FinLib.indices(1n+last)),
        rhs,
        get_unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, bs, i),
        FinLib.vec_bool_ext(1n+last,
          Formula.reduce_quant_go(nu, last, q, sl_m, 1n+last, dms, FinLib.indices(1n+last)),
          rhs,
          +s =>
            +ix_s: FinLib.At(1n+last) =
              FinLib.get(FinLib.At(1n+last), 1n+last, FinLib.indices(1n+last), s)
            +hcol: {Formula.col_at_slot(last, nu, sl_m, ix_s) ==
                    Formula.col_at_slot(last, nu, sl_1, ix_s) : FinLib.Vec(Bool, nu)} =
              FinLib.vec_bool_ext(nu,
                Formula.col_at_slot(last, nu, sl_m, ix_s),
                Formula.col_at_slot(last, nu, sl_1, ix_s),
                +u =>
                  +hbm: {FinLib.get(Lifetime.Sig(last), nu, sl_m, u) ==
                         Formula.core_eval_sig(n, nu, last, ctx,
                           Environment.push_list_singleton(nu, ei, u), body) :
                         Lifetime.Sig(last)} =
                    Equal.trans(Lifetime.Sig(last),
                      FinLib.get(Lifetime.Sig(last), nu, sl_m, u),
                      FinLib.get(Lifetime.Sig(last), Nat.mul(m, nu), bs, block_idx(m, nu, i, u)),
                      Formula.core_eval_sig(n, nu, last, ctx,
                        Environment.push_list_singleton(nu, ei, u), body),
                      get_slice_mul(Lifetime.Sig(last), m, nu, bs, i, u),
                      Equal.trans(Lifetime.Sig(last),
                        FinLib.get(Lifetime.Sig(last), Nat.mul(m, nu), bs, block_idx(m, nu, i, u)),
                        Formula.core_eval_sig(n, nu, last, ctx,
                          FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, nu), qenvs,
                            block_idx(m, nu, i, u)), body),
                        Formula.core_eval_sig(n, nu, last, ctx,
                          Environment.push_list_singleton(nu, ei, u), body),
                        core_eval_sig_vec_get(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs,
                          block_idx(m, nu, i, u)),
                        Equal.cong(Environment.ListEnv<nu>, Lifetime.Sig(last),
                          e => Formula.core_eval_sig(n, nu, last, ctx, e, body),
                          FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, nu), qenvs,
                            block_idx(m, nu, i, u)),
                          Environment.push_list_singleton(nu, ei, u),
                          get_flat_quant_envs(nu, m, envs, i, u))))
                  +hb1: {FinLib.get(Lifetime.Sig(last), nu, sl_1, u) ==
                         Formula.core_eval_sig(n, nu, last, ctx,
                           Environment.push_list_singleton(nu, ei, u), body) :
                         Lifetime.Sig(last)} =
                    Equal.trans(Lifetime.Sig(last),
                      FinLib.get(Lifetime.Sig(last), nu, sl_1, u),
                      FinLib.get(Lifetime.Sig(last), Nat.mul(1n, nu), bs1,
                        block_idx(1n, nu, FinLib.ZeroIndex{}, u)),
                      Formula.core_eval_sig(n, nu, last, ctx,
                        Environment.push_list_singleton(nu, ei, u), body),
                      get_slice_mul(Lifetime.Sig(last), 1n, nu, bs1, FinLib.ZeroIndex{}, u),
                      Equal.trans(Lifetime.Sig(last),
                        FinLib.get(Lifetime.Sig(last), Nat.mul(1n, nu), bs1,
                          block_idx(1n, nu, FinLib.ZeroIndex{}, u)),
                        Formula.core_eval_sig(n, nu, last, ctx,
                          FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, nu), qenvs1,
                            block_idx(1n, nu, FinLib.ZeroIndex{}, u)), body),
                        Formula.core_eval_sig(n, nu, last, ctx,
                          Environment.push_list_singleton(nu, ei, u), body),
                        core_eval_sig_vec_get(n, nu, last, ctx, body, Nat.mul(1n, nu), qenvs1,
                          block_idx(1n, nu, FinLib.ZeroIndex{}, u)),
                        Equal.cong(Environment.ListEnv<nu>, Lifetime.Sig(last),
                          e => Formula.core_eval_sig(n, nu, last, ctx, e, body),
                          FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, nu), qenvs1,
                            block_idx(1n, nu, FinLib.ZeroIndex{}, u)),
                          Environment.push_list_singleton(nu, ei, u),
                          get_flat_quant_envs(nu, 1n, FinLib.Cell{ei, FinLib.VNil{}},
                            FinLib.ZeroIndex{}, u))))
                  Equal.trans(Bool,
                    FinLib.get(Bool, nu, Formula.col_at_slot(last, nu, sl_m, ix_s), u),
                    FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), nu, sl_m, u), ix_s),
                    FinLib.get(Bool, nu, Formula.col_at_slot(last, nu, sl_1, ix_s), u),
                    get_col_at_slot(last, nu, sl_m, ix_s, u),
                    Equal.trans(Bool,
                      FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), nu, sl_m, u), ix_s),
                      FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), nu, sl_1, u), ix_s),
                      FinLib.get(Bool, nu, Formula.col_at_slot(last, nu, sl_1, ix_s), u),
                      Equal.cong(Lifetime.Sig(last), Bool, sg => FinLib.get(Bool, 1n+last, sg, ix_s),
                        FinLib.get(Lifetime.Sig(last), nu, sl_m, u),
                        FinLib.get(Lifetime.Sig(last), nu, sl_1, u),
                        Equal.trans(Lifetime.Sig(last),
                          FinLib.get(Lifetime.Sig(last), nu, sl_m, u),
                          Formula.core_eval_sig(n, nu, last, ctx,
                            Environment.push_list_singleton(nu, ei, u), body),
                          FinLib.get(Lifetime.Sig(last), nu, sl_1, u),
                          hbm,
                          Equal.sym(Lifetime.Sig(last),
                            FinLib.get(Lifetime.Sig(last), nu, sl_1, u),
                            Formula.core_eval_sig(n, nu, last, ctx,
                              Environment.push_list_singleton(nu, ei, u), body),
                            hb1))),
                      Equal.sym(Bool,
                        FinLib.get(Bool, nu, Formula.col_at_slot(last, nu, sl_1, ix_s), u),
                        FinLib.get(Bool, 1n+last, FinLib.get(Lifetime.Sig(last), nu, sl_1, u), ix_s),
                        get_col_at_slot(last, nu, sl_1, ix_s, u)))))
            Equal.trans(Bool,
              FinLib.get(Bool, 1n+last,
                Formula.reduce_quant_go(nu, last, q, sl_m, 1n+last, dms, FinLib.indices(1n+last)),
                s),
              Formula.quant_eval_mask(nu, q,
                FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s),
                Formula.col_at_slot(last, nu, sl_m, ix_s)),
              FinLib.get(Bool, 1n+last, rhs, s),
              get_reduce_quant_go(nu, last, q, sl_m, 1n+last, dms, FinLib.indices(1n+last), s),
              Equal.trans(Bool,
                Formula.quant_eval_mask(nu, q,
                  FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s),
                  Formula.col_at_slot(last, nu, sl_m, ix_s)),
                Formula.quant_eval_mask(nu, q,
                  FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s),
                  Formula.col_at_slot(last, nu, sl_1, ix_s)),
                FinLib.get(Bool, 1n+last, rhs, s),
                Equal.cong(FinLib.Vec(Bool, nu), Bool,
                  col => Formula.quant_eval_mask(nu, q,
                    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s), col),
                  Formula.col_at_slot(last, nu, sl_m, ix_s),
                  Formula.col_at_slot(last, nu, sl_1, ix_s), hcol),
                Equal.sym(Bool,
                  FinLib.get(Bool, 1n+last, rhs, s),
                  Formula.quant_eval_mask(nu, q,
                    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s),
                    Formula.col_at_slot(last, nu, sl_1, ix_s)),
                  get_reduce_quant_go(nu, last, q, sl_1, 1n+last, dms,
                    FinLib.indices(1n+last), s))))))
    case Formula.CLetSet{dom, body}:
      +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
      +lenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)
      +lenvs1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, ctx, dom, 1n, FinLib.Cell{ei, FinLib.VNil{}})
      +bs: NormLower.SigVec(last, Nat.mul(m, 1n+last)) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs)
      +bs1: NormLower.SigVec(last, Nat.mul(1n, 1n+last)) =
        Formula.core_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(1n, 1n+last), lenvs1)
      +lhs: Lifetime.Sig(last) =
        FinLib.get(Lifetime.Sig(last), m, Formula.unflat_let_sigs(last, m, bs), i)
      +rhs: Lifetime.Sig(last) =
        Formula.core_eval_sig(n, nu, last, ctx, ei, Formula.CLetSet{dom, body})
      FinLib.vec_bool_ext(1n+last, lhs, rhs,
        +s =>
          +es: Environment.ListEnv<nu> =
            Environment.push_list_env(nu, ei,
              FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                Formula.eval_dom_sig(n, nu, last, ctx, ei, dom), s))
          +h1: {FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)) ==
                Formula.core_eval_sig(n, nu, last, ctx, es, body) : Lifetime.Sig(last)} =
            Equal.trans(Lifetime.Sig(last),
              FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)),
              Formula.core_eval_sig(n, nu, last, ctx,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, 1n+last), lenvs,
                  block_idx(m, 1n+last, i, s)), body),
              Formula.core_eval_sig(n, nu, last, ctx, es, body),
              core_eval_sig_vec_get(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs,
                block_idx(m, 1n+last, i, s)),
              Equal.cong(Environment.ListEnv<nu>, Lifetime.Sig(last),
                e => Formula.core_eval_sig(n, nu, last, ctx, e, body),
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(m, 1n+last), lenvs,
                  block_idx(m, 1n+last, i, s)),
                es, get_flat_let_envs(n, nu, last, ctx, dom, m, envs, i, s)))
          +h2: {FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                  block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)) ==
                Formula.core_eval_sig(n, nu, last, ctx, es, body) : Lifetime.Sig(last)} =
            Equal.trans(Lifetime.Sig(last),
              FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
              Formula.core_eval_sig(n, nu, last, ctx,
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last), lenvs1,
                  block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)), body),
              Formula.core_eval_sig(n, nu, last, ctx, es, body),
              core_eval_sig_vec_get(n, nu, last, ctx, body, Nat.mul(1n, 1n+last), lenvs1,
                block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
              Equal.cong(Environment.ListEnv<nu>, Lifetime.Sig(last),
                e => Formula.core_eval_sig(n, nu, last, ctx, e, body),
                FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last), lenvs1,
                  block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
                es,
                get_flat_let_envs(n, nu, last, ctx, dom, 1n, FinLib.Cell{ei, FinLib.VNil{}},
                  FinLib.ZeroIndex{}, s)))
          Equal.trans(Bool,
            FinLib.get(Bool, 1n+last, lhs, s),
            FinLib.get(Bool, 1n+last,
              FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)),
              s),
            FinLib.get(Bool, 1n+last, rhs, s),
            get_unflat_let_sigs(last, m, bs, i, s),
            Equal.trans(Bool,
              FinLib.get(Bool, 1n+last,
                FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)),
                s),
              FinLib.get(Bool, 1n+last,
                FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                  block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)), s),
              FinLib.get(Bool, 1n+last, rhs, s),
              Equal.cong(Lifetime.Sig(last), Bool, sg => FinLib.get(Bool, 1n+last, sg, s),
                FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)),
                FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                  block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
                Equal.trans(Lifetime.Sig(last),
                  FinLib.get(Lifetime.Sig(last), Nat.mul(m, 1n+last), bs, block_idx(m, 1n+last, i, s)),
                  Formula.core_eval_sig(n, nu, last, ctx, es, body),
                  FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                    block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
                  h1,
                  Equal.sym(Lifetime.Sig(last),
                    FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                      block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
                    Formula.core_eval_sig(n, nu, last, ctx, es, body),
                    h2))),
              Equal.sym(Bool,
                FinLib.get(Bool, 1n+last, rhs, s),
                FinLib.get(Bool, 1n+last,
                  FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
                    block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)), s),
                get_unflat_let_sigs(last, 1n, bs1, FinLib.ZeroIndex{}, s)))))

# Lift batch independence to signed SourceFormula via NormLower.
def eval_sig_vec_get(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +f: Formula.SourceFormula, +sign: Bool,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m), +i: FinLib.At(m)) ->
    {FinLib.get(Lifetime.Sig(last), m,
       Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs), i) ==
     Formula.eval_sig(n, nu, last, ctx, sign,
       FinLib.get(Environment.ListEnv<nu>, m, envs, i), f) : Lifetime.Sig(last)}:
  +nf: NormLower.NormFormula = NormLower.normalize_go(f, sign)
  +cf: Formula.CoreFormula = NormLower.lower_norm(nf)
  +ei: Environment.ListEnv<nu> = FinLib.get(Environment.ListEnv<nu>, m, envs, i)
  +hc_m: {Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs) ==
          Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs) : NormLower.SigVec(last, m)} =
    Equal.trans(NormLower.SigVec(last, m),
      Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs),
      NormLower.norm_eval_sig_vec(n, nu, last, ctx, nf, m, envs),
      Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs),
      NormLower.lower_norm_agrees_vec(n, nu, last, ctx, nf, m, envs),
      NormLower.normalize_agrees_vec(n, nu, last, ctx, f, sign, m, envs))
  +hc_1: {Formula.core_eval_sig(n, nu, last, ctx, ei, cf) ==
          Formula.eval_sig(n, nu, last, ctx, sign, ei, f) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.core_eval_sig(n, nu, last, ctx, ei, cf),
      NormLower.norm_eval_sig(n, nu, last, ctx, ei, nf),
      Formula.eval_sig(n, nu, last, ctx, sign, ei, f),
      NormLower.lower_norm_agrees(n, nu, last, ctx, ei, nf),
      NormLower.normalize_agrees(n, nu, last, ctx, sign, ei, f))
  Equal.trans(Lifetime.Sig(last),
    FinLib.get(Lifetime.Sig(last), m, Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs), i),
    FinLib.get(Lifetime.Sig(last), m, Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs), i),
    Formula.eval_sig(n, nu, last, ctx, sign, ei, f),
    Equal.cong(NormLower.SigVec(last, m), Lifetime.Sig(last),
      v => FinLib.get(Lifetime.Sig(last), m, v, i),
      Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs),
      Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs),
      Equal.sym(NormLower.SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs), hc_m)),
    Equal.trans(Lifetime.Sig(last),
      FinLib.get(Lifetime.Sig(last), m, Formula.core_eval_sig_vec(n, nu, last, ctx, cf, m, envs), i),
      Formula.core_eval_sig(n, nu, last, ctx, ei, cf),
      Formula.eval_sig(n, nu, last, ctx, sign, ei, f),
      core_eval_sig_vec_get(n, nu, last, ctx, cf, m, envs, i), hc_1))

def push_list_env_this(+nu: Nat, +env: Environment.ListEnv<nu>, +s: FinLib.Vec(Bool, nu)) ->
    {Environment.list_env_this(nu, Environment.push_list_env(nu, env, s)) ==
     Environment.list_env_this(nu, env) : FinLib.At(nu)}:
  match env:
    case Environment.ListEnv{_, _}: {==}

def lookup_push_list_zero(+nu: Nat, +env: Environment.ListEnv<nu>, +s: FinLib.Vec(Bool, nu)) ->
    {Environment.lookup_list_env(nu, Environment.push_list_env(nu, env, s), 0n) == s :
     FinLib.Vec(Bool, nu)}:
  match env:
    case Environment.ListEnv{_, _}: {==}

def vec1_map_life_next(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_life_next_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def eval_next_at(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{f}, t) ==
     Logic.imp_bool(
       Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)), 1n+t),
       Formula.eval_at(n, nu, last, ctx, sign, env, f, 1n+t)) : Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +P: Lifetime.Sig(last) =
    Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
  +sf: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, sign, env, f)
  Equal.trans(Bool,
    Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{f}, t),
    Lifetime.sig_at(last, lp, Lifetime.life_next_sig(last, lp, P, sf), t),
    Logic.imp_bool(Lifetime.sig_at(last, lp, P, 1n+t), Lifetime.sig_at(last, lp, sf, 1n+t)),
    Equal.cong(Lifetime.Sig(last), Bool, sg => Lifetime.sig_at(last, lp, sg, t),
      Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FNext{f}),
      Lifetime.life_next_sig(last, lp, P, sf),
      vec1_map_life_next(n, nu, last, tr, env,
        Formula.eval_sig_vec(n, nu, last, ctx, f, sign, 1n, FinLib.Cell{env, FinLib.VNil{}}))),
    Lifetime.sig_at_life_next_sig(last, lp, P, sf, t))

# [proof->req~behavioral-environments~1]
def let_set_capture(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +dom: Formula.DomRef,
    +body: Formula.SourceFormula, +sign: Bool,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, t) ==
     Formula.eval_at(n, nu, last, ctx, sign,
       Environment.push_list_env(nu, env,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
           Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
           Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), t))),
       body, t) : Bool}:
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
  +s: FinLib.At(1n+last) = Lifetime.slot_at(last, lp, t)
  +lenvs1: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last)) =
    Formula.flat_let_envs(n, nu, last, ctx, dom, 1n, FinLib.Cell{env, FinLib.VNil{}})
  +bs1: NormLower.SigVec(last, Nat.mul(1n, 1n+last)) =
    Formula.eval_sig_vec(n, nu, last, ctx, body, sign, Nat.mul(1n, 1n+last), lenvs1)
  +es: Environment.ListEnv<nu> =
    Environment.push_list_env(nu, env,
      FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Formula.eval_dom_sig(n, nu, last, ctx, env, dom), s))
  Equal.trans(Bool,
    Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, t),
    FinLib.get(Bool, 1n+last,
      FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
        block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)), s),
    Formula.eval_at(n, nu, last, ctx, sign, es, body, t),
    get_unflat_let_sigs(last, 1n, bs1, FinLib.ZeroIndex{}, s),
    Equal.cong(Lifetime.Sig(last), Bool, sg => FinLib.get(Bool, 1n+last, sg, s),
      FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
        block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
      Formula.eval_sig(n, nu, last, ctx, sign, es, body),
      Equal.trans(Lifetime.Sig(last),
        FinLib.get(Lifetime.Sig(last), Nat.mul(1n, 1n+last), bs1,
          block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
        Formula.eval_sig(n, nu, last, ctx, sign,
          FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last), lenvs1,
            block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)), body),
        Formula.eval_sig(n, nu, last, ctx, sign, es, body),
        eval_sig_vec_get(n, nu, last, ctx, body, sign, Nat.mul(1n, 1n+last), lenvs1,
          block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
        Equal.cong(Environment.ListEnv<nu>, Lifetime.Sig(last),
          e => Formula.eval_sig(n, nu, last, ctx, sign, e, body),
          FinLib.get(Environment.ListEnv<nu>, Nat.mul(1n, 1n+last), lenvs1,
            block_idx(1n, 1n+last, FinLib.ZeroIndex{}, s)),
          es,
          get_flat_let_envs(n, nu, last, ctx, dom, 1n, FinLib.Cell{env, FinLib.VNil{}},
            FinLib.ZeroIndex{}, s)))))

# Captured local inside FNext still observes the slot-t set even if dom changes at t+1.
# [proof->req~behavioral-environments~1]
def let_set_next_capture(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +dom: Formula.DomRef,
    +env: Environment.ListEnv<nu>, +obj: Nat, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       Formula.FLetSet{dom, Formula.FNext{Formula.FAtom{Formula.ALocalHasObj{0n, obj}}}}, t) ==
     Logic.imp_bool(
       Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
         Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)), 1n+t),
       Formula.mask_has_nat(nu,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
           Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
           Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), t)),
         obj)) : Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +dm: FinLib.Vec(Bool, nu) =
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
      Formula.eval_dom_sig(n, nu, last, ctx, env, dom), Lifetime.slot_at(last, lp, t))
  +es: Environment.ListEnv<nu> = Environment.push_list_env(nu, env, dm)
  +a: Formula.SourceFormula = Formula.FAtom{Formula.ALocalHasObj{0n, obj}}
  +hp: {Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, es)), 1n+t) ==
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t) :
        Bool} =
    Equal.cong(FinLib.At(nu), Bool,
      x => Lifetime.sig_at(last, lp, Environment.parent_present_sig(n, nu, last, tr, x), 1n+t),
      Environment.list_env_this(nu, es), Environment.list_env_this(nu, env),
      push_list_env_this(nu, env, dm))
  +hlook: {Environment.lookup_list_env(nu, es, 0n) == dm : FinLib.Vec(Bool, nu)} =
    lookup_push_list_zero(nu, env, dm)
  +hval: {Formula.eval_at(n, nu, last, ctx, True{}, es, a, 1n+t) ==
          Formula.mask_has_nat(nu, dm, obj) : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Lifetime.sig_const(last, Formula.mask_has_nat(nu, Environment.lookup_list_env(nu, es, 0n), obj)),
        1n+t),
      Formula.mask_has_nat(nu, Environment.lookup_list_env(nu, es, 0n), obj),
      Formula.mask_has_nat(nu, dm, obj),
      Lifetime.sig_at_const(last, lp,
        Formula.mask_has_nat(nu, Environment.lookup_list_env(nu, es, 0n), obj), 1n+t),
      Equal.cong(FinLib.Vec(Bool, nu), Bool, msk => Formula.mask_has_nat(nu, msk, obj),
        Environment.lookup_list_env(nu, es, 0n), dm, hlook))
  Equal.trans(Bool,
    Formula.eval_at(n, nu, last, ctx, True{}, env, Formula.FLetSet{dom, Formula.FNext{a}}, t),
    Formula.eval_at(n, nu, last, ctx, True{}, es, Formula.FNext{a}, t),
    Logic.imp_bool(
      Lifetime.sig_at(last, lp,
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
      Formula.mask_has_nat(nu, dm, obj)),
    let_set_capture(n, nu, last, ctx, dom, Formula.FNext{a}, True{}, env, t),
    Equal.trans(Bool,
      Formula.eval_at(n, nu, last, ctx, True{}, es, Formula.FNext{a}, t),
      Logic.imp_bool(
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, es)), 1n+t),
        Formula.eval_at(n, nu, last, ctx, True{}, es, a, 1n+t)),
      Logic.imp_bool(
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
        Formula.mask_has_nat(nu, dm, obj)),
      eval_next_at(n, nu, last, ctx, True{}, es, a, t),
      Lifetime.bool_imp_congr(
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, es)), 1n+t),
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
        Formula.eval_at(n, nu, last, ctx, True{}, es, a, 1n+t),
        Formula.mask_has_nat(nu, dm, obj), hp, hval)))

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-formula-denotation~1]
def let_set_next_of_stable(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +dom: Formula.DomRef,
    +body: Formula.SourceFormula, +sign: Bool,
    +env: Environment.ListEnv<nu>, +t: Nat,
    hstable: {FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
                Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), 1n+t)) ==
              FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
                Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), t)) :
              FinLib.Vec(Bool, nu)}) ->
    {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, Formula.FNext{body}}, t) ==
     Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t) :
     Bool}:
  +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
  +dm_t: FinLib.Vec(Bool, nu) =
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
      Formula.eval_dom_sig(n, nu, last, ctx, env, dom), Lifetime.slot_at(last, lp, t))
  +dm_st: FinLib.Vec(Bool, nu) =
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
      Formula.eval_dom_sig(n, nu, last, ctx, env, dom), Lifetime.slot_at(last, lp, 1n+t))
  +et: Environment.ListEnv<nu> = Environment.push_list_env(nu, env, dm_t)
  +est: Environment.ListEnv<nu> = Environment.push_list_env(nu, env, dm_st)
  +mid: Bool =
    Logic.imp_bool(
      Lifetime.sig_at(last, lp,
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
      Formula.eval_at(n, nu, last, ctx, sign, et, body, 1n+t))
  +hlhs: {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, Formula.FNext{body}}, t) ==
          mid : Bool} =
    Equal.trans(Bool,
      Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, Formula.FNext{body}}, t),
      Formula.eval_at(n, nu, last, ctx, sign, et, Formula.FNext{body}, t), mid,
      let_set_capture(n, nu, last, ctx, dom, Formula.FNext{body}, sign, env, t),
      Equal.trans(Bool,
        Formula.eval_at(n, nu, last, ctx, sign, et, Formula.FNext{body}, t),
        Logic.imp_bool(
          Lifetime.sig_at(last, lp,
            Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, et)), 1n+t),
          Formula.eval_at(n, nu, last, ctx, sign, et, body, 1n+t)),
        mid,
        eval_next_at(n, nu, last, ctx, sign, et, body, t),
        Equal.cong(FinLib.At(nu), Bool,
          x => Logic.imp_bool(
            Lifetime.sig_at(last, lp, Environment.parent_present_sig(n, nu, last, tr, x), 1n+t),
            Formula.eval_at(n, nu, last, ctx, sign, et, body, 1n+t)),
          Environment.list_env_this(nu, et), Environment.list_env_this(nu, env),
          push_list_env_this(nu, env, dm_t))))
  +hrhs: {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t) ==
          mid : Bool} =
    Equal.trans(Bool,
      Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t),
      Logic.imp_bool(
        Lifetime.sig_at(last, lp,
          Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
        Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, 1n+t)),
      mid,
      eval_next_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, t),
      Equal.cong(Bool, Bool,
        b => Logic.imp_bool(
          Lifetime.sig_at(last, lp,
            Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)), 1n+t),
          b),
        Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, 1n+t),
        Formula.eval_at(n, nu, last, ctx, sign, et, body, 1n+t),
        Equal.trans(Bool,
          Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, body}, 1n+t),
          Formula.eval_at(n, nu, last, ctx, sign, est, body, 1n+t),
          Formula.eval_at(n, nu, last, ctx, sign, et, body, 1n+t),
          let_set_capture(n, nu, last, ctx, dom, body, sign, env, 1n+t),
          Equal.cong(FinLib.Vec(Bool, nu), Bool,
            msk => Formula.eval_at(n, nu, last, ctx, sign,
              Environment.push_list_env(nu, env, msk), body, 1n+t),
            dm_st, dm_t, hstable))))
  Equal.trans(Bool,
    Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, Formula.FNext{body}}, t),
    mid,
    Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t),
    hlhs,
    Equal.sym(Bool,
      Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t),
      mid, hrhs))

# Partial-formula corollary of let_set_next_of_stable on any completion fallback.
# [proof->req~behavioral-environments~1]
def plet_set_next_of_stable(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +fallback: Bool, +dom_id: Nat,
    +body: PFormula, +sign: Bool, +env: Environment.ListEnv<nu>, +t: Nat,
    hstable: {FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, fallback),
                  env, Formula.DInTable{dom_id}),
                Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)), 1n+t)) ==
              FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                Formula.eval_dom_sig(n, nu, last, complete_ctx(n, nu, last, pctx, fallback),
                  env, Formula.DInTable{dom_id}),
                Lifetime.slot_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)), t)) :
              FinLib.Vec(Bool, nu)}) ->
    {eval_on_completed(n, nu, last, pctx, fallback, sign, env, PLetSet{dom_id, PNext{body}}, t) ==
     eval_on_completed(n, nu, last, pctx, fallback, sign, env, PNext{PLetSet{dom_id, body}}, t) :
     Bool}:
  let_set_next_of_stable(n, nu, last, complete_ctx(n, nu, last, pctx, fallback),
    Formula.DInTable{dom_id}, to_source_formula(body), sign, env, t, hstable)

# Exact match to Clafer.Behavioral.Formula.letSet_truth_defined.
# [proof->req~behavioral-reference-atoms~1]
def let_set_truth_defined(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +dom_id: Nat, +env: Environment.ListEnv<nu>) ->
    {defined_sig(n, nu, last, pctx, env, PLetSet{dom_id, PTruth{}}) ==
     dom_def_of(n, nu, last, pctx, dom_id) : Lifetime.Sig(last)}:
  +d: Lifetime.Sig(last) = dom_def_of(n, nu, last, pctx, dom_id)
  +u1: NormLower.SigVec(last, 1n) =
    Formula.unflat_let_sigs(last, 1n,
      Formula.vec_repeat(Lifetime.Sig(last), Nat.mul(1n, 1n+last), Lifetime.sig_const(last, True{})))
  Equal.trans(Lifetime.Sig(last),
    Formula.vec1_head(Lifetime.Sig(last),
      Formula.zip_sig_and(last, 1n, Formula.vec_repeat(Lifetime.Sig(last), 1n, d), u1)),
    Lifetime.sig_and(last, d, Lifetime.sig_const(last, True{})), d,
    Equal.cong(NormLower.SigVec(last, 1n), Lifetime.Sig(last),
      v => Formula.vec1_head(Lifetime.Sig(last),
             Formula.zip_sig_and(last, 1n, Formula.vec_repeat(Lifetime.Sig(last), 1n, d), v)),
      u1, Formula.vec_repeat(Lifetime.Sig(last), 1n, Lifetime.sig_const(last, True{})),
      unflat_let_repeat_true(last, 1n)),
    vec_and_true_r(1n+last, d))

# Exact match to Clafer.Behavioral.Formula.letSet_undefined_neither.
# [proof->req~behavioral-reference-atoms~1]
def let_set_undefined_neither(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +dom_id: Nat, +body: PFormula,
    +env: Environment.ListEnv<nu>, +t: Nat,
    +hmissing: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx)),
                  dom_def_of(n, nu, last, pctx, dom_id), t) == False{} : Bool}) ->
    Logic.And(
      {satisfies_partial_at(n, nu, last, pctx, True{}, env, PLetSet{dom_id, body}, t) == False{} : Bool},
      {satisfies_partial_at(n, nu, last, pctx, False{}, env, PLetSet{dom_id, body}, t) == False{} : Bool}):
  +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, part_trace(n, nu, last, pctx))
  +d: Lifetime.Sig(last) = dom_def_of(n, nu, last, pctx, dom_id)
  +u1: NormLower.SigVec(last, 1n) =
    Formula.unflat_let_sigs(last, 1n,
      defined_sig_vec(n, nu, last, pctx, body, Nat.mul(1n, 1n+last),
        Formula.flat_let_envs(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
          Formula.DInTable{dom_id}, 1n, FinLib.Cell{env, FinLib.VNil{}})))
  +hdef_eq: {defined_sig(n, nu, last, pctx, env, PLetSet{dom_id, body}) ==
             Lifetime.sig_and(last, d, Formula.vec1_head(Lifetime.Sig(last), u1)) :
             Lifetime.Sig(last)} =
    vec1_zip_and(last, Formula.vec_repeat(Lifetime.Sig(last), 1n, d), u1)
  +hundef: {Lifetime.sig_at(last, lp,
              defined_sig(n, nu, last, pctx, env, PLetSet{dom_id, body}), t) == False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, defined_sig(n, nu, last, pctx, env, PLetSet{dom_id, body}), t),
      Lifetime.sig_at(last, lp, Lifetime.sig_and(last, d, Formula.vec1_head(Lifetime.Sig(last), u1)), t),
      False{},
      Equal.cong(Lifetime.Sig(last), Bool, sg => Lifetime.sig_at(last, lp, sg, t),
        defined_sig(n, nu, last, pctx, env, PLetSet{dom_id, body}),
        Lifetime.sig_and(last, d, Formula.vec1_head(Lifetime.Sig(last), u1)), hdef_eq),
      Equal.trans(Bool,
        Lifetime.sig_at(last, lp, Lifetime.sig_and(last, d, Formula.vec1_head(Lifetime.Sig(last), u1)), t),
        Bool.and(Lifetime.sig_at(last, lp, d, t),
          Lifetime.sig_at(last, lp, Formula.vec1_head(Lifetime.Sig(last), u1), t)),
        False{},
        Lifetime.sig_at_and(last, lp, d, Formula.vec1_head(Lifetime.Sig(last), u1), t),
        Equal.cong(Bool, Bool,
          b => Bool.and(b, Lifetime.sig_at(last, lp, Formula.vec1_head(Lifetime.Sig(last), u1), t)),
          Lifetime.sig_at(last, lp, d, t), False{}, hmissing)))
  undefined_neither_sign(n, nu, last, pctx, env, PLetSet{dom_id, body}, t, hundef)

# ---------------------------------------------------------------------------
# 9. Theorem 20: anchors_births_deaths_iff (and endless finally vacuity)
# ---------------------------------------------------------------------------

def vec1_map_initially(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_initially_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     at_births_sig(n, nu, last, tr, Environment.list_env_this(nu, env),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_map_finally(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_finally_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     at_deaths_sig(n, nu, last, tr, Environment.list_env_this(nu, env),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def and_imp_dist(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(Logic.imp_bool(a, b), Logic.imp_bool(a, c)) ==
     Logic.imp_bool(a, Bool.and(b, c)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def vec_and_imp_dist(+k: Nat, +sa: FinLib.Vec(Bool, k),
    +sb: FinLib.Vec(Bool, k), +sc: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_and(k, Lifetime.vec_imp(k, sa, sb), Lifetime.vec_imp(k, sa, sc)) ==
     Lifetime.vec_imp(k, sa, Lifetime.vec_and(k, sb, sc)) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match sa sb sc:
        case FinLib.VNil{} FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+kp:
      match sa sb sc:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb} FinLib.Cell{hc, tc}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Bool.and(Logic.imp_bool(ha, hb), Logic.imp_bool(ha, hc)),
            Logic.imp_bool(ha, Bool.and(hb, hc)),
            Lifetime.vec_and(kp, Lifetime.vec_imp(kp, ta, tb), Lifetime.vec_imp(kp, ta, tc)),
            Lifetime.vec_imp(kp, ta, Lifetime.vec_and(kp, tb, tc)),
            and_imp_dist(ha, hb, hc),
            vec_and_imp_dist(kp, ta, tb, tc))

def vec_imp_false_l(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_imp(k, Lifetime.vec_const(k, False{}), xs) ==
     Lifetime.vec_const(k, True{}) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{_, tl}:
          Equal.cong(FinLib.Vec(Bool, kp), FinLib.Vec(Bool, 1n+kp), r => FinLib.Cell{True{}, r},
            Lifetime.vec_imp(kp, Lifetime.vec_const(kp, False{}), tl),
            Lifetime.vec_const(kp, True{}), vec_imp_false_l(kp, tl))

# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-patterns~1]
def anchors_births_deaths_iff(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +p: PFormula) ->
    Logic.And(
      {eval_total_sig(n, nu, last, ctx, sign, env, PInitially{p}) ==
       at_births_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env),
         eval_total_sig(n, nu, last, ctx, sign, env, p)) : Lifetime.Sig(last)},
      {eval_total_sig(n, nu, last, ctx, sign, env, PFinally{p}) ==
       at_deaths_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env),
         eval_total_sig(n, nu, last, ctx, sign, env, p)) : Lifetime.Sig(last)}):
  (vec1_map_initially(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
     Formula.eval_sig_vec(n, nu, last, ctx, to_source_formula(p), sign, 1n,
       FinLib.Cell{env, FinLib.VNil{}})),
   vec1_map_finally(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
     Formula.eval_sig_vec(n, nu, last, ctx, to_source_formula(p), sign, 1n,
       FinLib.Cell{env, FinLib.VNil{}})))

# Strict partial anchor equivalence (Clafer.Behavioral.Anchors.initially_at_births / finally_at_deaths).
# [proof->req~behavioral-modifiers~1]
def partial_anchors_births_deaths(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +p: PFormula) ->
    Logic.And(
      {satisfies_partial_sig(n, nu, last, pctx, sign, env, PInitially{p}) ==
       at_births_sig(n, nu, last, part_trace(n, nu, last, pctx),
         Environment.list_env_this(nu, env),
         satisfies_partial_sig(n, nu, last, pctx, sign, env, p)) : Lifetime.Sig(last)},
      {satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}) ==
       at_deaths_sig(n, nu, last, part_trace(n, nu, last, pctx),
         Environment.list_env_this(nu, env),
         satisfies_partial_sig(n, nu, last, pctx, sign, env, p)) : Lifetime.Sig(last)}):
  +tr: Trace.LassoTrace<n, nu, last> = part_trace(n, nu, last, pctx)
  +x: FinLib.At(nu) = Environment.list_env_this(nu, env)
  +dp: Lifetime.Sig(last) = defined_sig(n, nu, last, pctx, env, p)
  +vp: Lifetime.Sig(last) = eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, p)
  +hinit_d: {defined_sig(n, nu, last, pctx, env, PInitially{p}) ==
             at_births_sig(n, nu, last, tr, x, dp) : Lifetime.Sig(last)} =
    vec1_map_initially(n, nu, last, tr, env,
      defined_sig_vec(n, nu, last, pctx, p, 1n, FinLib.Cell{env, FinLib.VNil{}}))
  +hinit_v: {eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, PInitially{p}) ==
             at_births_sig(n, nu, last, tr, x, vp) : Lifetime.Sig(last)} =
    vec1_map_initially(n, nu, last, tr, env,
      Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
        to_source_formula(p), sign, 1n, FinLib.Cell{env, FinLib.VNil{}}))
  +hfin_d: {defined_sig(n, nu, last, pctx, env, PFinally{p}) ==
            at_deaths_sig(n, nu, last, tr, x, dp) : Lifetime.Sig(last)} =
    vec1_map_finally(n, nu, last, tr, env,
      defined_sig_vec(n, nu, last, pctx, p, 1n, FinLib.Cell{env, FinLib.VNil{}}))
  +hfin_v: {eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, PFinally{p}) ==
            at_deaths_sig(n, nu, last, tr, x, vp) : Lifetime.Sig(last)} =
    vec1_map_finally(n, nu, last, tr, env,
      Formula.eval_sig_vec(n, nu, last, complete_ctx(n, nu, last, pctx, False{}),
        to_source_formula(p), sign, 1n, FinLib.Cell{env, FinLib.VNil{}}))
  +hinit: {satisfies_partial_sig(n, nu, last, pctx, sign, env, PInitially{p}) ==
           at_births_sig(n, nu, last, tr, x, satisfies_partial_sig(n, nu, last, pctx, sign, env, p)) :
           Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      satisfies_partial_sig(n, nu, last, pctx, sign, env, PInitially{p}),
      Lifetime.sig_and(last, at_births_sig(n, nu, last, tr, x, dp),
        at_births_sig(n, nu, last, tr, x, vp)),
      at_births_sig(n, nu, last, tr, x, Lifetime.sig_and(last, dp, vp)),
      NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
        defined_sig(n, nu, last, pctx, env, PInitially{p}),
        at_births_sig(n, nu, last, tr, x, dp),
        eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, PInitially{p}),
        at_births_sig(n, nu, last, tr, x, vp),
        hinit_d, hinit_v, a => b => Lifetime.sig_and(last, a, b)),
      vec_and_imp_dist(1n+last, Formula.starts_sig_of(n, nu, last, tr, x), dp, vp))
  +hfin: {satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}) ==
          at_deaths_sig(n, nu, last, tr, x, satisfies_partial_sig(n, nu, last, pctx, sign, env, p)) :
          Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}),
      Lifetime.sig_and(last, at_deaths_sig(n, nu, last, tr, x, dp),
        at_deaths_sig(n, nu, last, tr, x, vp)),
      at_deaths_sig(n, nu, last, tr, x, Lifetime.sig_and(last, dp, vp)),
      NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
        defined_sig(n, nu, last, pctx, env, PFinally{p}),
        at_deaths_sig(n, nu, last, tr, x, dp),
        eval_on_completed_sig(n, nu, last, pctx, False{}, sign, env, PFinally{p}),
        at_deaths_sig(n, nu, last, tr, x, vp),
        hfin_d, hfin_v, a => b => Lifetime.sig_and(last, a, b)),
      vec_and_imp_dist(1n+last, Formula.ends_sig_of(n, nu, last, tr, x), dp, vp))
  (hinit, hfin)

# Endless context: if ends_sig_of == False{}, at_deaths_sig and partial PFinally are vacuous True{}.
# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-patterns~1]
def at_deaths_vacuous(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu),
    +a: Lifetime.Sig(last),
    hno_end: {Formula.ends_sig_of(n, nu, last, tr, x) ==
              Lifetime.sig_const(last, False{}) : Lifetime.Sig(last)}) ->
    {at_deaths_sig(n, nu, last, tr, x, a) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  %Equal.sym(Lifetime.Sig(last), Formula.ends_sig_of(n, nu, last, tr, x),
     Lifetime.sig_const(last, False{}), hno_end) :
    {Lifetime.sig_imp(last, _, a) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}
  vec_imp_false_l(1n+last, a)

def and_snd(-A: Data, -B: Data, +p: Logic.And(A, B)) -> B:
  match p:
    case (_, b): b

# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-patterns~1]
def finally_vacuous(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +p: PFormula,
    hno_end: {Formula.ends_sig_of(n, nu, last, part_trace(n, nu, last, pctx),
                Environment.list_env_this(nu, env)) ==
              Lifetime.sig_const(last, False{}) : Lifetime.Sig(last)}) ->
    {satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  +tr: Trace.LassoTrace<n, nu, last> = part_trace(n, nu, last, pctx)
  +x: FinLib.At(nu) = Environment.list_env_this(nu, env)
  +sp: Lifetime.Sig(last) = satisfies_partial_sig(n, nu, last, pctx, sign, env, p)
  Equal.trans(Lifetime.Sig(last),
    satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}),
    at_deaths_sig(n, nu, last, tr, x, sp),
    Lifetime.sig_const(last, True{}),
    and_snd(
      {satisfies_partial_sig(n, nu, last, pctx, sign, env, PInitially{p}) ==
       at_births_sig(n, nu, last, tr, x, sp) : Lifetime.Sig(last)},
      {satisfies_partial_sig(n, nu, last, pctx, sign, env, PFinally{p}) ==
       at_deaths_sig(n, nu, last, tr, x, sp) : Lifetime.Sig(last)},
      partial_anchors_births_deaths(n, nu, last, pctx, sign, env, p)),
    at_deaths_vacuous(n, nu, last, tr, x, sp, hno_end))
