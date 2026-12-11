import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past
import ./Environment.bend as Environment
import ./Formula.bend as Formula

# Signed negation normalization before parent-bounded lifetime lowering
# (Juodisius et al. §5–6, pinned erratum T2, adopted D1 one/lone barrier, issue #187).
# Canonical Lean references: Clafer/Behavioral/{Normalization,Lowering}.lean.

# ---------------------------------------------------------------------------
# Normalized positive formula AST (free of negation above temporal/bool nodes)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
type NormFormula is Data:
  NAtom{+a: Formula.AtomRef}
  NNegAtom{+a: Formula.AtomRef}
  NTruth{}
  NFalse{}
  NAnd{+p: NormFormula, +q: NormFormula}
  NOr{+p: NormFormula, +q: NormFormula}
  NNext{+p: NormFormula}
  NEventually{+p: NormFormula}
  NAlways{+p: NormFormula}
  NUntil{+p: NormFormula, +q: NormFormula}
  NWeakUntil{+p: NormFormula, +q: NormFormula}
  NPrevious{+p: NormFormula}
  NWeakPrevious{+p: NormFormula}
  NOnce{+p: NormFormula}
  NHistorically{+p: NormFormula}
  NSince{+p: NormFormula, +q: NormFormula}
  NTriggered{+p: NormFormula, +q: NormFormula}
  NInitially{+p: NormFormula}
  NFinally{+p: NormFormula}
  NQuant{+q: Formula.QuantKind, +dom: Formula.DomRef, +body: NormFormula}
  NQuantBarrier{+pos: Bool, +q: Formula.QuantKind, +dom: Formula.DomRef, +raw_body: Formula.SourceFormula}
  NLetSet{+dom: Formula.DomRef, +body: NormFormula}

# ---------------------------------------------------------------------------
# Signed normalization (matches Clafer/Behavioral/Normalization.lean)
# ---------------------------------------------------------------------------

def normalize_go(+f: Formula.SourceFormula, +sign: Bool) -> NormFormula:
  match f:
    case Formula.FAtom{a}:
      match sign:
        case True{}: NAtom{a}
        case False{}: NNegAtom{a}
    case Formula.FTruth{}:
      match sign:
        case True{}: NTruth{}
        case False{}: NFalse{}
    case Formula.FNot{p}:
      normalize_go(p, Bool.not(sign))
    case Formula.FAnd{p, q}:
      match sign:
        case True{}: NAnd{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}: NOr{normalize_go(p, False{}), normalize_go(q, False{})}
    case Formula.FOr{p, q}:
      match sign:
        case True{}: NOr{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}: NAnd{normalize_go(p, False{}), normalize_go(q, False{})}
    case Formula.FImplies{p, q}:
      match sign:
        case True{}: NOr{normalize_go(p, False{}), normalize_go(q, True{})}
        case False{}: NAnd{normalize_go(p, True{}), normalize_go(q, False{})}
    case Formula.FIff{p, q}:
      match sign:
        case True{}:
          NAnd{
            NOr{normalize_go(p, False{}), normalize_go(q, True{})},
            NOr{normalize_go(q, False{}), normalize_go(p, True{})}}
        case False{}:
          NOr{
            NAnd{normalize_go(p, True{}), normalize_go(q, False{})},
            NAnd{normalize_go(q, True{}), normalize_go(p, False{})}}
    case Formula.FXor{p, q}:
      match sign:
        case True{}:
          NOr{
            NAnd{normalize_go(p, True{}), normalize_go(q, False{})},
            NAnd{normalize_go(p, False{}), normalize_go(q, True{})}}
        case False{}:
          NAnd{
            NOr{normalize_go(p, False{}), normalize_go(q, True{})},
            NOr{normalize_go(p, True{}), normalize_go(q, False{})}}
    case Formula.FIte{c, p, q}:
      match sign:
        case True{}:
          NAnd{
            NOr{normalize_go(c, False{}), normalize_go(p, True{})},
            NOr{normalize_go(c, True{}), normalize_go(q, True{})}}
        case False{}:
          NOr{
            NAnd{normalize_go(c, True{}), normalize_go(p, False{})},
            NAnd{normalize_go(c, False{}), normalize_go(q, False{})}}
    case Formula.FNext{p}: NNext{normalize_go(p, sign)}
    case Formula.FEventually{p}:
      match sign:
        case True{}: NEventually{normalize_go(p, True{})}
        case False{}: NAlways{normalize_go(p, False{})}
    case Formula.FAlways{p}:
      match sign:
        case True{}: NAlways{normalize_go(p, True{})}
        case False{}: NEventually{normalize_go(p, False{})}
    case Formula.FUntil{p, q}:
      match sign:
        case True{}: NUntil{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}:
          NWeakUntil{normalize_go(q, False{}),
            NAnd{normalize_go(p, False{}), normalize_go(q, False{})}}
    case Formula.FWeakUntil{p, q}:
      match sign:
        case True{}: NWeakUntil{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}:
          NUntil{normalize_go(q, False{}),
            NAnd{normalize_go(p, False{}), normalize_go(q, False{})}}
    case Formula.FPrevious{p}:
      match sign:
        case True{}: NPrevious{normalize_go(p, True{})}
        case False{}: NWeakPrevious{normalize_go(p, False{})}
    case Formula.FWeakPrevious{p}:
      match sign:
        case True{}: NWeakPrevious{normalize_go(p, True{})}
        case False{}: NPrevious{normalize_go(p, False{})}
    case Formula.FOnce{p}:
      match sign:
        case True{}: NOnce{normalize_go(p, True{})}
        case False{}: NHistorically{normalize_go(p, False{})}
    case Formula.FHistorically{p}:
      match sign:
        case True{}: NHistorically{normalize_go(p, True{})}
        case False{}: NOnce{normalize_go(p, False{})}
    case Formula.FSince{p, q}:
      match sign:
        case True{}: NSince{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}: NTriggered{normalize_go(p, False{}), normalize_go(q, False{})}
    case Formula.FTriggered{p, q}:
      match sign:
        case True{}: NTriggered{normalize_go(p, True{}), normalize_go(q, True{})}
        case False{}: NSince{normalize_go(p, False{}), normalize_go(q, False{})}
    case Formula.FInitially{p}: NInitially{normalize_go(p, sign)}
    case Formula.FFinally{p}: NFinally{normalize_go(p, sign)}
    case Formula.FQuant{q, dom, body}:
      match q:
        case Formula.QAll{}:
          match sign:
            case True{}: NQuant{Formula.QAll{}, dom, normalize_go(body, True{})}
            case False{}: NQuant{Formula.QSome{}, dom, normalize_go(body, False{})}
        case Formula.QSome{}:
          match sign:
            case True{}: NQuant{Formula.QSome{}, dom, normalize_go(body, True{})}
            case False{}: NQuant{Formula.QAll{}, dom, normalize_go(body, False{})}
        case Formula.QNo{}:
          match sign:
            case True{}: NQuant{Formula.QAll{}, dom, normalize_go(body, False{})}
            case False{}: NQuant{Formula.QSome{}, dom, normalize_go(body, True{})}
        case Formula.QOne{}: NQuantBarrier{sign, Formula.QOne{}, dom, body}
        case Formula.QLone{}: NQuantBarrier{sign, Formula.QLone{}, dom, body}
    case Formula.FLetSet{dom, body}: NLetSet{dom, normalize_go(body, sign)}

# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
def normalize(+sign: Bool, +f: Formula.SourceFormula) -> NormFormula:
  normalize_go(f, sign)

# ---------------------------------------------------------------------------
# Direct evaluator for NormFormula
# ---------------------------------------------------------------------------

# [impl->req~behavioral-signed-normalization~1]
def norm_eval_sig_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +nf: NormFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    FinLib.Vec(Lifetime.Sig(last), m):
  match nf:
    case NAtom{a}: Formula.map_atom_sig(n, nu, last, ctx, m, envs, a)
    case NNegAtom{a}:
      Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, a))
    case NTruth{}: Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))
    case NFalse{}: Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, False{}))
    case NAnd{p, q}:
      Formula.zip_sig_and(last, m,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NOr{p, q}:
      Formula.zip_sig_or(last, m,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NNext{p}:
      Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NEventually{p}:
      Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NAlways{p}:
      Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NUntil{p, q}:
      Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NWeakUntil{p, q}:
      Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NPrevious{p}:
      Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NWeakPrevious{p}:
      Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NOnce{p}:
      Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NHistorically{p}:
      Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NSince{p, q}:
      Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NTriggered{p, q}:
      Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs))
    case NInitially{p}:
      Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NFinally{p}:
      Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs))
    case NQuant{q, dom, body}:
      Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs,
        norm_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu),
          Formula.flat_quant_envs(nu, m, envs)))
    case NQuantBarrier{pos, q, dom, raw_body}:
      Formula.apply_sign_vec(last, pos, m,
        Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs,
          Formula.raw_eval_sig_vec(n, nu, last, ctx, raw_body, Nat.mul(m, nu),
            Formula.flat_quant_envs(nu, m, envs))))
    case NLetSet{dom, body}:
      Formula.unflat_let_sigs(last, m,
        norm_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last),
          Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)))

# [impl->req~behavioral-signed-normalization~1]
def norm_eval_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +nf: NormFormula) -> Lifetime.Sig(last):
  Formula.vec1_head(Lifetime.Sig(last),
    norm_eval_sig_vec(n, nu, last, ctx, nf, 1n, FinLib.Cell{env, FinLib.VNil{}}))

# ---------------------------------------------------------------------------
# Lowering: naive (raw) lowering, normalized lowering, and full source lower
# ---------------------------------------------------------------------------

# Lowers a raw SourceFormula directly to CoreFormula (FNot -> CNot) WITHOUT signed
# normalization. Used both inside one/lone counting barriers (matching Lean
# Formula.lower) and by the Candidate.bend normalization-order mutation gate.
# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
def naive_lower_without_norm(+f: Formula.SourceFormula) -> Formula.CoreFormula:
  match f:
    case Formula.FAtom{a}: Formula.CAtom{a}
    case Formula.FTruth{}: Formula.CTruth{}
    case Formula.FNot{p}: Formula.CNot{naive_lower_without_norm(p)}
    case Formula.FAnd{p, q}:
      Formula.CAnd{naive_lower_without_norm(p), naive_lower_without_norm(q)}
    case Formula.FOr{p, q}:
      Formula.COr{naive_lower_without_norm(p), naive_lower_without_norm(q)}
    case Formula.FImplies{p, q}:
      Formula.COr{Formula.CNot{naive_lower_without_norm(p)}, naive_lower_without_norm(q)}
    case Formula.FIff{p, q}:
      +lp: Formula.CoreFormula = naive_lower_without_norm(p)
      +lq: Formula.CoreFormula = naive_lower_without_norm(q)
      Formula.CAnd{Formula.COr{Formula.CNot{lp}, lq}, Formula.COr{Formula.CNot{lq}, lp}}
    case Formula.FXor{p, q}:
      +lp: Formula.CoreFormula = naive_lower_without_norm(p)
      +lq: Formula.CoreFormula = naive_lower_without_norm(q)
      Formula.CNot{Formula.CAnd{
        Formula.COr{Formula.CNot{lp}, lq},
        Formula.COr{Formula.CNot{lq}, lp}}}
    case Formula.FIte{c, p, q}:
      +lc: Formula.CoreFormula = naive_lower_without_norm(c)
      Formula.CAnd{
        Formula.COr{Formula.CNot{lc}, naive_lower_without_norm(p)},
        Formula.COr{lc, naive_lower_without_norm(q)}}
    case Formula.FNext{p}:
      Formula.CNext{Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
        naive_lower_without_norm(p)}}
    case Formula.FEventually{p}:
      Formula.CUntil{Formula.CAtom{Formula.AParentPresent{}},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          naive_lower_without_norm(p)}}
    case Formula.FAlways{p}:
      Formula.CWeakUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)},
        Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}}
    case Formula.FUntil{p, q}:
      Formula.CUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          naive_lower_without_norm(q)}}
    case Formula.FWeakUntil{p, q}:
      Formula.CWeakUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          naive_lower_without_norm(q)}}
    case Formula.FPrevious{p}:
      Formula.CPrevious{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)}}
    case Formula.FWeakPrevious{p}:
      Formula.CNot{Formula.CPrevious{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{naive_lower_without_norm(p)}}}}
    case Formula.FOnce{p}:
      Formula.CSince{Formula.CAtom{Formula.AParentPresent{}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)}}
    case Formula.FHistorically{p}:
      Formula.CNot{Formula.CSince{Formula.CAtom{Formula.AParentPresent{}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{naive_lower_without_norm(p)}}}}
    case Formula.FSince{p, q}:
      Formula.CSince{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(p)},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, naive_lower_without_norm(q)}}
    case Formula.FTriggered{p, q}:
      Formula.CNot{Formula.CSince{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{naive_lower_without_norm(p)}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{naive_lower_without_norm(q)}}}}
    case Formula.FInitially{p}:
      Formula.COr{Formula.CNot{Formula.CAtom{Formula.AStartsThis{}}},
        naive_lower_without_norm(p)}
    case Formula.FFinally{p}:
      Formula.COr{Formula.CNot{Formula.CAtom{Formula.AEndsThis{}}},
        naive_lower_without_norm(p)}
    case Formula.FQuant{q, dom, body}:
      Formula.CQuant{q, dom, naive_lower_without_norm(body)}
    case Formula.FLetSet{dom, body}:
      Formula.CLetSet{dom, naive_lower_without_norm(body)}

# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
def lower_norm(+nf: NormFormula) -> Formula.CoreFormula:
  match nf:
    case NAtom{a}: Formula.CAtom{a}
    case NNegAtom{a}: Formula.CNot{Formula.CAtom{a}}
    case NTruth{}: Formula.CTruth{}
    case NFalse{}: Formula.CNot{Formula.CTruth{}}
    case NAnd{p, q}: Formula.CAnd{lower_norm(p), lower_norm(q)}
    case NOr{p, q}: Formula.COr{lower_norm(p), lower_norm(q)}
    case NNext{p}:
      Formula.CNext{Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
        lower_norm(p)}}
    case NEventually{p}:
      Formula.CUntil{Formula.CAtom{Formula.AParentPresent{}},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          lower_norm(p)}}
    case NAlways{p}:
      Formula.CWeakUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)},
        Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}}
    case NUntil{p, q}:
      Formula.CUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          lower_norm(q)}}
    case NWeakUntil{p, q}:
      Formula.CWeakUntil{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)},
        Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
          lower_norm(q)}}
    case NPrevious{p}:
      Formula.CPrevious{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)}}
    case NWeakPrevious{p}:
      Formula.CNot{Formula.CPrevious{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{lower_norm(p)}}}}
    case NOnce{p}:
      Formula.CSince{Formula.CAtom{Formula.AParentPresent{}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)}}
    case NHistorically{p}:
      Formula.CNot{Formula.CSince{Formula.CAtom{Formula.AParentPresent{}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{lower_norm(p)}}}}
    case NSince{p, q}:
      Formula.CSince{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(p)},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, lower_norm(q)}}
    case NTriggered{p, q}:
      Formula.CNot{Formula.CSince{
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{lower_norm(p)}},
        Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}},
          Formula.CNot{lower_norm(q)}}}}
    case NInitially{p}:
      Formula.COr{Formula.CNot{Formula.CAtom{Formula.AStartsThis{}}}, lower_norm(p)}
    case NFinally{p}:
      Formula.COr{Formula.CNot{Formula.CAtom{Formula.AEndsThis{}}}, lower_norm(p)}
    case NQuant{q, dom, body}:
      Formula.CQuant{q, dom, lower_norm(body)}
    case NQuantBarrier{pos, q, dom, raw_body}:
      match pos:
        case True{}: Formula.CQuant{q, dom, naive_lower_without_norm(raw_body)}
        case False{}: Formula.CNot{Formula.CQuant{q, dom, naive_lower_without_norm(raw_body)}}
    case NLetSet{dom, body}:
      Formula.CLetSet{dom, lower_norm(body)}

# Canonical source lowering: signed normalization BEFORE lifetime lowering.
# [impl->req~behavioral-signed-normalization~1]
# [impl->req~behavioral-past-formulas~1]
def lower(+f: Formula.SourceFormula) -> Formula.CoreFormula:
  lower_norm(normalize(True{}, f))

# ---------------------------------------------------------------------------
# Congruence helper and tabulated signal lowering lemmas
# ---------------------------------------------------------------------------

def bin_congr(-A: Data, -B: Data, -C: Data, +a1: A, +a2: A, +b1: B, +b2: B,
    ea: {a1 == a2 : A}, eb: {b1 == b2 : B}, -f: A -> B -> C) ->
    {f(a1, b1) == f(a2, b2) : C}:
  %ea : {f(a1, b1) == f(_, b2) : C}
  %eb : {f(a1, b1) == f(a1, _) : C}
  {==}

def tri_congr(-A: Data, -B: Data, -C: Data, -D: Data,
    +a1: A, +a2: A, +b1: B, +b2: B, +c1: C, +c2: C,
    ea: {a1 == a2 : A}, eb: {b1 == b2 : B}, ec: {c1 == c2 : C},
    -f: A -> B -> C -> D) -> {f(a1, b1, c1) == f(a2, b2, c2) : D}:
  %ea : {f(a1, b1, c1) == f(_, b2, c2) : D}
  %eb : {f(a1, b1, c1) == f(a1, _, c2) : D}
  %ec : {f(a1, b1, c1) == f(a1, b1, _) : D}
  {==}

def vec_not_const_true(+k: Nat) ->
    {Lifetime.vec_not(k, Lifetime.vec_const(k, True{})) == Lifetime.vec_const(k, False{}) :
     FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      Equal.cong(FinLib.Vec(Bool, kp), FinLib.Vec(Bool, 1n+kp), r => FinLib.Cell{False{}, r},
        Lifetime.vec_not(kp, Lifetime.vec_const(kp, True{})),
        Lifetime.vec_const(kp, False{}),
        vec_not_const_true(kp))

def map_sig_not_repeat_true(+last: Nat, +m: Nat) ->
    {Formula.map_sig_not(last, m,
       Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, True{}))) ==
     Formula.vec_repeat(Lifetime.Sig(last), m, Lifetime.sig_const(last, False{})) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
        Lifetime.sig_not(last, Lifetime.sig_const(last, True{})),
        Lifetime.sig_const(last, False{}),
        Formula.map_sig_not(last, mp,
          Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, True{}))),
        Formula.vec_repeat(Lifetime.Sig(last), mp, Lifetime.sig_const(last, False{})),
        vec_not_const_true(1n+last),
        map_sig_not_repeat_true(last, mp))

def vec_or_not_eq_imp(+k: Nat, +a: FinLib.Vec(Bool, k), +b: FinLib.Vec(Bool, k)) ->
    {Lifetime.vec_or(k, Lifetime.vec_not(k, a), b) == Lifetime.vec_imp(k, a, b) :
     FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match a b:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+kp:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
            Bool.or(Bool.not(ha), hb), Logic.imp_bool(ha, hb),
            Lifetime.vec_or(kp, Lifetime.vec_not(kp, ta), tb),
            Lifetime.vec_imp(kp, ta, tb),
            Equal.sym(Bool, Logic.imp_bool(ha, hb), Bool.or(Bool.not(ha), hb),
              Lifetime.imp_eq_or_not(ha, hb)),
            vec_or_not_eq_imp(kp, ta, tb))

def next_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Lifetime.next_sig_from(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), k, t) ==
     Lifetime.life_next_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.next_at(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t),
        Lifetime.life_next(last, loop, P, a, t),
        Lifetime.next_sig_from(last, loop,
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), kp, 1n+t),
        Lifetime.life_next_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Lifetime.life_next(last, loop, P, a, t),
          Lifetime.next_at(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t),
          Lifetime.next_lower(last, loop, P, a, t)),
        next_sig_from_lower(last, loop, P, a, kp, 1n+t))

def eventually_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Lifetime.until_sig_from(last, loop, P,
       Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), k, t) ==
     Lifetime.life_eventually_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.until_at(last, loop, P, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t),
        Lifetime.life_eventually(last, loop, P, a, t),
        Lifetime.until_sig_from(last, loop, P,
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), kp, 1n+t),
        Lifetime.life_eventually_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Lifetime.life_eventually(last, loop, P, a, t),
          Lifetime.until_at(last, loop, P, Lifetime.sig_or(last, Lifetime.sig_not(last, P), a), t),
          Lifetime.eventually_lower_until(last, loop, P, a, t)),
        eventually_sig_from_lower(last, loop, P, a, kp, 1n+t))

def always_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Lifetime.weak_until_sig_from(last, loop,
       Lifetime.sig_and(last, P, a), Lifetime.sig_not(last, P), k, t) ==
     Lifetime.life_always_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.weak_until_at(last, loop,
          Lifetime.sig_and(last, P, a), Lifetime.sig_not(last, P), t),
        Lifetime.life_always(last, loop, P, a, t),
        Lifetime.weak_until_sig_from(last, loop,
          Lifetime.sig_and(last, P, a), Lifetime.sig_not(last, P), kp, 1n+t),
        Lifetime.life_always_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Lifetime.life_always(last, loop, P, a, t),
          Lifetime.weak_until_at(last, loop,
            Lifetime.sig_and(last, P, a), Lifetime.sig_not(last, P), t),
          Lifetime.always_lower(last, loop, P, a, t)),
        always_sig_from_lower(last, loop, P, a, kp, 1n+t))

def until_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Lifetime.until_sig_from(last, loop, Lifetime.sig_and(last, P, a),
       Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), k, t) ==
     Lifetime.life_until_sig_from(last, loop, P, a, b, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.until_at(last, loop, Lifetime.sig_and(last, P, a),
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), t),
        Lifetime.life_until(last, loop, P, a, b, t),
        Lifetime.until_sig_from(last, loop, Lifetime.sig_and(last, P, a),
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), kp, 1n+t),
        Lifetime.life_until_sig_from(last, loop, P, a, b, kp, 1n+t),
        Equal.sym(Bool, Lifetime.life_until(last, loop, P, a, b, t),
          Lifetime.until_at(last, loop, Lifetime.sig_and(last, P, a),
            Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), t),
          Lifetime.until_lower(last, loop, P, a, b, t)),
        until_sig_from_lower(last, loop, P, a, b, kp, 1n+t))

def weak_until_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Lifetime.weak_until_sig_from(last, loop, Lifetime.sig_and(last, P, a),
       Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), k, t) ==
     Lifetime.life_weak_until_sig_from(last, loop, P, a, b, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Lifetime.weak_until_at(last, loop, Lifetime.sig_and(last, P, a),
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), t),
        Lifetime.life_weak_until(last, loop, P, a, b, t),
        Lifetime.weak_until_sig_from(last, loop, Lifetime.sig_and(last, P, a),
          Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), kp, 1n+t),
        Lifetime.life_weak_until_sig_from(last, loop, P, a, b, kp, 1n+t),
        Equal.sym(Bool, Lifetime.life_weak_until(last, loop, P, a, b, t),
          Lifetime.weak_until_at(last, loop, Lifetime.sig_and(last, P, a),
            Lifetime.sig_or(last, Lifetime.sig_not(last, P), b), t),
          Lifetime.weak_until_lower(last, loop, P, a, b, t)),
        weak_until_sig_from_lower(last, loop, P, a, b, kp, 1n+t))

def previous_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Formula.previous_sig_from(last, loop, Lifetime.sig_and(last, P, a), k, t) ==
     Formula.life_previous_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Past.previous_at(last, loop, Lifetime.sig_and(last, P, a), t),
        Past.life_previous(last, loop, P, a, t),
        Formula.previous_sig_from(last, loop, Lifetime.sig_and(last, P, a), kp, 1n+t),
        Formula.life_previous_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Past.life_previous(last, loop, P, a, t),
          Past.previous_at(last, loop, Lifetime.sig_and(last, P, a), t),
          Past.previous_lower(last, loop, P, a, t)),
        previous_sig_from_lower(last, loop, P, a, kp, 1n+t))

def weak_previous_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Lifetime.vec_not(k,
       Formula.previous_sig_from(last, loop,
         Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), k, t)) ==
     Formula.life_weak_previous_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Bool.not(Past.previous_at(last, loop,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)),
        Past.life_weak_previous(last, loop, P, a, t),
        Lifetime.vec_not(kp, Formula.previous_sig_from(last, loop,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), kp, 1n+t)),
        Formula.life_weak_previous_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Past.life_weak_previous(last, loop, P, a, t),
          Bool.not(Past.previous_at(last, loop,
            Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)),
          Past.weak_previous_lower(last, loop, P, a, t)),
        weak_previous_sig_from_lower(last, loop, P, a, kp, 1n+t))

def once_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Formula.since_sig_from(last, loop, P, Lifetime.sig_and(last, P, a), k, t) ==
     Formula.life_once_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Past.since_at(last, loop, P, Lifetime.sig_and(last, P, a), t),
        Past.life_once(last, loop, P, a, t),
        Formula.since_sig_from(last, loop, P, Lifetime.sig_and(last, P, a), kp, 1n+t),
        Formula.life_once_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Past.life_once(last, loop, P, a, t),
          Past.since_at(last, loop, P, Lifetime.sig_and(last, P, a), t),
          Past.once_lower(last, loop, P, a, t)),
        once_sig_from_lower(last, loop, P, a, kp, 1n+t))

def historically_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +k: Nat, +t: Nat) ->
    {Lifetime.vec_not(k,
       Formula.since_sig_from(last, loop, P,
         Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), k, t)) ==
     Formula.life_historically_sig_from(last, loop, P, a, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Bool.not(Past.since_at(last, loop, P,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)),
        Past.life_historically(last, loop, P, a, t),
        Lifetime.vec_not(kp, Formula.since_sig_from(last, loop, P,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), kp, 1n+t)),
        Formula.life_historically_sig_from(last, loop, P, a, kp, 1n+t),
        Equal.sym(Bool, Past.life_historically(last, loop, P, a, t),
          Bool.not(Past.since_at(last, loop, P,
            Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)), t)),
          Past.historically_lower(last, loop, P, a, t)),
        historically_sig_from_lower(last, loop, P, a, kp, 1n+t))

def since_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Formula.since_sig_from(last, loop,
       Lifetime.sig_and(last, P, a), Lifetime.sig_and(last, P, b), k, t) ==
     Formula.life_since_sig_from(last, loop, P, a, b, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Past.since_at(last, loop, Lifetime.sig_and(last, P, a), Lifetime.sig_and(last, P, b), t),
        Past.life_since(last, loop, P, a, b, t),
        Formula.since_sig_from(last, loop,
          Lifetime.sig_and(last, P, a), Lifetime.sig_and(last, P, b), kp, 1n+t),
        Formula.life_since_sig_from(last, loop, P, a, b, kp, 1n+t),
        Equal.sym(Bool, Past.life_since(last, loop, P, a, b, t),
          Past.since_at(last, loop, Lifetime.sig_and(last, P, a), Lifetime.sig_and(last, P, b), t),
          Past.since_lower(last, loop, P, a, b, t)),
        since_sig_from_lower(last, loop, P, a, b, kp, 1n+t))

def triggered_sig_from_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Lifetime.Sig(last), +a: Lifetime.Sig(last), +b: Lifetime.Sig(last),
    +k: Nat, +t: Nat) ->
    {Lifetime.vec_not(k,
       Formula.since_sig_from(last, loop,
         Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
         Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), k, t)) ==
     Formula.life_triggered_sig_from(last, loop, P, a, b, k, t) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n: {==}
    case 1n+kp:
      FinLib.cell_congr(Bool, FinLib.Vec(Bool, kp),
        Bool.not(Past.since_at(last, loop,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), t)),
        Past.life_triggered(last, loop, P, a, b, t),
        Lifetime.vec_not(kp, Formula.since_sig_from(last, loop,
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
          Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), kp, 1n+t)),
        Formula.life_triggered_sig_from(last, loop, P, a, b, kp, 1n+t),
        Equal.sym(Bool, Past.life_triggered(last, loop, P, a, b, t),
          Bool.not(Past.since_at(last, loop,
            Lifetime.sig_and(last, P, Lifetime.sig_not(last, a)),
            Lifetime.sig_and(last, P, Lifetime.sig_not(last, b)), t)),
          Past.triggered_lower(last, loop, P, a, b, t)),
        triggered_sig_from_lower(last, loop, P, a, b, kp, 1n+t))

# ---------------------------------------------------------------------------
# Batch-vector liftings of all 13 lowering identities
# ---------------------------------------------------------------------------

def map_next_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.map_next_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_or(last, m,
         Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
         xs)) ==
     Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.next_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_or(last,
                Lifetime.sig_not(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e))), hx)),
            Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.map_next_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_or(last, mp,
                Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{})),
                tx)),
            Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            next_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_next_lower(n, nu, last, ctx, mp, te, tx))

def map_eventually_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
       Formula.zip_sig_or(last, m,
         Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
         xs)) ==
     Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)),
              Lifetime.sig_or(last,
                Lifetime.sig_not(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e))), hx)),
            Lifetime.life_eventually_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.zip_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
              Formula.zip_sig_or(last, mp,
                Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{})),
                tx)),
            Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            eventually_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_eventually_lower(n, nu, last, ctx, mp, te, tx))

def map_always_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs),
       Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))) ==
     Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx),
              Lifetime.sig_not(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)))),
            Lifetime.life_always_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.zip_weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx),
              Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}))),
            Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            always_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_always_lower(n, nu, last, ctx, mp, te, tx))

def zip_until_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m), +ys: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs),
       Formula.zip_sig_or(last, m,
         Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
         ys)) ==
     Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs, ys) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx),
              Lifetime.sig_or(last,
                Lifetime.sig_not(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e))), hy)),
            Lifetime.life_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy),
            Formula.zip_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx),
              Formula.zip_sig_or(last, mp,
                Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{})),
                ty)),
            Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx, ty),
            until_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy, 1n+last, 0n),
            zip_until_lower(n, nu, last, ctx, mp, te, tx, ty))

def zip_weak_until_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m), +ys: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs),
       Formula.zip_sig_or(last, m,
         Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
         ys)) ==
     Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs, ys) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx),
              Lifetime.sig_or(last,
                Lifetime.sig_not(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e))), hy)),
            Lifetime.life_weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy),
            Formula.zip_weak_until_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx),
              Formula.zip_sig_or(last, mp,
                Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{})),
                ty)),
            Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx, ty),
            weak_until_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy, 1n+last, 0n),
            zip_weak_until_lower(n, nu, last, ctx, mp, te, tx, ty))

def map_previous_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.map_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs)) ==
     Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Formula.previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx)),
            Formula.life_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.map_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx)),
            Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            previous_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_previous_lower(n, nu, last, ctx, mp, te, tx))

def map_weak_previous_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.map_sig_not(last, m,
       Formula.map_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
         Formula.zip_sig_and(last, m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
           Formula.map_sig_not(last, m, xs)))) ==
     Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.sig_not(last,
              Formula.previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
                Lifetime.sig_and(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e)), Lifetime.sig_not(last, hx)))),
            Formula.life_weak_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.map_sig_not(last, mp,
              Formula.map_previous_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
                Formula.zip_sig_and(last, mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
                  Formula.map_sig_not(last, mp, tx)))),
            Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            weak_previous_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_weak_previous_lower(n, nu, last, ctx, mp, te, tx))

def map_once_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs)) ==
     Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Formula.since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx)),
            Formula.life_once_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx)),
            Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            once_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_once_lower(n, nu, last, ctx, mp, te, tx))

def map_historically_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.map_sig_not(last, m,
       Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
         Formula.zip_sig_and(last, m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
           Formula.map_sig_not(last, m, xs)))) ==
     Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.sig_not(last,
              Formula.since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)),
                Lifetime.sig_and(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e)), Lifetime.sig_not(last, hx)))),
            Formula.life_historically_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.map_sig_not(last, mp,
              Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
                Formula.zip_sig_and(last, mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
                  Formula.map_sig_not(last, mp, tx)))),
            Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            historically_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, 1n+last, 0n),
            map_historically_lower(n, nu, last, ctx, mp, te, tx))

def zip_since_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m), +ys: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), xs),
       Formula.zip_sig_and(last, m,
         Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), ys)) ==
     Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs, ys) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Formula.since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hx),
              Lifetime.sig_and(last,
                Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e)), hy)),
            Formula.life_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy),
            Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), tx),
              Formula.zip_sig_and(last, mp,
                Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}), ty)),
            Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx, ty),
            since_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy, 1n+last, 0n),
            zip_since_lower(n, nu, last, ctx, mp, te, tx, ty))

def zip_triggered_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m), +ys: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.map_sig_not(last, m,
       Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), m,
         Formula.zip_sig_and(last, m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
           Formula.map_sig_not(last, m, xs)),
         Formula.zip_sig_and(last, m,
           Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
           Formula.map_sig_not(last, m, ys)))) ==
     Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs, ys) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs ys:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.sig_not(last,
              Formula.since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
                Lifetime.sig_and(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e)), Lifetime.sig_not(last, hx)),
                Lifetime.sig_and(last,
                  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                    Environment.list_env_this(nu, e)), Lifetime.sig_not(last, hy)))),
            Formula.life_triggered_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy),
            Formula.map_sig_not(last, mp,
              Formula.zip_since_sig(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), mp,
                Formula.zip_sig_and(last, mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
                  Formula.map_sig_not(last, mp, tx)),
                Formula.zip_sig_and(last, mp,
                  Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AParentPresent{}),
                  Formula.map_sig_not(last, mp, ty)))),
            Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx, ty),
            triggered_sig_from_lower(last, Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
              Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx, hy, 1n+last, 0n),
            zip_triggered_lower(n, nu, last, ctx, mp, te, tx, ty))

def map_initially_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_sig_or(last, m,
       Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
       xs) ==
     Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.sig_or(last,
              Lifetime.sig_not(last,
                Formula.starts_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e))), hx),
            Lifetime.sig_imp(last,
              Formula.starts_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.zip_sig_or(last, mp,
              Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AStartsThis{})),
              tx),
            Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            vec_or_not_eq_imp(1n+last,
              Formula.starts_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            map_initially_lower(n, nu, last, ctx, mp, te, tx))

def map_finally_lower(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m),
    +xs: FinLib.Vec(Lifetime.Sig(last), m)) ->
    {Formula.zip_sig_or(last, m,
       Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
       xs) ==
     Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, xs) :
     FinLib.Vec(Lifetime.Sig(last), m)}:
  match m:
    case 0n: {==}
    case 1n+mp:
      match envs xs:
        case FinLib.Cell{e, te} FinLib.Cell{hx, tx}:
          FinLib.cell_congr(Lifetime.Sig(last), FinLib.Vec(Lifetime.Sig(last), mp),
            Lifetime.sig_or(last,
              Lifetime.sig_not(last,
                Formula.ends_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                  Environment.list_env_this(nu, e))), hx),
            Lifetime.sig_imp(last,
              Formula.ends_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            Formula.zip_sig_or(last, mp,
              Formula.map_sig_not(last, mp, Formula.map_atom_sig(n, nu, last, ctx, mp, te, Formula.AEndsThis{})),
              tx),
            Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), mp, te, tx),
            vec_or_not_eq_imp(1n+last,
              Formula.ends_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
                Environment.list_env_this(nu, e)), hx),
            map_finally_lower(n, nu, last, ctx, mp, te, tx))

# ---------------------------------------------------------------------------
# Theorem 5: normalize_agrees (all 24 constructors, both polarities, all envs)
# ---------------------------------------------------------------------------

def SigVec(last: Nat, m: Nat) -> Data:
  FinLib.Vec(Lifetime.Sig(last), m)

def normalize_agrees_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +f: Formula.SourceFormula, +sign: Bool, +m: Nat,
    +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {norm_eval_sig_vec(n, nu, last, ctx, normalize_go(f, sign), m, envs) ==
     Formula.eval_sig_vec(n, nu, last, ctx, f, sign, m, envs) :
     SigVec(last, m)}:
  match f:
    case Formula.FAtom{a}:
      match sign:
        case True{}: {==}
        case False{}: {==}
    case Formula.FTruth{}:
      match sign:
        case True{}: {==}
        case False{}: {==}
    case Formula.FNot{p}:
      normalize_agrees_vec(n, nu, last, ctx, p, Bool.not(sign), m, envs)
    case Formula.FAnd{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_sig_and(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_sig_or(last, m, x, y))
    case Formula.FOr{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_sig_or(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_sig_and(last, m, x, y))
    case Formula.FImplies{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_sig_or(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_sig_and(last, m, x, y))
    case Formula.FIff{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            x => y => Formula.zip_sig_and(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            x => y => Formula.zip_sig_or(last, m, x, y))
    case Formula.FXor{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            x => y => Formula.zip_sig_or(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            x => y => Formula.zip_sig_and(last, m, x, y))
    case Formula.FIte{c, p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs)),
            Formula.zip_sig_or(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs)),
            Formula.zip_sig_or(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, c, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, c, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
              x => y => Formula.zip_sig_or(last, m, x, y)),
            x => y => Formula.zip_sig_and(last, m, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, True{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs)),
            Formula.zip_sig_and(last, m,
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, False{}), m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs)),
            Formula.zip_sig_and(last, m,
              Formula.eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, True{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, c, True{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, c, True{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(c, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, c, False{}, m, envs),
              norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
              Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, c, False{}, m, envs),
              normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
              x => y => Formula.zip_sig_and(last, m, x, y)),
            x => y => Formula.zip_sig_or(last, m, x, y))
    case Formula.FNext{p}:
      Equal.cong(SigVec(last, m), SigVec(last, m),
        x => Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, sign), m, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, p, sign, m, envs),
        normalize_agrees_vec(n, nu, last, ctx, p, sign, m, envs))
    case Formula.FEventually{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FAlways{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FUntil{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
              m, envs, y, Formula.zip_sig_and(last, m, x, y)))
    case Formula.FWeakUntil{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
              m, envs, y, Formula.zip_sig_and(last, m, x, y)))
    case Formula.FPrevious{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FWeakPrevious{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FOnce{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FHistorically{p}:
      match sign:
        case True{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs))
        case False{}:
          Equal.cong(SigVec(last, m), SigVec(last, m),
            x => Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs))
    case Formula.FSince{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
    case Formula.FTriggered{p, q}:
      match sign:
        case True{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, True{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, True{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, True{}, m, envs),
            x => y => Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
        case False{}:
          bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, m, envs),
            norm_eval_sig_vec(n, nu, last, ctx, normalize_go(q, False{}), m, envs),
            Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, p, False{}, m, envs),
            normalize_agrees_vec(n, nu, last, ctx, q, False{}, m, envs),
            x => y => Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x, y))
    case Formula.FInitially{p}:
      Equal.cong(SigVec(last, m), SigVec(last, m),
        x => Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, sign), m, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, p, sign, m, envs),
        normalize_agrees_vec(n, nu, last, ctx, p, sign, m, envs))
    case Formula.FFinally{p}:
      Equal.cong(SigVec(last, m), SigVec(last, m),
        x => Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, x),
        norm_eval_sig_vec(n, nu, last, ctx, normalize_go(p, sign), m, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, p, sign, m, envs),
        normalize_agrees_vec(n, nu, last, ctx, p, sign, m, envs))
    case Formula.FQuant{q, dom, body}:
      match q:
        case Formula.QAll{}:
          match sign:
            case True{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, True{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
            case False{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QSome{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, False{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
        case Formula.QSome{}:
          match sign:
            case True{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QSome{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, True{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
            case False{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, False{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
        case Formula.QNo{}:
          match sign:
            case True{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QAll{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, False{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, False{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
            case False{}:
              Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
                x => Formula.unflat_quant_sigs(n, nu, last, ctx, Formula.QSome{}, dom, m, envs, x),
                norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, True{}), Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                Formula.eval_sig_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)),
                normalize_agrees_vec(n, nu, last, ctx, body, True{}, Nat.mul(m, nu),
                  Formula.flat_quant_envs(nu, m, envs)))
        case Formula.QOne{}: {==}
        case Formula.QLone{}: {==}
    case Formula.FLetSet{dom, body}:
      Equal.cong(SigVec(last, Nat.mul(m, 1n+last)), SigVec(last, m),
        x => Formula.unflat_let_sigs(last, m, x),
        norm_eval_sig_vec(n, nu, last, ctx, normalize_go(body, sign), Nat.mul(m, 1n+last),
          Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)),
        Formula.eval_sig_vec(n, nu, last, ctx, body, sign, Nat.mul(m, 1n+last),
          Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)),
        normalize_agrees_vec(n, nu, last, ctx, body, sign, Nat.mul(m, 1n+last),
          Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)))

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
def normalize_agrees(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula) ->
    {norm_eval_sig(n, nu, last, ctx, env, normalize(sign, f)) ==
     Formula.eval_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}:
  Equal.cong(FinLib.Vec(Lifetime.Sig(last), 1n), Lifetime.Sig(last),
    v => Formula.vec1_head(Lifetime.Sig(last), v),
    norm_eval_sig_vec(n, nu, last, ctx, normalize_go(f, sign), 1n, FinLib.Cell{env, FinLib.VNil{}}),
    Formula.eval_sig_vec(n, nu, last, ctx, f, sign, 1n, FinLib.Cell{env, FinLib.VNil{}}),
    normalize_agrees_vec(n, nu, last, ctx, f, sign, 1n, FinLib.Cell{env, FinLib.VNil{}}))

# ---------------------------------------------------------------------------
# Raw lowering soundness (for counting barriers & Lean Formula.lower_agrees)
# ---------------------------------------------------------------------------

def raw_lower_agrees_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +f: Formula.SourceFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(f), m, envs) ==
     Formula.raw_eval_sig_vec(n, nu, last, ctx, f, m, envs) :
     SigVec(last, m)}:
  match f:
    case Formula.FAtom{a}: {==}
    case Formula.FTruth{}: {==}
    case Formula.FNot{p}:
      Equal.cong(SigVec(last, m), SigVec(last, m), x => Formula.map_sig_not(last, m, x),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs))
    case Formula.FAnd{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case Formula.FOr{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_or(last, m, x, y))
    case Formula.FImplies{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, x), y))
    case Formula.FIff{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m,
          Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, x), y),
          Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, y), x)))
    case Formula.FXor{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.map_sig_not(last, m,
          Formula.zip_sig_and(last, m,
            Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, x), y),
            Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, y), x))))
    case Formula.FIte{c, p, q}:
      tri_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(c), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, c, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, c, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
        raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
        sc => sp => sq => Formula.zip_sig_and(last, m,
          Formula.zip_sig_or(last, m, Formula.map_sig_not(last, m, sc), sp),
          Formula.zip_sig_or(last, m, sc, sq)))
    case Formula.FNext{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_next_sig(last, lp, m,
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))),
        Formula.map_next_sig(last, lp, m,
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            sp)),
        Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_next_sig(last, lp, m,
                 Formula.zip_sig_or(last, m,
                   Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
                   x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_next_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FEventually{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_until_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))),
        Formula.zip_until_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            sp)),
        Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_until_sig(last, lp, m,
                 Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                 Formula.zip_sig_or(last, m,
                   Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
                   x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_eventually_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FAlways{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
        Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_weak_until_sig(last, lp, m,
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_always_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs))),
        Formula.zip_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), sq)),
        Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs), sq,
          raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
          raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_until_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_or(last, m,
              Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), y))),
        zip_until_lower(n, nu, last, ctx, m, envs, sp, sq))
    case Formula.FWeakUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs))),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), sq)),
        Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs), sq,
          raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
          raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_weak_until_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_or(last, m,
              Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), y))),
        zip_weak_until_lower(n, nu, last, ctx, m, envs, sp, sq))
    case Formula.FPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_previous_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))),
        Formula.map_previous_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp)),
        Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_previous_sig(last, lp, m,
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_previous_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FWeakPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.map_previous_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.map_previous_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)))),
        Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_sig_not(last, m,
                 Formula.map_previous_sig(last, lp, m,
                   Formula.zip_sig_and(last, m,
                     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                     Formula.map_sig_not(last, m, x)))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_weak_previous_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FOnce{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_since_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))),
        Formula.zip_since_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp)),
        Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_since_sig(last, lp, m,
                 Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_once_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FHistorically{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)))),
        Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_sig_not(last, m,
                 Formula.zip_since_sig(last, lp, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                   Formula.zip_sig_and(last, m,
                     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                     Formula.map_sig_not(last, m, x)))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_historically_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FSince{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_since_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs))),
        Formula.zip_since_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sq)),
        Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs), sq,
          raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
          raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), y))),
        zip_since_lower(n, nu, last, ctx, m, envs, sp, sq))
    case Formula.FTriggered{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs))),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sq)))),
        Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(q), m, envs), sq,
          raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs),
          raw_lower_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.map_sig_not(last, m,
            Formula.zip_since_sig(last, lp, m,
              Formula.zip_sig_and(last, m,
                Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                Formula.map_sig_not(last, m, x)),
              Formula.zip_sig_and(last, m,
                Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                Formula.map_sig_not(last, m, y))))),
        zip_triggered_lower(n, nu, last, ctx, m, envs, sp, sq))
    case Formula.FInitially{p}:
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
          sp),
        Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_sig_or(last, m,
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
                 x),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_initially_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FFinally{p}:
      +sp: SigVec(last, m) = Formula.raw_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs)),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
          sp),
        Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_sig_or(last, m,
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
                 x),
          Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(p), m, envs),
          sp, raw_lower_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_finally_lower(n, nu, last, ctx, m, envs, sp))
    case Formula.FQuant{q, dom, body}:
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
        x => Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, x),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(body), Nat.mul(m, nu), qenvs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs),
        raw_lower_agrees_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs))
    case Formula.FLetSet{dom, body}:
      +lenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)
      Equal.cong(SigVec(last, Nat.mul(m, 1n+last)), SigVec(last, m),
        x => Formula.unflat_let_sigs(last, m, x),
        Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(body), Nat.mul(m, 1n+last), lenvs),
        Formula.raw_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs),
        raw_lower_agrees_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs))

# ---------------------------------------------------------------------------
# Normalized lowering soundness + Theorems 6 & 7 (lower_agrees, lower_not_agrees)
# ---------------------------------------------------------------------------

def lower_norm_agrees_vec(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +nf: NormFormula, +m: Nat, +envs: FinLib.Vec(Environment.ListEnv<nu>, m)) ->
    {Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(nf), m, envs) ==
     norm_eval_sig_vec(n, nu, last, ctx, nf, m, envs) :
     SigVec(last, m)}:
  match nf:
    case NAtom{a}: {==}
    case NNegAtom{a}: {==}
    case NTruth{}: {==}
    case NFalse{}: map_sig_not_repeat_true(last, m)
    case NAnd{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
        lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_and(last, m, x, y))
    case NOr{p, q}:
      bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, p, m, envs),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs),
        norm_eval_sig_vec(n, nu, last, ctx, q, m, envs),
        lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
        lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
        x => y => Formula.zip_sig_or(last, m, x, y))
    case NNext{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_next_sig(last, lp, m,
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))),
        Formula.map_next_sig(last, lp, m,
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            sp)),
        Formula.map_life_next_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_next_sig(last, lp, m,
                 Formula.zip_sig_or(last, m,
                   Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
                   x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_next_lower(n, nu, last, ctx, m, envs, sp))
    case NEventually{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_until_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))),
        Formula.zip_until_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            sp)),
        Formula.map_life_eventually_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_until_sig(last, lp, m,
                 Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                 Formula.zip_sig_or(last, m,
                   Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
                   x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_eventually_lower(n, nu, last, ctx, m, envs, sp))
    case NAlways{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
        Formula.map_life_always_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_weak_until_sig(last, lp, m,
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_always_lower(n, nu, last, ctx, m, envs, sp))
    case NUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs))),
        Formula.zip_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), sq)),
        Formula.zip_life_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs), sq,
          lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
          lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_until_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_or(last, m,
              Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), y))),
        zip_until_lower(n, nu, last, ctx, m, envs, sp, sq))
    case NWeakUntil{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs))),
        Formula.zip_weak_until_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_or(last, m,
            Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), sq)),
        Formula.zip_life_weak_until_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs), sq,
          lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
          lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_weak_until_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_or(last, m,
              Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{})), y))),
        zip_weak_until_lower(n, nu, last, ctx, m, envs, sp, sq))
    case NPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_previous_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))),
        Formula.map_previous_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp)),
        Formula.map_life_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_previous_sig(last, lp, m,
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_previous_lower(n, nu, last, ctx, m, envs, sp))
    case NWeakPrevious{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.map_previous_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.map_previous_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)))),
        Formula.map_life_weak_previous_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_sig_not(last, m,
                 Formula.map_previous_sig(last, lp, m,
                   Formula.zip_sig_and(last, m,
                     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                     Formula.map_sig_not(last, m, x)))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_weak_previous_lower(n, nu, last, ctx, m, envs, sp))
    case NOnce{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_since_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))),
        Formula.zip_since_sig(last, lp, m,
          Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp)),
        Formula.map_life_once_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_since_sig(last, lp, m,
                 Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                 Formula.zip_sig_and(last, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x)),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_once_lower(n, nu, last, ctx, m, envs, sp))
    case NHistorically{p}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)))),
        Formula.map_life_historically_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.map_sig_not(last, m,
                 Formula.zip_since_sig(last, lp, m,
                   Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                   Formula.zip_sig_and(last, m,
                     Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                     Formula.map_sig_not(last, m, x)))),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_historically_lower(n, nu, last, ctx, m, envs, sp))
    case NSince{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_since_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
            Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs))),
        Formula.zip_since_sig(last, lp, m,
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sp),
          Formula.zip_sig_and(last, m,
            Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), sq)),
        Formula.zip_life_since_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs), sq,
          lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
          lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), x),
            Formula.zip_sig_and(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}), y))),
        zip_since_lower(n, nu, last, ctx, m, envs, sp, sq))
    case NTriggered{p, q}:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      +sq: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, q, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs))),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m,
                Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs))))),
        Formula.map_sig_not(last, m,
          Formula.zip_since_sig(last, lp, m,
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sp)),
            Formula.zip_sig_and(last, m,
              Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
              Formula.map_sig_not(last, m, sq)))),
        Formula.zip_life_triggered_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp, sq),
        bin_congr(SigVec(last, m), SigVec(last, m), SigVec(last, m),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs), sp,
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(q), m, envs), sq,
          lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs),
          lower_norm_agrees_vec(n, nu, last, ctx, q, m, envs),
          x => y => Formula.map_sig_not(last, m,
            Formula.zip_since_sig(last, lp, m,
              Formula.zip_sig_and(last, m,
                Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                Formula.map_sig_not(last, m, x)),
              Formula.zip_sig_and(last, m,
                Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AParentPresent{}),
                Formula.map_sig_not(last, m, y))))),
        zip_triggered_lower(n, nu, last, ctx, m, envs, sp, sq))
    case NInitially{p}:
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
          sp),
        Formula.map_initially_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_sig_or(last, m,
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AStartsThis{})),
                 x),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_initially_lower(n, nu, last, ctx, m, envs, sp))
    case NFinally{p}:
      +sp: SigVec(last, m) = norm_eval_sig_vec(n, nu, last, ctx, p, m, envs)
      Equal.trans(SigVec(last, m),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs)),
        Formula.zip_sig_or(last, m,
          Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
          sp),
        Formula.map_finally_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx), m, envs, sp),
        Equal.cong(SigVec(last, m), SigVec(last, m),
          x => Formula.zip_sig_or(last, m,
                 Formula.map_sig_not(last, m, Formula.map_atom_sig(n, nu, last, ctx, m, envs, Formula.AEndsThis{})),
                 x),
          Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(p), m, envs),
          sp, lower_norm_agrees_vec(n, nu, last, ctx, p, m, envs)),
        map_finally_lower(n, nu, last, ctx, m, envs, sp))
    case NQuant{q, dom, body}:
      +qenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, nu)) =
        Formula.flat_quant_envs(nu, m, envs)
      Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
        x => Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, x),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(body), Nat.mul(m, nu), qenvs),
        norm_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs),
        lower_norm_agrees_vec(n, nu, last, ctx, body, Nat.mul(m, nu), qenvs))
    case NQuantBarrier{pos, q, dom, raw_body}:
      match pos:
        case True{}:
          Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
            x => Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, x),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(raw_body), Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)),
            Formula.raw_eval_sig_vec(n, nu, last, ctx, raw_body, Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)),
            raw_lower_agrees_vec(n, nu, last, ctx, raw_body, Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)))
        case False{}:
          Equal.cong(SigVec(last, Nat.mul(m, nu)), SigVec(last, m),
            x => Formula.map_sig_not(last, m,
                   Formula.unflat_quant_sigs(n, nu, last, ctx, q, dom, m, envs, x)),
            Formula.core_eval_sig_vec(n, nu, last, ctx, naive_lower_without_norm(raw_body), Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)),
            Formula.raw_eval_sig_vec(n, nu, last, ctx, raw_body, Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)),
            raw_lower_agrees_vec(n, nu, last, ctx, raw_body, Nat.mul(m, nu),
              Formula.flat_quant_envs(nu, m, envs)))
    case NLetSet{dom, body}:
      +lenvs: FinLib.Vec(Environment.ListEnv<nu>, Nat.mul(m, 1n+last)) =
        Formula.flat_let_envs(n, nu, last, ctx, dom, m, envs)
      Equal.cong(SigVec(last, Nat.mul(m, 1n+last)), SigVec(last, m),
        x => Formula.unflat_let_sigs(last, m, x),
        Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(body), Nat.mul(m, 1n+last), lenvs),
        norm_eval_sig_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs),
        lower_norm_agrees_vec(n, nu, last, ctx, body, Nat.mul(m, 1n+last), lenvs))

def lower_norm_agrees(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +nf: NormFormula) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, lower_norm(nf)) ==
     norm_eval_sig(n, nu, last, ctx, env, nf) : Lifetime.Sig(last)}:
  Equal.cong(FinLib.Vec(Lifetime.Sig(last), 1n), Lifetime.Sig(last),
    v => Formula.vec1_head(Lifetime.Sig(last), v),
    Formula.core_eval_sig_vec(n, nu, last, ctx, lower_norm(nf), 1n, FinLib.Cell{env, FinLib.VNil{}}),
    norm_eval_sig_vec(n, nu, last, ctx, nf, 1n, FinLib.Cell{env, FinLib.VNil{}}),
    lower_norm_agrees_vec(n, nu, last, ctx, nf, 1n, FinLib.Cell{env, FinLib.VNil{}}))

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
def lower_agrees(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, lower(f)) ==
     Formula.eval_sig(n, nu, last, ctx, True{}, env, f) : Lifetime.Sig(last)}:
  Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, lower_norm(normalize(True{}, f))),
    norm_eval_sig(n, nu, last, ctx, env, normalize(True{}, f)),
    Formula.eval_sig(n, nu, last, ctx, True{}, env, f),
    lower_norm_agrees(n, nu, last, ctx, env, normalize(True{}, f)),
    normalize_agrees(n, nu, last, ctx, True{}, env, f))

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
def lower_not_agrees(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, lower(Formula.FNot{f})) ==
     Formula.eval_sig(n, nu, last, ctx, False{}, env, f) : Lifetime.Sig(last)}:
  Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, lower_norm(normalize(False{}, f))),
    norm_eval_sig(n, nu, last, ctx, env, normalize(False{}, f)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, f),
    lower_norm_agrees(n, nu, last, ctx, env, normalize(False{}, f)),
    normalize_agrees(n, nu, last, ctx, False{}, env, f))
