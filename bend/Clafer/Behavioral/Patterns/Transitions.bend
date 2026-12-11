import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../Observation/Partial.bend as Partial

# Resolved transitions, required sequences, declaration-attached presence,
# independent signed semantics, signed normalization/lowering agreement, and
# strict partial-domain retention
# (Juodisius et al. §6.1 pp. 2:31–32, pinned errata T2–T4).
# Canonical Lean reference: Clafer/Behavioral/Transitions.lean.

# ---------------------------------------------------------------------------
# 1. Pure-Data transition syntax and signed signal pairs (zero closures)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-transition-sugar~1]
type Arrow is Data:
  AImmediate{}
  AEventual{}

def arrow_eq(+a: Arrow, +b: Arrow) -> Bool:
  match a b:
    case AImmediate{} AImmediate{}: True{}
    case AEventual{} AEventual{}: True{}
    case _ _: False{}

# [impl->req~behavioral-transition-sugar~1]
type Chain is Data:
  CStop{+target: Formula.SourceFormula}
  CLink{
    +source: Formula.SourceFormula,
    +guard: Maybe<&2, Formula.SourceFormula>,
    +arrow: Arrow,
    +rest: Chain
  }

# Partial-formula transition chain for strict partial-domain agreement.
# [impl->req~behavioral-transition-sugar~1]
type PChain is Data:
  PCStop{+target: Partial.PFormula}
  PCLink{
    +source: Partial.PFormula,
    +guard: Maybe<&2, Partial.PFormula>,
    +arrow: Arrow,
    +rest: PChain
  }

# Data-first signed signal pair (pos for sign=True{}, neg for sign=False{}).
# Replaces Lean's `Bool -> Signal` closure in Transitions.advance / Chain.required.
# [impl->req~behavioral-transition-sugar~1]
type SignedSig<-last: Nat> is Data:
  SignedSig{+pos: Lifetime.Sig(last), +neg: Lifetime.Sig(last)}

def signed_get(-last: Nat, +sign: Bool, +ss: SignedSig<last>) -> Lifetime.Sig(last):
  match sign ss:
    case True{} SignedSig{p, _}: p
    case False{} SignedSig{_, q}: q

# ---------------------------------------------------------------------------
# 2. Transition expansion (first link conditional, later links conjunctive)
# ---------------------------------------------------------------------------

# Guarded or unguarded entry test; guards are entry tests, not persistence.
# [impl->req~behavioral-transition-sugar~1]
def precondition(+src: Formula.SourceFormula,
    +guard: Maybe<&2, Formula.SourceFormula>) -> Formula.SourceFormula:
  match guard:
    case None{}: src
    case Some{g}: Formula.FAnd{src, g}

# Immediate step uses lifetime X; eventual step requires (context && source) U next.
# Exact match to Clafer.Behavioral.Transitions.step.
# [impl->req~behavioral-transition-sugar~1]
def step_formula(+ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +arr: Arrow, +next_f: Formula.SourceFormula) -> Formula.SourceFormula:
  match arr:
    case AImmediate{}: Formula.FNext{next_f}
    case AEventual{}: Formula.FUntil{Formula.FAnd{ctx_f, src}, next_f}

# Required continuation sequence (every link is a conjunctive obligation).
# [impl->req~behavioral-transition-sugar~1]
def chain_sequence(+ctx_f: Formula.SourceFormula, +ch: Chain) -> Formula.SourceFormula:
  match ch:
    case CStop{target}: target
    case CLink{src, guard, arr, rest}:
      Formula.FAnd{
        precondition(src, guard),
        step_formula(ctx_f, src, arr, chain_sequence(ctx_f, rest))
      }

# Top-level chain expansion: first link conditional (FImplies), rest required (FAnd).
# [impl->req~behavioral-transition-sugar~1]
def chain_expand(+ctx_f: Formula.SourceFormula, +ch: Chain) -> Formula.SourceFormula:
  match ch:
    case CStop{target}: target
    case CLink{src, guard, arr, rest}:
      Formula.FImplies{
        precondition(src, guard),
        step_formula(ctx_f, src, arr, chain_sequence(ctx_f, rest))
      }

# Buggy nested-implication contrast (wrongly weakens subsequent links to FImplies;
# matches Clafer/Behavioral/TransitionExamples.lean::nested_implication_bug).
def chain_expand_nested_bug(+ctx_f: Formula.SourceFormula, +ch: Chain) ->
    Formula.SourceFormula:
  match ch:
    case CStop{target}: target
    case CLink{src, guard, arr, rest}:
      Formula.FImplies{
        precondition(src, guard),
        step_formula(ctx_f, src, arr, chain_expand_nested_bug(ctx_f, rest))
      }

# Resolved presence adapter for declaration-attached transitions (Transitions.presence).
# [impl->req~behavioral-transition-sugar~1]
def presence() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AIsLiveThis{}}

# Declaration arrow attached to the current live instance (Transitions.declaration).
# [impl->req~behavioral-transition-sugar~1]
def declaration(+guard: Maybe<&2, Formula.SourceFormula>,
    +arr: Arrow, +rest: Chain) -> Formula.SourceFormula:
  chain_expand(presence(), CLink{presence(), guard, arr, rest})

# Signed normalization and core lowering of an expanded transition chain.
# [impl->req~behavioral-transition-sugar~1]
def chain_normalize(+sign: Bool, +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    NormLower.NormFormula:
  NormLower.normalize(sign, chain_expand(ctx_f, ch))

# [impl->req~behavioral-transition-sugar~1]
def chain_lower(+sign: Bool, +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    Formula.CoreFormula:
  NormLower.lower_norm(chain_normalize(sign, ctx_f, ch))

# ---------------------------------------------------------------------------
# 3. Independent signed semantics directly on Lifetime.Sig(last)
# ---------------------------------------------------------------------------

# Independent signed entry test (matches Transitions.entry).
# [impl->req~behavioral-transition-sugar~1]
def entry_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +src: Formula.SourceFormula,
    +guard: Maybe<&2, Formula.SourceFormula>) -> Lifetime.Sig(last):
  match sign guard:
    case True{} None{}: Formula.eval_sig(n, nu, last, ctx, True{}, env, src)
    case False{} None{}: Formula.eval_sig(n, nu, last, ctx, False{}, env, src)
    case True{} Some{g}:
      Lifetime.sig_and(last,
        Formula.eval_sig(n, nu, last, ctx, True{}, env, src),
        Formula.eval_sig(n, nu, last, ctx, True{}, env, g))
    case False{} Some{g}:
      Lifetime.sig_or(last,
        Formula.eval_sig(n, nu, last, ctx, False{}, env, src),
        Formula.eval_sig(n, nu, last, ctx, False{}, env, g))

# Independent signed step advance over a Data-first SignedSig suffix
# (matches Transitions.advance; negative eventual uses the signed U dual W).
# [impl->req~behavioral-transition-sugar~1]
def advance_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +arr: Arrow, +tgt: SignedSig<last>) -> Lifetime.Sig(last):
  match sign arr:
    case True{} AImmediate{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
        signed_get(last, True{}, tgt))
    case False{} AImmediate{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
        signed_get(last, False{}, tgt))
    case True{} AEventual{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      Lifetime.life_until_sig(last, Trace.trace_loop(n, nu, last, tr),
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
        Lifetime.sig_and(last,
          Formula.eval_sig(n, nu, last, ctx, True{}, env, ctx_f),
          Formula.eval_sig(n, nu, last, ctx, True{}, env, src)),
        signed_get(last, True{}, tgt))
    case False{} AEventual{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +tn: Lifetime.Sig(last) = signed_get(last, False{}, tgt)
      Lifetime.life_weak_until_sig(last, Trace.trace_loop(n, nu, last, tr),
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
        tn,
        Lifetime.sig_and(last,
          Lifetime.sig_or(last,
            Formula.eval_sig(n, nu, last, ctx, False{}, env, ctx_f),
            Formula.eval_sig(n, nu, last, ctx, False{}, env, src)),
          tn))

# Independent signed step meaning for a target formula (matches Transitions.step).
# [impl->req~behavioral-transition-sugar~1]
def step_meaning_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +arr: Arrow, +next_f: Formula.SourceFormula) -> Lifetime.Sig(last):
  advance_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr,
    SignedSig{
      Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f),
      Formula.eval_sig(n, nu, last, ctx, False{}, env, next_f)
    })

# Independent signed required sequence pair (matches Transitions.Chain.required).
# [impl->req~behavioral-transition-sugar~1]
def chain_required_pair(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) -> SignedSig<last>:
  match ch:
    case CStop{target}:
      SignedSig{
        Formula.eval_sig(n, nu, last, ctx, True{}, env, target),
        Formula.eval_sig(n, nu, last, ctx, False{}, env, target)
      }
    case CLink{src, guard, arr, rest}:
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      SignedSig{
        Lifetime.sig_and(last,
          entry_sig(n, nu, last, ctx, True{}, env, src, guard),
          advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp)),
        Lifetime.sig_or(last,
          entry_sig(n, nu, last, ctx, False{}, env, src, guard),
          advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp))
      }

# [impl->req~behavioral-transition-sugar~1]
def chain_required_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) -> Lifetime.Sig(last):
  signed_get(last, sign, chain_required_pair(n, nu, last, ctx, env, ctx_f, ch))

# Independent signed chain meaning (matches Transitions.Chain.meaning).
# [impl->req~behavioral-transition-sugar~1]
def chain_meaning_sig(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) -> Lifetime.Sig(last):
  match sign ch:
    case True{} CStop{target}:
      Formula.eval_sig(n, nu, last, ctx, True{}, env, target)
    case False{} CStop{target}:
      Formula.eval_sig(n, nu, last, ctx, False{}, env, target)
    case True{} CLink{src, guard, arr, rest}:
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      Lifetime.sig_or(last,
        entry_sig(n, nu, last, ctx, False{}, env, src, guard),
        advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp))
    case False{} CLink{src, guard, arr, rest}:
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      Lifetime.sig_and(last,
        entry_sig(n, nu, last, ctx, True{}, env, src, guard),
        advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp))

# ---------------------------------------------------------------------------
# 4. Singleton-vector reduction helpers
# ---------------------------------------------------------------------------

def vec1_zip_or(+last: Nat, +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xs, ys)) ==
     Lifetime.sig_or(last, Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_zip_life_until(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.zip_life_until_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs, ys)) ==
     Lifetime.life_until_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_zip_life_weak_until(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: NormLower.SigVec(last, 1n), +ys: NormLower.SigVec(last, 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.zip_life_weak_until_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs, ys)) ==
     Lifetime.life_weak_until_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def signed_sig_congr(-last: Nat,
    +p1: Lifetime.Sig(last), +p2: Lifetime.Sig(last),
    +n1: Lifetime.Sig(last), +n2: Lifetime.Sig(last),
    ep: {p1 == p2 : Lifetime.Sig(last)}, en: {n1 == n2 : Lifetime.Sig(last)}) ->
    {SignedSig{p1, n1} == SignedSig{p2, n2} : SignedSig<last>}:
  %ep : {SignedSig{p1, n1} == SignedSig{_, n2} : SignedSig<last>}
  %en : {SignedSig{p1, n1} == SignedSig{p1, _} : SignedSig<last>}
  {==}

# ---------------------------------------------------------------------------
# 5. Law 5: transition_precondition_step_agrees
# ---------------------------------------------------------------------------

# [proof->req~behavioral-transition-sugar~1]
def precondition_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +src: Formula.SourceFormula,
    +guard: Maybe<&2, Formula.SourceFormula>) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, precondition(src, guard)) ==
     entry_sig(n, nu, last, ctx, sign, env, src, guard) : Lifetime.Sig(last)}:
  match sign guard:
    case True{} None{}: {==}
    case False{} None{}: {==}
    case True{} Some{g}:
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      Partial.vec1_zip_and(last,
        Formula.eval_sig_vec(n, nu, last, ctx, src, True{}, 1n, envs1),
        Formula.eval_sig_vec(n, nu, last, ctx, g, True{}, 1n, envs1))
    case False{} Some{g}:
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_or(last,
        Formula.eval_sig_vec(n, nu, last, ctx, src, False{}, 1n, envs1),
        Formula.eval_sig_vec(n, nu, last, ctx, g, False{}, 1n, envs1))

# [proof->req~behavioral-transition-sugar~1]
def step_formula_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +arr: Arrow, +next_f: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, step_formula(ctx_f, src, arr, next_f)) ==
     step_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr, next_f) :
     Lifetime.Sig(last)}:
  match sign arr:
    case True{} AImmediate{}:
      Partial.vec1_map_life_next(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, next_f, True{}, 1n, FinLib.Cell{env, FinLib.VNil{}}))
    case False{} AImmediate{}:
      Partial.vec1_map_life_next(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, next_f, False{}, 1n, FinLib.Cell{env, FinLib.VNil{}}))
    case True{} AEventual{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) =
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +h1: {Formula.eval_sig(n, nu, last, ctx, True{}, env,
              Formula.FUntil{Formula.FAnd{ctx_f, src}, next_f}) ==
            Lifetime.life_until_sig(last, lp, P,
              Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{ctx_f, src}),
              Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f)) : Lifetime.Sig(last)} =
        vec1_zip_life_until(n, nu, last, tr, env,
          Formula.eval_sig_vec(n, nu, last, ctx, Formula.FAnd{ctx_f, src}, True{}, 1n, envs1),
          Formula.eval_sig_vec(n, nu, last, ctx, next_f, True{}, 1n, envs1))
      +h2: {Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{ctx_f, src}) ==
            Lifetime.sig_and(last,
              Formula.eval_sig(n, nu, last, ctx, True{}, env, ctx_f),
              Formula.eval_sig(n, nu, last, ctx, True{}, env, src)) : Lifetime.Sig(last)} =
        Partial.vec1_zip_and(last,
          Formula.eval_sig_vec(n, nu, last, ctx, ctx_f, True{}, 1n, envs1),
          Formula.eval_sig_vec(n, nu, last, ctx, src, True{}, 1n, envs1))
      %Equal.sym(Lifetime.Sig(last),
         Formula.eval_sig(n, nu, last, ctx, True{}, env,
           Formula.FUntil{Formula.FAnd{ctx_f, src}, next_f}),
         Lifetime.life_until_sig(last, lp, P,
           Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{ctx_f, src}),
           Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f)), h1) :
        {_ == Lifetime.life_until_sig(last, lp, P,
                Lifetime.sig_and(last,
                  Formula.eval_sig(n, nu, last, ctx, True{}, env, ctx_f),
                  Formula.eval_sig(n, nu, last, ctx, True{}, env, src)),
                Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f)) : Lifetime.Sig(last)}
      %h2 : {Lifetime.life_until_sig(last, lp, P,
               Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{ctx_f, src}),
               Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f)) ==
             Lifetime.life_until_sig(last, lp, P, _,
               Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f)) : Lifetime.Sig(last)}
      {==}
    case False{} AEventual{}:
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) =
        Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +v_cs: NormLower.SigVec(last, 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, Formula.FAnd{ctx_f, src}, False{}, 1n, envs1)
      +v_nx: NormLower.SigVec(last, 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, next_f, False{}, 1n, envs1)
      +tn: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, next_f)
      +h1: {Formula.eval_sig(n, nu, last, ctx, False{}, env,
              Formula.FUntil{Formula.FAnd{ctx_f, src}, next_f}) ==
            Lifetime.life_weak_until_sig(last, lp, P, tn,
              Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, v_cs, v_nx))) :
            Lifetime.Sig(last)} =
        vec1_zip_life_weak_until(n, nu, last, tr, env, v_nx,
          Formula.zip_sig_and(last, 1n, v_cs, v_nx))
      +h2: {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, v_cs, v_nx)) ==
            Lifetime.sig_and(last,
              Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{ctx_f, src}), tn) :
            Lifetime.Sig(last)} =
        Partial.vec1_zip_and(last, v_cs, v_nx)
      +h3: {Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{ctx_f, src}) ==
            Lifetime.sig_or(last,
              Formula.eval_sig(n, nu, last, ctx, False{}, env, ctx_f),
              Formula.eval_sig(n, nu, last, ctx, False{}, env, src)) : Lifetime.Sig(last)} =
        vec1_zip_or(last,
          Formula.eval_sig_vec(n, nu, last, ctx, ctx_f, False{}, 1n, envs1),
          Formula.eval_sig_vec(n, nu, last, ctx, src, False{}, 1n, envs1))
      %Equal.sym(Lifetime.Sig(last),
         Formula.eval_sig(n, nu, last, ctx, False{}, env,
           Formula.FUntil{Formula.FAnd{ctx_f, src}, next_f}),
         Lifetime.life_weak_until_sig(last, lp, P, tn,
           Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, v_cs, v_nx))),
         h1) :
        {_ == Lifetime.life_weak_until_sig(last, lp, P, tn,
                Lifetime.sig_and(last,
                  Lifetime.sig_or(last,
                    Formula.eval_sig(n, nu, last, ctx, False{}, env, ctx_f),
                    Formula.eval_sig(n, nu, last, ctx, False{}, env, src)), tn)) :
         Lifetime.Sig(last)}
      %Equal.sym(Lifetime.Sig(last),
         Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, v_cs, v_nx)),
         Lifetime.sig_and(last,
           Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{ctx_f, src}), tn),
         h2) :
        {Lifetime.life_weak_until_sig(last, lp, P, tn, _) ==
         Lifetime.life_weak_until_sig(last, lp, P, tn,
           Lifetime.sig_and(last,
             Lifetime.sig_or(last,
               Formula.eval_sig(n, nu, last, ctx, False{}, env, ctx_f),
               Formula.eval_sig(n, nu, last, ctx, False{}, env, src)), tn)) :
         Lifetime.Sig(last)}
      %h3 : {Lifetime.life_weak_until_sig(last, lp, P, tn,
               Lifetime.sig_and(last,
                 Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{ctx_f, src}), tn)) ==
             Lifetime.life_weak_until_sig(last, lp, P, tn,
               Lifetime.sig_and(last, _, tn)) : Lifetime.Sig(last)}
      {==}

# Law 5: both precondition and step_formula agree with independent signed semantics.
# [proof->req~behavioral-transition-sugar~1]
def transition_precondition_step_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +guard: Maybe<&2, Formula.SourceFormula>,
    +arr: Arrow, +next_f: Formula.SourceFormula) ->
    Logic.And(
      {Formula.eval_sig(n, nu, last, ctx, sign, env, precondition(src, guard)) ==
       entry_sig(n, nu, last, ctx, sign, env, src, guard) : Lifetime.Sig(last)},
      {Formula.eval_sig(n, nu, last, ctx, sign, env, step_formula(ctx_f, src, arr, next_f)) ==
       step_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr, next_f) :
       Lifetime.Sig(last)}):
  (precondition_agrees(n, nu, last, ctx, sign, env, src, guard),
   step_formula_agrees(n, nu, last, ctx, sign, env, ctx_f, src, arr, next_f))

# ---------------------------------------------------------------------------
# 6. Law 6: transition_chain_sequence_agrees
# ---------------------------------------------------------------------------

def step_advance_of_pair(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +src: Formula.SourceFormula,
    +arr: Arrow, +next_f: Formula.SourceFormula, +rp: SignedSig<last>,
    +hp: {SignedSig{
            Formula.eval_sig(n, nu, last, ctx, True{}, env, next_f),
            Formula.eval_sig(n, nu, last, ctx, False{}, env, next_f)
          } == rp : SignedSig<last>}) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, step_formula(ctx_f, src, arr, next_f)) ==
     advance_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr, rp) : Lifetime.Sig(last)}:
  %hp : {Formula.eval_sig(n, nu, last, ctx, sign, env, step_formula(ctx_f, src, arr, next_f)) ==
         advance_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr, _) : Lifetime.Sig(last)}
  step_formula_agrees(n, nu, last, ctx, sign, env, ctx_f, src, arr, next_f)

def chain_sequence_pair_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    {SignedSig{
       Formula.eval_sig(n, nu, last, ctx, True{}, env, chain_sequence(ctx_f, ch)),
       Formula.eval_sig(n, nu, last, ctx, False{}, env, chain_sequence(ctx_f, ch))
     } == chain_required_pair(n, nu, last, ctx, env, ctx_f, ch) : SignedSig<last>}:
  match ch:
    case CStop{_}: {==}
    case CLink{src, guard, arr, rest}:
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +pre_f: Formula.SourceFormula = precondition(src, guard)
      +rest_f: Formula.SourceFormula = chain_sequence(ctx_f, rest)
      +st_f: Formula.SourceFormula = step_formula(ctx_f, src, arr, rest_f)
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      +ih: {SignedSig{
              Formula.eval_sig(n, nu, last, ctx, True{}, env, rest_f),
              Formula.eval_sig(n, nu, last, ctx, False{}, env, rest_f)
            } == rp : SignedSig<last>} =
        chain_sequence_pair_agrees(n, nu, last, ctx, env, ctx_f, rest)
      +hpos: {Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{pre_f, st_f}) ==
              Lifetime.sig_and(last,
                entry_sig(n, nu, last, ctx, True{}, env, src, guard),
                advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp)) :
              Lifetime.Sig(last)} =
        Equal.trans(Lifetime.Sig(last),
          Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{pre_f, st_f}),
          Lifetime.sig_and(last,
            Formula.eval_sig(n, nu, last, ctx, True{}, env, pre_f),
            Formula.eval_sig(n, nu, last, ctx, True{}, env, st_f)),
          Lifetime.sig_and(last,
            entry_sig(n, nu, last, ctx, True{}, env, src, guard),
            advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp)),
          Partial.vec1_zip_and(last,
            Formula.eval_sig_vec(n, nu, last, ctx, pre_f, True{}, 1n, envs1),
            Formula.eval_sig_vec(n, nu, last, ctx, st_f, True{}, 1n, envs1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            Formula.eval_sig(n, nu, last, ctx, True{}, env, pre_f),
            entry_sig(n, nu, last, ctx, True{}, env, src, guard),
            Formula.eval_sig(n, nu, last, ctx, True{}, env, st_f),
            advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp),
            precondition_agrees(n, nu, last, ctx, True{}, env, src, guard),
            step_advance_of_pair(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rest_f, rp, ih),
            a => b => Lifetime.sig_and(last, a, b)))
      +hneg: {Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{pre_f, st_f}) ==
              Lifetime.sig_or(last,
                entry_sig(n, nu, last, ctx, False{}, env, src, guard),
                advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp)) :
              Lifetime.Sig(last)} =
        Equal.trans(Lifetime.Sig(last),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{pre_f, st_f}),
          Lifetime.sig_or(last,
            Formula.eval_sig(n, nu, last, ctx, False{}, env, pre_f),
            Formula.eval_sig(n, nu, last, ctx, False{}, env, st_f)),
          Lifetime.sig_or(last,
            entry_sig(n, nu, last, ctx, False{}, env, src, guard),
            advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp)),
          vec1_zip_or(last,
            Formula.eval_sig_vec(n, nu, last, ctx, pre_f, False{}, 1n, envs1),
            Formula.eval_sig_vec(n, nu, last, ctx, st_f, False{}, 1n, envs1)),
          NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
            Formula.eval_sig(n, nu, last, ctx, False{}, env, pre_f),
            entry_sig(n, nu, last, ctx, False{}, env, src, guard),
            Formula.eval_sig(n, nu, last, ctx, False{}, env, st_f),
            advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp),
            precondition_agrees(n, nu, last, ctx, False{}, env, src, guard),
            step_advance_of_pair(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rest_f, rp, ih),
            a => b => Lifetime.sig_or(last, a, b)))
      signed_sig_congr(last,
        Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{pre_f, st_f}),
        Lifetime.sig_and(last,
          entry_sig(n, nu, last, ctx, True{}, env, src, guard),
          advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp)),
        Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{pre_f, st_f}),
        Lifetime.sig_or(last,
          entry_sig(n, nu, last, ctx, False{}, env, src, guard),
          advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp)),
        hpos, hneg)

# Law 6: chain_sequence agrees with independent chain_required_sig for all Chains and polarities.
# [proof->req~behavioral-transition-sugar~1]
def transition_chain_sequence_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, chain_sequence(ctx_f, ch)) ==
     chain_required_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)}:
  match sign:
    case True{}:
      Equal.cong(SignedSig<last>, Lifetime.Sig(last), ss => signed_get(last, True{}, ss),
        SignedSig{
          Formula.eval_sig(n, nu, last, ctx, True{}, env, chain_sequence(ctx_f, ch)),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, chain_sequence(ctx_f, ch))
        },
        chain_required_pair(n, nu, last, ctx, env, ctx_f, ch),
        chain_sequence_pair_agrees(n, nu, last, ctx, env, ctx_f, ch))
    case False{}:
      Equal.cong(SignedSig<last>, Lifetime.Sig(last), ss => signed_get(last, False{}, ss),
        SignedSig{
          Formula.eval_sig(n, nu, last, ctx, True{}, env, chain_sequence(ctx_f, ch)),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, chain_sequence(ctx_f, ch))
        },
        chain_required_pair(n, nu, last, ctx, env, ctx_f, ch),
        chain_sequence_pair_agrees(n, nu, last, ctx, env, ctx_f, ch))

# ---------------------------------------------------------------------------
# 7. Law 7: transition_chain_expand_agrees (source, normalized core, presence)
# ---------------------------------------------------------------------------

def chain_expand_eval_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, chain_expand(ctx_f, ch)) ==
     chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)}:
  match sign ch:
    case True{} CStop{_}: {==}
    case False{} CStop{_}: {==}
    case True{} CLink{src, guard, arr, rest}:
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +pre_f: Formula.SourceFormula = precondition(src, guard)
      +rest_f: Formula.SourceFormula = chain_sequence(ctx_f, rest)
      +st_f: Formula.SourceFormula = step_formula(ctx_f, src, arr, rest_f)
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      Equal.trans(Lifetime.Sig(last),
        Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FImplies{pre_f, st_f}),
        Lifetime.sig_or(last,
          Formula.eval_sig(n, nu, last, ctx, False{}, env, pre_f),
          Formula.eval_sig(n, nu, last, ctx, True{}, env, st_f)),
        Lifetime.sig_or(last,
          entry_sig(n, nu, last, ctx, False{}, env, src, guard),
          advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp)),
        vec1_zip_or(last,
          Formula.eval_sig_vec(n, nu, last, ctx, pre_f, False{}, 1n, envs1),
          Formula.eval_sig_vec(n, nu, last, ctx, st_f, True{}, 1n, envs1)),
        NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, pre_f),
          entry_sig(n, nu, last, ctx, False{}, env, src, guard),
          Formula.eval_sig(n, nu, last, ctx, True{}, env, st_f),
          advance_sig(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rp),
          precondition_agrees(n, nu, last, ctx, False{}, env, src, guard),
          step_advance_of_pair(n, nu, last, ctx, True{}, env, ctx_f, src, arr, rest_f, rp,
            chain_sequence_pair_agrees(n, nu, last, ctx, env, ctx_f, rest)),
          a => b => Lifetime.sig_or(last, a, b)))
    case False{} CLink{src, guard, arr, rest}:
      +envs1: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +pre_f: Formula.SourceFormula = precondition(src, guard)
      +rest_f: Formula.SourceFormula = chain_sequence(ctx_f, rest)
      +st_f: Formula.SourceFormula = step_formula(ctx_f, src, arr, rest_f)
      +rp: SignedSig<last> = chain_required_pair(n, nu, last, ctx, env, ctx_f, rest)
      Equal.trans(Lifetime.Sig(last),
        Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FImplies{pre_f, st_f}),
        Lifetime.sig_and(last,
          Formula.eval_sig(n, nu, last, ctx, True{}, env, pre_f),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, st_f)),
        Lifetime.sig_and(last,
          entry_sig(n, nu, last, ctx, True{}, env, src, guard),
          advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp)),
        Partial.vec1_zip_and(last,
          Formula.eval_sig_vec(n, nu, last, ctx, pre_f, True{}, 1n, envs1),
          Formula.eval_sig_vec(n, nu, last, ctx, st_f, False{}, 1n, envs1)),
        NormLower.bin_congr(Lifetime.Sig(last), Lifetime.Sig(last), Lifetime.Sig(last),
          Formula.eval_sig(n, nu, last, ctx, True{}, env, pre_f),
          entry_sig(n, nu, last, ctx, True{}, env, src, guard),
          Formula.eval_sig(n, nu, last, ctx, False{}, env, st_f),
          advance_sig(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rp),
          precondition_agrees(n, nu, last, ctx, True{}, env, src, guard),
          step_advance_of_pair(n, nu, last, ctx, False{}, env, ctx_f, src, arr, rest_f, rp,
            chain_sequence_pair_agrees(n, nu, last, ctx, env, ctx_f, rest)),
          a => b => Lifetime.sig_and(last, a, b)))

# Law 7: chain_expand and its signed NormLower lowering agree with chain_meaning_sig
# for all Chains and both polarities.
# [proof->req~behavioral-transition-sugar~1]
def transition_chain_expand_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    Logic.And(
      {Formula.eval_sig(n, nu, last, ctx, sign, env, chain_expand(ctx_f, ch)) ==
       chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)},
      {Formula.core_eval_sig(n, nu, last, ctx, env, chain_lower(sign, ctx_f, ch)) ==
       chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)}):
  +heval: {Formula.eval_sig(n, nu, last, ctx, sign, env, chain_expand(ctx_f, ch)) ==
           chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)} =
    chain_expand_eval_agrees(n, nu, last, ctx, sign, env, ctx_f, ch)
  +hlow: {Formula.core_eval_sig(n, nu, last, ctx, env, chain_lower(sign, ctx_f, ch)) ==
          chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.core_eval_sig(n, nu, last, ctx, env, chain_lower(sign, ctx_f, ch)),
      NormLower.norm_eval_sig(n, nu, last, ctx, env, chain_normalize(sign, ctx_f, ch)),
      chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch),
      NormLower.lower_norm_agrees(n, nu, last, ctx, env, chain_normalize(sign, ctx_f, ch)),
      Equal.trans(Lifetime.Sig(last),
        NormLower.norm_eval_sig(n, nu, last, ctx, env, chain_normalize(sign, ctx_f, ch)),
        Formula.eval_sig(n, nu, last, ctx, sign, env, chain_expand(ctx_f, ch)),
        chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch),
        NormLower.normalize_agrees(n, nu, last, ctx, sign, env, chain_expand(ctx_f, ch)), heval))
  (heval, hlow)

# Positive-polarity NormLower.lower specialization.
# [proof->req~behavioral-transition-sugar~1]
def transition_chain_lower_pos_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>,
    +ctx_f: Formula.SourceFormula, +ch: Chain) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(chain_expand(ctx_f, ch))) ==
     chain_meaning_sig(n, nu, last, ctx, True{}, env, ctx_f, ch) : Lifetime.Sig(last)}:
  Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(chain_expand(ctx_f, ch))),
    Formula.eval_sig(n, nu, last, ctx, True{}, env, chain_expand(ctx_f, ch)),
    chain_meaning_sig(n, nu, last, ctx, True{}, env, ctx_f, ch),
    NormLower.lower_agrees(n, nu, last, ctx, env, chain_expand(ctx_f, ch)),
    chain_expand_eval_agrees(n, nu, last, ctx, True{}, env, ctx_f, ch))

# Presence adapter agreement (matches Transitions.presence_agrees).
# [proof->req~behavioral-transition-sugar~1]
def presence_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, presence()) ==
     signed_get(last, sign,
       SignedSig{
         Formula.live_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
           Environment.list_env_this(nu, env)),
         Lifetime.sig_not(last,
           Formula.live_sig_of(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
             Environment.list_env_this(nu, env)))
       }) : Lifetime.Sig(last)}:
  match sign:
    case True{}: {==}
    case False{}: {==}

# ---------------------------------------------------------------------------
# 8. Strict partial-domain retention for transition chains (Transitions.partial_agrees)
# ---------------------------------------------------------------------------

def pprecondition(+src: Partial.PFormula,
    +guard: Maybe<&2, Partial.PFormula>) -> Partial.PFormula:
  match guard:
    case None{}: src
    case Some{g}: Partial.PAnd{src, g}

def pstep_formula(+ctx_p: Partial.PFormula, +src: Partial.PFormula,
    +arr: Arrow, +next_p: Partial.PFormula) -> Partial.PFormula:
  match arr:
    case AImmediate{}: Partial.PNext{next_p}
    case AEventual{}: Partial.PUntil{Partial.PAnd{ctx_p, src}, next_p}

def pchain_sequence(+ctx_p: Partial.PFormula, +pch: PChain) -> Partial.PFormula:
  match pch:
    case PCStop{target}: target
    case PCLink{src, guard, arr, rest}:
      Partial.PAnd{
        pprecondition(src, guard),
        pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest))
      }

# [impl->req~behavioral-transition-sugar~1]
def pchain_expand(+ctx_p: Partial.PFormula, +pch: PChain) -> Partial.PFormula:
  match pch:
    case PCStop{target}: target
    case PCLink{src, guard, arr, rest}:
      Partial.PImplies{
        pprecondition(src, guard),
        pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest))
      }

def maybe_pformula_to_source(+mg: Maybe<&2, Partial.PFormula>) ->
    Maybe<&2, Formula.SourceFormula>:
  match mg:
    case None{}: None{}
    case Some{g}: Some{Partial.to_source_formula(g)}

def pchain_to_chain(+pch: PChain) -> Chain:
  match pch:
    case PCStop{target}: CStop{Partial.to_source_formula(target)}
    case PCLink{src, guard, arr, rest}:
      CLink{Partial.to_source_formula(src), maybe_pformula_to_source(guard), arr,
        pchain_to_chain(rest)}

def pprecondition_to_source(+src: Partial.PFormula, +guard: Maybe<&2, Partial.PFormula>) ->
    {Partial.to_source_formula(pprecondition(src, guard)) ==
     precondition(Partial.to_source_formula(src), maybe_pformula_to_source(guard)) :
     Formula.SourceFormula}:
  match guard:
    case None{}: {==}
    case Some{_}: {==}

def pstep_to_source(+ctx_p: Partial.PFormula, +src: Partial.PFormula,
    +arr: Arrow, +next_p: Partial.PFormula) ->
    {Partial.to_source_formula(pstep_formula(ctx_p, src, arr, next_p)) ==
     step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr,
       Partial.to_source_formula(next_p)) : Formula.SourceFormula}:
  match arr:
    case AImmediate{}: {==}
    case AEventual{}: {==}

def pchain_sequence_to_source(+ctx_p: Partial.PFormula, +pch: PChain) ->
    {Partial.to_source_formula(pchain_sequence(ctx_p, pch)) ==
     chain_sequence(Partial.to_source_formula(ctx_p), pchain_to_chain(pch)) :
     Formula.SourceFormula}:
  match pch:
    case PCStop{_}: {==}
    case PCLink{src, guard, arr, rest}:
      %pprecondition_to_source(src, guard) :
        {Formula.FAnd{Partial.to_source_formula(pprecondition(src, guard)),
           Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))} ==
         Formula.FAnd{_,
           step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr,
             chain_sequence(Partial.to_source_formula(ctx_p), pchain_to_chain(rest)))} :
         Formula.SourceFormula}
      %pchain_sequence_to_source(ctx_p, rest) :
        {Formula.FAnd{Partial.to_source_formula(pprecondition(src, guard)),
           Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))} ==
         Formula.FAnd{Partial.to_source_formula(pprecondition(src, guard)),
           step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr, _)} :
         Formula.SourceFormula}
      Equal.cong(Formula.SourceFormula, Formula.SourceFormula,
        s => Formula.FAnd{Partial.to_source_formula(pprecondition(src, guard)), s},
        Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest))),
        step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr,
          Partial.to_source_formula(pchain_sequence(ctx_p, rest))),
        pstep_to_source(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))

def pchain_expand_to_source(+ctx_p: Partial.PFormula, +pch: PChain) ->
    {Partial.to_source_formula(pchain_expand(ctx_p, pch)) ==
     chain_expand(Partial.to_source_formula(ctx_p), pchain_to_chain(pch)) :
     Formula.SourceFormula}:
  match pch:
    case PCStop{_}: {==}
    case PCLink{src, guard, arr, rest}:
      %pprecondition_to_source(src, guard) :
        {Formula.FImplies{Partial.to_source_formula(pprecondition(src, guard)),
           Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))} ==
         Formula.FImplies{_,
           step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr,
             chain_sequence(Partial.to_source_formula(ctx_p), pchain_to_chain(rest)))} :
         Formula.SourceFormula}
      %pchain_sequence_to_source(ctx_p, rest) :
        {Formula.FImplies{Partial.to_source_formula(pprecondition(src, guard)),
           Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))} ==
         Formula.FImplies{Partial.to_source_formula(pprecondition(src, guard)),
           step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr, _)} :
         Formula.SourceFormula}
      Equal.cong(Formula.SourceFormula, Formula.SourceFormula,
        s => Formula.FImplies{Partial.to_source_formula(pprecondition(src, guard)), s},
        Partial.to_source_formula(pstep_formula(ctx_p, src, arr, pchain_sequence(ctx_p, rest))),
        step_formula(Partial.to_source_formula(ctx_p), Partial.to_source_formula(src), arr,
          Partial.to_source_formula(pchain_sequence(ctx_p, rest))),
        pstep_to_source(ctx_p, src, arr, pchain_sequence(ctx_p, rest)))

# Strict partial-domain agreement (matches Clafer.Behavioral.Transitions.Chain.partial_agrees).
# [proof->req~behavioral-transition-sugar~1]
def pchain_partial_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>,
    +ctx_p: Partial.PFormula, +pch: PChain) ->
    {Partial.satisfies_partial_sig(n, nu, last, pctx, sign, env, pchain_expand(ctx_p, pch)) ==
     Lifetime.sig_and(last,
       Partial.defined_sig(n, nu, last, pctx, env, pchain_expand(ctx_p, pch)),
       chain_meaning_sig(n, nu, last, Partial.complete_ctx(n, nu, last, pctx, False{}),
         sign, env, Partial.to_source_formula(ctx_p), pchain_to_chain(pch))) :
     Lifetime.Sig(last)}:
  +cctx: Formula.ObsCtx<n, nu, last> = Partial.complete_ctx(n, nu, last, pctx, False{})
  +pf: Partial.PFormula = pchain_expand(ctx_p, pch)
  %Equal.sym(Formula.SourceFormula, Partial.to_source_formula(pf),
     chain_expand(Partial.to_source_formula(ctx_p), pchain_to_chain(pch)),
     pchain_expand_to_source(ctx_p, pch)) :
    {Lifetime.sig_and(last, Partial.defined_sig(n, nu, last, pctx, env, pf),
       Formula.eval_sig(n, nu, last, cctx, sign, env, _)) ==
     Lifetime.sig_and(last, Partial.defined_sig(n, nu, last, pctx, env, pf),
       chain_meaning_sig(n, nu, last, cctx, sign, env,
         Partial.to_source_formula(ctx_p), pchain_to_chain(pch))) : Lifetime.Sig(last)}
  Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
    v => Lifetime.sig_and(last, Partial.defined_sig(n, nu, last, pctx, env, pf), v),
    Formula.eval_sig(n, nu, last, cctx, sign, env,
      chain_expand(Partial.to_source_formula(ctx_p), pchain_to_chain(pch))),
    chain_meaning_sig(n, nu, last, cctx, sign, env,
      Partial.to_source_formula(ctx_p), pchain_to_chain(pch)),
    chain_expand_eval_agrees(n, nu, last, cctx, sign, env,
      Partial.to_source_formula(ctx_p), pchain_to_chain(pch)))
