import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower

# Six scoped behavioral temporal patterns across five scopes (30-cell source contract).
# Canonical Lean references:
#   Clafer/Behavioral/Patterns.lean (behavioral paper §§4.2/6.1, T2/T9, D2 corrections)
#   Clafer/Behavioral/PatternExamples.lean (pinned historical pre-D2 formulas & regressions)
#
# All types and combinators are 100% Data-first (zero closures).
# Signed interval meaning operates directly on pure-Data `Judgment(last)` pairs
# independently of `pattern_expand`, normalization, and core lowering.

# ---------------------------------------------------------------------------
# Pure-Data ASTs: Scope, PatKind, and signed Judgment(last)
# ---------------------------------------------------------------------------

# Five temporal scopes matching Clafer/Behavioral/Patterns.lean::Scope.
# [impl->req~behavioral-patterns~1]
type Scope is Data:
  SSuffix{}
  SBefore{+r: Formula.SourceFormula}
  SAfter{+q: Formula.SourceFormula}
  SBetween{+q: Formula.SourceFormula, +r: Formula.SourceFormula}
  SAfterUntil{+q: Formula.SourceFormula, +r: Formula.SourceFormula}

# Six temporal pattern kinds matching Clafer/Behavioral/Patterns.lean::Pattern.
# In PPrecede{s, p}, `s` precedes `p`; in PFollow{s, p}, response `s` follows trigger `p`.
# [impl->req~behavioral-patterns~1]
type PatKind is Data:
  PNever{+p: Formula.SourceFormula}
  PSometime{+p: Formula.SourceFormula}
  PLOnce{+p: Formula.SourceFormula}
  PAlways{+p: Formula.SourceFormula}
  PPrecede{+s: Formula.SourceFormula, +p: Formula.SourceFormula}
  PFollow{+s: Formula.SourceFormula, +p: Formula.SourceFormula}

# Pure-Data signed signal pair: (positive signal, negative signal).
# No classical-complement assumption between components is imposed.
# [impl->req~behavioral-patterns~1]
def Judgment(last: Nat) -> Data:
  Logic.And(Lifetime.Sig(last), Lifetime.Sig(last))

# ---------------------------------------------------------------------------
# Independent signed signal algebra over Judgment(last)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-patterns~1]
def j_pair(-last: Nat, +pos: Lifetime.Sig(last), +neg: Lifetime.Sig(last)) -> Judgment(last):
  (pos, neg)

# [impl->req~behavioral-patterns~1]
def j_pos(-last: Nat, +j: Judgment(last)) -> Lifetime.Sig(last):
  match j:
    case (p, _): p

# [impl->req~behavioral-patterns~1]
def j_false(-last: Nat, +j: Judgment(last)) -> Lifetime.Sig(last):
  match j:
    case (_, n): n

# [impl->req~behavioral-patterns~1]
def j_select(-last: Nat, +sign: Bool, +j: Judgment(last)) -> Lifetime.Sig(last):
  match sign:
    case True{}: j_pos(last, j)
    case False{}: j_false(last, j)

# Lift a classical finite-lasso signal to a signed judgment (s, !s).
# [impl->req~behavioral-patterns~1]
def j_of_sig(+last: Nat, +s: Lifetime.Sig(last)) -> Judgment(last):
  (s, Lifetime.sig_not(last, s))

# Evaluate both source polarities of an arbitrary SourceFormula into Judgment(last).
# [impl->req~behavioral-patterns~1]
def j_eval(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula) -> Judgment(last):
  (Formula.eval_sig(n, nu, last, ctx, True{}, env, f),
   Formula.eval_sig(n, nu, last, ctx, False{}, env, f))

# [impl->req~behavioral-patterns~1]
def j_neg(-last: Nat, +a: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na): (na, pa)

# [impl->req~behavioral-patterns~1]
def j_both(+last: Nat, +a: Judgment(last), +b: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      match b:
        case (pb, nb):
          (Lifetime.sig_and(last, pa, pb), Lifetime.sig_or(last, na, nb))

# [impl->req~behavioral-patterns~1]
def j_either(+last: Nat, +a: Judgment(last), +b: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      match b:
        case (pb, nb):
          (Lifetime.sig_or(last, pa, pb), Lifetime.sig_and(last, na, nb))

# [impl->req~behavioral-patterns~1]
def j_implies(+last: Nat, +a: Judgment(last), +b: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      match b:
        case (pb, nb):
          (Lifetime.sig_or(last, na, pb), Lifetime.sig_and(last, pa, nb))

# [impl->req~behavioral-patterns~1]
def j_all(+last: Nat, +loop: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +a: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      (Lifetime.life_always_sig(last, loop, P, pa),
       Lifetime.life_eventually_sig(last, loop, P, na))

# [impl->req~behavioral-patterns~1]
def j_eventual(+last: Nat, +loop: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +a: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      (Lifetime.life_eventually_sig(last, loop, P, pa),
       Lifetime.life_always_sig(last, loop, P, na))

# [impl->req~behavioral-patterns~1]
def j_strong(+last: Nat, +loop: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +a: Judgment(last), +b: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      match b:
        case (pb, nb):
          (Lifetime.life_until_sig(last, loop, P, pa, pb),
           Lifetime.life_weak_until_sig(last, loop, P, nb, Lifetime.sig_and(last, na, nb)))

# [impl->req~behavioral-patterns~1]
def j_weak(+last: Nat, +loop: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +a: Judgment(last), +b: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      match b:
        case (pb, nb):
          (Lifetime.life_weak_until_sig(last, loop, P, pa, pb),
           Lifetime.life_until_sig(last, loop, P, nb, Lifetime.sig_and(last, na, nb)))

# [impl->req~behavioral-patterns~1]
def j_next(+last: Nat, +loop: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +a: Judgment(last)) -> Judgment(last):
  match a:
    case (pa, na):
      (Lifetime.life_next_sig(last, loop, P, pa),
       Lifetime.life_next_sig(last, loop, P, na))

# ---------------------------------------------------------------------------
# Context projection helpers
# ---------------------------------------------------------------------------

def ctx_loop(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>) ->
    FinLib.At(1n+last):
  Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx))

def ctx_parent(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>) -> Lifetime.Sig(last):
  Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
    Environment.list_env_this(nu, env))

# ---------------------------------------------------------------------------
# 1. Independent 30-cell signed interval meaning (Clafer/Behavioral/Patterns.lean::meaning)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-patterns~1]
def pattern_meaning_j_with(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +pat: PatKind, +sc: Scope) -> Judgment(last):
  match pat sc:
    case PNever{p} SSuffix{}:
      j_all(last, lp, P, j_neg(last, j_eval(n, nu, last, ctx, env, p)))
    case PNever{p} SBefore{r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_implies(last,
        j_eventual(last, lp, P, jr),
        j_strong(last, lp, P, j_neg(last, j_eval(n, nu, last, ctx, env, p)), jr))
    case PNever{p} SAfter{q}:
      j_all(last, lp, P,
        j_implies(last,
          j_eval(n, nu, last, ctx, env, q),
          j_all(last, lp, P, j_neg(last, j_eval(n, nu, last, ctx, env, p)))))
    case PNever{p} SBetween{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last,
            j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
            j_eventual(last, lp, P, jr)),
          j_strong(last, lp, P, j_neg(last, j_eval(n, nu, last, ctx, env, p)), jr)))
    case PNever{p} SAfterUntil{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
          j_weak(last, lp, P, j_neg(last, j_eval(n, nu, last, ctx, env, p)), jr)))

    case PSometime{p} SSuffix{}:
      j_eventual(last, lp, P, j_eval(n, nu, last, ctx, env, p))
    case PSometime{p} SBefore{r}:
      +nr: Judgment(last) = j_neg(last, j_eval(n, nu, last, ctx, env, r))
      j_weak(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, p), nr))
    case PSometime{p} SAfter{q}:
      +jq: Judgment(last) = j_eval(n, nu, last, ctx, env, q)
      j_either(last,
        j_all(last, lp, P, j_neg(last, jq)),
        j_eventual(last, lp, P,
          j_both(last, jq, j_eventual(last, lp, P, j_eval(n, nu, last, ctx, env, p)))))
    case PSometime{p} SBetween{q, r}:
      +nr: Judgment(last) = j_neg(last, j_eval(n, nu, last, ctx, env, r))
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), nr),
          j_weak(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, p), nr))))
    case PSometime{p} SAfterUntil{q, r}:
      +nr: Judgment(last) = j_neg(last, j_eval(n, nu, last, ctx, env, r))
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), nr),
          j_strong(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, p), nr))))

    case PLOnce{p} SSuffix{}:
      +jp: Judgment(last) = j_eval(n, nu, last, ctx, env, p)
      +np: Judgment(last) = j_neg(last, jp)
      j_weak(last, lp, P, np, j_weak(last, lp, P, jp, j_all(last, lp, P, np)))
    case PLOnce{p} SBefore{r}:
      +jp: Judgment(last) = j_eval(n, nu, last, ctx, env, p)
      +np: Judgment(last) = j_neg(last, jp)
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_implies(last,
        j_eventual(last, lp, P, jr),
        j_strong(last, lp, P, j_both(last, np, nr),
          j_either(last, jr,
            j_strong(last, lp, P, j_both(last, jp, nr),
              j_either(last, jr, j_strong(last, lp, P, np, jr))))))
    case PLOnce{p} SAfter{q}:
      +jp: Judgment(last) = j_eval(n, nu, last, ctx, env, p)
      +np: Judgment(last) = j_neg(last, jp)
      +jq: Judgment(last) = j_eval(n, nu, last, ctx, env, q)
      j_implies(last,
        j_eventual(last, lp, P, jq),
        j_strong(last, lp, P, j_neg(last, jq),
          j_both(last, jq,
            j_weak(last, lp, P, np, j_weak(last, lp, P, jp, j_all(last, lp, P, np))))))
    case PLOnce{p} SBetween{q, r}:
      +jp: Judgment(last) = j_eval(n, nu, last, ctx, env, p)
      +np: Judgment(last) = j_neg(last, jp)
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), j_eventual(last, lp, P, jr)),
          j_strong(last, lp, P, j_both(last, np, nr),
            j_either(last, jr,
              j_strong(last, lp, P, j_both(last, jp, nr),
                j_either(last, jr, j_strong(last, lp, P, np, jr)))))))
    case PLOnce{p} SAfterUntil{q, r}:
      +jp: Judgment(last) = j_eval(n, nu, last, ctx, env, p)
      +np: Judgment(last) = j_neg(last, jp)
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_all(last, lp, P,
        j_implies(last,
          j_eval(n, nu, last, ctx, env, q),
          j_strong(last, lp, P, j_both(last, np, nr),
            j_either(last, jr,
              j_strong(last, lp, P, j_both(last, jp, nr),
                j_either(last,
                  j_either(last, jr, j_weak(last, lp, P, np, jr)),
                  j_all(last, lp, P, jp)))))))

    case PAlways{p} SSuffix{}:
      j_all(last, lp, P, j_eval(n, nu, last, ctx, env, p))
    case PAlways{p} SBefore{r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_implies(last,
        j_eventual(last, lp, P, jr),
        j_strong(last, lp, P, j_eval(n, nu, last, ctx, env, p), jr))
    case PAlways{p} SAfter{q}:
      j_all(last, lp, P,
        j_implies(last,
          j_eval(n, nu, last, ctx, env, q),
          j_all(last, lp, P, j_eval(n, nu, last, ctx, env, p))))
    case PAlways{p} SBetween{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last,
            j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
            j_eventual(last, lp, P, jr)),
          j_strong(last, lp, P, j_eval(n, nu, last, ctx, env, p), jr)))
    case PAlways{p} SAfterUntil{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
          j_weak(last, lp, P, j_eval(n, nu, last, ctx, env, p), jr)))

    case PPrecede{s, p} SSuffix{}:
      j_weak(last, lp, P,
        j_neg(last, j_eval(n, nu, last, ctx, env, p)),
        j_eval(n, nu, last, ctx, env, s))
    case PPrecede{s, p} SBefore{r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_implies(last,
        j_eventual(last, lp, P, jr),
        j_strong(last, lp, P,
          j_neg(last, j_eval(n, nu, last, ctx, env, p)),
          j_either(last, j_eval(n, nu, last, ctx, env, s), jr)))
    case PPrecede{s, p} SAfter{q}:
      +jq: Judgment(last) = j_eval(n, nu, last, ctx, env, q)
      j_implies(last,
        j_eventual(last, lp, P, jq),
        j_strong(last, lp, P,
          j_neg(last, jq),
          j_both(last, jq,
            j_weak(last, lp, P,
              j_neg(last, j_eval(n, nu, last, ctx, env, p)),
              j_eval(n, nu, last, ctx, env, s)))))
    case PPrecede{s, p} SBetween{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last,
            j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
            j_eventual(last, lp, P, jr)),
          j_strong(last, lp, P,
            j_neg(last, j_eval(n, nu, last, ctx, env, p)),
            j_either(last, j_eval(n, nu, last, ctx, env, s), jr))))
    case PPrecede{s, p} SAfterUntil{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), j_neg(last, jr)),
          j_weak(last, lp, P,
            j_neg(last, j_eval(n, nu, last, ctx, env, p)),
            j_either(last, j_eval(n, nu, last, ctx, env, s), jr))))

    case PFollow{s, p} SSuffix{}:
      j_all(last, lp, P,
        j_implies(last,
          j_eval(n, nu, last, ctx, env, p),
          j_eventual(last, lp, P, j_eval(n, nu, last, ctx, env, s))))
    case PFollow{s, p} SBefore{r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_implies(last,
        j_eventual(last, lp, P, jr),
        j_strong(last, lp, P,
          j_implies(last,
            j_eval(n, nu, last, ctx, env, p),
            j_strong(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, s), nr))),
          jr))
    case PFollow{s, p} SAfter{q}:
      j_all(last, lp, P,
        j_implies(last,
          j_eval(n, nu, last, ctx, env, q),
          j_all(last, lp, P,
            j_implies(last,
              j_eval(n, nu, last, ctx, env, p),
              j_eventual(last, lp, P, j_eval(n, nu, last, ctx, env, s))))))
    case PFollow{s, p} SBetween{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last,
            j_both(last, j_eval(n, nu, last, ctx, env, q), nr),
            j_eventual(last, lp, P, jr)),
          j_strong(last, lp, P,
            j_implies(last,
              j_eval(n, nu, last, ctx, env, p),
              j_strong(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, s), nr))),
            jr)))
    case PFollow{s, p} SAfterUntil{q, r}:
      +jr: Judgment(last) = j_eval(n, nu, last, ctx, env, r)
      +nr: Judgment(last) = j_neg(last, jr)
      j_all(last, lp, P,
        j_implies(last,
          j_both(last, j_eval(n, nu, last, ctx, env, q), nr),
          j_weak(last, lp, P,
            j_implies(last,
              j_eval(n, nu, last, ctx, env, p),
              j_strong(last, lp, P, nr, j_both(last, j_eval(n, nu, last, ctx, env, s), nr))),
            jr)))

# [impl->req~behavioral-patterns~1]
def pattern_meaning_j(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +pat: PatKind, +sc: Scope) -> Judgment(last):
  pattern_meaning_j_with(n, nu, last, ctx, env,
    ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env), pat, sc)

# [impl->req~behavioral-patterns~1]
def pattern_meaning_sig(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +pat: PatKind, +sc: Scope) -> Lifetime.Sig(last):
  j_select(last, sign, pattern_meaning_j(n, nu, last, ctx, env, pat, sc))

# ---------------------------------------------------------------------------
# 2. Resolved 30-cell source expansion (Clafer/Behavioral/Patterns.lean::expand)
#    plus pinned historical pre-D2 expansion (PatternExamples.lean)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-patterns~1]
def pattern_expand(+pat: PatKind, +sc: Scope) -> Formula.SourceFormula:
  match pat sc:
    case PNever{p} SSuffix{}:
      Formula.FAlways{Formula.FNot{p}}
    case PNever{p} SBefore{r}:
      Formula.FImplies{Formula.FEventually{r}, Formula.FUntil{Formula.FNot{p}, r}}
    case PNever{p} SAfter{q}:
      Formula.FAlways{Formula.FImplies{q, Formula.FAlways{Formula.FNot{p}}}}
    case PNever{p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{Formula.FAnd{q, Formula.FNot{r}}, Formula.FEventually{r}},
          Formula.FUntil{Formula.FNot{p}, r}}}
    case PNever{p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FWeakUntil{Formula.FNot{p}, r}}}

    case PSometime{p} SSuffix{}:
      Formula.FEventually{p}
    case PSometime{p} SBefore{r}:
      Formula.FWeakUntil{Formula.FNot{r}, Formula.FAnd{p, Formula.FNot{r}}}
    case PSometime{p} SAfter{q}:
      Formula.FOr{
        Formula.FAlways{Formula.FNot{q}},
        Formula.FEventually{Formula.FAnd{q, Formula.FEventually{p}}}}
    case PSometime{p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FWeakUntil{Formula.FNot{r}, Formula.FAnd{p, Formula.FNot{r}}}}}
    case PSometime{p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FUntil{Formula.FNot{r}, Formula.FAnd{p, Formula.FNot{r}}}}}

    case PLOnce{p} SSuffix{}:
      Formula.FWeakUntil{
        Formula.FNot{p},
        Formula.FWeakUntil{p, Formula.FAlways{Formula.FNot{p}}}}
    case PLOnce{p} SBefore{r}:
      Formula.FImplies{
        Formula.FEventually{r},
        Formula.FUntil{
          Formula.FAnd{Formula.FNot{p}, Formula.FNot{r}},
          Formula.FOr{r,
            Formula.FUntil{
              Formula.FAnd{p, Formula.FNot{r}},
              Formula.FOr{r, Formula.FUntil{Formula.FNot{p}, r}}}}}}
    case PLOnce{p} SAfter{q}:
      Formula.FImplies{
        Formula.FEventually{q},
        Formula.FUntil{
          Formula.FNot{q},
          Formula.FAnd{q,
            Formula.FWeakUntil{
              Formula.FNot{p},
              Formula.FWeakUntil{p, Formula.FAlways{Formula.FNot{p}}}}}}}
    case PLOnce{p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FEventually{r}},
          Formula.FUntil{
            Formula.FAnd{Formula.FNot{p}, Formula.FNot{r}},
            Formula.FOr{r,
              Formula.FUntil{
                Formula.FAnd{p, Formula.FNot{r}},
                Formula.FOr{r, Formula.FUntil{Formula.FNot{p}, r}}}}}}}
    case PLOnce{p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          q,
          Formula.FUntil{
            Formula.FAnd{Formula.FNot{p}, Formula.FNot{r}},
            Formula.FOr{r,
              Formula.FUntil{
                Formula.FAnd{p, Formula.FNot{r}},
                Formula.FOr{
                  Formula.FOr{r, Formula.FWeakUntil{Formula.FNot{p}, r}},
                  Formula.FAlways{p}}}}}}}

    case PAlways{p} SSuffix{}:
      Formula.FAlways{p}
    case PAlways{p} SBefore{r}:
      Formula.FImplies{Formula.FEventually{r}, Formula.FUntil{p, r}}
    case PAlways{p} SAfter{q}:
      Formula.FAlways{Formula.FImplies{q, Formula.FAlways{p}}}
    case PAlways{p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{Formula.FAnd{q, Formula.FNot{r}}, Formula.FEventually{r}},
          Formula.FUntil{p, r}}}
    case PAlways{p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FWeakUntil{p, r}}}

    case PPrecede{s, p} SSuffix{}:
      Formula.FWeakUntil{Formula.FNot{p}, s}
    case PPrecede{s, p} SBefore{r}:
      Formula.FImplies{
        Formula.FEventually{r},
        Formula.FUntil{Formula.FNot{p}, Formula.FOr{s, r}}}
    case PPrecede{s, p} SAfter{q}:
      Formula.FImplies{
        Formula.FEventually{q},
        Formula.FUntil{
          Formula.FNot{q},
          Formula.FAnd{q, Formula.FWeakUntil{Formula.FNot{p}, s}}}}
    case PPrecede{s, p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{Formula.FAnd{q, Formula.FNot{r}}, Formula.FEventually{r}},
          Formula.FUntil{Formula.FNot{p}, Formula.FOr{s, r}}}}
    case PPrecede{s, p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FWeakUntil{Formula.FNot{p}, Formula.FOr{s, r}}}}

    case PFollow{s, p} SSuffix{}:
      Formula.FAlways{Formula.FImplies{p, Formula.FEventually{s}}}
    case PFollow{s, p} SBefore{r}:
      Formula.FImplies{
        Formula.FEventually{r},
        Formula.FUntil{
          Formula.FImplies{p,
            Formula.FUntil{Formula.FNot{r}, Formula.FAnd{s, Formula.FNot{r}}}},
          r}}
    case PFollow{s, p} SAfter{q}:
      Formula.FAlways{
        Formula.FImplies{q,
          Formula.FAlways{Formula.FImplies{p, Formula.FEventually{s}}}}}
    case PFollow{s, p} SBetween{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{Formula.FAnd{q, Formula.FNot{r}}, Formula.FEventually{r}},
          Formula.FUntil{
            Formula.FImplies{p,
              Formula.FUntil{Formula.FNot{r}, Formula.FAnd{s, Formula.FNot{r}}}},
            r}}}
    case PFollow{s, p} SAfterUntil{q, r}:
      Formula.FAlways{
        Formula.FImplies{
          Formula.FAnd{q, Formula.FNot{r}},
          Formula.FWeakUntil{
            Formula.FImplies{p,
              Formula.FUntil{Formula.FNot{r}, Formula.FAnd{s, Formula.FNot{r}}}},
            r}}}

# Pinned historical pre-D2 expansion matching PatternExamples.{pinnedBetween, pinnedAfterPrecedence}.
# Identical to `pattern_expand` on all other 28 cells; used by Candidate.bend mutation gate.
# [impl->req~behavioral-patterns~1]
def pinned_pre_d2_expand(+pat: PatKind, +sc: Scope) -> Formula.SourceFormula:
  match pat:
    case PFollow{s, p}:
      match sc:
        case SBetween{q, r}:
          Formula.FAlways{
            Formula.FImplies{
              Formula.FAnd{Formula.FAnd{q, Formula.FNot{r}}, Formula.FEventually{r}},
              Formula.FImplies{p,
                Formula.FUntil{
                  Formula.FUntil{Formula.FNot{r}, Formula.FAnd{s, Formula.FNot{r}}},
                  r}}}}
        case SSuffix{}: pattern_expand(PFollow{s, p}, SSuffix{})
        case SBefore{r}: pattern_expand(PFollow{s, p}, SBefore{r})
        case SAfter{q}: pattern_expand(PFollow{s, p}, SAfter{q})
        case SAfterUntil{q, r}: pattern_expand(PFollow{s, p}, SAfterUntil{q, r})
    case PPrecede{s, p}:
      match sc:
        case SAfter{q}:
          Formula.FOr{
            Formula.FAlways{Formula.FNot{q}},
            Formula.FEventually{Formula.FAnd{q, Formula.FWeakUntil{Formula.FNot{p}, s}}}}
        case SSuffix{}: pattern_expand(PPrecede{s, p}, SSuffix{})
        case SBefore{r}: pattern_expand(PPrecede{s, p}, SBefore{r})
        case SBetween{q, r}: pattern_expand(PPrecede{s, p}, SBetween{q, r})
        case SAfterUntil{q, r}: pattern_expand(PPrecede{s, p}, SAfterUntil{q, r})
    case PNever{p}: pattern_expand(PNever{p}, sc)
    case PSometime{p}: pattern_expand(PSometime{p}, sc)
    case PLOnce{p}: pattern_expand(PLOnce{p}, sc)
    case PAlways{p}: pattern_expand(PAlways{p}, sc)

# ---------------------------------------------------------------------------
# 3. Single-environment eval_sig combinator lemmas and Judgment homomorphisms
# ---------------------------------------------------------------------------

def vec1_zip_and(+last: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n),
    +ys: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, xs, ys)) ==
     Lifetime.sig_and(last,
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_zip_or(+last: Nat,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n),
    +ys: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_or(last, 1n, xs, ys)) ==
     Lifetime.sig_or(last,
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def vec1_map_life_next(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_life_next_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     Lifetime.life_next_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_map_life_always(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_life_always_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     Lifetime.life_always_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_map_life_eventually(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.map_life_eventually_sig(n, nu, last, tr, 1n, FinLib.Cell{env, FinLib.VNil{}}, xs)) ==
     Lifetime.life_eventually_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs)) : Lifetime.Sig(last)}:
  match xs:
    case FinLib.Cell{_, _}: {==}

def vec1_zip_life_until(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +env: Environment.ListEnv<nu>,
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n),
    +ys: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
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
    +xs: FinLib.Vec(Lifetime.Sig(last), 1n),
    +ys: FinLib.Vec(Lifetime.Sig(last), 1n)) ->
    {Formula.vec1_head(Lifetime.Sig(last),
       Formula.zip_life_weak_until_sig(n, nu, last, tr, 1n,
         FinLib.Cell{env, FinLib.VNil{}}, xs, ys)) ==
     Lifetime.life_weak_until_sig(last, Trace.trace_loop(n, nu, last, tr),
       Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env)),
       Formula.vec1_head(Lifetime.Sig(last), xs),
       Formula.vec1_head(Lifetime.Sig(last), ys)) : Lifetime.Sig(last)}:
  match xs ys:
    case FinLib.Cell{_, _} FinLib.Cell{_, _}: {==}

def j_congr(-last: Nat,
    +p1: Lifetime.Sig(last), +p2: Lifetime.Sig(last),
    +n1: Lifetime.Sig(last), +n2: Lifetime.Sig(last),
    ep: {p1 == p2 : Lifetime.Sig(last)},
    en: {n1 == n2 : Lifetime.Sig(last)}) ->
    {(p1, n1) == (p2, n2) : Judgment(last)}:
  Equal.trans(Judgment(last),
    (p1, n1), (p2, n1), (p2, n2),
    Equal.cong(Lifetime.Sig(last), Judgment(last), x => (x, n1), p1, p2, ep),
    Equal.cong(Lifetime.Sig(last), Judgment(last), y => (p2, y), n1, n2, en))

def j_select_j_eval(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +f: Formula.SourceFormula) ->
    {j_select(last, sign, j_eval(n, nu, last, ctx, env, f)) ==
     Formula.eval_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)}:
  match sign:
    case False{}: {==}
    case True{}: {==}

# Signed `Formula.eval_sig` combinator equations matching the `j_*` algebra.
def eval_sig_not(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FNot{p}) ==
     j_select(last, sign, j_neg(last, j_eval(n, nu, last, ctx, env, p))) : Lifetime.Sig(last)}:
  match sign:
    case False{}: {==}
    case True{}: {==}

def eval_sig_and(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>,
    +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FAnd{p, q}) ==
     j_select(last, sign,
       j_both(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q))) :
     Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_and(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_or(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, 1n, envs))

def eval_sig_or(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>,
    +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FOr{p, q}) ==
     j_select(last, sign,
       j_either(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q))) :
     Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_or(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_and(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, 1n, envs))

def eval_sig_implies(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>,
    +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FImplies{p, q}) ==
     j_select(last, sign,
       j_implies(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q))) :
     Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_or(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_and(last,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, 1n, envs))

def eval_sig_always(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FAlways{p}) ==
     j_select(last, sign,
       j_all(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
         j_eval(n, nu, last, ctx, env, p))) : Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_always(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_eventually(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs))

def eval_sig_eventually(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FEventually{p}) ==
     j_select(last, sign,
       j_eventual(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
         j_eval(n, nu, last, ctx, env, p))) : Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_eventually(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_always(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs))

def eval_sig_until(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>,
    +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FUntil{p, q}) ==
     j_select(last, sign,
       j_strong(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
         j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q))) :
     Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_life_until(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +sp: FinLib.Vec(Lifetime.Sig(last), 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs)
      +sq: FinLib.Vec(Lifetime.Sig(last), 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, 1n, envs)
      Equal.trans(Lifetime.Sig(last),
        Formula.vec1_head(Lifetime.Sig(last),
          Formula.zip_life_weak_until_sig(n, nu, last, tr, 1n, envs, sq,
            Formula.zip_sig_and(last, 1n, sp, sq))),
        Lifetime.life_weak_until_sig(last, lp, P,
          Formula.vec1_head(Lifetime.Sig(last), sq),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, sp, sq))),
        Lifetime.life_weak_until_sig(last, lp, P,
          Formula.vec1_head(Lifetime.Sig(last), sq),
          Lifetime.sig_and(last,
            Formula.vec1_head(Lifetime.Sig(last), sp),
            Formula.vec1_head(Lifetime.Sig(last), sq))),
        vec1_zip_life_weak_until(n, nu, last, tr, env, sq,
          Formula.zip_sig_and(last, 1n, sp, sq)),
        Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
          x => Lifetime.life_weak_until_sig(last, lp, P, Formula.vec1_head(Lifetime.Sig(last), sq), x),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, sp, sq)),
          Lifetime.sig_and(last,
            Formula.vec1_head(Lifetime.Sig(last), sp),
            Formula.vec1_head(Lifetime.Sig(last), sq)),
          vec1_zip_and(last, sp, sq)))

def eval_sig_weak_until(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>,
    +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FWeakUntil{p, q}) ==
     j_select(last, sign,
       j_weak(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
         j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q))) :
     Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_zip_life_weak_until(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs),
        Formula.eval_sig_vec(n, nu, last, ctx, q, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      +tr: Trace.LassoTrace<n, nu, last> = Formula.obs_trace(n, nu, last, ctx)
      +lp: FinLib.At(1n+last) = Trace.trace_loop(n, nu, last, tr)
      +P: Lifetime.Sig(last) = Environment.parent_present_sig(n, nu, last, tr, Environment.list_env_this(nu, env))
      +sp: FinLib.Vec(Lifetime.Sig(last), 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs)
      +sq: FinLib.Vec(Lifetime.Sig(last), 1n) =
        Formula.eval_sig_vec(n, nu, last, ctx, q, False{}, 1n, envs)
      Equal.trans(Lifetime.Sig(last),
        Formula.vec1_head(Lifetime.Sig(last),
          Formula.zip_life_until_sig(n, nu, last, tr, 1n, envs, sq,
            Formula.zip_sig_and(last, 1n, sp, sq))),
        Lifetime.life_until_sig(last, lp, P,
          Formula.vec1_head(Lifetime.Sig(last), sq),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, sp, sq))),
        Lifetime.life_until_sig(last, lp, P,
          Formula.vec1_head(Lifetime.Sig(last), sq),
          Lifetime.sig_and(last,
            Formula.vec1_head(Lifetime.Sig(last), sp),
            Formula.vec1_head(Lifetime.Sig(last), sq))),
        vec1_zip_life_until(n, nu, last, tr, env, sq,
          Formula.zip_sig_and(last, 1n, sp, sq)),
        Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
          x => Lifetime.life_until_sig(last, lp, P, Formula.vec1_head(Lifetime.Sig(last), sq), x),
          Formula.vec1_head(Lifetime.Sig(last), Formula.zip_sig_and(last, 1n, sp, sq)),
          Lifetime.sig_and(last,
            Formula.vec1_head(Lifetime.Sig(last), sp),
            Formula.vec1_head(Lifetime.Sig(last), sq)),
          vec1_zip_and(last, sp, sq)))

def eval_sig_next(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +sign: Bool, +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Formula.FNext{p}) ==
     j_select(last, sign,
       j_next(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
         j_eval(n, nu, last, ctx, env, p))) : Lifetime.Sig(last)}:
  match sign:
    case True{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_next(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, True{}, 1n, envs))
    case False{}:
      +envs: FinLib.Vec(Environment.ListEnv<nu>, 1n) = FinLib.Cell{env, FinLib.VNil{}}
      vec1_map_life_next(n, nu, last, Formula.obs_trace(n, nu, last, ctx), env,
        Formula.eval_sig_vec(n, nu, last, ctx, p, False{}, 1n, envs))

# Judgment-pair homomorphisms for all 9 connectives.
def j_eval_not(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FNot{p}) ==
     j_neg(last, j_eval(n, nu, last, ctx, env, p)) : Judgment(last)}:
  {==}

def j_eval_and(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FAnd{p, q}) ==
     j_both(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q)) :
     Judgment(last)}:
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAnd{p, q}),
    Lifetime.sig_and(last,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, q)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAnd{p, q}),
    Lifetime.sig_or(last,
      Formula.eval_sig(n, nu, last, ctx, False{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, False{}, env, q)),
    eval_sig_and(n, nu, last, ctx, True{}, env, p, q),
    eval_sig_and(n, nu, last, ctx, False{}, env, p, q))

def j_eval_or(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FOr{p, q}) ==
     j_either(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q)) :
     Judgment(last)}:
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FOr{p, q}),
    Lifetime.sig_or(last,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, q)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FOr{p, q}),
    Lifetime.sig_and(last,
      Formula.eval_sig(n, nu, last, ctx, False{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, False{}, env, q)),
    eval_sig_or(n, nu, last, ctx, True{}, env, p, q),
    eval_sig_or(n, nu, last, ctx, False{}, env, p, q))

def j_eval_implies(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FImplies{p, q}) ==
     j_implies(last, j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q)) :
     Judgment(last)}:
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FImplies{p, q}),
    Lifetime.sig_or(last,
      Formula.eval_sig(n, nu, last, ctx, False{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, q)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FImplies{p, q}),
    Lifetime.sig_and(last,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, False{}, env, q)),
    eval_sig_implies(n, nu, last, ctx, True{}, env, p, q),
    eval_sig_implies(n, nu, last, ctx, False{}, env, p, q))

def j_eval_always(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FAlways{p}) ==
     j_all(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
       j_eval(n, nu, last, ctx, env, p)) : Judgment(last)}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FAlways{p}),
    Lifetime.life_always_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, True{}, env, p)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FAlways{p}),
    Lifetime.life_eventually_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, False{}, env, p)),
    eval_sig_always(n, nu, last, ctx, True{}, env, p),
    eval_sig_always(n, nu, last, ctx, False{}, env, p))

def j_eval_eventually(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FEventually{p}) ==
     j_eventual(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
       j_eval(n, nu, last, ctx, env, p)) : Judgment(last)}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FEventually{p}),
    Lifetime.life_eventually_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, True{}, env, p)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FEventually{p}),
    Lifetime.life_always_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, False{}, env, p)),
    eval_sig_eventually(n, nu, last, ctx, True{}, env, p),
    eval_sig_eventually(n, nu, last, ctx, False{}, env, p))

def j_eval_until(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FUntil{p, q}) ==
     j_strong(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
       j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q)) : Judgment(last)}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  +np: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, p)
  +nq: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, q)
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FUntil{p, q}),
    Lifetime.life_until_sig(last, lp, P,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, q)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FUntil{p, q}),
    Lifetime.life_weak_until_sig(last, lp, P, nq, Lifetime.sig_and(last, np, nq)),
    eval_sig_until(n, nu, last, ctx, True{}, env, p, q),
    eval_sig_until(n, nu, last, ctx, False{}, env, p, q))

def j_eval_weak_until(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula, +q: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FWeakUntil{p, q}) ==
     j_weak(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
       j_eval(n, nu, last, ctx, env, p), j_eval(n, nu, last, ctx, env, q)) : Judgment(last)}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  +np: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, p)
  +nq: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, q)
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{p, q}),
    Lifetime.life_weak_until_sig(last, lp, P,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, p),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, q)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FWeakUntil{p, q}),
    Lifetime.life_until_sig(last, lp, P, nq, Lifetime.sig_and(last, np, nq)),
    eval_sig_weak_until(n, nu, last, ctx, True{}, env, p, q),
    eval_sig_weak_until(n, nu, last, ctx, False{}, env, p, q))

def j_eval_next(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.SourceFormula) ->
    {j_eval(n, nu, last, ctx, env, Formula.FNext{p}) ==
     j_next(last, ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env),
       j_eval(n, nu, last, ctx, env, p)) : Judgment(last)}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  j_congr(last,
    Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FNext{p}),
    Lifetime.life_next_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, True{}, env, p)),
    Formula.eval_sig(n, nu, last, ctx, False{}, env, Formula.FNext{p}),
    Lifetime.life_next_sig(last, lp, P, Formula.eval_sig(n, nu, last, ctx, False{}, env, p)),
    eval_sig_next(n, nu, last, ctx, True{}, env, p),
    eval_sig_next(n, nu, last, ctx, False{}, env, p))

# ---------------------------------------------------------------------------
# 4. Law 8: pattern_expand_agrees_all_30 and pattern_lower_agrees_all_30
# ---------------------------------------------------------------------------

# Proof-only reflection skeleton (NOT used by pattern_meaning_sig or pattern_expand).
type AlgSkeleton is Data:
  SLeaf{+f: Formula.SourceFormula}
  SNot{+a: AlgSkeleton}
  SAnd{+a: AlgSkeleton, +b: AlgSkeleton}
  SOr{+a: AlgSkeleton, +b: AlgSkeleton}
  SImp{+a: AlgSkeleton, +b: AlgSkeleton}
  SAll{+a: AlgSkeleton}
  SEv{+a: AlgSkeleton}
  SStr{+a: AlgSkeleton, +b: AlgSkeleton}
  SWk{+a: AlgSkeleton, +b: AlgSkeleton}
  SNxt{+a: AlgSkeleton}

def skel_to_formula(+e: AlgSkeleton) -> Formula.SourceFormula:
  match e:
    case SLeaf{f}: f
    case SNot{a}: Formula.FNot{skel_to_formula(a)}
    case SAnd{a, b}: Formula.FAnd{skel_to_formula(a), skel_to_formula(b)}
    case SOr{a, b}: Formula.FOr{skel_to_formula(a), skel_to_formula(b)}
    case SImp{a, b}: Formula.FImplies{skel_to_formula(a), skel_to_formula(b)}
    case SAll{a}: Formula.FAlways{skel_to_formula(a)}
    case SEv{a}: Formula.FEventually{skel_to_formula(a)}
    case SStr{a, b}: Formula.FUntil{skel_to_formula(a), skel_to_formula(b)}
    case SWk{a, b}: Formula.FWeakUntil{skel_to_formula(a), skel_to_formula(b)}
    case SNxt{a}: Formula.FNext{skel_to_formula(a)}

def skel_to_j_with(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +lp: FinLib.At(1n+last), +P: Lifetime.Sig(last),
    +e: AlgSkeleton) -> Judgment(last):
  match e:
    case SLeaf{f}: j_eval(n, nu, last, ctx, env, f)
    case SNot{a}: j_neg(last, skel_to_j_with(n, nu, last, ctx, env, lp, P, a))
    case SAnd{a, b}:
      j_both(last,
        skel_to_j_with(n, nu, last, ctx, env, lp, P, a),
        skel_to_j_with(n, nu, last, ctx, env, lp, P, b))
    case SOr{a, b}:
      j_either(last,
        skel_to_j_with(n, nu, last, ctx, env, lp, P, a),
        skel_to_j_with(n, nu, last, ctx, env, lp, P, b))
    case SImp{a, b}:
      j_implies(last,
        skel_to_j_with(n, nu, last, ctx, env, lp, P, a),
        skel_to_j_with(n, nu, last, ctx, env, lp, P, b))
    case SAll{a}:
      j_all(last, lp, P, skel_to_j_with(n, nu, last, ctx, env, lp, P, a))
    case SEv{a}:
      j_eventual(last, lp, P, skel_to_j_with(n, nu, last, ctx, env, lp, P, a))
    case SStr{a, b}:
      j_strong(last, lp, P,
        skel_to_j_with(n, nu, last, ctx, env, lp, P, a),
        skel_to_j_with(n, nu, last, ctx, env, lp, P, b))
    case SWk{a, b}:
      j_weak(last, lp, P,
        skel_to_j_with(n, nu, last, ctx, env, lp, P, a),
        skel_to_j_with(n, nu, last, ctx, env, lp, P, b))
    case SNxt{a}:
      j_next(last, lp, P, skel_to_j_with(n, nu, last, ctx, env, lp, P, a))

def skel_to_j(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +e: AlgSkeleton) -> Judgment(last):
  skel_to_j_with(n, nu, last, ctx, env,
    ctx_loop(n, nu, last, ctx), ctx_parent(n, nu, last, ctx, env), e)

def bin_j_congr(-last: Nat,
    +a1: Judgment(last), +a2: Judgment(last),
    +b1: Judgment(last), +b2: Judgment(last),
    ea: {a1 == a2 : Judgment(last)}, eb: {b1 == b2 : Judgment(last)},
    -f: Judgment(last) -> Judgment(last) -> Judgment(last)) ->
    {f(a1, b1) == f(a2, b2) : Judgment(last)}:
  %ea : {f(a1, b1) == f(_, b2) : Judgment(last)}
  %eb : {f(a1, b1) == f(a1, _) : Judgment(last)}
  {==}

def skel_eval_agrees(+n: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<n, nu, last>,
    +env: Environment.ListEnv<nu>, +e: AlgSkeleton) ->
    {j_eval(n, nu, last, ctx, env, skel_to_formula(e)) ==
     skel_to_j(n, nu, last, ctx, env, e) : Judgment(last)}:
  match e:
    case SLeaf{_}: {==}
    case SNot{a}:
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FNot{skel_to_formula(a)}),
        j_neg(last, j_eval(n, nu, last, ctx, env, skel_to_formula(a))),
        j_neg(last, skel_to_j(n, nu, last, ctx, env, a)),
        j_eval_not(n, nu, last, ctx, env, skel_to_formula(a)),
        Equal.cong(Judgment(last), Judgment(last), x => j_neg(last, x),
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, a)))
    case SAnd{a, b}:
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FAnd{skel_to_formula(a), skel_to_formula(b)}),
        j_both(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b))),
        j_both(last, skel_to_j(n, nu, last, ctx, env, a), skel_to_j(n, nu, last, ctx, env, b)),
        j_eval_and(n, nu, last, ctx, env, skel_to_formula(a), skel_to_formula(b)),
        bin_j_congr(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b)),
          skel_to_j(n, nu, last, ctx, env, b),
          skel_eval_agrees(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, b),
          x => y => j_both(last, x, y)))
    case SOr{a, b}:
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FOr{skel_to_formula(a), skel_to_formula(b)}),
        j_either(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b))),
        j_either(last, skel_to_j(n, nu, last, ctx, env, a), skel_to_j(n, nu, last, ctx, env, b)),
        j_eval_or(n, nu, last, ctx, env, skel_to_formula(a), skel_to_formula(b)),
        bin_j_congr(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b)),
          skel_to_j(n, nu, last, ctx, env, b),
          skel_eval_agrees(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, b),
          x => y => j_either(last, x, y)))
    case SImp{a, b}:
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FImplies{skel_to_formula(a), skel_to_formula(b)}),
        j_implies(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b))),
        j_implies(last, skel_to_j(n, nu, last, ctx, env, a), skel_to_j(n, nu, last, ctx, env, b)),
        j_eval_implies(n, nu, last, ctx, env, skel_to_formula(a), skel_to_formula(b)),
        bin_j_congr(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b)),
          skel_to_j(n, nu, last, ctx, env, b),
          skel_eval_agrees(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, b),
          x => y => j_implies(last, x, y)))
    case SAll{a}:
      +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
      +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FAlways{skel_to_formula(a)}),
        j_all(last, lp, P, j_eval(n, nu, last, ctx, env, skel_to_formula(a))),
        j_all(last, lp, P, skel_to_j(n, nu, last, ctx, env, a)),
        j_eval_always(n, nu, last, ctx, env, skel_to_formula(a)),
        Equal.cong(Judgment(last), Judgment(last), x => j_all(last, lp, P, x),
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, a)))
    case SEv{a}:
      +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
      +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FEventually{skel_to_formula(a)}),
        j_eventual(last, lp, P, j_eval(n, nu, last, ctx, env, skel_to_formula(a))),
        j_eventual(last, lp, P, skel_to_j(n, nu, last, ctx, env, a)),
        j_eval_eventually(n, nu, last, ctx, env, skel_to_formula(a)),
        Equal.cong(Judgment(last), Judgment(last), x => j_eventual(last, lp, P, x),
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, a)))
    case SStr{a, b}:
      +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
      +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FUntil{skel_to_formula(a), skel_to_formula(b)}),
        j_strong(last, lp, P,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b))),
        j_strong(last, lp, P,
          skel_to_j(n, nu, last, ctx, env, a), skel_to_j(n, nu, last, ctx, env, b)),
        j_eval_until(n, nu, last, ctx, env, skel_to_formula(a), skel_to_formula(b)),
        bin_j_congr(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b)),
          skel_to_j(n, nu, last, ctx, env, b),
          skel_eval_agrees(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, b),
          x => y => j_strong(last, lp, P, x, y)))
    case SWk{a, b}:
      +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
      +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FWeakUntil{skel_to_formula(a), skel_to_formula(b)}),
        j_weak(last, lp, P,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b))),
        j_weak(last, lp, P,
          skel_to_j(n, nu, last, ctx, env, a), skel_to_j(n, nu, last, ctx, env, b)),
        j_eval_weak_until(n, nu, last, ctx, env, skel_to_formula(a), skel_to_formula(b)),
        bin_j_congr(last,
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          j_eval(n, nu, last, ctx, env, skel_to_formula(b)),
          skel_to_j(n, nu, last, ctx, env, b),
          skel_eval_agrees(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, b),
          x => y => j_weak(last, lp, P, x, y)))
    case SNxt{a}:
      +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
      +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
      Equal.trans(Judgment(last),
        j_eval(n, nu, last, ctx, env, Formula.FNext{skel_to_formula(a)}),
        j_next(last, lp, P, j_eval(n, nu, last, ctx, env, skel_to_formula(a))),
        j_next(last, lp, P, skel_to_j(n, nu, last, ctx, env, a)),
        j_eval_next(n, nu, last, ctx, env, skel_to_formula(a)),
        Equal.cong(Judgment(last), Judgment(last), x => j_next(last, lp, P, x),
          j_eval(n, nu, last, ctx, env, skel_to_formula(a)),
          skel_to_j(n, nu, last, ctx, env, a),
          skel_eval_agrees(n, nu, last, ctx, env, a)))

# All 30 cells agree at the full signed Judgment(last) level.
# [proof->req~behavioral-patterns~1]
def pattern_expand_j_agrees(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +pat: PatKind, +sc: Scope) ->
    {j_eval(n, nu, last, ctx, env, pattern_expand(pat, sc)) ==
     pattern_meaning_j(n, nu, last, ctx, env, pat, sc) : Judgment(last)}:
  match pat sc:
    case PNever{p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env, SAll{SNot{SLeaf{p}}})
    case PNever{p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{r}}, SStr{SNot{SLeaf{p}}, SLeaf{r}}})
    case PNever{p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SLeaf{q}, SAll{SNot{SLeaf{p}}}}})
    case PNever{p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SEv{SLeaf{r}}},
          SStr{SNot{SLeaf{p}}, SLeaf{r}}}})
    case PNever{p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SWk{SNot{SLeaf{p}}, SLeaf{r}}}})

    case PSometime{p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env, SEv{SLeaf{p}})
    case PSometime{p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SWk{SNot{SLeaf{r}}, SAnd{SLeaf{p}, SNot{SLeaf{r}}}})
    case PSometime{p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SOr{SAll{SNot{SLeaf{q}}}, SEv{SAnd{SLeaf{q}, SEv{SLeaf{p}}}}})
    case PSometime{p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}},
          SWk{SNot{SLeaf{r}}, SAnd{SLeaf{p}, SNot{SLeaf{r}}}}}})
    case PSometime{p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}},
          SStr{SNot{SLeaf{r}}, SAnd{SLeaf{p}, SNot{SLeaf{r}}}}}})

    case PLOnce{p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SWk{SNot{SLeaf{p}}, SWk{SLeaf{p}, SAll{SNot{SLeaf{p}}}}})
    case PLOnce{p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{r}},
          SStr{SAnd{SNot{SLeaf{p}}, SNot{SLeaf{r}}},
            SOr{SLeaf{r},
              SStr{SAnd{SLeaf{p}, SNot{SLeaf{r}}},
                SOr{SLeaf{r}, SStr{SNot{SLeaf{p}}, SLeaf{r}}}}}}})
    case PLOnce{p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{q}},
          SStr{SNot{SLeaf{q}},
            SAnd{SLeaf{q}, SWk{SNot{SLeaf{p}}, SWk{SLeaf{p}, SAll{SNot{SLeaf{p}}}}}}}})
    case PLOnce{p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SEv{SLeaf{r}}},
          SStr{SAnd{SNot{SLeaf{p}}, SNot{SLeaf{r}}},
            SOr{SLeaf{r},
              SStr{SAnd{SLeaf{p}, SNot{SLeaf{r}}},
                SOr{SLeaf{r}, SStr{SNot{SLeaf{p}}, SLeaf{r}}}}}}}})
    case PLOnce{p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SLeaf{q},
          SStr{SAnd{SNot{SLeaf{p}}, SNot{SLeaf{r}}},
            SOr{SLeaf{r},
              SStr{SAnd{SLeaf{p}, SNot{SLeaf{r}}},
                SOr{SOr{SLeaf{r}, SWk{SNot{SLeaf{p}}, SLeaf{r}}}, SAll{SLeaf{p}}}}}}}})

    case PAlways{p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env, SAll{SLeaf{p}})
    case PAlways{p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env, SImp{SEv{SLeaf{r}}, SStr{SLeaf{p}, SLeaf{r}}})
    case PAlways{p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env, SAll{SImp{SLeaf{q}, SAll{SLeaf{p}}}})
    case PAlways{p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SEv{SLeaf{r}}}, SStr{SLeaf{p}, SLeaf{r}}}})
    case PAlways{p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SWk{SLeaf{p}, SLeaf{r}}}})

    case PPrecede{s, p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env, SWk{SNot{SLeaf{p}}, SLeaf{s}})
    case PPrecede{s, p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{r}}, SStr{SNot{SLeaf{p}}, SOr{SLeaf{s}, SLeaf{r}}}})
    case PPrecede{s, p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{q}},
          SStr{SNot{SLeaf{q}}, SAnd{SLeaf{q}, SWk{SNot{SLeaf{p}}, SLeaf{s}}}}})
    case PPrecede{s, p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SEv{SLeaf{r}}},
          SStr{SNot{SLeaf{p}}, SOr{SLeaf{s}, SLeaf{r}}}}})
    case PPrecede{s, p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}},
          SWk{SNot{SLeaf{p}}, SOr{SLeaf{s}, SLeaf{r}}}}})

    case PFollow{s, p} SSuffix{}:
      skel_eval_agrees(n, nu, last, ctx, env, SAll{SImp{SLeaf{p}, SEv{SLeaf{s}}}})
    case PFollow{s, p} SBefore{r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SImp{SEv{SLeaf{r}},
          SStr{SImp{SLeaf{p}, SStr{SNot{SLeaf{r}}, SAnd{SLeaf{s}, SNot{SLeaf{r}}}}}, SLeaf{r}}})
    case PFollow{s, p} SAfter{q}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SLeaf{q}, SAll{SImp{SLeaf{p}, SEv{SLeaf{s}}}}}})
    case PFollow{s, p} SBetween{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SAnd{SLeaf{q}, SNot{SLeaf{r}}}, SEv{SLeaf{r}}},
          SStr{SImp{SLeaf{p}, SStr{SNot{SLeaf{r}}, SAnd{SLeaf{s}, SNot{SLeaf{r}}}}}, SLeaf{r}}}})
    case PFollow{s, p} SAfterUntil{q, r}:
      skel_eval_agrees(n, nu, last, ctx, env,
        SAll{SImp{SAnd{SLeaf{q}, SNot{SLeaf{r}}},
          SWk{SImp{SLeaf{p}, SStr{SNot{SLeaf{r}}, SAnd{SLeaf{s}, SNot{SLeaf{r}}}}}, SLeaf{r}}}})

# Law 8: All 30 cells, both polarities, arbitrary temporal operands and environments.
# Matches Clafer/Behavioral/Patterns.lean::expand_agrees.
# [proof->req~behavioral-patterns~1]
def pattern_expand_agrees_all_30(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.ListEnv<nu>, +pat: PatKind, +sc: Scope) ->
    {Formula.eval_sig(n, nu, last, ctx, sign, env, pattern_expand(pat, sc)) ==
     pattern_meaning_sig(n, nu, last, ctx, sign, env, pat, sc) : Lifetime.Sig(last)}:
  Equal.trans(Lifetime.Sig(last),
    Formula.eval_sig(n, nu, last, ctx, sign, env, pattern_expand(pat, sc)),
    j_select(last, sign, j_eval(n, nu, last, ctx, env, pattern_expand(pat, sc))),
    j_select(last, sign, pattern_meaning_j(n, nu, last, ctx, env, pat, sc)),
    Equal.sym(Lifetime.Sig(last),
      j_select(last, sign, j_eval(n, nu, last, ctx, env, pattern_expand(pat, sc))),
      Formula.eval_sig(n, nu, last, ctx, sign, env, pattern_expand(pat, sc)),
      j_select_j_eval(n, nu, last, ctx, sign, env, pattern_expand(pat, sc))),
    Equal.cong(Judgment(last), Lifetime.Sig(last), x => j_select(last, sign, x),
      j_eval(n, nu, last, ctx, env, pattern_expand(pat, sc)),
      pattern_meaning_j(n, nu, last, ctx, env, pat, sc),
      pattern_expand_j_agrees(n, nu, last, ctx, env, pat, sc)))

# Corollary via NormLower.lower_agrees (positive lowering).
# [proof->req~behavioral-patterns~1]
def pattern_lower_agrees_all_30(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +pat: PatKind, +sc: Scope) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(pattern_expand(pat, sc))) ==
     pattern_meaning_sig(n, nu, last, ctx, True{}, env, pat, sc) : Lifetime.Sig(last)}:
  Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower(pattern_expand(pat, sc))),
    Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)),
    pattern_meaning_sig(n, nu, last, ctx, True{}, env, pat, sc),
    NormLower.lower_agrees(n, nu, last, ctx, env, pattern_expand(pat, sc)),
    pattern_expand_agrees_all_30(n, nu, last, ctx, True{}, env, pat, sc))

# Signed lowering corollary matching Clafer/Behavioral/Patterns.lean::lower_agrees.
# [proof->req~behavioral-patterns~1]
def pattern_lower_signed_agrees_all_30(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool, +env: Environment.ListEnv<nu>,
    +pat: PatKind, +sc: Scope) ->
    {Formula.core_eval_sig(n, nu, last, ctx, env,
       NormLower.lower_norm(NormLower.normalize(sign, pattern_expand(pat, sc)))) ==
     pattern_meaning_sig(n, nu, last, ctx, sign, env, pat, sc) : Lifetime.Sig(last)}:
  +nf: NormLower.NormFormula = NormLower.normalize(sign, pattern_expand(pat, sc))
  Equal.trans(Lifetime.Sig(last),
    Formula.core_eval_sig(n, nu, last, ctx, env, NormLower.lower_norm(nf)),
    NormLower.norm_eval_sig(n, nu, last, ctx, env, nf),
    pattern_meaning_sig(n, nu, last, ctx, sign, env, pat, sc),
    NormLower.lower_norm_agrees(n, nu, last, ctx, env, nf),
    Equal.trans(Lifetime.Sig(last),
      NormLower.norm_eval_sig(n, nu, last, ctx, env, nf),
      Formula.eval_sig(n, nu, last, ctx, sign, env, pattern_expand(pat, sc)),
      pattern_meaning_sig(n, nu, last, ctx, sign, env, pat, sc),
      NormLower.normalize_agrees(n, nu, last, ctx, sign, env, pattern_expand(pat, sc)),
      pattern_expand_agrees_all_30(n, nu, last, ctx, sign, env, pat, sc)))

# ---------------------------------------------------------------------------
# 5. Law 9: D2 characterizations (response_interval and first_opener)
#    Canonical Lean references: Clafer/Behavioral/Patterns.lean lines 196-243
# ---------------------------------------------------------------------------

# Existential check: signal `s` holds at some offset in [k, k + rem).
# [impl->req~behavioral-patterns~1]
def any_before(+last: Nat, +loop: FinLib.At(1n+last), +s: Lifetime.Sig(last),
    +rem: Nat, +k: Nat) -> Bool:
  match rem:
    case 0n: False{}
    case 1n+rp: Bool.or(Lifetime.sig_at(last, loop, s, k), any_before(last, loop, s, rp, 1n+k))

# Independent interval response predicate:
# every trigger `p` in [t, t + d) has a response `s` in [k, t + d).
# [impl->req~behavioral-patterns~1]
def every_trigger_responded_before(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last), +d: Nat, +t: Nat) -> Bool:
  match d:
    case 0n: True{}
    case 1n+dp:
      Bool.and(
        Logic.imp_bool(Lifetime.sig_at(last, loop, p, t), any_before(last, loop, s, 1n+dp, t)),
        every_trigger_responded_before(last, loop, p, s, dp, 1n+t))

# Inner response-clause signal on a permanent parent: p -> (!r U (s && !r)).
# [impl->req~behavioral-patterns~1]
def resp_clause_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last), +r: Lifetime.Sig(last)) -> Lifetime.Sig(last):
  Lifetime.sig_or(last,
    Lifetime.sig_not(last, p),
    Lifetime.life_until_sig(last, loop, Lifetime.sig_const(last, True{}),
      Lifetime.sig_not(last, r),
      Lifetime.sig_and(last, s, Lifetime.sig_not(last, r))))

# Arithmetic and boolean helpers for bounded-interval inductions.
def le_succ_self(+a: Nat) -> NatLib.Le(a, 1n+a):
  match a:
    case 0n: {==}
    case 1n+ap: le_succ_self(ap)

def le_of_succ_le(+a: Nat, +b: Nat, h: NatLib.Le(1n+a, b)) -> NatLib.Le(a, b):
  NatLib.le_trans(a, 1n+a, b, le_succ_self(a), h)

def sig_at_add_zero(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last), +t: Nat) ->
    {Lifetime.sig_at(last, loop, a, Nat.add(t, 0n)) == Lifetime.sig_at(last, loop, a, t) : Bool}:
  Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, a, k),
    Nat.add(t, 0n), t, NatLib.add_zero_r(t))

def sig_at_add_succ(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last),
    +t: Nat, +d: Nat) ->
    {Lifetime.sig_at(last, loop, a, Nat.add(t, 1n+d)) ==
     Lifetime.sig_at(last, loop, a, Nat.add(1n+t, d)) : Bool}:
  Equal.cong(Nat, Bool, k => Lifetime.sig_at(last, loop, a, k),
    Nat.add(t, 1n+d), Nat.add(1n+t, d), NatLib.add_succ_r(t, d))

def sig_not_at_eq(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last),
    +t: Nat, +b: Bool, h: {Lifetime.sig_at(last, loop, a, t) == b : Bool}) ->
    {Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), t) == Bool.not(b) : Bool}:
  Equal.trans(Bool,
    Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), t),
    Bool.not(Lifetime.sig_at(last, loop, a, t)),
    Bool.not(b),
    Lifetime.sig_at_not(last, loop, a, t),
    Equal.cong(Bool, Bool, x => Bool.not(x), Lifetime.sig_at(last, loop, a, t), b, h))

def sig_of_not_true(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last), +t: Nat,
    h: {Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), t) == True{} : Bool}) ->
    {Lifetime.sig_at(last, loop, a, t) == False{} : Bool}:
  Logic.not_true_to_false(Lifetime.sig_at(last, loop, a, t),
    Equal.trans(Bool,
      Bool.not(Lifetime.sig_at(last, loop, a, t)),
      Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), t),
      True{},
      Equal.sym(Bool,
        Lifetime.sig_at(last, loop, Lifetime.sig_not(last, a), t),
        Bool.not(Lifetime.sig_at(last, loop, a, t)),
        Lifetime.sig_at_not(last, loop, a, t)),
      h))

def always_within_false_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Lifetime.Sig(last),
    +d: Nat, +fuel: Nat, +t: Nat, hd: NatLib.Le(d, fuel),
    hf: {Lifetime.sig_at(last, loop, a, Nat.add(t, d)) == False{} : Bool}) ->
    {Lifetime.always_within(last, loop, a, fuel, t) == False{} : Bool}:
  match d fuel:
    case 0n 0n:
      Equal.trans(Bool,
        Lifetime.sig_at(last, loop, a, t),
        Lifetime.sig_at(last, loop, a, Nat.add(t, 0n)),
        False{},
        Equal.sym(Bool,
          Lifetime.sig_at(last, loop, a, Nat.add(t, 0n)),
          Lifetime.sig_at(last, loop, a, t),
          sig_at_add_zero(last, loop, a, t)),
        hf)
    case 0n 1n+f:
      +h0: {Lifetime.sig_at(last, loop, a, t) == False{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, a, t),
          Lifetime.sig_at(last, loop, a, Nat.add(t, 0n)),
          False{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, a, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, a, t),
            sig_at_add_zero(last, loop, a, t)),
          hf)
      Equal.cong(Bool, Bool,
        x => Bool.and(x, Lifetime.always_within(last, loop, a, f, 1n+t)),
        Lifetime.sig_at(last, loop, a, t), False{}, h0)
    case 1n+dp 0n:
      Logic.false_eq_true_absurd(hd,
        {Lifetime.always_within(last, loop, a, 0n, t) == False{} : Bool})
    case 1n+dp 1n+f:
      +hnext: {Lifetime.sig_at(last, loop, a, Nat.add(1n+t, dp)) == False{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, a, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, a, Nat.add(t, 1n+dp)),
          False{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, a, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, a, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, a, t, dp)),
          hf)
      Equal.trans(Bool,
        Bool.and(Lifetime.sig_at(last, loop, a, t),
          Lifetime.always_within(last, loop, a, f, 1n+t)),
        Bool.and(Lifetime.sig_at(last, loop, a, t), False{}),
        False{},
        Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, a, t), x),
          Lifetime.always_within(last, loop, a, f, 1n+t), False{},
          always_within_false_at(last, loop, a, dp, f, 1n+t, hd, hnext)),
        Lifetime.bool_and_false_r(Lifetime.sig_at(last, loop, a, t)))

# Inner until reduction: (!r U (s && !r)) == any_before(s, d, t) before first close r at t+d.
def until_not_r_before_close(+last: Nat, +loop: FinLib.At(1n+last),
    +s: Lifetime.Sig(last), +r: Lifetime.Sig(last),
    +d: Nat, +fuel: Nat, +t: Nat, +hd: NatLib.Le(d, fuel),
    +h_close: {Lifetime.sig_at(last, loop, r, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, r), d, t) == True{} : Bool}) ->
    {Lifetime.until_within(last, loop,
       Lifetime.sig_not(last, r),
       Lifetime.sig_and(last, s, Lifetime.sig_not(last, r)),
       fuel, t) ==
     any_before(last, loop, s, d, t) : Bool}:
  match d fuel:
    case 0n 0n:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
      +hr0: {Lifetime.sig_at(last, loop, r, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, t),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, r, t),
            sig_at_add_zero(last, loop, r, t)),
          h_close)
      +hnr0: {Lifetime.sig_at(last, loop, nr, t) == False{} : Bool} =
        sig_not_at_eq(last, loop, r, t, True{}, hr0)
      Equal.trans(Bool,
        Lifetime.sig_at(last, loop, snr, t),
        Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
        False{},
        Lifetime.sig_at_and(last, loop, s, nr, t),
        Equal.trans(Bool,
          Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
          Bool.and(Lifetime.sig_at(last, loop, s, t), False{}),
          False{},
          Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, s, t), x),
            Lifetime.sig_at(last, loop, nr, t), False{}, hnr0),
          Lifetime.bool_and_false_r(Lifetime.sig_at(last, loop, s, t))))
    case 0n 1n+f:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
      +hr0: {Lifetime.sig_at(last, loop, r, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, t),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, r, t),
            sig_at_add_zero(last, loop, r, t)),
          h_close)
      +hnr0: {Lifetime.sig_at(last, loop, nr, t) == False{} : Bool} =
        sig_not_at_eq(last, loop, r, t, True{}, hr0)
      +hsnr0: {Lifetime.sig_at(last, loop, snr, t) == False{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, snr, t),
          Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
          False{},
          Lifetime.sig_at_and(last, loop, s, nr, t),
          Equal.trans(Bool,
            Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
            Bool.and(Lifetime.sig_at(last, loop, s, t), False{}),
            False{},
            Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, s, t), x),
              Lifetime.sig_at(last, loop, nr, t), False{}, hnr0),
            Lifetime.bool_and_false_r(Lifetime.sig_at(last, loop, s, t))))
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, snr, t), False{},
        Bool.and(Lifetime.sig_at(last, loop, nr, t),
          Lifetime.until_within(last, loop, nr, snr, f, 1n+t)),
        False{},
        hsnr0,
        Equal.cong(Bool, Bool,
          x => Bool.and(x, Lifetime.until_within(last, loop, nr, snr, f, 1n+t)),
          Lifetime.sig_at(last, loop, nr, t), False{}, hnr0))
    case 1n+dp 0n:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
      Logic.false_eq_true_absurd(hd,
        {Lifetime.until_within(last, loop, nr, snr, 0n, t) ==
         any_before(last, loop, s, 1n+dp, t) : Bool})
    case 1n+dp 1n+f:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
      +hnrt: {Lifetime.sig_at(last, loop, nr, t) == True{} : Bool} =
        Logic.and_left(
          Lifetime.sig_at(last, loop, nr, t),
          Lifetime.all_before(last, loop, nr, dp, 1n+t),
          h_first)
      +hrest: {Lifetime.all_before(last, loop, nr, dp, 1n+t) == True{} : Bool} =
        Logic.and_right(
          Lifetime.sig_at(last, loop, nr, t),
          Lifetime.all_before(last, loop, nr, dp, 1n+t),
          h_first)
      +hsnrt: {Lifetime.sig_at(last, loop, snr, t) == Lifetime.sig_at(last, loop, s, t) : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, snr, t),
          Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
          Lifetime.sig_at(last, loop, s, t),
          Lifetime.sig_at_and(last, loop, s, nr, t),
          Equal.trans(Bool,
            Bool.and(Lifetime.sig_at(last, loop, s, t), Lifetime.sig_at(last, loop, nr, t)),
            Bool.and(Lifetime.sig_at(last, loop, s, t), True{}),
            Lifetime.sig_at(last, loop, s, t),
            Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, s, t), x),
              Lifetime.sig_at(last, loop, nr, t), True{}, hnrt),
            Lifetime.bool_and_true_r(Lifetime.sig_at(last, loop, s, t))))
      +hclose_next: {Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, r, t, dp)),
          h_close)
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, snr, t),
        Lifetime.sig_at(last, loop, s, t),
        Bool.and(Lifetime.sig_at(last, loop, nr, t),
          Lifetime.until_within(last, loop, nr, snr, f, 1n+t)),
        any_before(last, loop, s, dp, 1n+t),
        hsnrt,
        Equal.trans(Bool,
          Bool.and(Lifetime.sig_at(last, loop, nr, t),
            Lifetime.until_within(last, loop, nr, snr, f, 1n+t)),
          Lifetime.until_within(last, loop, nr, snr, f, 1n+t),
          any_before(last, loop, s, dp, 1n+t),
          Equal.cong(Bool, Bool,
            x => Bool.and(x, Lifetime.until_within(last, loop, nr, snr, f, 1n+t)),
            Lifetime.sig_at(last, loop, nr, t), True{}, hnrt),
          until_not_r_before_close(last, loop, s, r, dp, f, 1n+t, hd, hclose_next, hrest)))

# Outer until reduction: (a U r) == all_before(a, d, t) before first close r at t+d.
def until_before_close_all(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Lifetime.Sig(last), +r: Lifetime.Sig(last),
    +d: Nat, +fuel: Nat, +t: Nat, +hd: NatLib.Le(d, fuel),
    +h_close: {Lifetime.sig_at(last, loop, r, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, r), d, t) == True{} : Bool}) ->
    {Lifetime.until_within(last, loop, a, r, fuel, t) ==
     Lifetime.all_before(last, loop, a, d, t) : Bool}:
  match d fuel:
    case 0n 0n:
      Equal.trans(Bool,
        Lifetime.sig_at(last, loop, r, t),
        Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
        True{},
        Equal.sym(Bool,
          Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
          Lifetime.sig_at(last, loop, r, t),
          sig_at_add_zero(last, loop, r, t)),
        h_close)
    case 0n 1n+f:
      +hr0: {Lifetime.sig_at(last, loop, r, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, t),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, r, t),
            sig_at_add_zero(last, loop, r, t)),
          h_close)
      Equal.cong(Bool, Bool,
        x => Bool.or(x, Bool.and(Lifetime.sig_at(last, loop, a, t),
               Lifetime.until_within(last, loop, a, r, f, 1n+t))),
        Lifetime.sig_at(last, loop, r, t), True{}, hr0)
    case 1n+dp 0n:
      Logic.false_eq_true_absurd(hd,
        {Lifetime.until_within(last, loop, a, r, 0n, t) ==
         Lifetime.all_before(last, loop, a, 1n+dp, t) : Bool})
    case 1n+dp 1n+f:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +hnrt: {Lifetime.sig_at(last, loop, nr, t) == True{} : Bool} =
        Logic.and_left(
          Lifetime.sig_at(last, loop, nr, t),
          Lifetime.all_before(last, loop, nr, dp, 1n+t),
          h_first)
      +hrt: {Lifetime.sig_at(last, loop, r, t) == False{} : Bool} =
        sig_of_not_true(last, loop, r, t, hnrt)
      +hrest: {Lifetime.all_before(last, loop, nr, dp, 1n+t) == True{} : Bool} =
        Logic.and_right(
          Lifetime.sig_at(last, loop, nr, t),
          Lifetime.all_before(last, loop, nr, dp, 1n+t),
          h_first)
      +hclose_next: {Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, r, t, dp)),
          h_close)
      Equal.trans(Bool,
        Bool.or(Lifetime.sig_at(last, loop, r, t),
          Bool.and(Lifetime.sig_at(last, loop, a, t),
            Lifetime.until_within(last, loop, a, r, f, 1n+t))),
        Bool.and(Lifetime.sig_at(last, loop, a, t),
          Lifetime.until_within(last, loop, a, r, f, 1n+t)),
        Bool.and(Lifetime.sig_at(last, loop, a, t),
          Lifetime.all_before(last, loop, a, dp, 1n+t)),
        Equal.cong(Bool, Bool,
          x => Bool.or(x, Bool.and(Lifetime.sig_at(last, loop, a, t),
                 Lifetime.until_within(last, loop, a, r, f, 1n+t))),
          Lifetime.sig_at(last, loop, r, t), False{}, hrt),
        Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, a, t), x),
          Lifetime.until_within(last, loop, a, r, f, 1n+t),
          Lifetime.all_before(last, loop, a, dp, 1n+t),
          until_before_close_all(last, loop, a, r, dp, f, 1n+t, hd, hclose_next, hrest)))

def resp_clause_at(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last), +r: Lifetime.Sig(last), +t: Nat) ->
    {Lifetime.sig_at(last, loop, resp_clause_sig(last, loop, p, s, r), t) ==
     Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
       Lifetime.until_at(last, loop, Lifetime.sig_not(last, r),
         Lifetime.sig_and(last, s, Lifetime.sig_not(last, r)), t)) : Bool}:
  +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
  +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
  +lu_sig: Lifetime.Sig(last) =
    Lifetime.life_until_sig(last, loop, Lifetime.sig_const(last, True{}), nr, snr)
  Equal.trans(Bool,
    Lifetime.sig_at(last, loop, Lifetime.sig_or(last, Lifetime.sig_not(last, p), lu_sig), t),
    Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, p), t),
      Lifetime.sig_at(last, loop, lu_sig, t)),
    Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
      Lifetime.until_at(last, loop, nr, snr, t)),
    Lifetime.sig_at_or(last, loop, Lifetime.sig_not(last, p), lu_sig, t),
    Equal.trans(Bool,
      Bool.or(Lifetime.sig_at(last, loop, Lifetime.sig_not(last, p), t),
        Lifetime.sig_at(last, loop, lu_sig, t)),
      Bool.or(Bool.not(Lifetime.sig_at(last, loop, p, t)),
        Lifetime.until_at(last, loop, nr, snr, t)),
      Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
        Lifetime.until_at(last, loop, nr, snr, t)),
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, Lifetime.sig_not(last, p), t),
        Bool.not(Lifetime.sig_at(last, loop, p, t)),
        Lifetime.sig_at(last, loop, lu_sig, t),
        Lifetime.until_at(last, loop, nr, snr, t),
        Lifetime.sig_at_not(last, loop, p, t),
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, lu_sig, t),
          Lifetime.life_until(last, loop, Lifetime.sig_const(last, True{}), nr, snr, t),
          Lifetime.until_at(last, loop, nr, snr, t),
          Lifetime.sig_at_life_until_sig(last, loop, Lifetime.sig_const(last, True{}), nr, snr, t),
          Lifetime.life_until_true(last, loop, nr, snr, t))),
      Equal.sym(Bool,
        Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
          Lifetime.until_at(last, loop, nr, snr, t)),
        Bool.or(Bool.not(Lifetime.sig_at(last, loop, p, t)),
          Lifetime.until_at(last, loop, nr, snr, t)),
        Lifetime.imp_eq_or_not(Lifetime.sig_at(last, loop, p, t),
          Lifetime.until_at(last, loop, nr, snr, t)))))

def all_before_resp_clause(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last), +r: Lifetime.Sig(last),
    +d: Nat, +t: Nat, +hd: NatLib.Le(d, last),
    +h_close: {Lifetime.sig_at(last, loop, r, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, r), d, t) == True{} : Bool}) ->
    {Lifetime.all_before(last, loop, resp_clause_sig(last, loop, p, s, r), d, t) ==
     every_trigger_responded_before(last, loop, p, s, d, t) : Bool}:
  match d:
    case 0n: {==}
    case 1n+dp:
      +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, r)
      +snr: Lifetime.Sig(last) = Lifetime.sig_and(last, s, nr)
      +rc: Lifetime.Sig(last) = resp_clause_sig(last, loop, p, s, r)
      +hrest: {Lifetime.all_before(last, loop, nr, dp, 1n+t) == True{} : Bool} =
        Logic.and_right(
          Lifetime.sig_at(last, loop, nr, t),
          Lifetime.all_before(last, loop, nr, dp, 1n+t),
          h_first)
      +hclose_next: {Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, r, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, r, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, r, t, dp)),
          h_close)
      Lifetime.bool_and_congr(
        Lifetime.sig_at(last, loop, rc, t),
        Logic.imp_bool(Lifetime.sig_at(last, loop, p, t), any_before(last, loop, s, 1n+dp, t)),
        Lifetime.all_before(last, loop, rc, dp, 1n+t),
        every_trigger_responded_before(last, loop, p, s, dp, 1n+t),
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, rc, t),
          Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
            Lifetime.until_at(last, loop, nr, snr, t)),
          Logic.imp_bool(Lifetime.sig_at(last, loop, p, t), any_before(last, loop, s, 1n+dp, t)),
          resp_clause_at(last, loop, p, s, r, t),
          Equal.cong(Bool, Bool, x => Logic.imp_bool(Lifetime.sig_at(last, loop, p, t), x),
            Lifetime.until_at(last, loop, nr, snr, t),
            any_before(last, loop, s, 1n+dp, t),
            until_not_r_before_close(last, loop, s, r, 1n+dp, last, t, hd, h_close, h_first))),
        all_before_resp_clause(last, loop, p, s, r, dp, 1n+t,
          le_of_succ_le(dp, last, hd), hclose_next, hrest))

# D2 characterization (a): signal-level response interval theorem
# matching Clafer/Behavioral/Patterns.lean::response_interval.
# [proof->req~behavioral-patterns~1]
def response_interval(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last), +r: Lifetime.Sig(last),
    +d: Nat, +t: Nat, +hd: NatLib.Le(d, last),
    +h_close: {Lifetime.sig_at(last, loop, r, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, r), d, t) == True{} : Bool}) ->
    {Lifetime.life_until(last, loop, Lifetime.sig_const(last, True{}),
       resp_clause_sig(last, loop, p, s, r), r, t) ==
     every_trigger_responded_before(last, loop, p, s, d, t) : Bool}:
  +rc: Lifetime.Sig(last) = resp_clause_sig(last, loop, p, s, r)
  Equal.trans(Bool,
    Lifetime.life_until(last, loop, Lifetime.sig_const(last, True{}), rc, r, t),
    Lifetime.until_at(last, loop, rc, r, t),
    every_trigger_responded_before(last, loop, p, s, d, t),
    Lifetime.life_until_true(last, loop, rc, r, t),
    Equal.trans(Bool,
      Lifetime.until_at(last, loop, rc, r, t),
      Lifetime.all_before(last, loop, rc, d, t),
      every_trigger_responded_before(last, loop, p, s, d, t),
      until_before_close_all(last, loop, rc, r, d, last, t, hd, h_close, h_first),
      all_before_resp_clause(last, loop, p, s, r, d, t, hd, h_close, h_first)))

# A single unresponded trigger at offset `k` before `k + (1n+rem)` refutes `every_trigger_responded_before`.
# [proof->req~behavioral-patterns~1]
def unresponded_trigger_refutes(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last),
    +k: Nat, +rem: Nat, +t: Nat,
    hp_k: {Lifetime.sig_at(last, loop, p, Nat.add(t, k)) == True{} : Bool},
    hs_none: {any_before(last, loop, s, 1n+rem, Nat.add(t, k)) == False{} : Bool}) ->
    {every_trigger_responded_before(last, loop, p, s, Nat.add(k, 1n+rem), t) == False{} : Bool}:
  match k:
    case 0n:
      +hpt: {Lifetime.sig_at(last, loop, p, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, p, t),
          Lifetime.sig_at(last, loop, p, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, p, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, p, t),
            sig_at_add_zero(last, loop, p, t)),
          hp_k)
      +hsn: {any_before(last, loop, s, 1n+rem, t) == False{} : Bool} =
        Equal.trans(Bool,
          any_before(last, loop, s, 1n+rem, t),
          any_before(last, loop, s, 1n+rem, Nat.add(t, 0n)),
          False{},
          Equal.cong(Nat, Bool, x => any_before(last, loop, s, 1n+rem, x),
            t, Nat.add(t, 0n), Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t))),
          hs_none)
      Equal.cong(Bool, Bool,
        x => Bool.and(x, every_trigger_responded_before(last, loop, p, s, rem, 1n+t)),
        Logic.imp_bool(Lifetime.sig_at(last, loop, p, t), any_before(last, loop, s, 1n+rem, t)),
        False{},
        Lifetime.bool_imp_congr(
          Lifetime.sig_at(last, loop, p, t), True{},
          any_before(last, loop, s, 1n+rem, t), False{},
          hpt, hsn))
    case 1n+kp:
      +hp_next: {Lifetime.sig_at(last, loop, p, Nat.add(1n+t, kp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, p, Nat.add(1n+t, kp)),
          Lifetime.sig_at(last, loop, p, Nat.add(t, 1n+kp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, p, Nat.add(t, 1n+kp)),
            Lifetime.sig_at(last, loop, p, Nat.add(1n+t, kp)),
            sig_at_add_succ(last, loop, p, t, kp)),
          hp_k)
      +hs_next: {any_before(last, loop, s, 1n+rem, Nat.add(1n+t, kp)) == False{} : Bool} =
        Equal.trans(Bool,
          any_before(last, loop, s, 1n+rem, Nat.add(1n+t, kp)),
          any_before(last, loop, s, 1n+rem, Nat.add(t, 1n+kp)),
          False{},
          Equal.cong(Nat, Bool, x => any_before(last, loop, s, 1n+rem, x),
            Nat.add(1n+t, kp), Nat.add(t, 1n+kp),
            Equal.sym(Nat, Nat.add(t, 1n+kp), Nat.add(1n+t, kp), NatLib.add_succ_r(t, kp))),
          hs_none)
      +hd_val: Bool =
        Logic.imp_bool(Lifetime.sig_at(last, loop, p, t),
          any_before(last, loop, s, 1n+Nat.add(kp, 1n+rem), t))
      Equal.trans(Bool,
        Bool.and(hd_val, every_trigger_responded_before(last, loop, p, s, Nat.add(kp, 1n+rem), 1n+t)),
        Bool.and(hd_val, False{}),
        False{},
        Equal.cong(Bool, Bool, x => Bool.and(hd_val, x),
          every_trigger_responded_before(last, loop, p, s, Nat.add(kp, 1n+rem), 1n+t),
          False{},
          unresponded_trigger_refutes(last, loop, p, s, kp, rem, 1n+t, hp_next, hs_next)),
        Lifetime.bool_and_false_r(hd_val))

# D2 characterization (b): signal-level first-opener theorem
# matching Clafer/Behavioral/Patterns.lean::first_opener.
def first_opener_within(+last: Nat, +loop: FinLib.At(1n+last),
    +q: Lifetime.Sig(last), +prop: Lifetime.Sig(last),
    +d: Nat, +fuel: Nat, +t: Nat, +hd: NatLib.Le(d, fuel),
    +h_open: {Lifetime.sig_at(last, loop, q, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, q), d, t) == True{} : Bool}) ->
    {Lifetime.until_within(last, loop,
       Lifetime.sig_not(last, q), Lifetime.sig_and(last, q, prop), fuel, t) ==
     Lifetime.sig_at(last, loop, prop, Nat.add(t, d)) : Bool}:
  match d fuel:
    case 0n 0n:
      +qp: Lifetime.Sig(last) = Lifetime.sig_and(last, q, prop)
      +hq0: {Lifetime.sig_at(last, loop, q, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, q, t),
          Lifetime.sig_at(last, loop, q, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, q, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, q, t),
            sig_at_add_zero(last, loop, q, t)),
          h_open)
      +hqp0: {Lifetime.sig_at(last, loop, qp, t) == Lifetime.sig_at(last, loop, prop, t) : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, qp, t),
          Bool.and(Lifetime.sig_at(last, loop, q, t), Lifetime.sig_at(last, loop, prop, t)),
          Lifetime.sig_at(last, loop, prop, t),
          Lifetime.sig_at_and(last, loop, q, prop, t),
          Equal.cong(Bool, Bool, x => Bool.and(x, Lifetime.sig_at(last, loop, prop, t)),
            Lifetime.sig_at(last, loop, q, t), True{}, hq0))
      +hprop0: {Lifetime.sig_at(last, loop, prop, t) ==
                Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)) : Bool} =
        Equal.sym(Bool,
          Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)),
          Lifetime.sig_at(last, loop, prop, t),
          sig_at_add_zero(last, loop, prop, t))
      Equal.trans(Bool,
        Lifetime.sig_at(last, loop, qp, t),
        Lifetime.sig_at(last, loop, prop, t),
        Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)),
        hqp0, hprop0)
    case 0n 1n+f:
      +nq: Lifetime.Sig(last) = Lifetime.sig_not(last, q)
      +qp: Lifetime.Sig(last) = Lifetime.sig_and(last, q, prop)
      +hq0: {Lifetime.sig_at(last, loop, q, t) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, q, t),
          Lifetime.sig_at(last, loop, q, Nat.add(t, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, q, Nat.add(t, 0n)),
            Lifetime.sig_at(last, loop, q, t),
            sig_at_add_zero(last, loop, q, t)),
          h_open)
      +hnq0: {Lifetime.sig_at(last, loop, nq, t) == False{} : Bool} =
        sig_not_at_eq(last, loop, q, t, True{}, hq0)
      +hqp0: {Lifetime.sig_at(last, loop, qp, t) == Lifetime.sig_at(last, loop, prop, t) : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, qp, t),
          Bool.and(Lifetime.sig_at(last, loop, q, t), Lifetime.sig_at(last, loop, prop, t)),
          Lifetime.sig_at(last, loop, prop, t),
          Lifetime.sig_at_and(last, loop, q, prop, t),
          Equal.cong(Bool, Bool, x => Bool.and(x, Lifetime.sig_at(last, loop, prop, t)),
            Lifetime.sig_at(last, loop, q, t), True{}, hq0))
      +hprop0: {Lifetime.sig_at(last, loop, prop, t) ==
                Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)) : Bool} =
        Equal.sym(Bool,
          Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)),
          Lifetime.sig_at(last, loop, prop, t),
          sig_at_add_zero(last, loop, prop, t))
      Equal.trans(Bool,
        Bool.or(Lifetime.sig_at(last, loop, qp, t),
          Bool.and(Lifetime.sig_at(last, loop, nq, t),
            Lifetime.until_within(last, loop, nq, qp, f, 1n+t))),
        Bool.or(Lifetime.sig_at(last, loop, prop, t), False{}),
        Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)),
        Lifetime.bool_or_congr(
          Lifetime.sig_at(last, loop, qp, t),
          Lifetime.sig_at(last, loop, prop, t),
          Bool.and(Lifetime.sig_at(last, loop, nq, t),
            Lifetime.until_within(last, loop, nq, qp, f, 1n+t)),
          False{},
          hqp0,
          Equal.cong(Bool, Bool,
            x => Bool.and(x, Lifetime.until_within(last, loop, nq, qp, f, 1n+t)),
            Lifetime.sig_at(last, loop, nq, t), False{}, hnq0)),
        Equal.trans(Bool,
          Bool.or(Lifetime.sig_at(last, loop, prop, t), False{}),
          Lifetime.sig_at(last, loop, prop, t),
          Lifetime.sig_at(last, loop, prop, Nat.add(t, 0n)),
          Lifetime.bool_or_false_r(Lifetime.sig_at(last, loop, prop, t)),
          hprop0))
    case 1n+dp 0n:
      +nq: Lifetime.Sig(last) = Lifetime.sig_not(last, q)
      +qp: Lifetime.Sig(last) = Lifetime.sig_and(last, q, prop)
      Logic.false_eq_true_absurd(hd,
        {Lifetime.until_within(last, loop, nq, qp, 0n, t) ==
         Lifetime.sig_at(last, loop, prop, Nat.add(t, 1n+dp)) : Bool})
    case 1n+dp 1n+f:
      +nq: Lifetime.Sig(last) = Lifetime.sig_not(last, q)
      +qp: Lifetime.Sig(last) = Lifetime.sig_and(last, q, prop)
      +hnqt: {Lifetime.sig_at(last, loop, nq, t) == True{} : Bool} =
        Logic.and_left(
          Lifetime.sig_at(last, loop, nq, t),
          Lifetime.all_before(last, loop, nq, dp, 1n+t),
          h_first)
      +hqt: {Lifetime.sig_at(last, loop, q, t) == False{} : Bool} =
        sig_of_not_true(last, loop, q, t, hnqt)
      +hrest: {Lifetime.all_before(last, loop, nq, dp, 1n+t) == True{} : Bool} =
        Logic.and_right(
          Lifetime.sig_at(last, loop, nq, t),
          Lifetime.all_before(last, loop, nq, dp, 1n+t),
          h_first)
      +hqpt: {Lifetime.sig_at(last, loop, qp, t) == False{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, qp, t),
          Bool.and(Lifetime.sig_at(last, loop, q, t), Lifetime.sig_at(last, loop, prop, t)),
          False{},
          Lifetime.sig_at_and(last, loop, q, prop, t),
          Equal.cong(Bool, Bool, x => Bool.and(x, Lifetime.sig_at(last, loop, prop, t)),
            Lifetime.sig_at(last, loop, q, t), False{}, hqt))
      +hopen_next: {Lifetime.sig_at(last, loop, q, Nat.add(1n+t, dp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, q, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, q, Nat.add(t, 1n+dp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, q, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, q, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, q, t, dp)),
          h_open)
      Equal.trans(Bool,
        Bool.or(Lifetime.sig_at(last, loop, qp, t),
          Bool.and(Lifetime.sig_at(last, loop, nq, t),
            Lifetime.until_within(last, loop, nq, qp, f, 1n+t))),
        Lifetime.until_within(last, loop, nq, qp, f, 1n+t),
        Lifetime.sig_at(last, loop, prop, Nat.add(t, 1n+dp)),
        Lifetime.bool_or_congr(
          Lifetime.sig_at(last, loop, qp, t), False{},
          Bool.and(Lifetime.sig_at(last, loop, nq, t),
            Lifetime.until_within(last, loop, nq, qp, f, 1n+t)),
          Lifetime.until_within(last, loop, nq, qp, f, 1n+t),
          hqpt,
          Equal.cong(Bool, Bool,
            x => Bool.and(x, Lifetime.until_within(last, loop, nq, qp, f, 1n+t)),
            Lifetime.sig_at(last, loop, nq, t), True{}, hnqt)),
        Equal.trans(Bool,
          Lifetime.until_within(last, loop, nq, qp, f, 1n+t),
          Lifetime.sig_at(last, loop, prop, Nat.add(1n+t, dp)),
          Lifetime.sig_at(last, loop, prop, Nat.add(t, 1n+dp)),
          first_opener_within(last, loop, q, prop, dp, f, 1n+t, hd, hopen_next, hrest),
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, prop, Nat.add(t, 1n+dp)),
            Lifetime.sig_at(last, loop, prop, Nat.add(1n+t, dp)),
            sig_at_add_succ(last, loop, prop, t, dp))))

# [proof->req~behavioral-patterns~1]
def first_opener(+last: Nat, +loop: FinLib.At(1n+last),
    +q: Lifetime.Sig(last), +prop: Lifetime.Sig(last),
    +d: Nat, +t: Nat, +hd: NatLib.Le(d, last),
    +h_open: {Lifetime.sig_at(last, loop, q, Nat.add(t, d)) == True{} : Bool},
    +h_first: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, q), d, t) == True{} : Bool}) ->
    {Lifetime.life_until(last, loop, Lifetime.sig_const(last, True{}),
       Lifetime.sig_not(last, q), Lifetime.sig_and(last, q, prop), t) ==
     Lifetime.sig_at(last, loop, prop, Nat.add(t, d)) : Bool}:
  +nq: Lifetime.Sig(last) = Lifetime.sig_not(last, q)
  +qp: Lifetime.Sig(last) = Lifetime.sig_and(last, q, prop)
  Equal.trans(Bool,
    Lifetime.life_until(last, loop, Lifetime.sig_const(last, True{}), nq, qp, t),
    Lifetime.until_at(last, loop, nq, qp, t),
    Lifetime.sig_at(last, loop, prop, Nat.add(t, d)),
    Lifetime.life_until_true(last, loop, nq, qp, t),
    first_opener_within(last, loop, q, prop, d, last, t, hd, h_open, h_first))

# Weak-until refutation helper: if `p` occurs at `k + dp` with no `s` on [k, k + dp],
# then (!p W s) evaluates to False{} at `k`.
def weak_until_not_p_s_false_within(+last: Nat, +loop: FinLib.At(1n+last),
    +p: Lifetime.Sig(last), +s: Lifetime.Sig(last),
    +dp: Nat, +fuel: Nat, +k: Nat, +hdp: NatLib.Le(dp, fuel),
    +hp_at: {Lifetime.sig_at(last, loop, p, Nat.add(k, dp)) == True{} : Bool},
    +hs_none: {Lifetime.all_before(last, loop, Lifetime.sig_not(last, s), 1n+dp, k) == True{} : Bool}) ->
    {Lifetime.weak_until_within(last, loop, Lifetime.sig_not(last, p), s, fuel, k) == False{} : Bool}:
  match dp fuel:
    case 0n 0n:
      +np: Lifetime.Sig(last) = Lifetime.sig_not(last, p)
      +ns: Lifetime.Sig(last) = Lifetime.sig_not(last, s)
      +hpk: {Lifetime.sig_at(last, loop, p, k) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, p, k),
          Lifetime.sig_at(last, loop, p, Nat.add(k, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, p, Nat.add(k, 0n)),
            Lifetime.sig_at(last, loop, p, k),
            sig_at_add_zero(last, loop, p, k)),
          hp_at)
      +hnpk: {Lifetime.sig_at(last, loop, np, k) == False{} : Bool} =
        sig_not_at_eq(last, loop, p, k, True{}, hpk)
      +hsk: {Lifetime.sig_at(last, loop, s, k) == False{} : Bool} =
        sig_of_not_true(last, loop, s, k,
          Logic.and_left(Lifetime.sig_at(last, loop, ns, k), True{}, hs_none))
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, s, k), False{},
        Lifetime.sig_at(last, loop, np, k), False{},
        hsk, hnpk)
    case 0n 1n+f:
      +np: Lifetime.Sig(last) = Lifetime.sig_not(last, p)
      +ns: Lifetime.Sig(last) = Lifetime.sig_not(last, s)
      +hpk: {Lifetime.sig_at(last, loop, p, k) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, p, k),
          Lifetime.sig_at(last, loop, p, Nat.add(k, 0n)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, p, Nat.add(k, 0n)),
            Lifetime.sig_at(last, loop, p, k),
            sig_at_add_zero(last, loop, p, k)),
          hp_at)
      +hnpk: {Lifetime.sig_at(last, loop, np, k) == False{} : Bool} =
        sig_not_at_eq(last, loop, p, k, True{}, hpk)
      +hsk: {Lifetime.sig_at(last, loop, s, k) == False{} : Bool} =
        sig_of_not_true(last, loop, s, k,
          Logic.and_left(Lifetime.sig_at(last, loop, ns, k), True{}, hs_none))
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, s, k), False{},
        Bool.and(Lifetime.sig_at(last, loop, np, k),
          Lifetime.weak_until_within(last, loop, np, s, f, 1n+k)),
        False{},
        hsk,
        Equal.cong(Bool, Bool,
          x => Bool.and(x, Lifetime.weak_until_within(last, loop, np, s, f, 1n+k)),
          Lifetime.sig_at(last, loop, np, k), False{}, hnpk))
    case 1n+dpp 0n:
      +np: Lifetime.Sig(last) = Lifetime.sig_not(last, p)
      Logic.false_eq_true_absurd(hdp,
        {Lifetime.weak_until_within(last, loop, np, s, 0n, k) == False{} : Bool})
    case 1n+dpp 1n+f:
      +np: Lifetime.Sig(last) = Lifetime.sig_not(last, p)
      +ns: Lifetime.Sig(last) = Lifetime.sig_not(last, s)
      +hsk: {Lifetime.sig_at(last, loop, s, k) == False{} : Bool} =
        sig_of_not_true(last, loop, s, k,
          Logic.and_left(
            Lifetime.sig_at(last, loop, ns, k),
            Lifetime.all_before(last, loop, ns, 1n+dpp, 1n+k),
            hs_none))
      +hs_rest: {Lifetime.all_before(last, loop, ns, 1n+dpp, 1n+k) == True{} : Bool} =
        Logic.and_right(
          Lifetime.sig_at(last, loop, ns, k),
          Lifetime.all_before(last, loop, ns, 1n+dpp, 1n+k),
          hs_none)
      +hp_next: {Lifetime.sig_at(last, loop, p, Nat.add(1n+k, dpp)) == True{} : Bool} =
        Equal.trans(Bool,
          Lifetime.sig_at(last, loop, p, Nat.add(1n+k, dpp)),
          Lifetime.sig_at(last, loop, p, Nat.add(k, 1n+dpp)),
          True{},
          Equal.sym(Bool,
            Lifetime.sig_at(last, loop, p, Nat.add(k, 1n+dpp)),
            Lifetime.sig_at(last, loop, p, Nat.add(1n+k, dpp)),
            sig_at_add_succ(last, loop, p, k, dpp)),
          hp_at)
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, loop, s, k), False{},
        Bool.and(Lifetime.sig_at(last, loop, np, k),
          Lifetime.weak_until_within(last, loop, np, s, f, 1n+k)),
        False{},
        hsk,
        Equal.trans(Bool,
          Bool.and(Lifetime.sig_at(last, loop, np, k),
            Lifetime.weak_until_within(last, loop, np, s, f, 1n+k)),
          Bool.and(Lifetime.sig_at(last, loop, np, k), False{}),
          False{},
          Equal.cong(Bool, Bool, x => Bool.and(Lifetime.sig_at(last, loop, np, k), x),
            Lifetime.weak_until_within(last, loop, np, s, f, 1n+k), False{},
            weak_until_not_p_s_false_within(last, loop, p, s, dpp, f, 1n+k, hdp, hp_next, hs_rest)),
          Lifetime.bool_and_false_r(Lifetime.sig_at(last, loop, np, k))))

# ---------------------------------------------------------------------------
# 6. Pattern-expansion D2 corollaries and combined Law 9
# ---------------------------------------------------------------------------

# Direct `pattern_expand` characterization (a):
# Under SBetween{q, r} on a permanent parent, if `q` opens at `t`, `r` closes first at `t + (1n+d)`,
# and some trigger in [t, t + (1n+d)) goes unresponded, then `pattern_expand(PFollow{s, p}, SBetween{q, r})`
# evaluates to False{} at `t`.
# [proof->req~behavioral-patterns~1]
def follow_between_unresponded_false(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +aq: Formula.AtomRef, +ar: Formula.AtomRef,
    +ap: Formula.AtomRef, +as: Formula.AtomRef,
    +d: Nat, +t: Nat,
    +hp: {ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    +hd: NatLib.Le(1n+d, last),
    +hq: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
            Formula.eval_atom_sig(n, nu, last, ctx, env, aq), t) == True{} : Bool},
    +hr_close: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                  Formula.eval_atom_sig(n, nu, last, ctx, env, ar), Nat.add(t, 1n+d)) ==
                True{} : Bool},
    +hr_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                  Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, ar)),
                  1n+d, t) == True{} : Bool},
    +hunresp: {every_trigger_responded_before(last, ctx_loop(n, nu, last, ctx),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, ap),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, as),
                 1n+d, t) == False{} : Bool}) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       pattern_expand(PFollow{Formula.FAtom{as}, Formula.FAtom{ap}},
         SBetween{Formula.FAtom{aq}, Formula.FAtom{ar}}), t) == False{} : Bool}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  +T: Lifetime.Sig(last) = Lifetime.sig_const(last, True{})
  +sq: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, aq)
  +sr: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, ar)
  +sp: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, ap)
  +ss: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, as)
  +nr: Lifetime.Sig(last) = Lifetime.sig_not(last, sr)
  +body_true: Lifetime.Sig(last) =
    Lifetime.sig_or(last,
      Lifetime.sig_or(last,
        Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
        Lifetime.life_always_sig(last, lp, T, nr)),
      Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr))
  +pat: PatKind = PFollow{Formula.FAtom{as}, Formula.FAtom{ap}}
  +sc: Scope = SBetween{Formula.FAtom{aq}, Formula.FAtom{ar}}
  # Step 1: rewrite eval_sig(pattern_expand) to pattern_meaning_sig, then P -> T.
  +h_meaning: {Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)) ==
               Lifetime.life_always_sig(last, lp, T, body_true) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)),
      pattern_meaning_sig(n, nu, last, ctx, True{}, env, pat, sc),
      Lifetime.life_always_sig(last, lp, T, body_true),
      pattern_expand_agrees_all_30(n, nu, last, ctx, True{}, env, pat, sc),
      Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
        p_sig => Lifetime.life_always_sig(last, lp, p_sig,
          Lifetime.sig_or(last,
            Lifetime.sig_or(last,
              Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
              Lifetime.life_always_sig(last, lp, p_sig, nr)),
            Lifetime.life_until_sig(last, lp, p_sig,
              Lifetime.sig_or(last, Lifetime.sig_not(last, sp),
                Lifetime.life_until_sig(last, lp, p_sig, nr, Lifetime.sig_and(last, ss, nr))),
              sr))),
        P, T, hp))
  # Step 2: evaluate the premise negative components to False{} at t.
  +hnqt: {Lifetime.sig_at(last, lp, Lifetime.sig_not(last, sq), t) == False{} : Bool} =
    sig_not_at_eq(last, lp, sq, t, True{}, hq)
  +hrt: {Lifetime.sig_at(last, lp, sr, t) == False{} : Bool} =
    sig_of_not_true(last, lp, sr, t,
      Logic.and_left(
        Lifetime.sig_at(last, lp, nr, t),
        Lifetime.all_before(last, lp, nr, d, 1n+t),
        hr_first))
  +h_nqr: {Lifetime.sig_at(last, lp, Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr), t) ==
           False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr), t),
      Bool.or(Lifetime.sig_at(last, lp, Lifetime.sig_not(last, sq), t),
        Lifetime.sig_at(last, lp, sr, t)),
      False{},
      Lifetime.sig_at_or(last, lp, Lifetime.sig_not(last, sq), sr, t),
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, lp, Lifetime.sig_not(last, sq), t), False{},
        Lifetime.sig_at(last, lp, sr, t), False{},
        hnqt, hrt))
  +h_g_nr: {Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nr), t) ==
            False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nr), t),
      Lifetime.life_always(last, lp, T, nr, t),
      False{},
      Lifetime.sig_at_life_always_sig(last, lp, T, nr, t),
      Equal.trans(Bool,
        Lifetime.life_always(last, lp, T, nr, t),
        Lifetime.always_at(last, lp, nr, t),
        False{},
        Lifetime.life_always_true(last, lp, nr, t),
        always_within_false_at(last, lp, nr, 1n+d, last, t, hd,
          sig_not_at_eq(last, lp, sr, Nat.add(t, 1n+d), True{}, hr_close))))
  +h_prem: {Lifetime.sig_at(last, lp,
              Lifetime.sig_or(last,
                Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
                Lifetime.life_always_sig(last, lp, T, nr)), t) == False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Lifetime.sig_or(last,
          Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
          Lifetime.life_always_sig(last, lp, T, nr)), t),
      Bool.or(
        Lifetime.sig_at(last, lp, Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr), t),
        Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nr), t)),
      False{},
      Lifetime.sig_at_or(last, lp,
        Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
        Lifetime.life_always_sig(last, lp, T, nr), t),
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, lp, Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr), t), False{},
        Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nr), t), False{},
        h_nqr, h_g_nr))
  # Step 3: evaluate the conclusion to False{} via `response_interval`.
  +h_conc: {Lifetime.sig_at(last, lp,
              Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr), t) ==
            False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr), t),
      Lifetime.life_until(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr, t),
      False{},
      Lifetime.sig_at_life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr, t),
      Equal.trans(Bool,
        Lifetime.life_until(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr, t),
        every_trigger_responded_before(last, lp, sp, ss, 1n+d, t),
        False{},
        response_interval(last, lp, sp, ss, sr, 1n+d, t, hd, hr_close, hr_first),
        hunresp))
  # Step 4: combine premise + conclusion at t, then refute outer G.
  +h_body_t: {Lifetime.sig_at(last, lp, body_true, t) == False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, body_true, t),
      Bool.or(
        Lifetime.sig_at(last, lp,
          Lifetime.sig_or(last,
            Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
            Lifetime.life_always_sig(last, lp, T, nr)), t),
        Lifetime.sig_at(last, lp,
          Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr), t)),
      False{},
      Lifetime.sig_at_or(last, lp,
        Lifetime.sig_or(last,
          Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
          Lifetime.life_always_sig(last, lp, T, nr)),
        Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr), t),
      Lifetime.bool_or_congr(
        Lifetime.sig_at(last, lp,
          Lifetime.sig_or(last,
            Lifetime.sig_or(last, Lifetime.sig_not(last, sq), sr),
            Lifetime.life_always_sig(last, lp, T, nr)), t), False{},
        Lifetime.sig_at(last, lp,
          Lifetime.life_until_sig(last, lp, T, resp_clause_sig(last, lp, sp, ss, sr), sr), t), False{},
        h_prem, h_conc))
  +h_body_t0: {Lifetime.sig_at(last, lp, body_true, Nat.add(t, 0n)) == False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, body_true, Nat.add(t, 0n)),
      Lifetime.sig_at(last, lp, body_true, t),
      False{},
      sig_at_add_zero(last, lp, body_true, t),
      h_body_t)
  Equal.trans(Bool,
    Lifetime.sig_at(last, lp, Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)), t),
    Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, body_true), t),
    False{},
    Equal.cong(Lifetime.Sig(last), Bool, x => Lifetime.sig_at(last, lp, x, t),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)),
      Lifetime.life_always_sig(last, lp, T, body_true),
      h_meaning),
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, body_true), t),
      Lifetime.life_always(last, lp, T, body_true, t),
      False{},
      Lifetime.sig_at_life_always_sig(last, lp, T, body_true, t),
      Equal.trans(Bool,
        Lifetime.life_always(last, lp, T, body_true, t),
        Lifetime.always_at(last, lp, body_true, t),
        False{},
        Lifetime.life_always_true(last, lp, body_true, t),
        always_within_false_at(last, lp, body_true, 0n, last, t, {==}, h_body_t0))))

# Specialized late-trigger corollary: trigger `p` at `t + k` with `r` at `t + k + (1n+rem)`
# and no response `s` in [t + k, t + k + (1n+rem)) refutes `pattern_expand(PFollow{s, p}, SBetween{q, r})`.
# [proof->req~behavioral-patterns~1]
def follow_between_late_trigger_false(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +aq: Formula.AtomRef, +ar: Formula.AtomRef,
    +ap: Formula.AtomRef, +as: Formula.AtomRef,
    +k: Nat, +rem: Nat, +t: Nat,
    +hp: {ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    +hd: NatLib.Le(1n+Nat.add(k, rem), last),
    +hq: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
            Formula.eval_atom_sig(n, nu, last, ctx, env, aq), t) == True{} : Bool},
    +hr_close: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                  Formula.eval_atom_sig(n, nu, last, ctx, env, ar),
                  Nat.add(t, 1n+Nat.add(k, rem))) == True{} : Bool},
    +hr_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                  Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, ar)),
                  1n+Nat.add(k, rem), t) == True{} : Bool},
    +hp_k: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
              Formula.eval_atom_sig(n, nu, last, ctx, env, ap), Nat.add(t, k)) == True{} : Bool},
    +hs_none: {any_before(last, ctx_loop(n, nu, last, ctx),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, as),
                 1n+rem, Nat.add(t, k)) == False{} : Bool}) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       pattern_expand(PFollow{Formula.FAtom{as}, Formula.FAtom{ap}},
         SBetween{Formula.FAtom{aq}, Formula.FAtom{ar}}), t) == False{} : Bool}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +sp: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, ap)
  +ss: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, as)
  +hunresp: {every_trigger_responded_before(last, lp, sp, ss, 1n+Nat.add(k, rem), t) == False{} : Bool} =
    Equal.trans(Bool,
      every_trigger_responded_before(last, lp, sp, ss, 1n+Nat.add(k, rem), t),
      every_trigger_responded_before(last, lp, sp, ss, Nat.add(k, 1n+rem), t),
      False{},
      Equal.cong(Nat, Bool, x => every_trigger_responded_before(last, lp, sp, ss, x, t),
        1n+Nat.add(k, rem), Nat.add(k, 1n+rem),
        Equal.sym(Nat, Nat.add(k, 1n+rem), 1n+Nat.add(k, rem), NatLib.add_succ_r(k, rem))),
      unresponded_trigger_refutes(last, lp, sp, ss, k, rem, t, hp_k, hs_none))
  follow_between_unresponded_false(n, nu, last, ctx, env, aq, ar, ap, as,
    Nat.add(k, rem), t, hp, hd, hq, hr_close, hr_first, hunresp)

# Direct `pattern_expand` characterization (b):
# Under SAfter{q} on a permanent parent, `pattern_expand(PPrecede{s, p}, SAfter{FAtom{aq}})`
# pins strictly to the FIRST opener `q` at `t + dq` and equals `(!p W s)` at `t + dq`
# (regardless of any repeated opener `q` at later times).
# [proof->req~behavioral-patterns~1]
def precede_after_pins_first_opener(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +aq: Formula.AtomRef, +s: Formula.SourceFormula, +p: Formula.SourceFormula,
    +dq: Nat, +t: Nat,
    +hp: {ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    +hdq: NatLib.Le(dq, last),
    +hq_open: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, aq), Nat.add(t, dq)) == True{} : Bool},
    +hq_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                  Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, aq)),
                  dq, t) == True{} : Bool}) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       pattern_expand(PPrecede{s, p}, SAfter{Formula.FAtom{aq}}), t) ==
     Formula.eval_at(n, nu, last, ctx, True{}, env,
       Formula.FWeakUntil{Formula.FNot{p}, s}, Nat.add(t, dq)) : Bool}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  +T: Lifetime.Sig(last) = Lifetime.sig_const(last, True{})
  +sq: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, aq)
  +nq: Lifetime.Sig(last) = Lifetime.sig_not(last, sq)
  +np_sig: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, False{}, env, p)
  +s_sig: Lifetime.Sig(last) = Formula.eval_sig(n, nu, last, ctx, True{}, env, s)
  +wu_sig_P: Lifetime.Sig(last) = Lifetime.life_weak_until_sig(last, lp, P, np_sig, s_sig)
  +wu_sig_T: Lifetime.Sig(last) = Lifetime.life_weak_until_sig(last, lp, T, np_sig, s_sig)
  +pat: PatKind = PPrecede{s, p}
  +sc: Scope = SAfter{Formula.FAtom{aq}}
  +h_meaning: {Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)) ==
               Lifetime.sig_or(last,
                 Lifetime.life_always_sig(last, lp, T, nq),
                 Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))) :
               Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)),
      pattern_meaning_sig(n, nu, last, ctx, True{}, env, pat, sc),
      Lifetime.sig_or(last,
        Lifetime.life_always_sig(last, lp, T, nq),
        Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))),
      pattern_expand_agrees_all_30(n, nu, last, ctx, True{}, env, pat, sc),
      Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
        p_sig => Lifetime.sig_or(last,
          Lifetime.life_always_sig(last, lp, p_sig, nq),
          Lifetime.life_until_sig(last, lp, p_sig, nq,
            Lifetime.sig_and(last, sq,
              Lifetime.life_weak_until_sig(last, lp, p_sig, np_sig, s_sig)))),
        P, T, hp))
  +h_g_nq: {Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nq), t) == False{} : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nq), t),
      Lifetime.life_always(last, lp, T, nq, t),
      False{},
      Lifetime.sig_at_life_always_sig(last, lp, T, nq, t),
      Equal.trans(Bool,
        Lifetime.life_always(last, lp, T, nq, t),
        Lifetime.always_at(last, lp, nq, t),
        False{},
        Lifetime.life_always_true(last, lp, nq, t),
        always_within_false_at(last, lp, nq, dq, last, t, hdq,
          sig_not_at_eq(last, lp, sq, Nat.add(t, dq), True{}, hq_open))))
  +h_u_op: {Lifetime.sig_at(last, lp,
              Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T)), t) ==
            Lifetime.sig_at(last, lp, wu_sig_T, Nat.add(t, dq)) : Bool} =
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T)), t),
      Lifetime.life_until(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T), t),
      Lifetime.sig_at(last, lp, wu_sig_T, Nat.add(t, dq)),
      Lifetime.sig_at_life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T), t),
      first_opener(last, lp, sq, wu_sig_T, dq, t, hdq, hq_open, hq_first))
  +h_wu_eq: {wu_sig_T ==
             Formula.eval_sig(n, nu, last, ctx, True{}, env,
               Formula.FWeakUntil{Formula.FNot{p}, s}) : Lifetime.Sig(last)} =
    Equal.trans(Lifetime.Sig(last),
      wu_sig_T, wu_sig_P,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{Formula.FNot{p}, s}),
      Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
        p_sig => Lifetime.life_weak_until_sig(last, lp, p_sig, np_sig, s_sig),
        T, P, Equal.sym(Lifetime.Sig(last), P, T, hp)),
      Equal.sym(Lifetime.Sig(last),
        Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{Formula.FNot{p}, s}),
        wu_sig_P,
        eval_sig_weak_until(n, nu, last, ctx, True{}, env, Formula.FNot{p}, s)))
  Equal.trans(Bool,
    Lifetime.sig_at(last, lp, Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)), t),
    Lifetime.sig_at(last, lp,
      Lifetime.sig_or(last,
        Lifetime.life_always_sig(last, lp, T, nq),
        Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))), t),
    Lifetime.sig_at(last, lp,
      Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{Formula.FNot{p}, s}),
      Nat.add(t, dq)),
    Equal.cong(Lifetime.Sig(last), Bool, x => Lifetime.sig_at(last, lp, x, t),
      Formula.eval_sig(n, nu, last, ctx, True{}, env, pattern_expand(pat, sc)),
      Lifetime.sig_or(last,
        Lifetime.life_always_sig(last, lp, T, nq),
        Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))),
      h_meaning),
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Lifetime.sig_or(last,
          Lifetime.life_always_sig(last, lp, T, nq),
          Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))), t),
      Lifetime.sig_at(last, lp, wu_sig_T, Nat.add(t, dq)),
      Lifetime.sig_at(last, lp,
        Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{Formula.FNot{p}, s}),
        Nat.add(t, dq)),
      Equal.trans(Bool,
        Lifetime.sig_at(last, lp,
          Lifetime.sig_or(last,
            Lifetime.life_always_sig(last, lp, T, nq),
            Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T))), t),
        Bool.or(
          Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nq), t),
          Lifetime.sig_at(last, lp,
            Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T)), t)),
        Lifetime.sig_at(last, lp, wu_sig_T, Nat.add(t, dq)),
        Lifetime.sig_at_or(last, lp,
          Lifetime.life_always_sig(last, lp, T, nq),
          Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T)), t),
        Lifetime.bool_or_congr(
          Lifetime.sig_at(last, lp, Lifetime.life_always_sig(last, lp, T, nq), t), False{},
          Lifetime.sig_at(last, lp,
            Lifetime.life_until_sig(last, lp, T, nq, Lifetime.sig_and(last, sq, wu_sig_T)), t),
          Lifetime.sig_at(last, lp, wu_sig_T, Nat.add(t, dq)),
          h_g_nq, h_u_op)),
      Equal.cong(Lifetime.Sig(last), Bool, x => Lifetime.sig_at(last, lp, x, Nat.add(t, dq)),
        wu_sig_T,
        Formula.eval_sig(n, nu, last, ctx, True{}, env, Formula.FWeakUntil{Formula.FNot{p}, s}),
        h_wu_eq)))

# Specialized first-opener refutation corollary: if `p` occurs at `(t + dq) + dp`
# without `s` on [t + dq, (t + dq) + dp], then `pattern_expand(PPrecede{s, p}, SAfter{q})`
# evaluates to False{} at `t` regardless of any later repeated opener `q`.
# [proof->req~behavioral-patterns~1]
def precede_after_p_before_s_false(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +aq: Formula.AtomRef, +ap: Formula.AtomRef, +as: Formula.AtomRef,
    +dq: Nat, +dp: Nat, +t: Nat,
    +hp: {ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    +hdq: NatLib.Le(dq, last),
    +hq_open: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, aq), Nat.add(t, dq)) == True{} : Bool},
    +hq_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                  Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, aq)),
                  dq, t) == True{} : Bool},
    +hdp: NatLib.Le(dp, last),
    +hp_at: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
               Formula.eval_atom_sig(n, nu, last, ctx, env, ap),
               Nat.add(Nat.add(t, dq), dp)) == True{} : Bool},
    +hs_none: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                 Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, as)),
                 1n+dp, Nat.add(t, dq)) == True{} : Bool}) ->
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       pattern_expand(PPrecede{Formula.FAtom{as}, Formula.FAtom{ap}},
         SAfter{Formula.FAtom{aq}}), t) == False{} : Bool}:
  +lp: FinLib.At(1n+last) = ctx_loop(n, nu, last, ctx)
  +P: Lifetime.Sig(last) = ctx_parent(n, nu, last, ctx, env)
  +T: Lifetime.Sig(last) = Lifetime.sig_const(last, True{})
  +sp: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, ap)
  +ss: Lifetime.Sig(last) = Formula.eval_atom_sig(n, nu, last, ctx, env, as)
  +np: Lifetime.Sig(last) = Lifetime.sig_not(last, sp)
  +k: Nat = Nat.add(t, dq)
  Equal.trans(Bool,
    Formula.eval_at(n, nu, last, ctx, True{}, env,
      pattern_expand(PPrecede{Formula.FAtom{as}, Formula.FAtom{ap}},
        SAfter{Formula.FAtom{aq}}), t),
    Formula.eval_at(n, nu, last, ctx, True{}, env,
      Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}}, k),
    False{},
    precede_after_pins_first_opener(n, nu, last, ctx, env, aq,
      Formula.FAtom{as}, Formula.FAtom{ap}, dq, t, hp, hdq, hq_open, hq_first),
    Equal.trans(Bool,
      Lifetime.sig_at(last, lp,
        Formula.eval_sig(n, nu, last, ctx, True{}, env,
          Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}}), k),
      Lifetime.sig_at(last, lp, Lifetime.life_weak_until_sig(last, lp, T, np, ss), k),
      False{},
      Equal.cong(Lifetime.Sig(last), Bool, x => Lifetime.sig_at(last, lp, x, k),
        Formula.eval_sig(n, nu, last, ctx, True{}, env,
          Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}}),
        Lifetime.life_weak_until_sig(last, lp, T, np, ss),
        Equal.trans(Lifetime.Sig(last),
          Formula.eval_sig(n, nu, last, ctx, True{}, env,
            Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}}),
          Lifetime.life_weak_until_sig(last, lp, P, np, ss),
          Lifetime.life_weak_until_sig(last, lp, T, np, ss),
          eval_sig_weak_until(n, nu, last, ctx, True{}, env,
            Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}),
          Equal.cong(Lifetime.Sig(last), Lifetime.Sig(last),
            p_sig => Lifetime.life_weak_until_sig(last, lp, p_sig, np, ss),
            P, T, hp))),
      Equal.trans(Bool,
        Lifetime.sig_at(last, lp, Lifetime.life_weak_until_sig(last, lp, T, np, ss), k),
        Lifetime.life_weak_until(last, lp, T, np, ss, k),
        False{},
        Lifetime.sig_at_life_weak_until_sig(last, lp, T, np, ss, k),
        Equal.trans(Bool,
          Lifetime.life_weak_until(last, lp, T, np, ss, k),
          Lifetime.weak_until_at(last, lp, np, ss, k),
          False{},
          Lifetime.life_weak_until_true(last, lp, np, ss, k),
          weak_until_not_p_s_false_within(last, lp, sp, ss, dp, last, k, hdp, hp_at, hs_none)))))

# Law 9: Combined D2 characterization over arbitrary finite-lasso signals:
#   (a) response_interval on `pattern_expand(PFollow{s, p}, SBetween{q1, r})`
#   (b) first_opener pinning on `pattern_expand(PPrecede{s, p}, SAfter{q2})`
# [proof->req~behavioral-patterns~1]
def pattern_response_interval_and_first_opener(+n: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +env: Environment.ListEnv<nu>,
    +aq_between: Formula.AtomRef, +ar: Formula.AtomRef,
    +ap: Formula.AtomRef, +as: Formula.AtomRef,
    +aq_after: Formula.AtomRef,
    +dr: Nat, +dq: Nat, +t: Nat,
    +hp: {ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    +hdr: NatLib.Le(1n+dr, last),
    +hq_b: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
              Formula.eval_atom_sig(n, nu, last, ctx, env, aq_between), t) == True{} : Bool},
    +hr_close: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                  Formula.eval_atom_sig(n, nu, last, ctx, env, ar), Nat.add(t, 1n+dr)) ==
                True{} : Bool},
    +hr_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                  Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, ar)),
                  1n+dr, t) == True{} : Bool},
    +hunresp: {every_trigger_responded_before(last, ctx_loop(n, nu, last, ctx),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, ap),
                 Formula.eval_atom_sig(n, nu, last, ctx, env, as),
                 1n+dr, t) == False{} : Bool},
    +hdq: NatLib.Le(dq, last),
    +hq_a_open: {Lifetime.sig_at(last, ctx_loop(n, nu, last, ctx),
                   Formula.eval_atom_sig(n, nu, last, ctx, env, aq_after), Nat.add(t, dq)) ==
                 True{} : Bool},
    +hq_a_first: {Lifetime.all_before(last, ctx_loop(n, nu, last, ctx),
                    Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, aq_after)),
                    dq, t) == True{} : Bool}) ->
    Logic.And(
      {Formula.eval_at(n, nu, last, ctx, True{}, env,
         pattern_expand(PFollow{Formula.FAtom{as}, Formula.FAtom{ap}},
           SBetween{Formula.FAtom{aq_between}, Formula.FAtom{ar}}), t) == False{} : Bool},
      {Formula.eval_at(n, nu, last, ctx, True{}, env,
         pattern_expand(PPrecede{Formula.FAtom{as}, Formula.FAtom{ap}},
           SAfter{Formula.FAtom{aq_after}}), t) ==
       Formula.eval_at(n, nu, last, ctx, True{}, env,
         Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}},
         Nat.add(t, dq)) : Bool}):
  (follow_between_unresponded_false(n, nu, last, ctx, env,
     aq_between, ar, ap, as, dr, t, hp, hdr, hq_b, hr_close, hr_first, hunresp),
   precede_after_pins_first_opener(n, nu, last, ctx, env,
     aq_after, Formula.FAtom{as}, Formula.FAtom{ap}, dq, t, hp, hdq, hq_a_open, hq_a_first))
