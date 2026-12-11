import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Integers.bend as Integers
import ../Observation/References.bend as Refs
import ../Observation/Partial.bend as Partial

# Behavioral model properties, assertions vs. scenarios, and absent-reference
# / pending-value-obligation laws
# (Juodisius et al. §§4.5, 5 Definitions 2–5, §6.1; errata T2, T5–T7, T9, T11;
# accepted reading in issue #168).
# Canonical Lean references:
#   Clafer/Behavioral/{Properties,AbsentReference}.lean.

# ---------------------------------------------------------------------------
# 1. Constraints, finite candidate-trace models, assertions, and scenarios
# ---------------------------------------------------------------------------

# Resolved root and nested behavioral constraints (Properties.Constraint).
# [impl->req~behavioral-properties~1]
type Constraint<-nc: Nat> is Data:
  CRoot{+body: Partial.PFormula}
  CNested{+decl: FinLib.At(nc), +body: Partial.PFormula}

# Finite behavioral model pairing an effective core, a candidate trace family
# with partial observations, and attached constraints (Properties.Model).
# [impl->req~behavioral-properties~1]
type BehModel<-nc: Nat, -nu: Nat, -last: Nat> is Data:
  BehModel{
    +core: MCS.EffectiveCore<nc>,
    +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>,
    +constraints: List<&2, Constraint<nc>>
  }

def model_core(-nc: Nat, -nu: Nat, -last: Nat, m: BehModel<nc, nu, last>) -> MCS.EffectiveCore<nc>:
  match m:
    case BehModel{core, _, _}: core

def model_ctxs(-nc: Nat, -nu: Nat, -last: Nat, m: BehModel<nc, nu, last>) ->
    List<&2, Partial.PartCtx<nc, nu, last>>:
  match m:
    case BehModel{_, ctxs, _}: ctxs

def model_constraints(-nc: Nat, -nu: Nat, -last: Nat, m: BehModel<nc, nu, last>) ->
    List<&2, Constraint<nc>>:
  match m:
    case BehModel{_, _, cs}: cs

# Checks whether identity u is both live and in head[decl] at finite-lasso slot s.
# [impl->req~behavioral-properties~1]
# [impl->req~behavioral-snapshot-bridge~1]
def live_in_head_at_slot(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +decl: FinLib.At(nc), +s: FinLib.At(1n+last), +u: FinLib.At(nu)) -> Bool:
  +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
  +lv: FinLib.Vec(Bool, nu) =
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s)
  Bool.and(
    FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), decl), u),
    FinLib.get(Bool, nu, lv, u))

# Root evaluation of a partial formula at the synthetic root at time 0.
# [impl->req~behavioral-properties~1]
def root_holds_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +prop: Partial.PFormula) -> Bool:
  +r: FinLib.At(nu) =
    Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))
  Partial.satisfies_partial_at(nc, nu, last, pctx, True{}, Environment.closed_list_env(nu, r), prop, 0n)

def nested_at_slot_u(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +s: FinLib.At(1n+last), +u: FinLib.At(nu)) -> Bool:
  Logic.imp_bool(
    live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u),
    Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
      Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s)))

def nested_holds_us(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +s: FinLib.At(1n+last),
    +m: Nat, +us: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match us:
        case FinLib.Cell{u, tl}:
          Bool.and(nested_at_slot_u(nc, nu, last, pctx, decl, body, s, u),
            nested_holds_us(nc, nu, last, pctx, decl, body, s, k, tl))

def nested_holds_slots(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(nested_holds_us(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu)),
            nested_holds_slots(nc, nu, last, pctx, decl, body, k, tl))

# Constraint satisfaction on a partial observation trace context:
# CRoot checks root at t=0; CNested checks every live instance in head[decl] at every slot.
# [impl->req~behavioral-properties~1]
def constraint_holds_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +c: Constraint<nc>) -> Bool:
  match c:
    case CRoot{body}: root_holds_bool(nc, nu, last, pctx, body)
    case CNested{decl, body}:
      nested_holds_slots(nc, nu, last, pctx, decl, body, 1n+last, FinLib.indices(1n+last))

def all_constraints_hold_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +cs: List<&2, Constraint<nc>>) -> Bool:
  match cs:
    case Nil{}: True{}
    case c <> rest:
      Bool.and(constraint_holds_bool(nc, nu, last, pctx, c),
        all_constraints_hold_bool(nc, nu, last, pctx, rest))

# Model satisfaction for a single candidate context (Properties.Model.Satisfies).
# [impl->req~behavioral-properties~1]
def ctx_admits_model_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +constraints: List<&2, Constraint<nc>>,
    +pctx: Partial.PartCtx<nc, nu, last>) -> Bool:
  Bool.and(
    all_constraints_hold_bool(nc, nu, last, pctx, constraints),
    Trace.trace_valid_bool(nc, nu, last, core, Partial.part_trace(nc, nu, last, pctx)))

def model_asserts_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +prop: Partial.PFormula, +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) -> Bool:
  match ctxs:
    case Nil{}: True{}
    case pctx <> rest:
      Bool.and(
        Bool.or(root_holds_bool(nc, nu, last, pctx, prop),
          Bool.not(ctx_admits_model_bool(nc, nu, last, core, cs, pctx))),
        model_asserts_list(nc, nu, last, core, cs, prop, rest))

# Universal model assertion: every admitted trace satisfies prop at root t=0.
# [impl->req~behavioral-properties~1]
def model_asserts_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) -> Bool:
  match m:
    case BehModel{core, ctxs, cs}: model_asserts_list(nc, nu, last, core, cs, prop, ctxs)

def model_counterexample_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +prop: Partial.PFormula, +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) -> Bool:
  match ctxs:
    case Nil{}: False{}
    case pctx <> rest:
      Bool.or(
        Bool.and(Bool.not(root_holds_bool(nc, nu, last, pctx, prop)),
          ctx_admits_model_bool(nc, nu, last, core, cs, pctx)),
        model_counterexample_list(nc, nu, last, core, cs, prop, rest))

# Existential counterexample: classical Bool.not of interpreted root satisfaction,
# including strict partial definedness, never source PNot.
# [impl->req~behavioral-properties~1]
def model_counterexample_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) -> Bool:
  match m:
    case BehModel{core, ctxs, cs}: model_counterexample_list(nc, nu, last, core, cs, prop, ctxs)

def model_possible_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +prop: Partial.PFormula, +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) -> Bool:
  match ctxs:
    case Nil{}: False{}
    case pctx <> rest:
      Bool.or(
        Bool.and(root_holds_bool(nc, nu, last, pctx, prop),
          ctx_admits_model_bool(nc, nu, last, core, cs, pctx)),
        model_possible_list(nc, nu, last, core, cs, prop, rest))

# Existential scenario feasibility (Properties.Model.Possible).
# [impl->req~behavioral-properties~1]
def model_possible_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) -> Bool:
  match m:
    case BehModel{core, ctxs, cs}: model_possible_list(nc, nu, last, core, cs, prop, ctxs)

# Scenario extension prepends CRoot{prop} while retaining all model constraints.
# [impl->req~behavioral-properties~1]
def model_with_scenario(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) -> BehModel<nc, nu, last>:
  match m:
    case BehModel{core, ctxs, cs}: BehModel{core, ctxs, CRoot{prop} <> cs}

def model_has_admitted_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) -> Bool:
  match ctxs:
    case Nil{}: False{}
    case pctx <> rest:
      Bool.or(ctx_admits_model_bool(nc, nu, last, core, cs, pctx),
        model_has_admitted_list(nc, nu, last, core, cs, rest))

# Checks whether at least one candidate trace in m.ctxs is admitted by m.
# [impl->req~behavioral-properties~1]
def model_has_admitted_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>) -> Bool:
  match m:
    case BehModel{core, ctxs, cs}: model_has_admitted_list(nc, nu, last, core, cs, ctxs)

# ---------------------------------------------------------------------------
# 2. Laws 11, 12, and 13 (Properties.lean)
# ---------------------------------------------------------------------------

def and_split_use(+a: Bool, +b: Bool, -R: Type,
    h: {Bool.and(a, b) == True{} : Bool},
    f: {a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R:
  match a:
    case False{}: Logic.false_eq_true_absurd(h, R)
    case True{}: f({==})(h)

def not_or_not_eq_and(+rh: Bool, +adm: Bool) ->
    {Bool.and(Bool.not(rh), adm) == Bool.not(Bool.or(rh, Bool.not(adm))) : Bool}:
  match rh adm:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def counterexample_iff_not_asserts_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +prop: Partial.PFormula, +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) ->
    {model_counterexample_list(nc, nu, last, core, cs, prop, ctxs) ==
     Bool.not(model_asserts_list(nc, nu, last, core, cs, prop, ctxs)) : Bool}:
  match ctxs:
    case Nil{}: {==}
    case pctx <> rest:
      +adm: Bool = ctx_admits_model_bool(nc, nu, last, core, cs, pctx)
      +rh: Bool = root_holds_bool(nc, nu, last, pctx, prop)
      +ce_r: Bool = model_counterexample_list(nc, nu, last, core, cs, prop, rest)
      +as_r: Bool = model_asserts_list(nc, nu, last, core, cs, prop, rest)
      Equal.trans(Bool,
        Bool.or(Bool.and(Bool.not(rh), adm), ce_r),
        Bool.or(Bool.not(Bool.or(rh, Bool.not(adm))), Bool.not(as_r)),
        Bool.not(Bool.and(Bool.or(rh, Bool.not(adm)), as_r)),
        Lifetime.bool_or_congr(
          Bool.and(Bool.not(rh), adm), Bool.not(Bool.or(rh, Bool.not(adm))), ce_r, Bool.not(as_r),
          not_or_not_eq_and(rh, adm),
          counterexample_iff_not_asserts_list(nc, nu, last, core, cs, prop, rest)),
        Equal.sym(Bool,
          Bool.not(Bool.and(Bool.or(rh, Bool.not(adm)), as_r)),
          Bool.or(Bool.not(Bool.or(rh, Bool.not(adm))), Bool.not(as_r)),
          Lifetime.bool_not_and(Bool.or(rh, Bool.not(adm)), as_r)))

# Law 11: Counterexample existence is exact classical negation of model assertion
# (Properties.Model.counterexample_iff).
# [proof->req~behavioral-properties~1]
def counterexample_iff_not_asserts(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) ->
    {model_counterexample_bool(nc, nu, last, m, prop) ==
     Bool.not(model_asserts_bool(nc, nu, last, m, prop)) : Bool}:
  match m:
    case BehModel{core, ctxs, cs}:
      counterexample_iff_not_asserts_list(nc, nu, last, core, cs, prop, ctxs)

def and_assoc_l(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def possible_iff_with_scenario_list(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +cs: List<&2, Constraint<nc>>,
    +prop: Partial.PFormula, +ctxs: List<&2, Partial.PartCtx<nc, nu, last>>) ->
    {model_possible_list(nc, nu, last, core, cs, prop, ctxs) ==
     model_has_admitted_list(nc, nu, last, core, CRoot{prop} <> cs, ctxs) : Bool}:
  match ctxs:
    case Nil{}: {==}
    case pctx <> rest:
      +tv: Bool = Trace.trace_valid_bool(nc, nu, last, core, Partial.part_trace(nc, nu, last, pctx))
      +ac: Bool = all_constraints_hold_bool(nc, nu, last, pctx, cs)
      +rh: Bool = root_holds_bool(nc, nu, last, pctx, prop)
      Lifetime.bool_or_congr(
        Bool.and(rh, Bool.and(ac, tv)), Bool.and(Bool.and(rh, ac), tv),
        model_possible_list(nc, nu, last, core, cs, prop, rest),
        model_has_admitted_list(nc, nu, last, core, CRoot{prop} <> cs, rest),
        and_assoc_l(rh, ac, tv),
        possible_iff_with_scenario_list(nc, nu, last, core, cs, prop, rest))

# Law 12: Scenario feasibility equals admitting at least one trace after
# prepending CRoot{prop} (Properties.Model.possible_iff).
# [proof->req~behavioral-properties~1]
def possible_iff_with_scenario(+nc: Nat, +nu: Nat, +last: Nat,
    +m: BehModel<nc, nu, last>, +prop: Partial.PFormula) ->
    {model_possible_bool(nc, nu, last, m, prop) ==
     model_has_admitted_bool(nc, nu, last, model_with_scenario(nc, nu, last, m, prop)) : Bool}:
  match m:
    case BehModel{core, ctxs, cs}:
      possible_iff_with_scenario_list(nc, nu, last, core, cs, prop, ctxs)

def nested_holds_us_at(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +s: FinLib.At(1n+last),
    +m: Nat, +us: FinLib.Vec(FinLib.At(nu), m),
    +h: {nested_holds_us(nc, nu, last, pctx, decl, body, s, m, us) == True{} : Bool},
    +u: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, u, us) == True{} : Bool}) ->
    {nested_at_slot_u(nc, nu, last, pctx, decl, body, s, u) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {nested_at_slot_u(nc, nu, last, pctx, decl, body, s, u) == True{} : Bool})
    case 1n+k:
      match us:
        case FinLib.Cell{hd, tl}:
          +bhd: Bool = nested_at_slot_u(nc, nu, last, pctx, decl, body, s, hd)
          Span.or_split_use(FinLib.fin_eq(nu, u, hd), Span.vec_mem_fin(nu, k, u, tl),
            {nested_at_slot_u(nc, nu, last, pctx, decl, body, s, u) == True{} : Bool}, hmem,
            heq =>
              +eu: {u == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, u, hd, heq)
              %Equal.sym(FinLib.At(nu), u, hd, eu) :
                {nested_at_slot_u(nc, nu, last, pctx, decl, body, s, _) == True{} : Bool}
              Logic.and_left(bhd, nested_holds_us(nc, nu, last, pctx, decl, body, s, k, tl), h),
            hrest =>
              nested_holds_us_at(nc, nu, last, pctx, decl, body, s, k, tl,
                Logic.and_right(bhd, nested_holds_us(nc, nu, last, pctx, decl, body, s, k, tl), h),
                u, hrest))

def nested_holds_slots_at(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc), +body: Partial.PFormula,
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m),
    +h: {nested_holds_slots(nc, nu, last, pctx, decl, body, m, ss) == True{} : Bool},
    +s: FinLib.At(1n+last), +hmem: {Span.vec_mem_fin(1n+last, m, s, ss) == True{} : Bool}) ->
    {nested_holds_us(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {nested_holds_us(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu)) == True{} : Bool})
    case 1n+k:
      match ss:
        case FinLib.Cell{hd, tl}:
          +bhd: Bool = nested_holds_us(nc, nu, last, pctx, decl, body, hd, nu, FinLib.indices(nu))
          Span.or_split_use(FinLib.fin_eq(1n+last, s, hd), Span.vec_mem_fin(1n+last, k, s, tl),
            {nested_holds_us(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu)) == True{} : Bool},
            hmem,
            heq =>
              +es: {s == hd : FinLib.At(1n+last)} = FinLib.fin_eq_sound(1n+last, s, hd, heq)
              %Equal.sym(FinLib.At(1n+last), s, hd, es) :
                {nested_holds_us(nc, nu, last, pctx, decl, body, _, nu, FinLib.indices(nu)) == True{} : Bool}
              Logic.and_left(bhd, nested_holds_slots(nc, nu, last, pctx, decl, body, k, tl), h),
            hrest =>
              nested_holds_slots_at(nc, nu, last, pctx, decl, body, k, tl,
                Logic.and_right(bhd, nested_holds_slots(nc, nu, last, pctx, decl, body, k, tl), h),
                s, hrest))

# [proof->req~behavioral-properties~1]
def constraint_root_holds(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +body: Partial.PFormula) ->
    {constraint_holds_bool(nc, nu, last, pctx, CRoot{body}) ==
     Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
       Environment.closed_list_env(nu,
         Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))),
       body, 0n) : Bool}:
  {==}

# [proof->req~behavioral-properties~1]
def constraint_nested_holds(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +s: FinLib.At(1n+last), +u: FinLib.At(nu),
    +hnested: {constraint_holds_bool(nc, nu, last, pctx, CNested{decl, body}) == True{} : Bool},
    +hlive: {live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u) ==
             True{} : Bool}) ->
    {Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
       Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s)) == True{} : Bool}:
  +hs: {nested_holds_us(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu)) == True{} : Bool} =
    nested_holds_slots_at(nc, nu, last, pctx, decl, body, 1n+last, FinLib.indices(1n+last),
      hnested, s, Span.vec_mem_indices(1n+last, s))
  Logic.imp_sound(
    live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u),
    Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
      Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s)),
    nested_holds_us_at(nc, nu, last, pctx, decl, body, s, nu, FinLib.indices(nu),
      hs, u, Span.vec_mem_indices(nu, u)), hlive)

# Law 13: Root constraints evaluate directly at root t=0, and nested constraints
# enforce body on every live instance u in head[decl] at every slot s
# (Properties.Constraint.{root_holds,nested_holds}).
# [proof->req~behavioral-properties~1]
def constraint_root_and_nested_holds(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Partial.PFormula, +s: FinLib.At(1n+last), +u: FinLib.At(nu)) ->
    Logic.And(
      {constraint_holds_bool(nc, nu, last, pctx, CRoot{body}) ==
       Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
         Environment.closed_list_env(nu,
           Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))),
         body, 0n) : Bool},
      {Logic.imp_bool(
         Bool.and(
           constraint_holds_bool(nc, nu, last, pctx, CNested{decl, body}),
           live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u)),
         Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
           Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s))) == True{} : Bool}):
  +hc: Bool = constraint_holds_bool(nc, nu, last, pctx, CNested{decl, body})
  +hl: Bool = live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u)
  +hsat: Bool = Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
    Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s))
  (constraint_root_holds(nc, nu, last, pctx, body),
   Logic.imp_complete(Bool.and(hc, hl), hsat,
     hab => and_split_use(hc, hl, {hsat == True{} : Bool}, hab,
              h1 => h2 => constraint_nested_holds(nc, nu, last, pctx, decl, body, s, u, h1, h2))))

# ---------------------------------------------------------------------------
# 3. Absent reference semantics and pending value obligations (AbsentReference.lean)
# ---------------------------------------------------------------------------

# Relational inherited-dereference value check at a single observation state
# (AbsentReference.equalValue; never integer coercion).
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-inherited-reference-observation~1]
# [impl->req~behavioral-formula-denotation~1]
def equal_value_bool(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu)) -> Bool:
  Refs.inherited_deref(nc, nu, fam, cfg, d, h, v)

def obs_targets_of_head_go(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu),
    +m: Nat, +vs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match vs:
        case FinLib.Cell{v, tl}:
          FinLib.Cell{Refs.inherited_deref(nc, nu, fam, cfg, d, h, v),
            obs_targets_of_head_go(nc, nu, fam, cfg, d, h, k, tl)}

# Observed inherited-dereference target mask for a single (possibly captured) head h.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-environments~1]
def obs_targets_of_head(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  obs_targets_of_head_go(nc, nu, fam, cfg, d, h, nu, FinLib.indices(nu))

# Functional-deref check at head h: at most one observed inherited target.
# [impl->req~behavioral-reference-atoms~1]
def deref_functional_at(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu)) -> Bool:
  NatLib.is_le(FinLib.count_true(nu, obs_targets_of_head(nc, nu, fam, cfg, d, h)), 1n)

# Current-state observation config unfolded at natural time t.
# [impl->req~behavioral-snapshot-bridge~1]
def obs_at_time(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat) ->
    Refs.ObsConfig<nc, nu>:
  Refs.obs_of_slot(nc, nu, last, core, tr, Trace.slot_at(last, Trace.trace_loop(nc, nu, last, tr), t))

# Parent presence of identity h at natural time t (matches Trace.ParentPresent).
# [impl->req~behavioral-formula-denotation~1]
def parent_present_at(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +h: FinLib.At(nu), +t: Nat) -> Bool:
  +ids: Trace.Identities<nc, nu> = Trace.trace_ids(nc, nu, last, tr)
  Environment.parent_present_live(nu, Trace.live_mask_at(nc, nu, last, tr, t),
    FinLib.fin_eq(nu, h, Trace.ids_root(nc, nu, ids)),
    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), h))

# Value observation deref(d, h) == v at natural time t.
# [impl->req~behavioral-formula-denotation~1]
def equal_value_at_time(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat) -> Bool:
  equal_value_bool(nc, nu, MCS.core_family(nc, core), obs_at_time(nc, nu, last, core, tr, t), d, h, v)

# Parent-bounded X(deref(d, h) == v): cancels when parent is absent at t+1;
# otherwise requires h live at t+1 and inherited_deref(d, h, v) at t+1
# (AbsentReference.next_equalValue_iff).
# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-reference-atoms~1]
def next_equal_value_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat) -> Bool:
  Logic.imp_bool(parent_present_at(nc, nu, last, tr, h, 1n+t),
    equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t))

# Immediate single-step value transition: equal_value(t, v) => next_equal_value(t, w)
# (AbsentReference.valueTransition / valueTransition_iff).
# [impl->req~behavioral-transition-sugar~1]
def value_transition_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat) -> Bool:
  Logic.imp_bool(equal_value_at_time(nc, nu, last, core, tr, d, h, v, t),
    next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t))

# ---------------------------------------------------------------------------
# 4. Laws 14, 15, 16, and 17 (AbsentReference.lean)
# ---------------------------------------------------------------------------

def obs_targets_of_head_absent_go(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu),
    +habs: {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == False{} : Bool},
    +m: Nat, +vs: FinLib.Vec(FinLib.At(nu), m)) ->
    {obs_targets_of_head_go(nc, nu, fam, cfg, d, h, m, vs) == Groups.vec_false(m) :
     FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match vs:
        case FinLib.Cell{v, tl}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, k),
            Refs.inherited_deref(nc, nu, fam, cfg, d, h, v), False{},
            obs_targets_of_head_go(nc, nu, fam, cfg, d, h, k, tl), Groups.vec_false(k),
            Refs.absent_head_no_deref(nc, nu, fam, cfg, d, h, v, habs),
            obs_targets_of_head_absent_go(nc, nu, fam, cfg, d, h, habs, k, tl))

# Captured singleton head identity remains bound in env even when absent.
# [proof->req~behavioral-environments~1]
def captured_head_retained(+nu: Nat, +env: Environment.ListEnv<nu>, +h: FinLib.At(nu)) ->
    {Environment.lookup_list_env(nu, Environment.push_list_singleton(nu, env, h), 0n) ==
     Environment.singleton_mask(nu, h) : FinLib.Vec(Bool, nu)}:
  match env:
    case Environment.ListEnv{_, _}: {==}

# Law 14: An absent head h has no observed value and an empty captured-head
# dereference image (AbsentReference.{inherited_empty,captured_empty,direct_empty}).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-inherited-reference-observation~1]
# [proof->req~behavioral-environments~1]
def absent_deref_and_capture_empty(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu),
    +habs: {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == False{} : Bool}) ->
    Logic.And(
      {equal_value_bool(nc, nu, fam, cfg, d, h, v) == False{} : Bool},
      {obs_targets_of_head(nc, nu, fam, cfg, d, h) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}):
  (Refs.absent_head_no_deref(nc, nu, fam, cfg, d, h, v, habs),
   obs_targets_of_head_absent_go(nc, nu, fam, cfg, d, h, habs, nu, FinLib.indices(nu)))

def inherited_deref_requires_live_from(+nc: Nat, +nu: Nat, +cfg: Refs.ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +ow_res: Refs.OwnerResult<nc>,
    +hev: {Refs.inherited_deref_from(nc, nu, cfg, d, h, v, ow_res) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == True{} : Bool}:
  match ow_res:
    case Refs.NoOwner{}:
      Logic.false_eq_true_absurd(hev, {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == True{} : Bool})
    case Refs.FoundOwner{ow, _, _}:
      Logic.and_left(FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h),
        Bool.and(FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), v),
          Bool.and(Groups.in_head(nc, nu, Refs.obs_rel(nc, nu, cfg), d, h),
            Groups.deref_at(nc, nu, Refs.obs_rel(nc, nu, cfg), ow, h, v))), hev)

# [proof->req~behavioral-reference-atoms~1]
def equal_value_requires_live(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu),
    +hev: {equal_value_bool(nc, nu, fam, cfg, d, h, v) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == True{} : Bool}:
  inherited_deref_requires_live_from(nc, nu, cfg, d, h, v, Refs.lookup_owner(nc, fam, d), hev)

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
def next_equal_value_live_of(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +hnext: {next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t) == True{} : Bool}) ->
    Logic.And(
      {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == True{} : Bool},
      {equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t) == True{} : Bool}):
  +hev: {equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t) == True{} : Bool} =
    Logic.imp_sound(parent_present_at(nc, nu, last, tr, h, 1n+t),
      equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t), hnext, hpar)
  (equal_value_requires_live(nc, nu, MCS.core_family(nc, core),
     obs_at_time(nc, nu, last, core, tr, 1n+t), d, h, v, hev), hev)

# [proof->req~behavioral-reference-atoms~1]
def next_equal_value_absent_false(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +habs: {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == False{} : Bool}) ->
    {next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t) == False{} : Bool}:
  %Equal.sym(Bool, parent_present_at(nc, nu, last, tr, h, 1n+t), True{}, hpar) :
    {Logic.imp_bool(_, equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t)) == False{} : Bool}
  Refs.absent_head_no_deref(nc, nu, MCS.core_family(nc, core),
    obs_at_time(nc, nu, last, core, tr, 1n+t), d, h, v, habs)

# [proof->req~behavioral-formula-denotation~1]
def next_equal_value_cancel(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat,
    +hgone: {parent_present_at(nc, nu, last, tr, h, 1n+t) == False{} : Bool}) ->
    {next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t) == True{} : Bool}:
  %Equal.sym(Bool, parent_present_at(nc, nu, last, tr, h, 1n+t), False{}, hgone) :
    {Logic.imp_bool(_, equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t)) == True{} : Bool}
  {==}

# Law 15: Under a live parent at t+1, next_equal_value requires h live and
# equal_value at t+1; absence of h under a live parent falsifies it; absence of
# the parent cancels it (AbsentReference.{next_equalValue_live,absent,cancel}).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
def next_equal_value_requires_live(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat) ->
    Logic.And(
      {Logic.imp_bool(
         Bool.and(parent_present_at(nc, nu, last, tr, h, 1n+t),
           next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)),
         Bool.and(Trace.is_live_at(nc, nu, last, tr, 1n+t, h),
           equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t))) == True{} : Bool},
      Logic.And(
        {Logic.imp_bool(
           Bool.and(parent_present_at(nc, nu, last, tr, h, 1n+t),
             Bool.not(Trace.is_live_at(nc, nu, last, tr, 1n+t, h))),
           Bool.not(next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t))) == True{} : Bool},
        {Logic.imp_bool(Bool.not(parent_present_at(nc, nu, last, tr, h, 1n+t)),
           next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)) == True{} : Bool})):
  +par: Bool = parent_present_at(nc, nu, last, tr, h, 1n+t)
  +nxt: Bool = next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)
  +lv: Bool = Trace.is_live_at(nc, nu, last, tr, 1n+t, h)
  +ev: Bool = equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t)
  (Logic.imp_complete(Bool.and(par, nxt), Bool.and(lv, ev),
     hboth => and_split_use(par, nxt, {Bool.and(lv, ev) == True{} : Bool}, hboth,
       hpar => hnxt =>
         Span.and_elim({lv == True{} : Bool}, {ev == True{} : Bool}, {Bool.and(lv, ev) == True{} : Bool},
           next_equal_value_live_of(nc, nu, last, core, tr, d, h, v, t, hpar, hnxt),
           hl => he => Logic.and_join(lv, ev, hl, he)))),
   (Logic.imp_complete(Bool.and(par, Bool.not(lv)), Bool.not(nxt),
      hboth => and_split_use(par, Bool.not(lv), {Bool.not(nxt) == True{} : Bool}, hboth,
        hpar => hnlv =>
          Equal.cong(Bool, Bool, Bool.not, nxt, False{},
            next_equal_value_absent_false(nc, nu, last, core, tr, d, h, v, t,
              hpar, Logic.not_true_to_false(lv, hnlv))))),
    Logic.imp_complete(Bool.not(par), nxt,
      hnp => next_equal_value_cancel(nc, nu, last, core, tr, d, h, v, t,
               Logic.not_true_to_false(par, hnp)))))

def get_obs_targets_of_head_go(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu),
    +m: Nat, +vs: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, obs_targets_of_head_go(nc, nu, fam, cfg, d, h, m, vs), i) ==
     equal_value_bool(nc, nu, fam, cfg, d, h, FinLib.get(FinLib.At(nu), m, vs, i)) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, obs_targets_of_head_go(nc, nu, fam, cfg, d, h, 0n, vs), i) ==
         equal_value_bool(nc, nu, fam, cfg, d, h, FinLib.get(FinLib.At(nu), 0n, vs, i)) : Bool}, i)
    case 1n+k:
      match vs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_obs_targets_of_head_go(nc, nu, fam, cfg, d, h, k, tl, j)

def get_obs_targets_of_head(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: Refs.ObsConfig<nc, nu>, +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu)) ->
    {FinLib.get(Bool, nu, obs_targets_of_head(nc, nu, fam, cfg, d, h), v) ==
     equal_value_bool(nc, nu, fam, cfg, d, h, v) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, nu, obs_targets_of_head(nc, nu, fam, cfg, d, h), v),
    equal_value_bool(nc, nu, fam, cfg, d, h, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), v)),
    equal_value_bool(nc, nu, fam, cfg, d, h, v),
    get_obs_targets_of_head_go(nc, nu, fam, cfg, d, h, nu, FinLib.indices(nu), v),
    Equal.cong(FinLib.At(nu), Bool, u => equal_value_bool(nc, nu, fam, cfg, d, h, u),
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), v), v, Semantics.get_indices(nu, v)))

def singleton_hit_eq(+nu: Nat, +mask: FinLib.Vec(Bool, nu), +u: FinLib.At(nu), +v: FinLib.At(nu),
    +eqs: {mask == Semantics.singleton_mask(nu, u) : FinLib.Vec(Bool, nu)},
    +hv: {FinLib.get(Bool, nu, mask, v) == True{} : Bool}) -> {u == v : FinLib.At(nu)}:
  FinLib.fin_eq_sound(nu, u, v,
    Equal.trans(Bool, FinLib.fin_eq(nu, u, v),
      FinLib.get(Bool, nu, Semantics.singleton_mask(nu, u), v), True{},
      Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, u), v),
        FinLib.fin_eq(nu, u, v), Semantics.get_singleton_mask(nu, u, v)),
      Equal.trans(Bool, FinLib.get(Bool, nu, Semantics.singleton_mask(nu, u), v),
        FinLib.get(Bool, nu, mask, v), True{},
        Equal.cong(FinLib.Vec(Bool, nu), Bool, m => FinLib.get(Bool, nu, m, v),
          Semantics.singleton_mask(nu, u), mask,
          Equal.sym(FinLib.Vec(Bool, nu), mask, Semantics.singleton_mask(nu, u), eqs)), hv)))

def at_most_one_two_hits_eq(+nu: Nat, +mask: FinLib.Vec(Bool, nu),
    +v: FinLib.At(nu), +w: FinLib.At(nu), +hit: Semantics.AtMostOneHit<nu, mask>,
    +hv: {FinLib.get(Bool, nu, mask, v) == True{} : Bool},
    +hw: {FinLib.get(Bool, nu, mask, w) == True{} : Bool}) -> {v == w : FinLib.At(nu)}:
  match hit:
    case Semantics.ZeroHits{eqf}:
      +hfalse: {FinLib.get(Bool, nu, mask, v) == False{} : Bool} =
        Equal.trans(Bool, FinLib.get(Bool, nu, mask, v),
          FinLib.get(Bool, nu, Groups.vec_false(nu), v), False{},
          Equal.cong(FinLib.Vec(Bool, nu), Bool, m => FinLib.get(Bool, nu, m, v),
            mask, Groups.vec_false(nu), eqf), Semantics.get_vec_false(nu, v))
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, FinLib.get(Bool, nu, mask, v), True{},
          Equal.sym(Bool, FinLib.get(Bool, nu, mask, v), False{}, hfalse), hv),
        {v == w : FinLib.At(nu)})
    case Semantics.OneHit{u, eqs}:
      Equal.trans(FinLib.At(nu), v, u, w,
        Equal.sym(FinLib.At(nu), u, v, singleton_hit_eq(nu, mask, u, v, eqs, hv)),
        singleton_hit_eq(nu, mask, u, w, eqs, hw))

# [proof->req~behavioral-reference-atoms~1]
def next_distinct_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +hfunc: {deref_functional_at(nc, nu, MCS.core_family(nc, core),
               obs_at_time(nc, nu, last, core, tr, 1n+t), d, h) == True{} : Bool},
    +hv: {next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t) == True{} : Bool},
    +hw: {next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t) == True{} : Bool}) ->
    {v == w : FinLib.At(nu)}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +cfg: Refs.ObsConfig<nc, nu> = obs_at_time(nc, nu, last, core, tr, 1n+t)
  +mask: FinLib.Vec(Bool, nu) = obs_targets_of_head(nc, nu, fam, cfg, d, h)
  +hgv: {FinLib.get(Bool, nu, mask, v) == True{} : Bool} =
    Equal.trans(Bool, FinLib.get(Bool, nu, mask, v), equal_value_bool(nc, nu, fam, cfg, d, h, v), True{},
      get_obs_targets_of_head(nc, nu, fam, cfg, d, h, v),
      Logic.imp_sound(parent_present_at(nc, nu, last, tr, h, 1n+t),
        equal_value_bool(nc, nu, fam, cfg, d, h, v), hv, hpar))
  +hgw: {FinLib.get(Bool, nu, mask, w) == True{} : Bool} =
    Equal.trans(Bool, FinLib.get(Bool, nu, mask, w), equal_value_bool(nc, nu, fam, cfg, d, h, w), True{},
      get_obs_targets_of_head(nc, nu, fam, cfg, d, h, w),
      Logic.imp_sound(parent_present_at(nc, nu, last, tr, h, 1n+t),
        equal_value_bool(nc, nu, fam, cfg, d, h, w), hw, hpar))
  at_most_one_two_hits_eq(nu, mask, v, w, Semantics.at_most_one_sound(nu, mask, hfunc), hgv, hgw)

def next_disappearance_false_branch(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +lv: Bool, +hlv: {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == lv : Bool}) ->
    {Bool.and(next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t), Bool.not(lv)) == False{} : Bool}:
  match lv:
    case True{}: Lifetime.bool_and_false_r(next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t))
    case False{}:
      %Equal.sym(Bool, next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t), False{},
         next_equal_value_absent_false(nc, nu, last, core, tr, d, h, v, t, hpar, hlv)) :
        {Bool.and(_, True{}) == False{} : Bool}
      {==}

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
def next_disappearance_absurd(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +hnext: {next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t) == True{} : Bool},
    +habs: {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == False{} : Bool}) -> Empty:
  Logic.true_eq_false_empty(
    Equal.trans(Bool, True{}, next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t), False{},
      Equal.sym(Bool, next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t), True{}, hnext),
      next_equal_value_absent_false(nc, nu, last, core, tr, d, h, v, t, hpar, habs)))

# Law 16: Under a live parent and functional dereference at t+1, two next-value
# obligations on the same head must agree on their target (v == w), and a
# next-value obligation contradicts head disappearance at t+1
# (AbsentReference.{next_distinct_values,next_disappearance_contradiction}).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
def next_distinct_and_disappearance_contradiction(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat,
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool},
    +hfunc: {deref_functional_at(nc, nu, MCS.core_family(nc, core),
               obs_at_time(nc, nu, last, core, tr, 1n+t), d, h) == True{} : Bool}) ->
    Logic.And(
      {Logic.imp_bool(
         Bool.and(next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t),
           next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t)),
         FinLib.fin_eq(nu, v, w)) == True{} : Bool},
      {Bool.and(next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t),
         Bool.not(Trace.is_live_at(nc, nu, last, tr, 1n+t, h))) == False{} : Bool}):
  +nv: Bool = next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)
  +nw: Bool = next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t)
  (Logic.imp_complete(Bool.and(nv, nw), FinLib.fin_eq(nu, v, w),
     hboth => and_split_use(nv, nw, {FinLib.fin_eq(nu, v, w) == True{} : Bool}, hboth,
       hv => hw => FinLib.fin_eq_complete(nu, v, w,
         next_distinct_eq(nc, nu, last, core, tr, d, h, v, w, t, hpar, hfunc, hv, hw)))),
   next_disappearance_false_branch(nc, nu, last, core, tr, d, h, v, t, hpar,
     Trace.is_live_at(nc, nu, last, tr, 1n+t, h), {==}))

# Dividing by a coerced absent (empty) integer set yields None{} (absent_divisor).
# [proof->req~behavioral-reference-atoms~1]
def absent_divisor_none(+nu: Nat, +tags: FinLib.Vec(Integers.IntTag, nu), +a: IntLib.Integer) ->
    {Integers.eval_bin(Integers.BDiv{}, Some{a},
       Integers.coerce_int_set(nu, tags, Integers.vec_false(nu))) ==
     None{} : Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Maybe<&2, IntLib.Integer>,
     Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)),
     Some{Integers.int_zero()}, Integers.coerce_empty_zero(nu, tags)) :
    {Integers.eval_bin(Integers.BDiv{}, Some{a}, _) == None{} : Maybe<&2, IntLib.Integer>}
  Integers.divide_zero_none(a)

# Enabled value transition under a surviving parent keeps head h live at t+1
# (AbsentReference.valueTransition_live).
# [proof->req~behavioral-transition-sugar~1]
def value_transition_requires_live(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat,
    +hev: {equal_value_at_time(nc, nu, last, core, tr, d, h, v, t) == True{} : Bool},
    +htr: {value_transition_bool(nc, nu, last, core, tr, d, h, v, w, t) == True{} : Bool},
    +hpar: {parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool}) ->
    {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == True{} : Bool}:
  +hnext: {next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t) == True{} : Bool} =
    Logic.imp_sound(equal_value_at_time(nc, nu, last, core, tr, d, h, v, t),
      next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t), htr, hev)
  Span.and_elim(
    {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == True{} : Bool},
    {equal_value_at_time(nc, nu, last, core, tr, d, h, w, 1n+t) == True{} : Bool},
    {Trace.is_live_at(nc, nu, last, tr, 1n+t, h) == True{} : Bool},
    next_equal_value_live_of(nc, nu, last, core, tr, d, h, w, t, hpar, hnext),
    hl => _ => hl)

# A disabled value transition (absent head at t) holds vacuously without
# imposing any obligation at t+1.
# [proof->req~behavioral-transition-sugar~1]
def value_transition_absent_vacuous(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat,
    +habs: {Trace.is_live_at(nc, nu, last, tr, t, h) == False{} : Bool}) ->
    {value_transition_bool(nc, nu, last, core, tr, d, h, v, w, t) == True{} : Bool}:
  %Equal.sym(Bool, equal_value_at_time(nc, nu, last, core, tr, d, h, v, t), False{},
     Refs.absent_head_no_deref(nc, nu, MCS.core_family(nc, core),
       obs_at_time(nc, nu, last, core, tr, t), d, h, v, habs)) :
    {Logic.imp_bool(_, next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t)) == True{} : Bool}
  {==}

# Law 17: Coercing an empty/absent integer set yields Some{0} while dividing by
# zero yields None{}, separate from an enabled value transition keeping the
# observed head live at t+1 under a surviving parent
# (AbsentReference.{absent_arithmetic,absent_divisor,valueTransition_live}).
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-transition-sugar~1]
def absent_arithmetic_vs_value_transition(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +tags: FinLib.Vec(Integers.IntTag, nu), +a: IntLib.Integer,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +v: FinLib.At(nu), +w: FinLib.At(nu), +t: Nat) ->
    Logic.And(
      {Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)) ==
       Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>},
      Logic.And(
        {Integers.apply_bin(Integers.BDiv{}, a, Integers.int_zero()) ==
         None{} : Maybe<&2, IntLib.Integer>},
        {Logic.imp_bool(
           Bool.and(equal_value_at_time(nc, nu, last, core, tr, d, h, v, t),
             Bool.and(value_transition_bool(nc, nu, last, core, tr, d, h, v, w, t),
               parent_present_at(nc, nu, last, tr, h, 1n+t))),
           Trace.is_live_at(nc, nu, last, tr, 1n+t, h)) == True{} : Bool})):
  +ev: Bool = equal_value_at_time(nc, nu, last, core, tr, d, h, v, t)
  +vt: Bool = value_transition_bool(nc, nu, last, core, tr, d, h, v, w, t)
  +par: Bool = parent_present_at(nc, nu, last, tr, h, 1n+t)
  +lv: Bool = Trace.is_live_at(nc, nu, last, tr, 1n+t, h)
  (Integers.coerce_empty_zero(nu, tags),
   (Integers.divide_zero_none(a),
    Logic.imp_complete(Bool.and(ev, Bool.and(vt, par)), lv,
      hall => and_split_use(ev, Bool.and(vt, par), {lv == True{} : Bool}, hall,
        hev => hvp => and_split_use(vt, par, {lv == True{} : Bool}, hvp,
          hvt => hpar =>
            value_transition_requires_live(nc, nu, last, core, tr, d, h, v, w, t, hev, hvt, hpar))))))
