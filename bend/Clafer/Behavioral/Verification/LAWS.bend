import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../Observation/Partial.bend as Partial
import ../Patterns/Transitions.bend as Transitions
import ../Patterns/Patterns.bend as Patterns
import ./Lasso.bend as Lasso
import ./Orbit.bend as Orbit
import ./Machine.bend as Machine
import ./FiniteEval.bend as FiniteEval
import ./Composition.bend as Composition
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-11 Clafer/Behavioral/Verification semantic laws
# (22 laws matching bend/check.py::BEHAVIORAL_VERIFICATION_SPEC.laws).

# [proof->req~behavioral-lassos~1]
law loop_index_none_iff:
  for +nstates: Nat
  for +i: Nat
  {Lasso.is_none_at(nstates, Lasso.loop_index(nstates, i)) == NatLib.is_le(nstates, i) : Bool}

# [proof->req~behavioral-lassos~1]
law raw_admit_none_iff:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +r: Lasso.RawLasso<nc, nu, 1n+last>
  {Lasso.is_none_trace(nc, nu, last, Lasso.raw_admit(nc, nu, last, r)) ==
   Bool.or(NatLib.is_le(1n+last, Lasso.raw_loop_idx(nc, nu, 1n+last, r)),
     Bool.not(Lasso.raw_meta_ok(nc, nu, 1n+last, r))) : Bool}

# [proof->req~behavioral-lassos~1]
law lasso_clock_first:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +i: FinLib.At(1n+last)
  {Lasso.lclock_cur(last, Lasso.lasso_clock(last, loop, FinLib.fin_to_nat(1n+last, i))) == i :
   FinLib.At(1n+last)}

# [proof->req~behavioral-lassos~1]
law lasso_clock_add:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +t: Nat
  for +k: Nat
  {Lasso.lasso_clock(last, loop, Nat.add(t, k)) ==
   Lasso.clock_iter(last, loop, k, Lasso.lasso_clock(last, loop, t)) : Lasso.LClock<last>}

# [proof->req~behavioral-lassos~1]
law lasso_starts_ends_parent_agree:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +t: Nat
  for +x: FinLib.At(nu)
  Logic.And(
    {Lasso.clock_starts(nc, nu, last, tr,
       Lasso.lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
     Trace.starts_at(nc, nu, last, tr, t, x) : Bool},
    Logic.And(
      {Lasso.clock_ends(nc, nu, last, tr,
         Lasso.lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
       Trace.ends_at(nc, nu, last, tr, t, x) : Bool},
      {Lasso.clock_parent_present(nc, nu, last, tr,
         Lasso.lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
       Lasso.parent_present_at(nc, nu, last, tr, t, x) : Bool}))

# [proof->req~behavioral-lassos~1]
law lasso_valid_iff_unfold:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +t: Nat
  Logic.And(
    {Logic.imp_bool(Lasso.lasso_checks(nc, nu, last, core, tr),
       Lasso.unfolded_valid_at(nc, nu, last, core, tr, t)) == True{} : Bool},
    {Lasso.lasso_checks(nc, nu, last, core, tr) ==
     Lasso.unfolded_valid_all_slots(nc, nu, last, core, tr) : Bool})

# [proof->req~behavioral-past-verification~1]
law orbit_until_step:
  for +N: Nat
  for +tbl: Orbit.OrbitTable<N>
  for +s: FinLib.At(N)
  for +w: Orbit.UntilWit<N, tbl, s>
  Logic.And(
    Logic.OrData(
      {FinLib.get(Bool, N, Orbit.tbl_b(N, tbl), s) == True{} : Bool},
      Logic.And(
        {FinLib.get(Bool, N, Orbit.tbl_a(N, tbl), s) == True{} : Bool},
        Orbit.UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, Orbit.tbl_step(N, tbl), s)>)),
    {Orbit.until_wit_fold(N, tbl, s, Orbit.until_wit_unfold(N, tbl, s, w)) == w :
     Orbit.UntilWit<N, tbl, s>})

# [proof->req~behavioral-past-verification~1]
law orbit_no_goal_of_closed:
  for +N: Nat
  for +step: FinLib.Vec(FinLib.At(N), N)
  for +b: FinLib.Vec(Bool, N)
  for +seen: FinLib.Vec(Bool, N)
  for +k: Nat
  for +s: FinLib.At(N)
  for +hs: {FinLib.get(Bool, N, seen, s) == True{} : Bool}
  for +hcl: {Orbit.closed_under_step(N, step, seen) == True{} : Bool}
  for +hno: {Orbit.all_b_false_on(N, b, seen) == True{} : Bool}
  {FinLib.get(Bool, N, b, Orbit.iter_step(N, step, k, s)) == False{} : Bool}

# [proof->req~behavioral-past-verification~1]
law orbit_scan_agrees:
  for +N: Nat
  for +tbl: Orbit.OrbitTable<N>
  for +fuel: Nat
  for +seen: FinLib.Vec(Bool, N)
  for +s: FinLib.At(N)
  for +hcl: {Orbit.closed_or_cur(N, Orbit.tbl_step(N, tbl), seen, s) == True{} : Bool}
  for +hno: {Orbit.all_b_false_on(N, Orbit.tbl_b(N, tbl), seen) == True{} : Bool}
  for +hbud: NatLib.Le(N, Nat.add(FinLib.count_true(N, seen), fuel))
  Orbit.ScanVerdict<N, tbl, fuel, seen, s>

# [proof->req~behavioral-finite-checker~1]
law orbit_representative:
  for +N: Nat
  for +step: FinLib.Vec(FinLib.At(N), N)
  for +m: Nat
  for +s: FinLib.At(N)
  Orbit.OrbitRep<N, step, m, s>

# [proof->req~behavioral-past-verification~1]
law mstate_encode_inj:
  for +last: Nat
  for +h: Nat
  for +s1: Machine.MState<last, h>
  for +s2: Machine.MState<last, h>
  for heq: {Machine.encode_mstate(last, h, s1) == Machine.encode_mstate(last, h, s2) :
            FinLib.At(Machine.mstate_bound(last, h))}
  {s1 == s2 : Machine.MState<last, h>}

# [proof->req~behavioral-past-verification~1]
law machine_previous_agrees:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +m: Machine.MSpec<last>
  for +t: Nat
  Logic.And(
    {Machine.mrun(last, loop, Machine.MPrev{m}, 0n) == False{} : Bool},
    {Machine.mrun(last, loop, Machine.MPrev{m}, 1n+t) == Machine.mrun(last, loop, m, t) : Bool})

# [proof->req~behavioral-past-verification~1]
law machine_since_agrees:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +a: Machine.MSpec<last>
  for +b: Machine.MSpec<last>
  for +t: Nat
  Logic.And(
    {Machine.mrun(last, loop, Machine.MSince{a, b}, 0n) == Machine.mrun(last, loop, b, 0n) : Bool},
    {Machine.mrun(last, loop, Machine.MSince{a, b}, 1n+t) ==
     Bool.or(Machine.mrun(last, loop, b, 1n+t),
       Bool.and(Machine.mrun(last, loop, a, 1n+t),
         Machine.mrun(last, loop, Machine.MSince{a, b}, t))) : Bool})

# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-finite-checker~1]
law machine_search_until_agrees:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +a: Machine.MSpec<last>
  for +b: Machine.MSpec<last>
  for +st: Machine.MState<last, Machine.mslots(last, Machine.MUntil{a, b})>
  {Machine.mout(last, loop, Machine.MUntil{a, b}, st) ==
   Bool.or(Machine.mout_until_b(last, loop, a, b, st),
     Bool.and(Machine.mout_until_a(last, loop, a, b, st),
       Machine.mout(last, loop, Machine.MUntil{a, b},
         Machine.mstep(last, loop, Machine.MUntil{a, b}, st)))) : Bool}

# [proof->req~behavioral-finite-checker~1]
law quant_finite_agrees:
  for +nu: Nat
  for +dom: FinLib.Vec(Bool, nu)
  for +pred: FinLib.Vec(Bool, nu)
  Logic.And(
    {FiniteEval.quant_finite(nu, Formula.QAll{}, dom, pred) ==
     Bool.not(FiniteEval.quant_finite(nu, Formula.QSome{}, dom, Lifetime.vec_not(nu, pred))) : Bool},
    Logic.And(
      {FiniteEval.quant_finite(nu, Formula.QNo{}, dom, pred) ==
       Bool.not(FiniteEval.quant_finite(nu, Formula.QSome{}, dom, pred)) : Bool},
      Logic.And(
        {FiniteEval.quant_finite(nu, Formula.QOne{}, dom, pred) ==
         Bool.and(FiniteEval.quant_finite(nu, Formula.QSome{}, dom, pred),
           FiniteEval.quant_finite(nu, Formula.QLone{}, dom, pred)) : Bool},
        Logic.And(
          {FiniteEval.quant_finite(nu, Formula.QOne{}, dom, pred) ==
           NatLib.nat_eq(FinLib.count_true(nu, Lifetime.vec_and(nu, dom, pred)), 1n) : Bool},
          Logic.And(
            {FiniteEval.quant_finite(nu, Formula.QLone{}, dom, pred) ==
             NatLib.is_le(FinLib.count_true(nu, Lifetime.vec_and(nu, dom, pred)), 1n) : Bool},
            Logic.And(
              {FiniteEval.quant_finite(nu, Formula.QAll{}, Lifetime.vec_const(nu, False{}), pred) ==
               True{} : Bool},
              {FiniteEval.quant_finite(nu, Formula.QSome{}, Lifetime.vec_const(nu, False{}), pred) ==
               False{} : Bool}))))))

# [proof->req~behavioral-finite-checker~1]
# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-past-formulas~1]
law core_finite_agrees:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<nc, nu, last>
  for +env: Environment.ListEnv<nu>
  for +c: Formula.CoreFormula
  for +t: Nat
  FiniteEval.CoreAgreesAt(nc, nu, last, ctx, env, c, t)

# [proof->req~behavioral-past-verification~1]
law equal_clock_different_past:
  Logic.And(
    {Machine.mrun_clock(0n, FinLib.ZeroIndex{}, 1n) ==
     Machine.mrun_clock(0n, FinLib.ZeroIndex{}, 2n) : Machine.MClock<0n>},
    Logic.And(
      {Machine.mrun(0n, FinLib.ZeroIndex{},
         Machine.MPrev{Machine.MPrev{Machine.MConst{True{}}}}, 1n) == False{} : Bool},
      Logic.And(
        {Machine.mrun(0n, FinLib.ZeroIndex{},
           Machine.MPrev{Machine.MPrev{Machine.MConst{True{}}}}, 2n) == True{} : Bool},
        {Machine.mrun(0n, FinLib.ZeroIndex{},
           Machine.MEventually{Machine.MPrev{Machine.MPrev{Machine.MConst{True{}}}}}, 0n) ==
         True{} : Bool})))

# [proof->req~behavioral-finite-checker~1]
law check_at_correct_and_missing_adapter:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +raw: Lasso.RawLasso<nc, nu, 1n+last>
  for +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>
  for +ctx: Formula.ObsCtx<nc, nu, last>
  for +env: Environment.ListEnv<nu>
  for +c: Formula.CoreFormula
  for +t: Nat
  for +hv: {Lasso.lasso_checks(nc, nu, last, core, tr) == True{} : Bool}
  for +hnone: {Lasso.raw_admit(nc, nu, last, raw) == None{} :
               Maybe<&2, Trace.LassoTrace<nc, nu, last>>}
  Logic.And(
    {FiniteEval.check_verdict_eq(
       FiniteEval.check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t),
       FiniteEval.VSatisfied{}) ==
     Bool.and(Lasso.lasso_checks(nc, nu, last, core, tr),
       FiniteEval.eval_core_machine(nc, nu, last, ctx, env, c, t)) : Bool},
    Logic.And(
      {FiniteEval.check_at(nc, nu, last, core, tr, None{}, env, c, t) ==
       FiniteEval.VUnsupported{} : FiniteEval.CheckVerdict},
      {FiniteEval.check_raw(nc, nu, last, core, raw, m_obs, env, c, t) ==
       FiniteEval.VMalformed{} : FiniteEval.CheckVerdict}))

# [proof->req~behavioral-qualification~1]
# [proof->req~behavioral-past-verification~1]
law checked_obs_and_program_agrees:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<nc, nu, last>
  for +pctx: Partial.PartCtx<nc, nu, last>
  for +prog: Composition.FormulaProgram
  for +val: Formula.CoreFormula
  for +env: Environment.ListEnv<nu>
  for +id: Nat
  for +t: Nat
  Logic.And(
    {Composition.prog_verdict_eq(
       Composition.program_check(nc, nu, last, pctx, prog, env, t),
       Composition.ProgUndefined{}) ==
     Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
       Partial.checked_ctx(nc, nu, last, pctx), env, Composition.prog_domain(prog), t)) : Bool},
    Logic.And(
      {Composition.prog_verdict_eq(
         Composition.program_check(nc, nu, last, pctx, prog, env, t),
         Composition.ProgSatisfied{}) ==
       Bool.and(
         FiniteEval.eval_core_machine(nc, nu, last,
           Partial.checked_ctx(nc, nu, last, pctx), env, Composition.prog_domain(prog), t),
         FiniteEval.eval_core_machine(nc, nu, last,
           Partial.checked_ctx(nc, nu, last, pctx), env, Composition.prog_value(prog), t)) : Bool},
      Logic.And(
        {Composition.prog_verdict_eq(
           Composition.program_check(nc, nu, last, pctx, prog, env, t),
           Composition.ProgViolated{}) ==
         Bool.and(
           FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env, Composition.prog_domain(prog), t),
           Bool.not(FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, pctx), env, Composition.prog_value(prog), t))) : Bool},
        Logic.And(
          {FiniteEval.eval_core_machine(nc, nu, last,
             Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
             env, Partial.domain_core(Partial.PAtom{id}), t) == True{} : Bool},
          Logic.And(
            {FiniteEval.eval_core_machine(nc, nu, last,
               Partial.checked_ctx(nc, nu, last, Partial.of_total_ctx(nc, nu, last, ctx)),
               env, Partial.domain_core(Partial.PTruth{}), t) == True{} : Bool},
            {Composition.prog_verdict_eq(
               Composition.program_check(nc, nu, last, pctx, Composition.Prog{Formula.CTruth{}, val}, env, t),
               Composition.ProgUndefined{}) == False{} : Bool})))))

# [proof->req~behavioral-qualification~1]
law body_check_and_common_check_correct:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +m: Composition.FiniteModel<nc>
  for +pctx: Partial.PartCtx<nc, nu, last>
  for +xs: List<&2, Composition.FiniteConstraint<nc>>
  for +ys: List<&2, Composition.FiniteConstraint<nc>>
  for +ctx_f: Formula.SourceFormula
  for +ch: Transitions.Chain
  for +pat: Patterns.PatKind
  for +sc: Patterns.Scope
  for +env: Environment.ListEnv<nu>
  for +t: Nat
  Logic.And(
    {Composition.common_check(nc, nu, last, m, pctx) ==
     Bool.and(
       Lasso.lasso_checks(nc, nu, last, Composition.model_core(nc, m), Partial.part_trace(nc, nu, last, pctx)),
       Composition.body_check(nc, nu, last, pctx, Composition.model_constraints(nc, m))) : Bool},
    Logic.And(
      {Composition.body_check(nc, nu, last, pctx,
         FiniteEval.list_append(Composition.FiniteConstraint<nc>, xs, ys)) ==
       Bool.and(Composition.body_check(nc, nu, last, pctx, xs),
         Composition.body_check(nc, nu, last, pctx, ys)) : Bool},
      Logic.And(
        {Composition.prog_verdict_eq(
           Composition.program_check(nc, nu, last, pctx,
             Composition.Prog{Formula.CTruth{}, NormLower.lower(Transitions.chain_expand(ctx_f, ch))}, env, t),
           Composition.ProgSatisfied{}) ==
         FiniteEval.eval_core_machine(nc, nu, last,
           Partial.checked_ctx(nc, nu, last, pctx), env,
           NormLower.lower(Transitions.chain_expand(ctx_f, ch)), t) : Bool},
        {Composition.prog_verdict_eq(
           Composition.program_check(nc, nu, last, pctx,
             Composition.Prog{Formula.CTruth{}, NormLower.lower(Patterns.pattern_expand(pat, sc))}, env, t),
           Composition.ProgSatisfied{}) ==
         FiniteEval.eval_core_machine(nc, nu, last,
           Partial.checked_ctx(nc, nu, last, pctx), env,
           NormLower.lower(Patterns.pattern_expand(pat, sc)), t) : Bool})))

# [proof->req~behavioral-qualification~1]
# [utest->req~behavioral-qualification~1]
law strict_domain_guards_partial_check:
  {Bool.and(Candidate.check_once_missing_at_zero_undef(),
     Bool.and(Bool.not(Candidate.check_strict_false_implication_sat()),
       Candidate.check_partial_domain_cases_undef())) == True{} : Bool}

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-lassos~1]
# [utest->req~behavioral-finite-checker~1]
# [utest->req~behavioral-past-verification~1]
# [utest->req~behavioral-qualification~1]
# [utest->req~behavioral-past-formulas~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n] :
   List<&2, Nat>}
