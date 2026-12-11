import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../FormulasIntegers/Integers.bend as Integers
import ../Observation/References.bend as Refs
import ../Observation/Structural.bend as Structural
import ../Observation/Partial.bend as Partial
import ./Modifiers.bend as Modifiers
import ./Transitions.bend as Transitions
import ./Patterns.bend as Patterns
import ./Properties.bend as Properties
import ./AbstractMult.bend as AbstractMult
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-09 Clafer/Behavioral/Patterns semantic laws
# (20 laws matching bend/check.py::BEHAVIORAL_PATTERNS_SPEC.laws).

# [proof->req~behavioral-modifiers~1]
law stable_iff_adjacent:
  for +nu: Nat
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +obs: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)
  for +fuel: Nat
  for +t: Nat
  {Modifiers.stable_within(nu, last, loop, P, obs, fuel, t) ==
   Modifiers.stable_adjacent_within(nu, last, loop, P, obs, fuel, t) : Bool}

# [proof->req~behavioral-modifiers~1]
law effective_modifier_monotone:
  for +nc: Nat
  for +fam: MCS.Family<nc>
  for +authored: FinLib.Vec(Modifiers.ModSet, nc)
  for +d: FinLib.At(nc)
  for +s: FinLib.At(nc)
  for +m: Modifiers.Modifier
  Logic.And(
    {Logic.imp_bool(Modifiers.mod_set_has(FinLib.get(Modifiers.ModSet, nc, authored, d), m),
       Modifiers.mod_set_has(Modifiers.effective_mods(nc, fam, authored, d), m)) == True{} : Bool},
    Logic.And(
      {Logic.imp_bool(
         Bool.and(MCS.maybe_fin_eq(nc, MCS.super_of(nc, fam, d), Some{s}),
           Modifiers.mod_set_has(FinLib.get(Modifiers.ModSet, nc, authored, s), m)),
         Modifiers.mod_set_has(Modifiers.effective_mods(nc, fam, authored, d), m)) == True{} : Bool},
      Logic.And(
        {Modifiers.mod_final(Modifiers.enum_literal_mods(True{})) == True{} : Bool},
        {Modifiers.mod_final(Modifiers.enum_literal_mods(False{})) == False{} : Bool})))

# [proof->req~behavioral-modifiers~1]
law final_implies_final_target:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +d: FinLib.At(nc)
  for +hf: {Modifiers.holds_final(nc, nu, last, core, tr, d) == True{} : Bool}
  {Modifiers.holds_final_target(nc, nu, last, core, tr, d) == True{} : Bool}

# [proof->req~behavioral-modifiers~1]
law modifier_expand_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +dom_id: Nat
  Logic.And(
    {Formula.eval_sig(n, nu, last, ctx, True{}, env, Modifiers.expand_stable_formula(dom_id)) ==
     Modifiers.stable_adjacent_sig(nu, last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)) : Lifetime.Sig(last)},
    {Formula.core_eval_sig(n, nu, last, ctx, env,
       NormLower.lower(Modifiers.expand_stable_formula(dom_id))) ==
     Modifiers.stable_adjacent_sig(nu, last,
       Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)),
       Environment.parent_present_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
         Environment.list_env_this(nu, env)),
       Formula.nth_dom(nu, last, Formula.obs_dom_tbl(n, nu, last, ctx), dom_id)) : Lifetime.Sig(last)})

# [proof->req~behavioral-transition-sugar~1]
law transition_precondition_step_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +ctx_f: Formula.SourceFormula
  for +src: Formula.SourceFormula
  for +guard: Maybe<&2, Formula.SourceFormula>
  for +arr: Transitions.Arrow
  for +next_f: Formula.SourceFormula
  Logic.And(
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Transitions.precondition(src, guard)) ==
     Transitions.entry_sig(n, nu, last, ctx, sign, env, src, guard) : Lifetime.Sig(last)},
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Transitions.step_formula(ctx_f, src, arr, next_f)) ==
     Transitions.step_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, src, arr, next_f) :
     Lifetime.Sig(last)})

# [proof->req~behavioral-transition-sugar~1]
law transition_chain_sequence_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +ctx_f: Formula.SourceFormula
  for +ch: Transitions.Chain
  {Formula.eval_sig(n, nu, last, ctx, sign, env, Transitions.chain_sequence(ctx_f, ch)) ==
   Transitions.chain_required_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)}

# [proof->req~behavioral-transition-sugar~1]
law transition_chain_expand_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +ctx_f: Formula.SourceFormula
  for +ch: Transitions.Chain
  Logic.And(
    {Formula.eval_sig(n, nu, last, ctx, sign, env, Transitions.chain_expand(ctx_f, ch)) ==
     Transitions.chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)},
    {Formula.core_eval_sig(n, nu, last, ctx, env, Transitions.chain_lower(sign, ctx_f, ch)) ==
     Transitions.chain_meaning_sig(n, nu, last, ctx, sign, env, ctx_f, ch) : Lifetime.Sig(last)})

# [proof->req~behavioral-patterns~1]
law pattern_expand_agrees_all_30:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +pat: Patterns.PatKind
  for +sc: Patterns.Scope
  {Formula.eval_sig(n, nu, last, ctx, sign, env, Patterns.pattern_expand(pat, sc)) ==
   Patterns.pattern_meaning_sig(n, nu, last, ctx, sign, env, pat, sc) : Lifetime.Sig(last)}

# [proof->req~behavioral-patterns~1]
law pattern_response_interval_and_first_opener:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +aq_between: Formula.AtomRef
  for +ar: Formula.AtomRef
  for +ap: Formula.AtomRef
  for +as: Formula.AtomRef
  for +aq_after: Formula.AtomRef
  for +dr: Nat
  for +dq: Nat
  for +t: Nat
  for +hp: {Patterns.ctx_parent(n, nu, last, ctx, env) == Lifetime.sig_const(last, True{}) :
            Lifetime.Sig(last)}
  for +hdr: NatLib.Le(1n+dr, last)
  for +hq_b: {Lifetime.sig_at(last, Patterns.ctx_loop(n, nu, last, ctx),
                Formula.eval_atom_sig(n, nu, last, ctx, env, aq_between), t) == True{} : Bool}
  for +hr_close: {Lifetime.sig_at(last, Patterns.ctx_loop(n, nu, last, ctx),
                    Formula.eval_atom_sig(n, nu, last, ctx, env, ar), Nat.add(t, 1n+dr)) ==
                  True{} : Bool}
  for +hr_first: {Lifetime.all_before(last, Patterns.ctx_loop(n, nu, last, ctx),
                    Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, ar)),
                    1n+dr, t) == True{} : Bool}
  for +hunresp: {Patterns.every_trigger_responded_before(last, Patterns.ctx_loop(n, nu, last, ctx),
                   Formula.eval_atom_sig(n, nu, last, ctx, env, ap),
                   Formula.eval_atom_sig(n, nu, last, ctx, env, as),
                   1n+dr, t) == False{} : Bool}
  for +hdq: NatLib.Le(dq, last)
  for +hq_a_open: {Lifetime.sig_at(last, Patterns.ctx_loop(n, nu, last, ctx),
                     Formula.eval_atom_sig(n, nu, last, ctx, env, aq_after), Nat.add(t, dq)) ==
                   True{} : Bool}
  for +hq_a_first: {Lifetime.all_before(last, Patterns.ctx_loop(n, nu, last, ctx),
                      Lifetime.sig_not(last, Formula.eval_atom_sig(n, nu, last, ctx, env, aq_after)),
                      dq, t) == True{} : Bool}
  Logic.And(
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       Patterns.pattern_expand(Patterns.PFollow{Formula.FAtom{as}, Formula.FAtom{ap}},
         Patterns.SBetween{Formula.FAtom{aq_between}, Formula.FAtom{ar}}), t) == False{} : Bool},
    {Formula.eval_at(n, nu, last, ctx, True{}, env,
       Patterns.pattern_expand(Patterns.PPrecede{Formula.FAtom{as}, Formula.FAtom{ap}},
         Patterns.SAfter{Formula.FAtom{aq_after}}), t) ==
     Formula.eval_at(n, nu, last, ctx, True{}, env,
       Formula.FWeakUntil{Formula.FNot{Formula.FAtom{ap}}, Formula.FAtom{as}},
       Nat.add(t, dq)) : Bool})

# [proof->req~behavioral-patterns~1]
# [utest->req~behavioral-patterns~1]
law d2_pattern_regressions:
  Logic.And(
    {Candidate.check_follow_between_later_trigger() == False{} : Bool},
    {Candidate.check_precede_after_repeated_opener() == False{} : Bool})

# [proof->req~behavioral-properties~1]
law counterexample_iff_not_asserts:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +m: Properties.BehModel<nc, nu, last>
  for +prop: Partial.PFormula
  {Properties.model_counterexample_bool(nc, nu, last, m, prop) ==
   Bool.not(Properties.model_asserts_bool(nc, nu, last, m, prop)) : Bool}

# [proof->req~behavioral-properties~1]
law possible_iff_with_scenario:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +m: Properties.BehModel<nc, nu, last>
  for +prop: Partial.PFormula
  {Properties.model_possible_bool(nc, nu, last, m, prop) ==
   Properties.model_has_admitted_bool(nc, nu, last,
     Properties.model_with_scenario(nc, nu, last, m, prop)) : Bool}

# [proof->req~behavioral-properties~1]
law constraint_root_and_nested_holds:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +pctx: Partial.PartCtx<nc, nu, last>
  for +decl: FinLib.At(nc)
  for +body: Partial.PFormula
  for +s: FinLib.At(1n+last)
  for +u: FinLib.At(nu)
  Logic.And(
    {Properties.constraint_holds_bool(nc, nu, last, pctx, Properties.CRoot{body}) ==
     Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
       Environment.closed_list_env(nu,
         Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, Partial.part_trace(nc, nu, last, pctx)))),
       body, 0n) : Bool},
    {Logic.imp_bool(
       Bool.and(
         Properties.constraint_holds_bool(nc, nu, last, pctx, Properties.CNested{decl, body}),
         Properties.live_in_head_at_slot(nc, nu, last, Partial.part_trace(nc, nu, last, pctx), decl, s, u)),
       Partial.satisfies_partial_at(nc, nu, last, pctx, True{},
         Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s))) == True{} : Bool})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-inherited-reference-observation~1]
# [proof->req~behavioral-environments~1]
law absent_deref_and_capture_empty:
  for +nc: Nat
  for +nu: Nat
  for +fam: MCS.Family<nc>
  for +cfg: Refs.ObsConfig<nc, nu>
  for +d: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +v: FinLib.At(nu)
  for +habs: {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == False{} : Bool}
  Logic.And(
    {Properties.equal_value_bool(nc, nu, fam, cfg, d, h, v) == False{} : Bool},
    {Properties.obs_targets_of_head(nc, nu, fam, cfg, d, h) == Groups.vec_false(nu) :
     FinLib.Vec(Bool, nu)})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
law next_equal_value_requires_live:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +d: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +v: FinLib.At(nu)
  for +t: Nat
  Logic.And(
    {Logic.imp_bool(
       Bool.and(Properties.parent_present_at(nc, nu, last, tr, h, 1n+t),
         Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)),
       Bool.and(Trace.is_live_at(nc, nu, last, tr, 1n+t, h),
         Properties.equal_value_at_time(nc, nu, last, core, tr, d, h, v, 1n+t))) == True{} : Bool},
    Logic.And(
      {Logic.imp_bool(
         Bool.and(Properties.parent_present_at(nc, nu, last, tr, h, 1n+t),
           Bool.not(Trace.is_live_at(nc, nu, last, tr, 1n+t, h))),
         Bool.not(Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t))) == True{} : Bool},
      {Logic.imp_bool(Bool.not(Properties.parent_present_at(nc, nu, last, tr, h, 1n+t)),
         Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t)) == True{} : Bool}))

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-formula-denotation~1]
law next_distinct_and_disappearance_contradiction:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +d: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +v: FinLib.At(nu)
  for +w: FinLib.At(nu)
  for +t: Nat
  for +hpar: {Properties.parent_present_at(nc, nu, last, tr, h, 1n+t) == True{} : Bool}
  for +hfunc: {Properties.deref_functional_at(nc, nu, MCS.core_family(nc, core),
                 Properties.obs_at_time(nc, nu, last, core, tr, 1n+t), d, h) == True{} : Bool}
  Logic.And(
    {Logic.imp_bool(
       Bool.and(Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t),
         Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, w, t)),
       FinLib.fin_eq(nu, v, w)) == True{} : Bool},
    {Bool.and(Properties.next_equal_value_bool(nc, nu, last, core, tr, d, h, v, t),
       Bool.not(Trace.is_live_at(nc, nu, last, tr, 1n+t, h))) == False{} : Bool})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-transition-sugar~1]
law absent_arithmetic_vs_value_transition:
  for +nc: Nat
  for +nu: Nat
  for +last: Nat
  for +core: MCS.EffectiveCore<nc>
  for +tr: Trace.LassoTrace<nc, nu, last>
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +a: IntLib.Integer
  for +d: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +v: FinLib.At(nu)
  for +w: FinLib.At(nu)
  for +t: Nat
  Logic.And(
    {Integers.coerce_int_set(nu, tags, Integers.vec_false(nu)) ==
     Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>},
    Logic.And(
      {Integers.apply_bin(Integers.BDiv{}, a, Integers.int_zero()) ==
       None{} : Maybe<&2, IntLib.Integer>},
      {Logic.imp_bool(
         Bool.and(Properties.equal_value_at_time(nc, nu, last, core, tr, d, h, v, t),
           Bool.and(Properties.value_transition_bool(nc, nu, last, core, tr, d, h, v, w, t),
             Properties.parent_present_at(nc, nu, last, tr, h, 1n+t))),
         Trace.is_live_at(nc, nu, last, tr, 1n+t, h)) == True{} : Bool}))

# [proof->req~abstract-multiplicity~1]
law abstract_mult_source_and_omitted:
  for +nc: Nat
  for +nu: Nat
  for +ac: AbstractMult.AbsCore<nc>
  for +cand: Semantics.FinCandidate<nc, nu>
  for +d: FinLib.At(nc)
  for +r: NatLib.Range
  Logic.And(
    {Logic.imp_bool(
       Bool.and(Structural.authored_abstract_of(nc, AbstractMult.abs_sc(nc, ac), d),
         AbstractMult.maybe_range_eq(AbstractMult.authored_mult_of(nc, ac, d), Some{r})),
       NatLib.range_eq(AbstractMult.eff_range(nc, ac, d), r)) == True{} : Bool},
    Logic.And(
      {Logic.imp_bool(
         Bool.and(Structural.authored_abstract_of(nc, AbstractMult.abs_sc(nc, ac), d),
           AbstractMult.maybe_range_eq(AbstractMult.authored_mult_of(nc, ac, d), None{})),
         Bool.and(NatLib.range_eq(AbstractMult.eff_range(nc, ac, d), NatLib.unrestricted()),
           AbstractMult.global_mult_holds_bool(nc, nu, ac, cand, d))) == True{} : Bool},
      {Logic.imp_bool(Bool.not(Structural.authored_abstract_of(nc, AbstractMult.abs_sc(nc, ac), d)),
         NatLib.range_eq(AbstractMult.eff_range(nc, ac, d),
           MCS.multiplicity_of(nc, AbstractMult.abs_family(nc, ac), d))) == True{} : Bool}))

# [proof->req~abstract-multiplicity~1]
# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~behavioral-structural-compatibility~1]
law abstract_mult_valid_iff_global_and_snapshot:
  for +nc: Nat
  for +nu: Nat
  for +ac: AbstractMult.AbsCore<nc>
  for +cand: Semantics.FinCandidate<nc, nu>
  for +halign: {AbstractMult.nested_abs_ranges_aligned_bool(nc, ac) == True{} : Bool}
  for +hwf: {MCS.core_well_formed_bool(nc, AbstractMult.abs_core(nc, ac)) == True{} : Bool}
  for +hsupp: {MCS.core_supported_bool(nc, AbstractMult.abs_core(nc, ac)) == True{} : Bool}
  for +hchk: {Finite.check_candidate_bool(nc, nu, AbstractMult.abs_core(nc, ac), cand) == True{} : Bool}
  Logic.And(
    {AbstractMult.abs_mult_valid_bool(nc, nu, ac, cand) ==
     Bool.and(Structural.struct_state_valid_bool(nc, nu, AbstractMult.abs_sc(nc, ac), cand),
       AbstractMult.all_global_mult_holds(nc, nu, ac, cand)) : Bool},
    {AbstractMult.abs_trace_valid_bool(nc, nu, 0n, ac,
       Snapshot.constant_trace(nc, nu, AbstractMult.abs_core(nc, ac), cand)) ==
     AbstractMult.abs_mult_valid_bool(nc, nu, ac, cand) : Bool})

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-properties~1]
# [utest->req~behavioral-transition-sugar~1]
# [utest->req~behavioral-patterns~1]
# [utest->req~abstract-multiplicity~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-inherited-reference-observation~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-snapshot-bridge~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 0n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 0n, 0n] :
   List<&2, Nat>}
