import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Integers.bend as Integers
import ./References.bend as Refs
import ./Structural.bend as Structural
import ./Primitives.bend as Primitives
import ./Partial.bend as Partial
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-08 Clafer/Behavioral/Observation semantic laws
# (22 laws matching bend/check.py::BEHAVIORAL_OBSERVATION_SPEC.laws).

# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~clafer-compile-groups~1]
law group_live_count_agrees:
  for +nc: Nat
  for +nu: Nat
  for +fam: MCS.Family<nc>
  for +cfg: Refs.ObsConfig<nc, nu>
  for +p: FinLib.At(nc)
  for +x: FinLib.At(nu)
  for +hlive: {Refs.contains_live_bool(nc, nu, cfg) == True{} : Bool}
  {FinLib.count_true(nu, Refs.group_live_child_mask(nc, nu, fam, cfg, p, x)) ==
   FinLib.count_true(nu, Groups.child_objects_mask(nc, nu, fam, Refs.obs_rel(nc, nu, cfg), p, x)) :
   Nat}

# [proof->req~behavioral-snapshot-bridge~1]
law absent_parent_heads_empty:
  for +nc: Nat
  for +nu: Nat
  for +cfg: Refs.ObsConfig<nc, nu>
  for +d: FinLib.At(nc)
  for +p: FinLib.At(nu)
  for +habs: {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), p) == False{} : Bool}
  {Refs.obs_heads(nc, nu, cfg, d, p) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}

# [proof->req~behavioral-inherited-reference-observation~1]
# [proof->req~behavioral-snapshot-bridge~1]
law absent_head_no_deref:
  for +nc: Nat
  for +nu: Nat
  for +fam: MCS.Family<nc>
  for +cfg: Refs.ObsConfig<nc, nu>
  for +d: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +t: FinLib.At(nu)
  for +habs: {FinLib.get(Bool, nu, Refs.obs_live(nc, nu, cfg), h) == False{} : Bool}
  {Refs.inherited_deref(nc, nu, fam, cfg, d, h, t) == False{} : Bool}

# [proof->req~behavioral-inherited-reference-observation~1]
law owner_unique:
  for +nc: Nat
  for +fam: MCS.Family<nc>
  for +d: FinLib.At(nc)
  for +o1: FinLib.At(nc)
  for +t1: FinLib.At(nc)
  for +s1: Bool
  for +o2: FinLib.At(nc)
  for +t2: FinLib.At(nc)
  for +s2: Bool
  for h1: {Refs.lookup_owner(nc, fam, d) == Refs.FoundOwner{o1, t1, s1} : Refs.OwnerResult<nc>}
  for h2: {Refs.lookup_owner(nc, fam, d) == Refs.FoundOwner{o2, t2, s2} : Refs.OwnerResult<nc>}
  Logic.And({o1 == o2 : FinLib.At(nc)},
    Logic.And({t1 == t2 : FinLib.At(nc)}, {s1 == s2 : Bool}))

# [proof->req~behavioral-inherited-reference-observation~1]
law owner_declared_own:
  for +k: Nat
  for +fam: MCS.Family<1n+k>
  for +d: FinLib.At(1n+k)
  for +t: FinLib.At(1n+k)
  for +is_set: Bool
  for +hr: {MCS.reference_of(1n+k, fam, d) == Refs.make_nonbasic_ref(1n+k, t, is_set) :
            MCS.ReferenceTo<1n+k>}
  {Refs.lookup_owner(1n+k, fam, d) == Refs.FoundOwner{d, t, is_set} : Refs.OwnerResult<1n+k>}

# [proof->req~behavioral-inherited-reference-observation~1]
law shared_head_views_agree:
  for +nc: Nat
  for +nu: Nat
  for +fam: MCS.Family<nc>
  for +cfg: Refs.ObsConfig<nc, nu>
  for +d1: FinLib.At(nc)
  for +d2: FinLib.At(nc)
  for +ow: FinLib.At(nc)
  for +tgt: FinLib.At(nc)
  for +s1: Bool
  for +s2: Bool
  for +h: FinLib.At(nu)
  for +t: FinLib.At(nu)
  for +ho1: {Refs.lookup_owner(nc, fam, d1) == Refs.FoundOwner{ow, tgt, s1} : Refs.OwnerResult<nc>}
  for +ho2: {Refs.lookup_owner(nc, fam, d2) == Refs.FoundOwner{ow, tgt, s2} : Refs.OwnerResult<nc>}
  for +hh1: {Groups.in_head(nc, nu, Refs.obs_rel(nc, nu, cfg), d1, h) == True{} : Bool}
  for +hh2: {Groups.in_head(nc, nu, Refs.obs_rel(nc, nu, cfg), d2, h) == True{} : Bool}
  {Refs.inherited_deref(nc, nu, fam, cfg, d1, h, t) ==
   Refs.inherited_deref(nc, nu, fam, cfg, d2, h, t) : Bool}

# [proof->req~behavioral-structural-compatibility~1]
law of_effective_preserves_wf:
  for +nc: Nat
  for +core: MCS.EffectiveCore<nc>
  for +hwf: {MCS.core_well_formed_bool(nc, core) == True{} : Bool}
  for +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool}
  {Structural.struct_wf_bool(nc, Structural.of_effective(nc, core)) == True{} : Bool}

# [proof->req~behavioral-structural-compatibility~1]
law common_fragment_valid_agrees:
  for +nc: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<nc>
  for +cand: Semantics.FinCandidate<nc, nu>
  for +hwf: {MCS.core_well_formed_bool(nc, core) == True{} : Bool}
  for +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool}
  {Structural.struct_state_valid_bool(nc, nu, Structural.of_effective(nc, core), cand) ==
   Finite.check_candidate_bool(nc, nu, core, cand) : Bool}

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-structural-compatibility~1]
law refined_reference_coherent:
  for +nc: Nat
  for +nu: Nat
  for +sc: Structural.StructCore<nc>
  for +cand: Semantics.FinCandidate<nc, nu>
  for +d: FinLib.At(nc)
  for +s: FinLib.At(nc)
  for +h: FinLib.At(nu)
  for +t: FinLib.At(nu)
  for +hv: {Structural.struct_state_valid_bool(nc, nu, sc, cand) == True{} : Bool}
  for +hsup: {MCS.super_of(nc, Structural.struct_family(nc, sc), d) == Some{s} :
              Maybe<&2, FinLib.At(nc)>}
  for +hd_nb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, Structural.struct_family(nc, sc), d)) ==
               False{} : Bool}
  for +hs_nb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, Structural.struct_family(nc, sc), s)) ==
               False{} : Bool}
  for +hh: {Groups.in_head(nc, nu, Semantics.cand_rel(nc, nu, cand), d, h) == True{} : Bool}
  {Groups.deref_at(nc, nu, Semantics.cand_rel(nc, nu, cand), d, h, t) ==
   Groups.deref_at(nc, nu, Semantics.cand_rel(nc, nu, cand), s, h, t) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law target_link_retains_head:
  for +nu: Nat
  for +p: FinLib.At(nu)
  for +h1: FinLib.At(nu)
  for +h2: FinLib.At(nu)
  for +y: FinLib.At(nu)
  for heq: {Structural.TargetLink{p, h1, y} == Structural.TargetLink{p, h2, y} :
            Structural.SupportLink<nu>}
  {h1 == h2 : FinLib.At(nu)}

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-environments~1]
law captured_static_agrees_singleton:
  for +nu: Nat
  for +st: Primitives.PrimState<nu>
  for +senv: Primitives.StaticEnv<nu>
  for +a: Primitives.PrimAtom
  {Primitives.eval_prim_atom(nu, st, Primitives.capture_env(nu, senv), a) ==
   Primitives.eval_prim_atom_static(nu, st, senv, a) : Maybe<&2, Bool>}

# [proof->req~behavioral-integer-coercion~1]
# [proof->req~behavioral-reference-atoms~1]
law coerce_empty_zero_vs_extract_none:
  for +nu: Nat
  for +st: Primitives.PrimState<nu>
  for +cenv: Primitives.CapEnv<nu>
  Logic.And(
    {Primitives.eval_int(nu, st, cenv, Primitives.ICoerce{Primitives.CEmpty{}}) ==
     Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>},
    {Primitives.eval_int(nu, st, cenv, Primitives.IExtract{Primitives.CEmpty{}}) ==
     None{} : Maybe<&2, IntLib.Integer>})

# [proof->req~behavioral-integer-arithmetic~1]
# [proof->req~behavioral-reference-atoms~1]
law division_zero_none:
  for +nu: Nat
  for +st: Primitives.PrimState<nu>
  for +cenv: Primitives.CapEnv<nu>
  for +e: Primitives.IntExpr
  {Primitives.eval_int(nu, st, cenv,
     Primitives.IBin{Integers.BDiv{}, e, Primitives.ILit{Integers.int_zero()}}) ==
   None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-reference-atoms~1]
law fold_empty_identities:
  for +nu: Nat
  for +tags: FinLib.Vec(Integers.IntTag, nu)
  for +sets: List<&2, FinLib.Vec(Bool, nu)>
  for +cenv: Primitives.CapEnv<nu>
  Logic.And(
    {Primitives.eval_int(nu, Primitives.PrimState{tags, sets, [[]]}, cenv,
       Primitives.IFold{Integers.FSum{}, 0n}) ==
     Some{Integers.int_zero()} : Maybe<&2, IntLib.Integer>},
    {Primitives.eval_int(nu, Primitives.PrimState{tags, sets, [[]]}, cenv,
       Primitives.IFold{Integers.FProd{}, 0n}) ==
     Some{Integers.int_one()} : Maybe<&2, IntLib.Integer>})

# [proof->req~behavioral-reference-atoms~1]
law undefined_neither_sign:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +pctx: Partial.PartCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +f: Partial.PFormula
  for +t: Nat
  for +hundef: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Partial.part_trace(n, nu, last, pctx)),
                  Partial.defined_sig(n, nu, last, pctx, env, f), t) == False{} : Bool}
  Logic.And(
    {Partial.satisfies_partial_at(n, nu, last, pctx, True{}, env, f, t) == False{} : Bool},
    {Partial.satisfies_partial_at(n, nu, last, pctx, False{}, env, f, t) == False{} : Bool})

# [proof->req~behavioral-reference-atoms~1]
law total_agrees_partial:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +f: Partial.PFormula
  Logic.And(
    {Partial.defined_sig(n, nu, last, Partial.of_total_ctx(n, nu, last, ctx), env, f) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)},
    {Partial.satisfies_partial_sig(n, nu, last, Partial.of_total_ctx(n, nu, last, ctx), sign, env, f) ==
     Partial.eval_total_sig(n, nu, last, ctx, sign, env, f) : Lifetime.Sig(last)})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-past-formulas~1]
law completion_independence:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +pctx: Partial.PartCtx<n, nu, last>
  for +b1: Bool
  for +b2: Bool
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +f: Partial.PFormula
  for +t: Nat
  for hdef: {Lifetime.sig_at(last, Trace.trace_loop(n, nu, last, Partial.part_trace(n, nu, last, pctx)),
               Partial.defined_sig(n, nu, last, pctx, env, f), t) == True{} : Bool}
  {Partial.eval_on_completed(n, nu, last, pctx, b1, sign, env, f, t) ==
   Partial.eval_on_completed(n, nu, last, pctx, b2, sign, env, f, t) : Bool}

# [proof->req~behavioral-qualification~1]
# [proof->req~behavioral-past-formulas~1]
law checked_core_agrees:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +pctx: Partial.PartCtx<n, nu, last>
  for +env: Environment.ListEnv<nu>
  for +f: Partial.PFormula
  {Formula.core_eval_sig(n, nu, last, Partial.checked_ctx(n, nu, last, pctx), env,
     Partial.checked_core(f)) ==
   Partial.satisfies_partial_sig(n, nu, last, pctx, True{}, env, f) : Lifetime.Sig(last)}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-formula-denotation~1]
law let_set_next_of_stable:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +dom: Formula.DomRef
  for +body: Formula.SourceFormula
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +t: Nat
  for hstable: {FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                  Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
                  Lifetime.slot_at(last,
                    Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), 1n+t)) ==
                FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
                  Formula.eval_dom_sig(n, nu, last, ctx, env, dom),
                  Lifetime.slot_at(last,
                    Trace.trace_loop(n, nu, last, Formula.obs_trace(n, nu, last, ctx)), t)) :
                FinLib.Vec(Bool, nu)}
  {Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FLetSet{dom, Formula.FNext{body}}, t) ==
   Formula.eval_at(n, nu, last, ctx, sign, env, Formula.FNext{Formula.FLetSet{dom, body}}, t) :
   Bool}

# [proof->req~behavioral-modifiers~1]
# [proof->req~behavioral-patterns~1]
law anchors_births_deaths_iff:
  for +n: Nat
  for +nu: Nat
  for +last: Nat
  for +ctx: Formula.ObsCtx<n, nu, last>
  for +sign: Bool
  for +env: Environment.ListEnv<nu>
  for +p: Partial.PFormula
  Logic.And(
    {Partial.eval_total_sig(n, nu, last, ctx, sign, env, Partial.PInitially{p}) ==
     Partial.at_births_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
       Environment.list_env_this(nu, env),
       Partial.eval_total_sig(n, nu, last, ctx, sign, env, p)) : Lifetime.Sig(last)},
    {Partial.eval_total_sig(n, nu, last, ctx, sign, env, Partial.PFinally{p}) ==
     Partial.at_deaths_sig(n, nu, last, Formula.obs_trace(n, nu, last, ctx),
       Environment.list_env_this(nu, env),
       Partial.eval_total_sig(n, nu, last, ctx, sign, env, p)) : Lifetime.Sig(last)})

# [proof->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-reference-atoms~1]
law strict_boolean_defined_exact:
  {Candidate.check_or_truth_missing() == False{} : Bool}

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-compile-groups~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-inherited-reference-observation~1]
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-identities~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-qualification~1]
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-patterns~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 0n, 1n, 0n, 1n, 1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 0n, 1n, 1n, 0n, 0n] :
   List<&2, Nat>}
