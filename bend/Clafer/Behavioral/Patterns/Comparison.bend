import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ../Observation/References.bend as Refs
import ../Observation/Structural.bend as Structural
import ../Observation/Primitives.bend as Primitives
import ../Observation/Partial.bend as Partial
import ../Observation/Examples.bend as ObsExamples
import ./Modifiers.bend as Modifiers
import ./Transitions.bend as Transitions
import ./Patterns.bend as Patterns
import ./Properties.bend as Properties
import ./AbstractMult.bend as AbstractMult
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 24-element observation vector matching
# tests/bend_behavioral_patterns_comparison.lean.
# Expected: [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0]
# Mutated:  [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0]

# ---------------------------------------------------------------------------
# Local Data-first helpers
# ---------------------------------------------------------------------------

def maybe_bool_eq(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: Logic.bool_eq(x, y)
    case _ _: False{}

def nested_source_u_ok(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +body: Formula.SourceFormula,
    +s: FinLib.At(1n+last), +u: FinLib.At(nu), +is_live: Bool) -> Bool:
  match is_live:
    case False{}: True{}
    case True{}:
      Formula.eval_at(nc, nu, last, ctx, True{},
        Environment.closed_list_env(nu, u), body, FinLib.fin_to_nat(1n+last, s))

def nested_source_us(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Formula.SourceFormula, +s: FinLib.At(1n+last),
    +m: Nat, +us: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match us:
        case FinLib.Cell{u, tl}:
          Bool.and(
            nested_source_u_ok(nc, nu, last, ctx, body, s, u,
              Properties.live_in_head_at_slot(nc, nu, last,
                Formula.obs_trace(nc, nu, last, ctx), decl, s, u)),
            nested_source_us(nc, nu, last, ctx, decl, body, s, k, tl))

def nested_source_slots(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +decl: FinLib.At(nc),
    +body: Formula.SourceFormula,
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(nested_source_us(nc, nu, last, ctx, decl, body, s, nu, FinLib.indices(nu)),
            nested_source_slots(nc, nu, last, ctx, decl, body, k, tl))

def pool_abs_slot_valid(+nc: Nat, +nu: Nat, +last: Nat,
    +ac: AbstractMult.AbsCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +s: FinLib.At(1n+last)) -> Bool:
  +sc: Structural.StructCore<nc> = AbstractMult.abs_sc(nc, ac)
  +cand: Semantics.FinCandidate<nc, nu> =
    Snapshot.slot_cand_raw(nc, nu, last, AbstractMult.abs_core(nc, ac), tr, s)
  Bool.and(AbstractMult.all_global_mult_holds(nc, nu, ac, cand),
    Bool.and(AbstractMult.all_nested_abs_mult_holds(nc, nu, ac, cand),
      Bool.and(Trace.state_valid_bool(nc, nu, Structural.authored_core(nc, sc), cand),
        Bool.and(Structural.ref_coherent_bool(nc, nu, sc, cand),
          Structural.inherited_keys_bool(nc, nu, sc, cand)))))

def pat_eval(+ctx: Formula.ObsCtx<4n, 8n, 3n>, +sign: Bool,
    +env: Environment.ListEnv<8n>, +pat: Patterns.PatKind, +sc: Patterns.Scope, +t: Nat) -> Bool:
  Formula.eval_at(4n, 8n, 3n, ctx, sign, env, Patterns.pattern_expand(pat, sc), t)

def pat_cell_with(+pat: Patterns.PatKind, +rt: Environment.ListEnv<8n>,
    +cg: Formula.ObsCtx<4n, 8n, 3n>, +cb: Formula.ObsCtx<4n, 8n, 3n>, +col: Nat) -> Bool:
  +f: Formula.SourceFormula = Patterns.pattern_expand(pat, Examples.pat_scope_of(col))
  Bool.and(Formula.eval_at(4n, 8n, 3n, cg, True{}, rt, f, 0n),
    Bool.and(Bool.not(Formula.eval_at(4n, 8n, 3n, cb, True{}, rt, f, 0n)),
      Bool.and(Bool.not(Formula.eval_at(4n, 8n, 3n, cg, False{}, rt, f, 0n)),
        Formula.eval_at(4n, 8n, 3n, cb, False{}, rt, f, 0n))))

def pat_cell_ok(+row: Nat, +col: Nat) -> Bool:
  pat_cell_with(Examples.pat_kind_of(row), FormulaExamples.root_env(),
    Examples.pat_matrix_ctx(row, True{}), Examples.pat_matrix_ctx(row, False{}), col)

def pat_row_ok(+row: Nat) -> Bool:
  +pat: Patterns.PatKind = Examples.pat_kind_of(row)
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  +cg: Formula.ObsCtx<4n, 8n, 3n> = Examples.pat_matrix_ctx(row, True{})
  +cb: Formula.ObsCtx<4n, 8n, 3n> = Examples.pat_matrix_ctx(row, False{})
  Bool.and(pat_cell_with(pat, rt, cg, cb, 0n),
    Bool.and(pat_cell_with(pat, rt, cg, cb, 1n),
      Bool.and(pat_cell_with(pat, rt, cg, cb, 2n),
        Bool.and(pat_cell_with(pat, rt, cg, cb, 3n), pat_cell_with(pat, rt, cg, cb, 4n)))))

def abs_check(+tr: Trace.LassoTrace<4n, 8n, 2n>, +f: Formula.SourceFormula, +t: Nat) -> Bool:
  Formula.eval_at(4n, 8n, 2n, Formula.ObsCtx{tr, Nil{}, Nil{}}, True{}, Examples.absent_env(), f, t)

def abs_outcomes_at(+t: Nat) -> Bool:
  +v: Formula.SourceFormula = Examples.absent_value()
  Bool.and(abs_check(Examples.absent_fixture(0n), Formula.FNext{v}, t),
    Bool.and(Bool.not(abs_check(Examples.absent_fixture(1n), Formula.FNext{v}, t)),
      Bool.and(Bool.not(abs_check(Examples.absent_fixture(2n), Formula.FNext{v}, t)),
        Bool.and(abs_check(Examples.absent_fixture(3n), Formula.FNext{v}, t),
          Bool.and(abs_check(Examples.absent_fixture(1n), Formula.FNext{Formula.FNot{v}}, t),
            Bool.not(abs_check(Examples.absent_fixture(4n), Formula.FNext{v}, t)))))))

def abs_trans_at(+t: Nat) -> Bool:
  +tr_f: Formula.SourceFormula = Examples.absent_transition()
  Bool.and(abs_check(Examples.absent_fixture(0n), tr_f, t),
    Bool.and(Bool.not(abs_check(Examples.absent_fixture(1n), tr_f, t)),
      Bool.and(Bool.not(abs_check(Examples.absent_fixture(2n), tr_f, t)),
        Bool.and(abs_check(Examples.absent_fixture(3n), tr_f, t),
          abs_check(Examples.absent_fixture(1n), Examples.absent_disabled_transition(), t)))))

# ---------------------------------------------------------------------------
# 24 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. Target swap admissible + finaltarget; cycle 3 finalref; birthFixture true initial
def obs_00_a() -> Bool:
  Bool.and(
    Trace.trace_admissible_bool(4n, 8n, 1n, TracesExamples.model(), Examples.mod_swap_trace()),
    Modifiers.holds_final_target(4n, 8n, 1n, TracesExamples.model(), Examples.mod_swap_trace(),
      TracesExamples.f4_2()))

def obs_00_b() -> Bool:
  Bool.and(
    Modifiers.holds_final_ref(4n, 8n, 3n, TracesExamples.model(), Examples.lasso_cycle3(),
      TracesExamples.f4_2()),
    Modifiers.holds_initial(4n, 8n, 2n, TracesExamples.model(), Examples.birth_fixture(True{}),
      TracesExamples.f4_2()))

# 1. Target swap violates finalref despite preserving target image
def obs_01() -> Nat:
  Logic.bool_to_nat(
    Modifiers.holds_final_ref(4n, 8n, 1n, TracesExamples.model(), Examples.mod_swap_trace(),
      TracesExamples.f4_2()))

# 2. Inherited reference mutation violates finalref on the inherited field
def obs_02() -> Nat:
  Logic.bool_to_nat(
    Modifiers.holds_final_ref(8n, 7n, 1n,
      Structural.struct_core(8n, ObsExamples.struct_model(False{}, False{})),
      ObsExamples.struct_trace(False{}), TracesExamples.f8_5()))

# 3. Missing child on parent rebirth violates initial
def obs_03() -> Nat:
  Logic.bool_to_nat(
    Modifiers.holds_initial(4n, 8n, 2n, TracesExamples.model(), Examples.birth_fixture(False{}),
      TracesExamples.f4_2()))

# 4. Inherited modifier boundaries: replacement, bag multiplicity, headGap, parentGap
def obs_04_eff() -> Bool:
  +fam: MCS.Family<5n> = MCS.core_family(5n, Structural.struct_core(5n, Examples.mb_model(True{})))
  +ann: FinLib.Vec(Modifiers.ModSet, 5n) = Examples.mb_annotations(True{})
  +emp: Modifiers.ModSet = Modifiers.mod_set_empty()
  +both: Modifiers.ModSet = Modifiers.ModSet{False{}, False{}, True{}, True{}}
  Bool.and(Modifiers.mod_set_eq(Modifiers.effective_mods(5n, fam, ann, ObsExamples.f5_0()), emp),
    Bool.and(Modifiers.mod_set_eq(Modifiers.effective_mods(5n, fam, ann, ObsExamples.f5_1()), emp),
      Bool.and(Modifiers.mod_set_eq(Modifiers.effective_mods(5n, fam, ann, ObsExamples.f5_2()), both),
        Bool.and(Modifiers.mod_set_eq(Modifiers.effective_mods(5n, fam, ann, ObsExamples.f5_3()), emp),
          Modifiers.mod_set_eq(Modifiers.effective_mods(5n, fam, ann, ObsExamples.f5_4()), both)))))

def obs_04_rep_refs() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, Examples.mb_model(True{}))
  +tr: Trace.LassoTrace<5n, 9n, 2n> = Examples.mb_fixture(True{}, Examples.MBReplace{})
  Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
    Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_4()),
      Bool.not(Modifiers.holds_final(5n, 9n, 2n, core, tr, ObsExamples.f5_2()))))

def obs_04_rep_ft2() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBReplace{}), ObsExamples.f5_2())

def obs_04_rep_ft4() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBReplace{}), ObsExamples.f5_4())

def obs_04_bag() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, Examples.mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +tr: Trace.LassoTrace<5n, 9n, 2n> = Examples.mb_fixture(True{}, Examples.MBBag{})
  +o0: Refs.ObsConfig<5n, 9n> = Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_0())
  +o1: Refs.ObsConfig<5n, 9n> = Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_1())
  Bool.and(NatLib.nat_eq(Examples.mb_bag_target_count_obs(fam, o0, Examples.f9_6()), 2n),
    Bool.and(NatLib.nat_eq(Examples.mb_bag_target_count_obs(fam, o0, Examples.f9_7()), 1n),
      Bool.and(NatLib.nat_eq(Examples.mb_bag_target_count_obs(fam, o1, Examples.f9_6()), 1n),
        Bool.and(NatLib.nat_eq(Examples.mb_bag_target_count_obs(fam, o1, Examples.f9_7()), 2n),
          Bool.and(
            Modifiers.holds_final_target(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
            Formula.vec_bool_eq(9n,
              Refs.obs_heads(5n, 9n, o0, ObsExamples.f5_2(), Examples.f9_1()),
              Refs.obs_heads(5n, 9n, o1, ObsExamples.f5_2(), Examples.f9_1())))))))

def obs_04_hg_refs() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, Examples.mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +tr: Trace.LassoTrace<5n, 9n, 2n> = Examples.mb_fixture(True{}, Examples.MBHeadGap{})
  Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
    Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_4()),
      Bool.and(
        FinLib.vec_all_true(3n, Formula.live_sig_of(5n, 9n, 2n, tr, Examples.f9_1())),
        Bool.and(
          Trace.starts_at(5n, 9n, 2n, tr, 2n, Examples.f9_2()),
          Bool.and(
            Refs.inherited_deref(5n, 9n, fam,
              Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_0()),
              ObsExamples.f5_2(), Examples.f9_2(), Examples.f9_6()),
            Refs.inherited_deref(5n, 9n, fam,
              Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_2()),
              ObsExamples.f5_2(), Examples.f9_2(), Examples.f9_7()))))))

def obs_04_hg_ft2() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBHeadGap{}), ObsExamples.f5_2())

def obs_04_hg_ft4() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBHeadGap{}), ObsExamples.f5_4())

def obs_04_pg_refs() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, Examples.mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +tr: Trace.LassoTrace<5n, 9n, 2n> = Examples.mb_fixture(True{}, Examples.MBParentGap{})
  Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
    Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_4()),
      Bool.and(
        Trace.starts_at(5n, 9n, 2n, tr, 2n, Examples.f9_1()),
        Bool.not(Formula.vec_bool_eq(9n,
          Modifiers.inh_targets_mask(5n, 9n, fam,
            Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_0()),
            ObsExamples.f5_2(), Examples.f9_1()),
          Modifiers.inh_targets_mask(5n, 9n, fam,
            Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_2()),
            ObsExamples.f5_2(), Examples.f9_1()))))))

def obs_04_pg_ft2() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBParentGap{}), ObsExamples.f5_2())

def obs_04_pg_ft4() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, Examples.mb_model(True{})),
    Examples.mb_fixture(True{}, Examples.MBParentGap{}), ObsExamples.f5_4())

# 5. Losing a target violates finaltarget even while finalref holds
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Modifiers.holds_final_target(5n, 9n, 2n,
      Structural.struct_core(5n, Examples.mb_model(True{})),
      Examples.mb_fixture(True{}, Examples.MBLoseTarget{}), ObsExamples.f5_2()))

# 6. Adding a target violates finaltarget even while finalref holds
def obs_06() -> Nat:
  Logic.bool_to_nat(
    Modifiers.holds_final_target(5n, 9n, 2n,
      Structural.struct_core(5n, Examples.mb_model(True{})),
      Examples.mb_fixture(True{}, Examples.MBAddTarget{}), ObsExamples.f5_2()))

# 7. Feasibility separates from universality, source `!` != meta-failure, negative scenario conjunction
def obs_07_a() -> Bool:
  Bool.and(
    Properties.model_possible_bool(4n, 8n, 3n, Examples.prop_model(), Examples.prop_starts_present()),
    Bool.not(Properties.model_asserts_bool(4n, 8n, 3n, Examples.prop_model(),
      Examples.prop_starts_present())))

def obs_07_b() -> Bool:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = FormulaExamples.cycling_ctx()
  +src: Environment.ListEnv<8n> = FormulaExamples.source_env()
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  +err: Formula.SourceFormula = FormulaExamples.f_error()
  Bool.and(
    Formula.eval_at(4n, 8n, 3n, ctx, True{}, src, FormulaExamples.f_eventually_error(), 0n),
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, src,
        Formula.FNot{FormulaExamples.f_eventually_error()}, 0n),
      Bool.and(
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, rt,
          Formula.FNot{Formula.FImplies{err, Formula.FNext{err}}}, 0n)),
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, rt,
          Formula.FNot{Formula.FAnd{err, Formula.FNext{err}}}, 0n))))

# 8. A nested assertion fails when one sibling instance violates it
def obs_08() -> Nat:
  +body: Formula.SourceFormula =
    Formula.FAtom{Formula.ADomEq{Formula.DThisSingleton{}, Formula.DInTable{0n}}}
  Logic.bool_to_nat(
    Bool.or(
      nested_source_slots(4n, 8n, 3n, Examples.one_good_instance_ctx(),
        TracesExamples.f4_2(), body, 4n, FinLib.indices(4n)),
      Properties.constraint_holds_bool(4n, 8n, 1n, Examples.nested_sibling_pctx(),
        Properties.CNested{TracesExamples.f4_2(), Partial.PAtom{0n}})))

# 9. Transition chains: three states, conditional first source, non-persisting guard, parent cancel, mixed
def obs_09_a() -> Bool:
  +seq_f: Formula.SourceFormula = Transitions.chain_expand(Formula.FTruth{}, Examples.tr_sequence())
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  Bool.and(
    Formula.eval_at(4n, 8n, 3n, Examples.tr_timed_ctx(), True{}, rt, seq_f, 0n),
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, Examples.tr_timed_ctx(), True{}, rt, seq_f, 7n),
      Formula.eval_at(4n, 8n, 3n, Examples.tr_delayed_ctx(), True{}, rt,
        Transitions.chain_expand(Formula.FTruth{}, Examples.tr_guarded_eventual()), 0n)))

def obs_09_b() -> Bool:
  Bool.and(
    Trace.is_live_at(4n, 8n, 1n, Examples.tr_parent_gap_trace(), 0n, TracesExamples.f8_3()),
    Bool.and(
      Formula.eval_at(4n, 8n, 1n, Examples.tr_parent_gap_ctx(), True{}, FormulaExamples.source_env(),
        Transitions.chain_expand(Examples.tr_live_atom(), Examples.tr_leave_live()), 0n),
      Formula.eval_at(4n, 8n, 3n, Examples.tr_timed_ctx(), True{}, FormulaExamples.root_env(),
        Transitions.chain_expand(Formula.FTruth{}, Examples.tr_mixed_chain()), 0n)))

# 10. A missing intermediate state violates a chained transition
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Formula.eval_at(4n, 8n, 3n, Examples.tr_missing_middle_ctx(), True{}, FormulaExamples.root_env(),
      Transitions.chain_expand(Formula.FTruth{}, Examples.tr_sequence()), 0n))

# 11. Early source disappearance before target holds violates an eventual transition
def obs_11() -> Nat:
  Logic.bool_to_nat(
    Formula.eval_at(4n, 8n, 3n, FormulaExamples.cycling_ctx(), True{}, FormulaExamples.source_env(),
      Transitions.chain_expand(Examples.tr_live_atom(), Examples.tr_eventual_live()), 0n))

# 12. Complete 6x5 pattern/scope matrix passes all positive, negative, and opposite-sign checks
def obs_12_r0() -> Bool:
  pat_row_ok(0n)

def obs_12_r1() -> Bool:
  pat_row_ok(1n)

def obs_12_r2() -> Bool:
  pat_row_ok(2n)

def obs_12_r3() -> Bool:
  pat_row_ok(3n)

def obs_12_r4() -> Bool:
  pat_row_ok(4n)

def obs_12_r5() -> Bool:
  pat_row_ok(5n)

# 13. Mutation witness 1 (`0 -> 1`): D2 between late-trigger regression
def obs_13() -> Nat:
  Logic.bool_to_nat(Candidate.check_follow_between_later_trigger())

# 14. Mutation witness 2 (`0 -> 1`): D2 after first-opener regression
def obs_14() -> Nat:
  Logic.bool_to_nat(Candidate.check_precede_after_repeated_opener())

# 15. Pattern scope boundaries: unfinished, atClose, atOpen, simultaneous, cancel, gap, first closer, root attachment
def obs_15_a() -> Bool:
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  +p: Formula.SourceFormula = Examples.pat_p()
  +q: Formula.SourceFormula = Examples.pat_q()
  +r: Formula.SourceFormula = Examples.pat_r()
  +s: Formula.SourceFormula = Examples.pat_s()
  +sc_b: Patterns.Scope = Patterns.SBetween{q, r}
  +sc_au: Patterns.Scope = Patterns.SAfterUntil{q, r}
  Bool.and(pat_eval(Examples.unfinished_ctx(), True{}, rt, Patterns.PSometime{p}, sc_b, 0n),
    Bool.and(Bool.not(pat_eval(Examples.unfinished_ctx(), True{}, rt, Patterns.PSometime{p}, sc_au, 0n)),
      Bool.and(Bool.not(pat_eval(Examples.at_close_ctx(), True{}, rt, Patterns.PSometime{p}, sc_b, 0n)),
        Bool.and(pat_eval(Examples.at_close_ctx(), True{}, rt, Patterns.PNever{p}, sc_b, 0n),
          Bool.and(pat_eval(Examples.at_open_ctx(), True{}, rt, Patterns.PSometime{p}, sc_b, 0n),
            Bool.and(Bool.not(pat_eval(Examples.at_open_ctx(), True{}, rt, Patterns.PNever{p}, sc_b, 0n)),
              Bool.and(pat_eval(Examples.simultaneous_ctx(), True{}, rt, Patterns.PSometime{p}, sc_b, 0n),
                pat_eval(Examples.simultaneous_ctx(), True{}, rt, Patterns.PFollow{s, p}, sc_b, 0n))))))))

def obs_15_b() -> Bool:
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  +src: Environment.ListEnv<8n> = FormulaExamples.source_env()
  +p: Formula.SourceFormula = Examples.pat_p()
  +q: Formula.SourceFormula = Examples.pat_q()
  +r: Formula.SourceFormula = Examples.pat_r()
  +s: Formula.SourceFormula = Examples.pat_s()
  +sc_b: Patterns.Scope = Patterns.SBetween{q, r}
  +sc_au: Patterns.Scope = Patterns.SAfterUntil{q, r}
  +att_p: Partial.PartCtx<4n, 8n, 3n> = Examples.attachment_openers_pctx()
  +pa: Partial.PFormula = Examples.p_after_precedence()
  Bool.and(pat_eval(Examples.unfinished_ctx(), True{}, src, Patterns.PAlways{p}, sc_b, 0n),
    Bool.and(pat_eval(Examples.unfinished_ctx(), False{}, src, Patterns.PAlways{p}, sc_b, 0n),
      Bool.and(pat_eval(Examples.across_gap_ctx(), True{}, src, Patterns.PFollow{s, p}, sc_au, 0n),
        Bool.and(Bool.not(pat_eval(Examples.across_gap_ctx(), True{}, src, Patterns.PFollow{s, p}, sc_au, 3n)),
          Bool.and(Bool.not(pat_eval(Examples.repeated_closer_ctx(), True{}, rt, Patterns.PSometime{p}, sc_b, 0n)),
            Bool.and(
              Properties.constraint_holds_bool(4n, 8n, 3n, att_p,
                Properties.CRoot{Partial.PAlways{Partial.PInitially{pa}}}),
              Bool.not(Properties.constraint_holds_bool(4n, 8n, 3n, att_p,
                Properties.CRoot{Partial.PAlways{pa}}))))))))

# 16. Absent-reference outcomes A-E, explicit identity gaps, capture absence, non-resuming cancelled obligations
def obs_16_a() -> Bool:
  Bool.and(abs_outcomes_at(0n), abs_outcomes_at(2n))

def obs_16_b() -> Bool:
  +f1: Trace.LassoTrace<4n, 8n, 2n> = Examples.absent_fixture(1n)
  +f2: Trace.LassoTrace<4n, 8n, 2n> = Examples.absent_fixture(2n)
  +f3: Trace.LassoTrace<4n, 8n, 2n> = Examples.absent_fixture(3n)
  +cap_ctx: Formula.ObsCtx<4n, 8n, 2n> = Formula.ObsCtx{f1, Nil{}, Nil{}}
  +cap_env: Environment.ListEnv<8n> = Examples.absent_capture_env()
  +v: Formula.SourceFormula = Examples.absent_value()
  +ids_ok: Bool =
    Bool.and(Bool.not(Trace.is_live_at(4n, 8n, 2n, f1, 1n, TracesExamples.f8_3())),
      Bool.and(Trace.starts_at(4n, 8n, 2n, f1, 2n, TracesExamples.f8_3()),
        Bool.and(Bool.not(Trace.is_live_at(4n, 8n, 2n, f2, 1n, TracesExamples.f8_3())),
          Bool.and(Trace.is_live_at(4n, 8n, 2n, f2, 1n, TracesExamples.f8_4()),
            Bool.and(Trace.deref_at(4n, 8n, 2n, f2, 1n, TracesExamples.f4_2(), TracesExamples.f8_4(), TracesExamples.f8_5()),
              Bool.and(Bool.not(Properties.parent_present_at(4n, 8n, 2n, f3, TracesExamples.f8_3(), 1n)),
                Trace.starts_at(4n, 8n, 2n, f3, 2n, TracesExamples.f8_1())))))))
  +cap_ok: Bool =
    Bool.and(
      Formula.vec_bool_eq(8n,
        FinLib.get(FinLib.Vec(Bool, 8n), 3n,
          Formula.eval_dom_sig(4n, 8n, 2n, cap_ctx, cap_env, Formula.DLocal{0n}),
          TracesExamples.f3_1()),
        Environment.singleton_mask(8n, TracesExamples.f8_3())),
      Formula.vec_bool_eq(8n,
        FinLib.get(FinLib.Vec(Bool, 8n), 3n,
          Formula.eval_dom_sig(4n, 8n, 2n, cap_ctx, cap_env, Formula.DDerefOf{2n, Formula.DLocal{0n}}),
          TracesExamples.f3_1()),
        TracesExamples.z8()))
  +cancel_ok: Bool =
    Bool.and(abs_check(f3, Formula.FAnd{Formula.FNext{v}, Formula.FNext{Formula.FNot{v}}}, 0n),
      Bool.and(abs_check(Examples.absent_after_parent_gap(), Formula.FAlways{v}, 0n),
        Bool.not(abs_check(Examples.absent_after_parent_gap(), Formula.FAlways{v}, 2n))))
  Bool.and(ids_ok, Bool.and(cap_ok, cancel_ok))

# 17. Absent-reference transition boundaries, counter boundaries, permitted disappearance
def obs_17_a() -> Bool:
  Bool.and(abs_trans_at(0n), abs_trans_at(2n))

def obs_17_b() -> Bool:
  +ctr: Formula.SourceFormula = Examples.absent_counter()
  +f1: Trace.LassoTrace<4n, 8n, 2n> = Examples.absent_fixture(1n)
  +ctr_ok: Bool =
    Bool.and(abs_check(Examples.absent_fixture(4n), Formula.FAlways{ctr}, 0n),
      Bool.and(abs_check(Examples.absent_fixture(4n), ctr, 2n),
        Bool.and(Bool.not(abs_check(f1, ctr, 0n)),
          Bool.and(Bool.not(abs_check(Examples.absent_fixture(2n), ctr, 2n)),
            abs_check(Examples.absent_fixture(3n), ctr, 2n)))))
  +perm_ok: Bool =
    Bool.and(
      Properties.ctx_admits_model_bool(4n, 8n, 2n, TracesExamples.model(), Nil{},
        Partial.of_total_ctx(4n, 8n, 2n, Formula.ObsCtx{f1, Nil{}, Nil{}})),
      Bool.and(Trace.is_live_at(4n, 8n, 2n, f1, 0n, TracesExamples.f8_3()),
        Bool.not(Trace.is_live_at(4n, 8n, 2n, f1, 1n, TracesExamples.f8_3()))))
  Bool.and(ctr_ok, perm_ok)

# 18. Adding a hidden dereference tuple to an absent head invalidates the candidate lasso
def obs_18() -> Nat:
  Logic.bool_to_nat(
    Trace.trace_valid_bool(4n, 8n, 2n, TracesExamples.model(), Examples.absent_hidden_trace()))

# 19. Integer absent-reference witness is valid and separates literal 3 satisfaction from literal 4 failure
def obs_19_a() -> Bool:
  +sc: Structural.StructCore<3n> = ObsExamples.prim_model()
  +tr: Trace.LassoTrace<3n, 6n, 0n> = Examples.int_witness_trace()
  Bool.and(Structural.struct_wf_bool(3n, sc),
    Bool.and(
      Trace.identities_valid_bool(3n, 6n, Structural.authored_core(3n, sc),
        Trace.trace_ids(3n, 6n, 0n, tr)),
      Structural.struct_state_valid_bool(3n, 6n, sc,
        Snapshot.slot_cand_raw(3n, 6n, 0n, Structural.struct_core(3n, sc), tr, TracesExamples.f1_0()))))

def obs_19_b() -> Bool:
  +core: MCS.EffectiveCore<3n> = Structural.struct_core(3n, ObsExamples.prim_model())
  +tr: Trace.LassoTrace<3n, 6n, 0n> = Examples.int_witness_trace()
  +st: Primitives.PrimState<6n> = Examples.int_witness_state()
  +cenv1: Primitives.CapEnv<6n> = Primitives.closed_cap_env(6n, FormulaExamples.f6_1())
  +env1: Environment.ListEnv<6n> = Environment.closed_list_env(6n, FormulaExamples.f6_1())
  +eq3: Maybe<&2, Bool> = Primitives.eval_prim_atom(6n, st, cenv1,
    Primitives.PIntEq{Primitives.IExtract{Primitives.CSet{0n}}, Primitives.ILit{FormulaExamples.z_3()}})
  +eq4: Maybe<&2, Bool> = Primitives.eval_prim_atom(6n, st, cenv1,
    Primitives.PIntEq{Primitives.IExtract{Primitives.CSet{0n}}, Primitives.ILit{Examples.z_4()}})
  +pctx3: Partial.PartCtx<3n, 6n, 0n> = Partial.PartCtx{tr, [TracesExamples.vec1(Maybe<&2, Bool>, eq3)], Nil{}}
  +pctx4: Partial.PartCtx<3n, 6n, 0n> = Partial.PartCtx{tr, [TracesExamples.vec1(Maybe<&2, Bool>, eq4)], Nil{}}
  Bool.and(
    Properties.next_equal_value_bool(3n, 6n, 0n, core, tr,
      TracesExamples.f3_1(), FormulaExamples.f6_1(), FormulaExamples.f6_3(), 0n),
    Bool.and(
      Bool.not(Properties.next_equal_value_bool(3n, 6n, 0n, core, tr,
        TracesExamples.f3_1(), FormulaExamples.f6_1(), FormulaExamples.f6_4(), 0n)),
      Bool.and(maybe_bool_eq(eq3, Some{True{}}),
        Bool.and(maybe_bool_eq(eq4, Some{False{}}),
          Bool.and(
            Partial.satisfies_partial_at(3n, 6n, 0n, pctx3, True{}, env1, Partial.PNext{Partial.PAtom{0n}}, 0n),
            Bool.not(Partial.satisfies_partial_at(3n, 6n, 0n, pctx4, True{}, env1,
              Partial.PNext{Partial.PAtom{0n}}, 0n)))))))

# 20. Aggregate abstract multiplicity admits optional-ancestor global count 4 in 3..6 and nested exact-one
def obs_20_opt() -> Bool:
  +ac: AbstractMult.AbsCore<7n> = Examples.abs_source_ex(Some{Examples.range_3_6()})
  Bool.and(Structural.struct_wf_bool(7n, AbstractMult.abs_sc(7n, ac)),
    Bool.and(
      Trace.identities_valid_bool(7n, 6n, Structural.authored_core(7n, AbstractMult.abs_sc(7n, ac)),
        Trace.trace_ids(7n, 6n, 0n, Examples.abs_live_snap_4())),
      AbstractMult.abs_trace_valid_bool(7n, 6n, 0n, ac, Examples.abs_live_snap_4())))

def obs_20_nested() -> Bool:
  +ac: AbstractMult.AbsCore<8n> = Examples.abs_nested_source(NatLib.exact_range(1n))
  +tr: Trace.LassoTrace<8n, 7n, 1n> = ObsExamples.struct_trace(False{})
  Bool.and(Structural.struct_wf_bool(8n, AbstractMult.abs_sc(8n, ac)),
    Bool.and(
      Trace.identities_valid_bool(8n, 7n, Structural.authored_core(8n, AbstractMult.abs_sc(8n, ac)),
        Trace.trace_ids(8n, 7n, 1n, tr)),
      AbstractMult.abs_trace_valid_bool(8n, 7n, 1n, ac, tr)))

# 21. Two present parents totaling 8 heads violate global abstract upper bound 3..6
def obs_21() -> Nat:
  Logic.bool_to_nat(
    AbstractMult.abs_trace_valid_bool(7n, 11n, 0n,
      Examples.abs_source_ex(Some{Examples.range_3_6()}),
      Examples.abs_const_trace(True{})))

# 22. Absent optional parent leaving 4 heads violates global abstract lower bound 5..*
def obs_22() -> Nat:
  Logic.bool_to_nat(
    AbstractMult.abs_trace_valid_bool(7n, 6n, 0n,
      Examples.abs_source_ex(Some{Examples.range_5_inf()}),
      Examples.abs_live_snap_4()))

# 23. Later-state expansion violates every-state aggregate abstract multiplicity
def obs_23_s0() -> Bool:
  pool_abs_slot_valid(7n, 11n, 1n,
    Examples.abs_source_ex(Some{Examples.range_3_6()}),
    Examples.abs_expanding_trace(), ObsExamples.f2_0())

def obs_23_s1() -> Bool:
  pool_abs_slot_valid(7n, 11n, 1n,
    Examples.abs_source_ex(Some{Examples.range_3_6()}),
    Examples.abs_expanding_trace(), ObsExamples.f2_1())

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
def main() -> List<&2, Nat>:
  [Logic.bool_to_nat(Bool.and(obs_00_a(), obs_00_b())),
   obs_01(), obs_02(), obs_03(),
   Logic.bool_to_nat(
     Bool.and(obs_04_eff(),
       Bool.and(Bool.and(obs_04_rep_refs(), Bool.and(obs_04_rep_ft2(), obs_04_rep_ft4())),
         Bool.and(obs_04_bag(),
           Bool.and(Bool.and(obs_04_hg_refs(), Bool.and(obs_04_hg_ft2(), obs_04_hg_ft4())),
             Bool.and(obs_04_pg_refs(), Bool.and(obs_04_pg_ft2(), obs_04_pg_ft4()))))))),
   obs_05(), obs_06(),
   Logic.bool_to_nat(Bool.and(obs_07_a(), obs_07_b())),
   obs_08(),
   Logic.bool_to_nat(Bool.and(obs_09_a(), obs_09_b())),
   obs_10(), obs_11(),
   Logic.bool_to_nat(Bool.and(obs_12_r0(),
     Bool.and(obs_12_r1(),
       Bool.and(obs_12_r2(),
         Bool.and(obs_12_r3(), Bool.and(obs_12_r4(), obs_12_r5())))))),
   obs_13(), obs_14(),
   Logic.bool_to_nat(Bool.and(obs_15_a(), obs_15_b())),
   Logic.bool_to_nat(Bool.and(obs_16_a(), obs_16_b())),
   Logic.bool_to_nat(Bool.and(obs_17_a(), obs_17_b())),
   obs_18(),
   Logic.bool_to_nat(Bool.and(obs_19_a(), obs_19_b())),
   Logic.bool_to_nat(Bool.and(obs_20_opt(), obs_20_nested())),
   obs_21(), obs_22(),
   Logic.bool_to_nat(Bool.and(obs_23_s0(), obs_23_s1()))]
