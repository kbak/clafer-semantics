import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ../Observation/Structural.bend as Structural
import ../Observation/Examples.bend as ObsExamples
import ../Patterns/Modifiers.bend as Modifiers
import ../Patterns/Examples.bend as PatternsExamples
import ./Transport.bend as Transport
import ./Bounds.bend as Bounds
import ./Classification.bend as Classification
import ./Lowering.bend as Lowering
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 24-element observation vector matching
# tests/bend_behavioral_initializers_comparison.lean.
# Expected: [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0]
# Mutated:  [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0]

def outcome_is_ok(-A: Data, +res: Classification.ClassOutcome<A>) -> Bool:
  match res:
    case Classification.COk{_}: True{}
    case Classification.CErr{_}: False{}

# ---------------------------------------------------------------------------
# 24 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. Source-context transport preserves false temporal condition under original Box attachment and yields 2
def obs_00() -> Nat:
  +moved_env: Environment.ListEnv<8n> = Examples.moved_box1_to_x3_env()
  +orig_cond: Bool =
    Formula.eval_at(4n, 8n, 1n, Examples.disappearing_ctx(), True{},
      FormulaExamples.machine_env(), Examples.flag_condition(), 0n)
  +rhs_val: Maybe<&2, IntLib.Integer> =
    Examples.transport_cond_rhs(moved_env, Examples.flag_condition(), 0n)
  Logic.bool_to_nat(
    Bool.and(Examples.maybe_int_eq(rhs_val, Some{FormulaExamples.z_2()}),
      Bool.not(orig_cond)))

# 1. Name-only rewrite into child context flips the condition and yields Some{1}, refuting Some{2}
def obs_01() -> Nat:
  +naive_val: Maybe<&2, IntLib.Integer> =
    Examples.transport_cond_rhs(FormulaExamples.source_env(), Examples.flag_condition(), 0n)
  Logic.bool_to_nat(Examples.maybe_int_eq(naive_val, Some{FormulaExamples.z_2()}))

# 2. Transport preserves parent navigation across absence while direct absent navigation is empty and captures stay intact
def obs_02() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 1n> = Examples.disappearing_ctx()
  +moved_par: FinLib.Vec(Bool, 8n) =
    FinLib.get(FinLib.Vec(Bool, 8n), 2n,
      Formula.eval_dom_sig(4n, 8n, 1n, ctx, Examples.moved_box1_to_x3_env(), Formula.DThisParent{}),
      ObsExamples.f2_1())
  +direct_par: FinLib.Vec(Bool, 8n) =
    FinLib.get(FinLib.Vec(Bool, 8n), 2n,
      Formula.eval_dom_sig(4n, 8n, 1n, ctx, FormulaExamples.source_env(), Formula.DThisParent{}),
      ObsExamples.f2_1())
  +cap_val: FinLib.Vec(Bool, 8n) =
    FinLib.get(FinLib.Vec(Bool, 8n), 2n,
      Formula.eval_dom_sig(4n, 8n, 1n, ctx, Examples.moved_captured_box1_to_x4_env(), Formula.DLocal{0n}),
      ObsExamples.f2_1())
  Logic.bool_to_nat(
    Bool.and(Formula.vec_bool_eq(8n, moved_par, Examples.mask8_0()),
      Bool.and(Formula.vec_bool_eq(8n, direct_par, TracesExamples.z8()),
        Formula.vec_bool_eq(8n, cap_val, Examples.mask8_3()))))

# 3. Historical strict legacy profile rejects `:=` (LegacyDefault{}) elaboration
def obs_03() -> Nat:
  Logic.bool_to_nat(Transport.is_some(Bool, Bounds.legacy_elaborate(Bounds.LegacyDefault{})))

# 4. Empty collection at parent birth satisfies CollectionBirths even with undefined RHS and later additions
def obs_04() -> Nat:
  Logic.bool_to_nat(
    Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.delayed_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICParentBirth{}, 0n}))

# 5. Later additions with an undefined RHS violate EveryLive
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.delayed_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICEveryLive{}, 0n}))

# 6. Legacy strict implication rejects division-by-zero RHS even on an empty head set
def obs_06() -> Nat:
  Logic.bool_to_nat(
    Bounds.legacy_strict_bool(6n, ObsExamples.z6(), ObsExamples.z6(), Examples.zero_div_rhs()))

# 7. Late single birth succeeds with defined RHS at birth, and never-present head satisfies SingleBirths with undefined RHS
def obs_07() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.delayed_view(),
        Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 1n}),
      Lowering.check_obligation(8n, 0n, TracesExamples.f1_0(), Examples.never_present_view(),
        Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n})))

# 8. Wrong target value at head rebirth violates SingleBirths
def obs_08() -> Nat:
  Logic.bool_to_nat(
    Lowering.check_obligation(8n, 3n, TracesExamples.f4_0(), Examples.rebirth_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n}))

# 9. Shorthand initializer classification admits defaults, parented/parentless abstract clocks, and concrete optional
def obs_09() -> Nat:
  Logic.bool_to_nat(
    Bool.and(NatLib.range_eq(Syntax.group_card_child_default(Syntax.GOpt{}), NatLib.optional()),
      Bool.and(NatLib.range_eq(Syntax.group_card_child_default(Syntax.GBounds{NatLib.unrestricted()}), NatLib.mandatory()),
        Bool.and(Classification.outcome_clock_eq(
            Classification.classify(Classification.DeclMeta{True{}, True{}, None{}, Syntax.GOpt{}}, True{}, None{}),
            Classification.COk{Classification.CInstBirth{}}),
          Bool.and(Classification.outcome_clock_eq(
              Classification.classify(Classification.DeclMeta{True{}, True{}, Some{NatLib.unrestricted()}, Syntax.GOpt{}}, False{}, None{}),
              Classification.COk{Classification.CParBirth{}}),
            Bool.and(Classification.outcome_clock_eq(
                Classification.classify(Classification.DeclMeta{True{}, False{}, None{}, Syntax.GOpt{}}, True{}, None{}),
                Classification.COk{Classification.CInstBirth{}}),
              Bool.and(Classification.outcome_clock_eq(
                  Classification.classify(Classification.DeclMeta{True{}, False{}, Some{NatLib.unrestricted()}, Syntax.GOpt{}}, False{}, None{}),
                  Classification.COk{Classification.CGlobZero{}}),
                Classification.outcome_clock_eq(
                  Classification.classify(Classification.DeclMeta{False{}, True{}, Some{NatLib.optional()}, Syntax.GOpt{}}, False{}, None{}),
                  Classification.COk{Classification.CInstBirth{}}))))))))

# 10. Bounded parentless abstract shorthand, non-scalar abstract single, and invalid bounds are rejected
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Bool.or(outcome_is_ok(Classification.Clock,
        Classification.classify(Classification.DeclMeta{True{}, False{}, Some{NatLib.optional()}, Syntax.GOpt{}}, True{}, None{})),
      Bool.or(outcome_is_ok(Classification.Clock,
          Classification.classify(Classification.DeclMeta{True{}, False{}, Some{Examples.range_2_2()}, Syntax.GOpt{}}, False{}, None{})),
        Bool.or(outcome_is_ok(Classification.Clock,
            Classification.classify(Classification.DeclMeta{True{}, False{}, Some{Examples.range_1_inf()}, Syntax.GOpt{}}, True{}, None{})),
          Bool.or(outcome_is_ok(Classification.Clock,
              Classification.classify(Classification.DeclMeta{True{}, True{}, None{}, Syntax.GOpt{}}, False{}, None{})),
            outcome_is_ok(Classification.Clock,
              Classification.classify(Classification.DeclMeta{False{}, True{}, Some{Examples.range_2_1()}, Syntax.GOpt{}}, True{}, None{})))))))

# 11. Conservative scalar admission examples (literals, duplicate union, multi union, inter, extent, partial div)
def obs_11() -> Nat:
  +u: List<&2, Bool> = Examples.scalar_leaves_uncert()
  +c: List<&2, Bool> = Examples.scalar_leaves_cert()
  Logic.bool_to_nat(
    Bool.and(Bounds.scalar_expr(u, Bounds.SELeaf{0n}),
      Bool.and(Bounds.scalar_expr(u, Bounds.SEUnion{Bounds.SELeaf{0n}, Bounds.SELeaf{0n}}),
        Bool.and(Bool.not(Bounds.scalar_expr(u, Bounds.SEUnion{Bounds.SELeaf{0n}, Bounds.SELeaf{1n}})),
          Bool.and(Bounds.scalar_expr(u, Bounds.SEInter{Bounds.SELeaf{2n}, Bounds.SELeaf{0n}}),
            Bool.and(Bool.not(Bounds.scalar_expr(u, Bounds.SELeaf{2n})),
              Bool.and(Bounds.scalar_expr(c, Bounds.SELeaf{2n}),
                Bounds.scalar_expr(u, Bounds.SELeaf{3n}))))))))

# 12. Inherited per-instance initializer rejects a late birth with a mismatched target
def obs_12() -> Nat:
  Logic.bool_to_nat(
    Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(), Examples.lc_late_two_view(),
      Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICInstanceBirth{}, 0n}))

# 13. Global collection aggregates across parents and repeated-target bag satisfies exact-three birth
def obs_13_a() -> Bool:
  Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(), Examples.lc_cross_view(),
    Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICParentBirth{}, 0n})

def obs_13_b() -> Bool:
  +sc: Structural.StructCore<5n> = PatternsExamples.mb_model(True{})
  +tr: Trace.LassoTrace<5n, 9n, 0n> = Examples.restart_bag_0_trace()
  +cand: Semantics.FinCandidate<5n, 9n> =
    Snapshot.slot_cand_raw(5n, 9n, 0n, Structural.struct_core(5n, sc), tr, TracesExamples.f1_0())
  Bool.and(Structural.struct_wf_bool(5n, sc),
    Bool.and(
      Trace.identities_valid_bool(5n, 9n, Structural.authored_core(5n, sc),
        Trace.trace_ids(5n, 9n, 0n, tr)),
      Bool.and(
        Trace.state_valid_bool(5n, 9n, Structural.authored_core(5n, sc), cand),
        Bool.and(
          Structural.ref_coherent_bool(5n, 9n, sc, cand),
          Bool.and(
            Structural.inherited_keys_bool(5n, 9n, sc, cand),
            Lowering.check_obligation(9n, 0n, TracesExamples.f1_0(), Examples.restart_bag_0_view(),
              Classification.Oblig{2n, Classification.OKParent{}, Classification.ICParentBirth{}, 0n}))))))

# 14. Missing target in nonempty bag collection is rejected by guarded initializer equation
def obs_14() -> Nat:
  Logic.bool_to_nat(Examples.lose_target_1_guarded_67())

# 15. Changing RHS violates constant `=` equality across live states
def obs_15() -> Nat:
  Logic.bool_to_nat(
    Lowering.check_obligation(9n, 1n, ObsExamples.f2_1(), Examples.prod_fixed_view(),
      Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICEveryLive{}, 2n}))

# 16. Production elaboration preserves distinct original root vs concrete parent contexts
def obs_16() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Lowering.check_obligation(9n, 0n, TracesExamples.f1_0(),
        Examples.prod_context_view(Transport.ORoot{}),
        Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICInstanceBirth{}, 0n}),
      Bool.not(Lowering.check_obligation(9n, 0n, TracesExamples.f1_0(),
        Examples.prod_context_view(Transport.OParent{}),
        Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n}))))

# 17. Production elaboration satisfies parent replacement, simultaneous mutual init, and source temporal condition
def obs_17_a() -> Bool:
  Bool.and(
    Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.repl_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n}),
    Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.simul_x_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n}))

def obs_17_b() -> Bool:
  Lowering.check_obligation(8n, 1n, ObsExamples.f2_1(), Examples.source_x_view(),
    Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n})

# 18. Mutation witness 1 (`1 -> 0`): bounded 0..3 parentless abstract + explicit Some{SelColl{}}
def obs_18() -> Nat:
  Logic.bool_to_nat(Candidate.check_bounded_explicit_collection())

# 19. Mutation witness 2 (`1 -> 0`): bounded 0..3 parentless abstract + explicit Some{SelInst{}}
def obs_19() -> Nat:
  Logic.bool_to_nat(Candidate.check_bounded_explicit_instance())

# 20. Mutation witness 3 (`0 -> 1`): constant exact-3 bag + explicit Some{SelInst{}}
def obs_20() -> Nat:
  Logic.bool_to_nat(Candidate.check_constant_bag_explicit_instance())

# 21. Explicit per-instance head rebirth and parent collection rebirth both recheck and reject stale values
def obs_21() -> Nat:
  Logic.bool_to_nat(
    Bool.or(
      Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(), Examples.mb_head_gap_view(),
        Classification.Oblig{2n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n}),
      Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(), Examples.mb_parent_gap_view(),
        Classification.Oblig{2n, Classification.OKParent{}, Classification.ICParentBirth{}, 0n})))

# 22. Plural concrete per-instance duplicates, duplicate bag collection, and lowered finality cores all succeed
def obs_22_a() -> Bool:
  Bool.and(
    Bool.and(
      FinLib.get(Bool, 11n, Examples.mask11_3456(), Examples.f11_3()),
      Lowering.check_obligation(11n, 0n, TracesExamples.f1_0(), Examples.plural_dup_view(),
        Classification.Oblig{3n, Classification.OKParent{}, Classification.ICInstanceBirth{}, 0n})),
    Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(), Examples.mb_bag_view(),
      Classification.Oblig{2n, Classification.OKParent{}, Classification.ICParentBirth{}, 0n}))

def obs_22_b_ref() -> Bool:
  Modifiers.holds_final_ref(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBReplace{}), ObsExamples.f5_2())

def obs_22_b_ft() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBReplace{}), ObsExamples.f5_2())

def obs_22_b_nfin() -> Bool:
  Bool.not(Modifiers.holds_final(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBReplace{}), ObsExamples.f5_2()))

def obs_22_b_core() -> Bool:
  Bool.and(
    Lowering.all_core_mod_anchor_free(5n,
      Lowering.lower_placed_modifier(5n, ObsExamples.f5_2(), Modifiers.MFinalTarget{}, 0n, 1n, 2n)),
    Examples.check_mb_targets_lowered_core(PatternsExamples.MBReplace{}))

def obs_22_c_hg_ref() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, PatternsExamples.mb_model(True{}))
  +tr: Trace.LassoTrace<5n, 9n, 2n> = PatternsExamples.mb_fixture(True{}, PatternsExamples.MBHeadGap{})
  Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
    Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_4()))

def obs_22_c_hg_ft2() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBHeadGap{}), ObsExamples.f5_2())

def obs_22_c_hg_ft4() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBHeadGap{}), ObsExamples.f5_4())

def obs_22_c_pg_ref() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, PatternsExamples.mb_model(True{}))
  +tr: Trace.LassoTrace<5n, 9n, 2n> = PatternsExamples.mb_fixture(True{}, PatternsExamples.MBParentGap{})
  Bool.and(Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_2()),
    Modifiers.holds_final_ref(5n, 9n, 2n, core, tr, ObsExamples.f5_4()))

def obs_22_c_pg_ft2() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBParentGap{}), ObsExamples.f5_2())

def obs_22_c_pg_ft4() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBParentGap{}), ObsExamples.f5_4())

def obs_22_c_core() -> Bool:
  Examples.check_mb_targets_lowered_core(PatternsExamples.MBParentGap{})

# 23. Lowered `finaltarget` core rejects target loss
def obs_23_a() -> Bool:
  Modifiers.holds_final_target(5n, 9n, 2n,
    Structural.struct_core(5n, PatternsExamples.mb_model(True{})),
    PatternsExamples.mb_fixture(True{}, PatternsExamples.MBLoseTarget{}), ObsExamples.f5_2())

def obs_23_b() -> Bool:
  Examples.check_mb_targets_lowered_core(PatternsExamples.MBLoseTarget{})

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~initializer-clock-selection~1]
# [utest->req~behavioral-initializer-birth-test~1]
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-qualification~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(), obs_06(), obs_07(),
   obs_08(), obs_09(), obs_10(), obs_11(), obs_12(),
   Logic.bool_to_nat(Bool.and(obs_13_a(), obs_13_b())),
   obs_14(), obs_15(), obs_16(),
   Logic.bool_to_nat(Bool.and(obs_17_a(), obs_17_b())),
   obs_18(), obs_19(), obs_20(), obs_21(),
   Logic.bool_to_nat(
     Bool.and(obs_22_a(),
       Bool.and(
         Bool.and(obs_22_b_ref(), Bool.and(obs_22_b_ft(), Bool.and(obs_22_b_nfin(), obs_22_b_core()))),
         Bool.and(
           Bool.and(obs_22_c_hg_ref(), Bool.and(obs_22_c_hg_ft2(), obs_22_c_hg_ft4())),
           Bool.and(obs_22_c_pg_ref(), Bool.and(obs_22_c_pg_ft2(), Bool.and(obs_22_c_pg_ft4(), obs_22_c_core()))))))),
   Logic.bool_to_nat(Bool.and(obs_23_a(), obs_23_b()))]
