import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../FormulasIntegers/Integers.bend as Integers
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ./References.bend as Refs
import ./Structural.bend as Structural
import ./Primitives.bend as Primitives
import ./Partial.bend as Partial
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 24-element observation vector matching
# tests/bend_behavioral_observation_comparison.lean.
# Expected: [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0]
# Mutated:  [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0]

# ---------------------------------------------------------------------------
# Local Data-first equality, admissibility, and anchor-freeness helpers
# ---------------------------------------------------------------------------

def assign_list_eq(+nu: Nat,
    +xs: List<&2, Refs.AssignPair<nu>>,
    +ys: List<&2, Refs.AssignPair<nu>>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> ta b <> tb:
      Bool.and(Refs.assign_pair_eq(nu, a, b), assign_list_eq(nu, ta, tb))
    case _ _: False{}

def link_list_eq(+nu: Nat,
    +xs: List<&2, Structural.SupportLink<nu>>,
    +ys: List<&2, Structural.SupportLink<nu>>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> ta b <> tb:
      Bool.and(Structural.support_link_eq(nu, a, b), link_list_eq(nu, ta, tb))
    case _ _: False{}

def maybe_bool_eq(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: Logic.bool_eq(x, y)
    case _ _: False{}

def maybe_vec_bool_eq(+nu: Nat,
    +a: Maybe<&2, FinLib.Vec(Bool, nu)>,
    +b: Maybe<&2, FinLib.Vec(Bool, nu)>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: Formula.vec_bool_eq(nu, x, y)
    case _ _: False{}

def atom_anchor_free(+a: Formula.AtomRef) -> Bool:
  match a:
    case Formula.AStartsThis{}: False{}
    case Formula.AEndsThis{}: False{}
    case _: True{}

def core_anchor_free(+c: Formula.CoreFormula) -> Bool:
  match c:
    case Formula.CAtom{a}: atom_anchor_free(a)
    case Formula.CTruth{}: True{}
    case Formula.CNot{p}: core_anchor_free(p)
    case Formula.CAnd{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.COr{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CNext{p}: core_anchor_free(p)
    case Formula.CUntil{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CWeakUntil{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CPrevious{p}: core_anchor_free(p)
    case Formula.CSince{p, q}: Bool.and(core_anchor_free(p), core_anchor_free(q))
    case Formula.CQuant{_, _, body}: core_anchor_free(body)
    case Formula.CLetSet{_, body}: core_anchor_free(body)

def struct_slot_valid(+nc: Nat, +nu: Nat, +last: Nat,
    +sc: Structural.StructCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +s: FinLib.At(1n+last)) -> Bool:
  Structural.struct_state_valid_bool(nc, nu, sc,
    Snapshot.slot_cand_raw(nc, nu, last, Structural.struct_core(nc, sc), tr, s))

def struct_admissible_1slot(+nc: Nat, +nu: Nat,
    +sc: Structural.StructCore<nc>, +tr: Trace.LassoTrace<nc, nu, 0n>) -> Bool:
  Bool.and(
    Structural.struct_wf_bool(nc, sc),
    Bool.and(
      Trace.identities_valid_bool(nc, nu, Structural.authored_core(nc, sc),
        Trace.trace_ids(nc, nu, 0n, tr)),
      struct_slot_valid(nc, nu, 0n, sc, tr, TracesExamples.f1_0())))

def struct_admissible_2slot(+nc: Nat, +nu: Nat,
    +sc: Structural.StructCore<nc>, +tr: Trace.LassoTrace<nc, nu, 1n>) -> Bool:
  Bool.and(
    Structural.struct_wf_bool(nc, sc),
    Bool.and(
      Trace.identities_valid_bool(nc, nu, Structural.authored_core(nc, sc),
        Trace.trace_ids(nc, nu, 1n, tr)),
      Bool.and(
        struct_slot_valid(nc, nu, 1n, sc, tr, Examples.f2_0()),
        struct_slot_valid(nc, nu, 1n, sc, tr, Examples.f2_1()))))

# ---------------------------------------------------------------------------
# 24 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. Swapping reference assignments preserves heads and targets while distinguishing assignments
def obs_00() -> Nat:
  +s0: Refs.ObsConfig<1n, 5n> = Examples.swapped_obs(False{})
  +s1: Refs.ObsConfig<1n, 5n> = Examples.swapped_obs(True{})
  +d0: FinLib.At(1n) = TracesExamples.f1_0()
  +p0: FinLib.At(5n) = Examples.f5_0()
  Logic.bool_to_nat(
    Bool.and(
      Semantics.vec_bool_eq(5n, Refs.obs_heads(1n, 5n, s0, d0, p0), Refs.obs_heads(1n, 5n, s1, d0, p0)),
      Bool.and(
        Semantics.vec_bool_eq(5n, Refs.obs_targets(1n, 5n, s0, d0, p0), Refs.obs_targets(1n, 5n, s1, d0, p0)),
        Bool.not(assign_list_eq(5n,
          Refs.obs_assignments(1n, 5n, s0, d0, p0),
          Refs.obs_assignments(1n, 5n, s1, d0, p0))))))

# 1. Bag head vs target counts (2 heads, 1 target) and finite integer target observation (-37)
def obs_01() -> Nat:
  +cyc0: Refs.ObsConfig<4n, 8n> =
    Refs.obs_of_slot(4n, 8n, 3n, TracesExamples.model(), TracesExamples.cycling(), TracesExamples.f4_0())
  +ir: Refs.ObsConfig<1n, 4n> = Examples.int_refs_obs()
  +ir_tgts: FinLib.Vec(Bool, 4n) = Refs.obs_targets(1n, 4n, ir, TracesExamples.f1_0(), TracesExamples.f4_0())
  Logic.bool_to_nat(
    Bool.and(
      NatLib.nat_eq(FinLib.count_true(8n,
        Refs.obs_heads(4n, 8n, cyc0, TracesExamples.f4_2(), TracesExamples.f8_1())), 2n),
      Bool.and(
        NatLib.nat_eq(FinLib.count_true(8n,
          Refs.obs_targets(4n, 8n, cyc0, TracesExamples.f4_2(), TracesExamples.f8_1())), 1n),
        Bool.and(
          NatLib.nat_eq(FinLib.count_true(4n, ir_tgts), 1n),
          IntLib.maybe_int_eq(
            Integers.coerce_int_set(4n, Examples.int_refs_tags(), ir_tgts),
            Some{Examples.z_neg37()})))))

# 2. Absent reference head has no raw or inherited dereference tuple
def obs_02() -> Nat:
  +cyc1: Refs.ObsConfig<4n, 8n> =
    Refs.obs_of_slot(4n, 8n, 3n, TracesExamples.model(), TracesExamples.cycling(), TracesExamples.f4_1())
  Logic.bool_to_nat(
    Bool.or(
      Trace.deref_at(4n, 8n, 3n, TracesExamples.cycling(), 1n,
        TracesExamples.f4_2(), TracesExamples.f8_3(), TracesExamples.f8_5()),
      Refs.inherited_deref(4n, 8n, MCS.core_family(4n, TracesExamples.model()), cyc1,
        TracesExamples.f4_2(), TracesExamples.f8_3(), TracesExamples.f8_5())))

# 3. Inherited reference resolves to nearest declared owner along the super chain
def obs_03() -> Nat:
  +fam: MCS.Family<5n> = Examples.inh_family()
  Logic.bool_to_nat(
    Bool.and(
      Refs.owner_res_eq(5n, Refs.lookup_owner(5n, fam, Examples.f5_2()),
        Refs.FoundOwner{Examples.f5_1(), Examples.f5_3(), False{}}),
      Bool.and(
        Refs.owner_res_eq(5n, Refs.lookup_owner(5n, fam, Examples.f5_4()),
          Refs.FoundOwner{Examples.f5_4(), Examples.f5_3(), True{}}),
        Bool.not(Refs.owner_res_eq(5n, Refs.lookup_owner(5n, fam, Examples.f5_4()),
          Refs.FoundOwner{Examples.f5_1(), Examples.f5_3(), False{}})))))

# 4. Reference target declaration is not the reference owner
def obs_04() -> Nat:
  +ow_res: Refs.OwnerResult<5n> = Refs.lookup_owner(5n, Examples.inh_family(), Examples.f5_2())
  Logic.bool_to_nat(
    FinLib.fin_eq(5n, Refs.owner_res_owner(5n, Examples.f5_0(), ow_res), Examples.f5_3()))

# 5. Inherited bag heads share a changing target and disappear when heads leave live state
def obs_05() -> Nat:
  +fam: MCS.Family<5n> = Examples.inh_family()
  +st0: Refs.ObsConfig<5n, 5n> = Examples.inh_state(0n)
  +st1: Refs.ObsConfig<5n, 5n> = Examples.inh_state(1n)
  +st2: Refs.ObsConfig<5n, 5n> = Examples.inh_state(2n)
  Logic.bool_to_nat(
    Bool.and(
      Bool.and(
        Refs.inherited_deref(5n, 5n, fam, st0, Examples.f5_2(), Examples.f5_1(), Examples.f5_3()),
        Bool.and(
          Refs.inherited_deref(5n, 5n, fam, st0, Examples.f5_2(), Examples.f5_2(), Examples.f5_3()),
          Bool.not(FinLib.fin_eq(5n, Examples.f5_1(), Examples.f5_2())))),
      Bool.and(
        Bool.and(
          Refs.inherited_deref(5n, 5n, fam, st1, Examples.f5_2(), Examples.f5_1(), Examples.f5_4()),
          Bool.not(Refs.inherited_deref(5n, 5n, fam, st1, Examples.f5_2(), Examples.f5_1(), Examples.f5_3()))),
        Bool.and(
          Bool.not(Refs.inherited_deref(5n, 5n, fam, st2, Examples.f5_2(), Examples.f5_1(), Examples.f5_3())),
          Logic.bool_eq(
            Refs.inherited_deref(5n, 5n, fam, st0, Examples.f5_2(), Examples.f5_1(), Examples.f5_3()),
            Refs.inherited_deref(5n, 5n, fam, st0, Examples.f5_1(), Examples.f5_1(), Examples.f5_3()))))))

# 6. Richer behavioral structural models (nested abstract and redeclared reference) are admitted
def obs_06_ff() -> Bool:
  struct_admissible_2slot(8n, 7n, Examples.struct_model(False{}, False{}), Examples.struct_trace(False{}))

def obs_06_tt() -> Bool:
  struct_admissible_2slot(8n, 7n, Examples.struct_model(True{}, True{}), Examples.struct_trace(True{}))

def obs_06() -> Nat:
  Logic.bool_to_nat(Bool.and(obs_06_ff(), obs_06_tt()))

# 7. Nested abstract under concrete parent lies outside the old guarded family domain
def obs_07() -> Nat:
  Logic.bool_to_nat(
    MCS.family_well_formed_bool(8n,
      Structural.struct_family(8n, Examples.struct_model(True{}, False{}))))

# 8. Set-reference duplicate target within a containment fiber is rejected
def obs_08() -> Nat:
  Logic.bool_to_nat(
    struct_slot_valid(8n, 7n, 1n, Examples.struct_set_model(), Examples.struct_trace(False{}), Examples.f2_0()))

# 9. Conflicting redeclared reference refinement tuple is rejected
def obs_09() -> Nat:
  Logic.bool_to_nat(
    struct_slot_valid(8n, 7n, 1n, Examples.struct_model(False{}, True{}),
      Examples.struct_conflicting(), Examples.f2_0()))

# 10. Inherited effective group bound overflow is rejected
def obs_10() -> Nat:
  Logic.bool_to_nat(
    struct_slot_valid(8n, 7n, 1n, Examples.struct_too_small_group(),
      Examples.struct_trace(False{}), Examples.f2_0()))

# 11. Structural support binding keeps distinct target links, updates explicit deref, and satisfies inclusion
def obs_11() -> Nat:
  +sc: Structural.StructCore<8n> = Examples.struct_model(False{}, False{})
  +sc_r: Structural.StructCore<8n> = Examples.struct_model(False{}, True{})
  +fam: MCS.Family<8n> = Structural.struct_family(8n, sc)
  +tr: Trace.LassoTrace<8n, 7n, 1n> = Examples.struct_trace(False{})
  +tr_r: Trace.LassoTrace<8n, 7n, 1n> = Examples.struct_trace(True{})
  +obs0: Refs.ObsConfig<8n, 7n> = Refs.obs_of_slot(8n, 7n, 1n, Structural.struct_core(8n, sc), tr, Examples.f2_0())
  +obs1: Refs.ObsConfig<8n, 7n> = Refs.obs_of_slot(8n, 7n, 1n, Structural.struct_core(8n, sc), tr, Examples.f2_1())
  +cand_r0: Semantics.FinCandidate<8n, 7n> =
    Snapshot.slot_cand_raw(8n, 7n, 1n, Structural.struct_core(8n, sc_r), tr_r, Examples.f2_0())
  +l1: Structural.SupportLink<7n> = Structural.TargetLink{Examples.f7_2(), Examples.f7_3(), Examples.f7_5()}
  +l2: Structural.SupportLink<7n> = Structural.TargetLink{Examples.f7_2(), Examples.f7_4(), Examples.f7_5()}
  +links_ok: Bool =
    Bool.and(
      Bool.not(Structural.support_link_eq(7n, l1, l2)),
      Bool.and(
        FinLib.fin_eq(7n, Structural.support_link_src(7n, l1), Structural.support_link_src(7n, l2)),
        Bool.and(
          FinLib.fin_eq(7n, Structural.support_link_tgt(7n, l1), Structural.support_link_tgt(7n, l2)),
          link_list_eq(7n, Structural.target_links(8n, 7n, cand_r0, TracesExamples.f8_5()), [l1, l2]))))
  +deref_ok: Bool =
    Bool.and(
      Refs.inherited_deref(8n, 7n, fam, obs0, TracesExamples.f8_5(), Examples.f7_3(), Examples.f7_5()),
      Bool.and(
        Refs.inherited_deref(8n, 7n, fam, obs1, TracesExamples.f8_5(), Examples.f7_3(), Examples.f7_6()),
        Bool.not(Refs.inherited_deref(8n, 7n, fam, obs1, TracesExamples.f8_5(), Examples.f7_3(), Examples.f7_5()))))
  +incl_ok: Bool =
    Semantics.mask_subset_bool(7n,
      Groups.head_mask(8n, 7n, Refs.obs_rel(8n, 7n, obs0), TracesExamples.f8_5()),
      Groups.head_mask(8n, 7n, Refs.obs_rel(8n, 7n, obs0), TracesExamples.f8_7()))
  Logic.bool_to_nat(Bool.and(links_ok, Bool.and(deref_ok, incl_ok)))

# 12. Inheritance from a concrete clafer is admitted in behavioral source semantics outside the static guard
def obs_12() -> Nat:
  +sc: Structural.StructCore<3n> = Examples.concrete_inh_model()
  Logic.bool_to_nat(
    Bool.and(
      struct_admissible_1slot(3n, 2n, sc, Examples.concrete_inh_trace()),
      Bool.not(MCS.core_supported_bool(3n, Structural.struct_core(3n, sc)))))

# 13. Integer carrier admits trace; stored head tracks current target while captured target stays fixed
def obs_13() -> Nat:
  +st1: Primitives.PrimState<6n> = Examples.prim_state_at(Examples.f2_1())
  +cenv_h1: Primitives.CapEnv<6n> =
    Primitives.push_cap_singleton(6n, Primitives.closed_cap_env(6n, FormulaExamples.f6_0()), FormulaExamples.f6_1())
  +cenv_t3: Primitives.CapEnv<6n> =
    Primitives.push_cap_singleton(6n, Primitives.closed_cap_env(6n, FormulaExamples.f6_0()), FormulaExamples.f6_3())
  +lenv_h1: Environment.ListEnv<6n> =
    Environment.push_list_env(6n,
      Environment.closed_list_env(6n, FormulaExamples.f6_0()),
      Environment.singleton_mask(6n, FormulaExamples.f6_1()))
  +deref_at_1: FinLib.Vec(Bool, 6n) =
    FinLib.get(FinLib.Vec(Bool, 6n), 2n,
      Formula.eval_dom_sig(3n, 6n, 1n, Examples.prim_obs_ctx(), lenv_h1,
        Formula.DDerefOf{1n, Formula.DLocal{0n}}),
      Examples.f2_1())
  Logic.bool_to_nat(
    Bool.and(
      struct_admissible_2slot(3n, 6n, Examples.prim_model(), Examples.prim_trace()),
      Bool.and(
        IntLib.maybe_int_eq(
          Primitives.eval_int(6n, st1, cenv_h1, Primitives.ICoerce{Primitives.CSet{0n}}),
          Some{FormulaExamples.z_5()}),
        Bool.and(
          IntLib.maybe_int_eq(
            Integers.coerce_int_set(6n, Examples.prim_tags(), deref_at_1),
            Some{FormulaExamples.z_5()}),
          maybe_vec_bool_eq(6n,
            Primitives.eval_col(6n, st1, cenv_t3, Primitives.CLocal{0n}),
            Some{Integers.singleton_mask(6n, FormulaExamples.f6_3())})))))

# 14. Occurrence-indexed reference head sum counts both heads (6) and empty extrema differs from literal 0
def obs_14() -> Nat:
  +st0: Primitives.PrimState<6n> = Examples.prim_state_at(Examples.f2_0())
  +cenv0: Primitives.CapEnv<6n> = Primitives.closed_cap_env(6n, FormulaExamples.f6_0())
  Logic.bool_to_nat(
    Bool.and(
      IntLib.maybe_int_eq(
        Primitives.eval_int(6n, st0, cenv0, Primitives.IFold{Integers.FSum{}, 0n}),
        Some{FormulaExamples.z_6()}),
      maybe_bool_eq(
        Primitives.eval_prim_atom(6n, st0, cenv0,
          Primitives.PColEq{Primitives.CExtreme{Integers.EMin{}, Primitives.CEmpty{}}, Primitives.CSet{2n}}),
        Some{False{}})))

# 15. Division by zero is undefined and satisfies neither polarity
def obs_15() -> Nat:
  +st0: Primitives.PrimState<6n> = Examples.prim_state_at(Examples.f2_0())
  +cenv1: Primitives.CapEnv<6n> = Primitives.closed_cap_env(6n, FormulaExamples.f6_1())
  +div0: Maybe<&2, Bool> =
    Primitives.eval_prim_atom(6n, st0, cenv1,
      Primitives.PIntEq{
        Primitives.IBin{Integers.BDiv{}, Primitives.ILit{FormulaExamples.z_5()}, Primitives.ILit{FormulaExamples.z_0()}},
        Primitives.ILit{FormulaExamples.z_0()}})
  +pctx: Partial.PartCtx<3n, 6n, 1n> = Examples.prim_atom_pctx(div0)
  +env1: Environment.ListEnv<6n> = Environment.closed_list_env(6n, FormulaExamples.f6_1())
  Logic.bool_to_nat(
    Bool.or(
      Partial.satisfies_partial_at(3n, 6n, 1n, pctx, True{}, env1, Partial.PAtom{0n}, 0n),
      Partial.satisfies_partial_at(3n, 6n, 1n, pctx, False{}, env1, Partial.PAtom{0n}, 0n)))

# 16. Strict static integer extraction on an empty set is undefined and fails satisfaction
def obs_16() -> Nat:
  +st0: Primitives.PrimState<6n> = Examples.prim_state_at(Examples.f2_0())
  +senv1: Primitives.StaticEnv<6n> = Primitives.closed_static_env(6n, FormulaExamples.f6_1())
  +ext_empty: Maybe<&2, Bool> =
    Primitives.eval_prim_atom_static(6n, st0, senv1,
      Primitives.PIntEq{Primitives.IExtract{Primitives.CEmpty{}}, Primitives.ILit{FormulaExamples.z_0()}})
  +pctx: Partial.PartCtx<3n, 6n, 1n> = Examples.prim_atom_pctx(ext_empty)
  +env1: Environment.ListEnv<6n> = Environment.closed_list_env(6n, FormulaExamples.f6_1())
  Logic.bool_to_nat(
    Bool.or(
      Partial.satisfies_partial_at(3n, 6n, 1n, pctx, True{}, env1, Partial.PAtom{0n}, 0n),
      Partial.satisfies_partial_at(3n, 6n, 1n, pctx, False{}, env1, Partial.PAtom{0n}, 0n)))

# 17. Mutation witness (`0 -> 1`): strict Boolean disjunction rejects undefined RHS even when LHS is truth
def obs_17() -> Nat:
  Logic.bool_to_nat(Candidate.check_or_truth_missing())

# 18. Cancellation bounds definedness for G/X, empty quantifier domains are defined, and inactive anchors are defined
def obs_18() -> Nat:
  +src: Environment.ListEnv<8n> = FormulaExamples.source_env()
  +mp: Partial.PartCtx<4n, 8n, 3n> = Examples.missing_pctx()
  Logic.bool_to_nat(
    Bool.and(
      Partial.satisfies_partial_at(4n, 8n, 3n, Examples.before_gap_pctx(), True{}, src,
        Partial.PAlways{Partial.PAtom{0n}}, 0n),
      Bool.and(
        Bool.and(
          Partial.satisfies_partial_at(4n, 8n, 3n, mp, True{}, src, Partial.PNext{Partial.PAtom{0n}}, 1n),
          Partial.satisfies_partial_at(4n, 8n, 3n, mp, False{}, src, Partial.PNext{Partial.PAtom{0n}}, 1n)),
        Bool.and(
          Partial.defined_at(4n, 8n, 3n, Examples.missing_empty_dom_pctx(), src,
            Partial.PQuant{Formula.QAll{}, 0n, Partial.PAtom{0n}}, 0n),
          Partial.defined_at(4n, 8n, 3n, mp, src, Partial.PInitially{Partial.PAtom{0n}}, 1n)))))

# 19. Early truth at t = 0 does not hide an undefined state before parent cancellation in F
def obs_19() -> Nat:
  Logic.bool_to_nat(
    Partial.defined_at(4n, 8n, 3n, Examples.only_zero_pctx(), FormulaExamples.source_env(),
      Partial.PEventually{Partial.PAtom{0n}}, 0n))

# 20. let-set capture distinguishes outer vs inner next, preserves same-state/current-head split, and survives rebirth
def obs_20() -> Nat:
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = FormulaExamples.cycling_ctx()
  +src: Environment.ListEnv<8n> = FormulaExamples.source_env()
  +old_env: Environment.ListEnv<8n> = Examples.old_target_env()
  +tgts: Formula.DomRef = Formula.DDerefOf{2n, Formula.DThisLive{}}
  +same_old: Formula.SourceFormula = Formula.FAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DLocal{1n}}}
  +distinguishes: Bool =
    Bool.and(
      Trace.trace_admissible_bool(4n, 8n, 3n, TracesExamples.model(), TracesExamples.cycling()),
      Bool.and(
        Formula.eval_at(4n, 8n, 3n, ctx, True{}, old_env,
          Formula.FLetSet{tgts, Formula.FNext{same_old}}, 3n),
        Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, old_env,
          Formula.FNext{Formula.FLetSet{tgts, same_old}}, 3n))))
  +env_h3: Environment.ListEnv<8n> =
    Environment.push_list_env(8n, src, Environment.singleton_mask(8n, TracesExamples.f8_3()))
  +same_and_head: Bool =
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, old_env, Formula.FLetSet{tgts, same_old}, 3n),
      Bool.and(
        Formula.vec_bool_eq(8n,
          FinLib.get(FinLib.Vec(Bool, 8n), 4n,
            Formula.eval_dom_sig(4n, 8n, 3n, ctx, env_h3, Formula.DDerefOf{2n, Formula.DLocal{0n}}),
            TracesExamples.f4_0()),
          Environment.singleton_mask(8n, TracesExamples.f8_5())),
        Formula.vec_bool_eq(8n,
          FinLib.get(FinLib.Vec(Bool, 8n), 4n,
            Formula.eval_dom_sig(4n, 8n, 3n, ctx, old_env, Formula.DLocal{0n}),
            TracesExamples.f4_0()),
          Environment.singleton_mask(8n, TracesExamples.f8_6()))))
  +ext2: FinLib.Vec(FinLib.Vec(Bool, 8n), 4n) =
    Formula.eval_dom_sig(4n, 8n, 3n, ctx, src, Formula.DDeclLive{2n})
  +cap34_env: Environment.ListEnv<8n> =
    Environment.push_list_env(8n, src, FormulaExamples.mask_obj_34())
  +cap34_sig: FinLib.Vec(FinLib.Vec(Bool, 8n), 4n) =
    Formula.eval_dom_sig(4n, 8n, 3n, ctx, cap34_env, Formula.DLocal{0n})
  +rebirth: Bool =
    Bool.and(
      Formula.vec_bool_eq(8n, FinLib.get(FinLib.Vec(Bool, 8n), 4n, ext2, TracesExamples.f4_0()),
        FormulaExamples.mask_obj_34()),
      Bool.and(
        Formula.vec_bool_eq(8n, FinLib.get(FinLib.Vec(Bool, 8n), 4n, ext2, TracesExamples.f4_1()),
          TracesExamples.z8()),
        Bool.and(
          Formula.vec_bool_eq(8n, FinLib.get(FinLib.Vec(Bool, 8n), 4n, cap34_sig, TracesExamples.f4_1()),
            FormulaExamples.mask_obj_34()),
          Trace.is_live_at(4n, 8n, 3n, TracesExamples.cycling(), 3n, TracesExamples.f8_3()))))
  Logic.bool_to_nat(Bool.and(distinguishes, Bool.and(same_and_head, rebirth)))

# 21. Anchored existence differs from recurrence, endless finally is vacuous, nested initially needs presence, and signed negation stays inside anchors
def obs_21() -> Nat:
  +e1_ctx: Formula.ObsCtx<1n, 1n, 2n> = Examples.event_at_one_ctx()
  +e1_env: Environment.ListEnv<1n> = Examples.root_once_env()
  +once_vs_rec: Bool =
    Bool.and(
      FinLib.vec_all_true(3n,
        Formula.eval_sig(1n, 1n, 2n, e1_ctx, True{}, e1_env,
          Formula.FInitially{Formula.FEventually{Formula.FAtom{Formula.AInTable{0n}}}})),
      Bool.not(FinLib.vec_all_true(3n,
        Formula.eval_sig(1n, 1n, 2n, e1_ctx, True{}, e1_env,
          Formula.FEventually{Formula.FAtom{Formula.AInTable{0n}}}))))
  +endless_fin: Bool =
    FinLib.vec_all_true(4n,
      Partial.satisfies_partial_sig(4n, 8n, 3n, Examples.anchor_missing_pctx(), True{},
        FormulaExamples.root_env(), Partial.PFinally{Partial.PAtom{0n}}))
  +ctx: Formula.ObsCtx<4n, 8n, 3n> = FormulaExamples.cycling_ctx()
  +p_false: Formula.SourceFormula = Formula.FNot{Formula.FTruth{}}
  +present_this: Formula.SourceFormula = Formula.FAtom{Formula.AIsLiveThis{}}
  +written: Formula.CoreFormula =
    NormLower.lower(Formula.FNext{Formula.FNext{Formula.FInitially{p_false}}})
  +printed: Formula.CoreFormula =
    NormLower.lower(Formula.FNext{Formula.FNext{
      Formula.FImplies{Formula.FNot{Formula.FPrevious{present_this}}, p_false}}})
  +env2: Environment.ListEnv<8n> = Examples.parent2_env()
  +nested_init: Bool =
    Bool.and(
      Trace.is_live_at(4n, 8n, 3n, TracesExamples.cycling(), 2n, TracesExamples.f8_2()),
      Bool.and(
        Formula.core_eval_at(4n, 8n, 3n, ctx, env2, written, 2n),
        Bool.and(
          Bool.not(Formula.core_eval_at(4n, 8n, 3n, ctx, env2, printed, 2n)),
          core_anchor_free(printed))))
  +rt: Environment.ListEnv<8n> = FormulaExamples.root_env()
  +neg_anchor: Bool =
    Bool.and(
      Formula.eval_at(4n, 8n, 3n, ctx, True{}, rt,
        Formula.FNot{Formula.FInitially{Formula.FTruth{}}}, 1n),
      Bool.not(Formula.eval_at(4n, 8n, 3n, ctx, True{}, rt,
        Formula.FNot{Formula.FImplies{
          Formula.FAnd{present_this, Formula.FNot{Formula.FPrevious{present_this}}},
          Formula.FTruth{}}}, 1n)))
  Logic.bool_to_nat(Bool.and(once_vs_rec, Bool.and(endless_fin, Bool.and(nested_init, neg_anchor))))

# 22. Existential quantifier requires every quantified member to be defined (strict domain)
def obs_22() -> Nat:
  Logic.bool_to_nat(
    Partial.defined_at(4n, 8n, 3n, Examples.missing_pctx(), FormulaExamples.source_env(),
      Partial.PQuant{Formula.QSome{}, 0n, Partial.PAtom{0n}}, 0n))

# 23. Anchored initially requires the body at every repeated birth, not only time 0
def obs_23() -> Nat:
  +pctx: Partial.PartCtx<4n, 8n, 3n> =
    Partial.of_total_ctx(4n, 8n, 3n, Examples.only_zero_total_ctx())
  +sig: Lifetime.Sig(3n) =
    Partial.satisfies_partial_sig(4n, 8n, 3n, pctx, True{},
      FormulaExamples.source_env(), Partial.PInitially{Partial.PAtom{0n}})
  +lv3: Lifetime.Sig(3n) =
    Formula.live_sig_of(4n, 8n, 3n, TracesExamples.cycling(), TracesExamples.f8_3())
  Logic.bool_to_nat(FinLib.vec_all_true(4n, Lifetime.sig_imp(3n, lv3, sig)))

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
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(),
   Logic.bool_to_nat(Bool.and(obs_06_ff(), obs_06_tt())),
   obs_07(), obs_08(), obs_09(), obs_10(), obs_11(),
   obs_12(), obs_13(), obs_14(), obs_15(), obs_16(), obs_17(),
   obs_18(), obs_19(), obs_20(), obs_21(), obs_22(), obs_23()]
