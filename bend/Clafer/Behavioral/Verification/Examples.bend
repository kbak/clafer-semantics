import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/NormLower.bend as NormLower
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ../Observation/Structural.bend as Structural
import ../Observation/Partial.bend as Partial
import ../Observation/Examples.bend as ObsExamples
import ../Patterns/Modifiers.bend as Modifiers
import ../Initializers/Classification.bend as Classification
import ../Initializers/Lowering.bend as InitLowering
import ../Initializers/Examples.bend as InitExamples
import ./Lasso.bend as Lasso
import ./FiniteEval.bend as FiniteEval
import ./Composition.bend as Composition

# Canonical finite behavioral verification fixtures mirroring:
#   Clafer/Behavioral/LassoExamples.lean
#   Clafer/Behavioral/PastIntegrationExamples.lean
#   Clafer/Behavioral/QualificationExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# 1. Small finite environment and cycling lasso fixtures (LassoExamples)
# ---------------------------------------------------------------------------

def env8(+x: FinLib.At(8n)) -> Environment.ListEnv<8n>:
  Environment.closed_list_env(8n, x)

def env3(+x: FinLib.At(3n)) -> Environment.ListEnv<3n>:
  Environment.closed_list_env(3n, x)

# Parameterized 4-slot cycling lasso (LassoExamples.cycle loop).
# [utest->req~behavioral-lassos~1]
def cycle(+lp: FinLib.At(4n)) -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    lp,
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_1(),
      TracesExamples.phase_live_2(), TracesExamples.phase_live_3()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8(),
      TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())
  }

def cycle_ctx(+lp: FinLib.At(4n)) -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{cycle(lp), Nil{}, Nil{}}

def cycle_pctx(+lp: FinLib.At(4n)) -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.of_total_ctx(4n, 8n, 3n, cycle_ctx(lp))

# 1-slot self-looping lasso at phase 0 (LassoExamples.selfLoop).
# [utest->req~behavioral-lassos~1]
def self_loop() -> Trace.LassoTrace<4n, 8n, 0n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 8n), TracesExamples.phase_live_0()),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0())
  }

def row_target_56() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool,
    False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})

def dup_phase_deref_0() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n):
  TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    TracesExamples.mat0_8(),
    TracesExamples.mat0_8(),
    TracesExamples.vec8(FinLib.Vec(Bool, 8n),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(),
      row_target_56(), TracesExamples.row_target_5(),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8()),
    TracesExamples.mat0_8())

# Duplicate reference target for head 3 at slot 0 (LassoExamples.duplicateTarget).
# [utest->req~behavioral-lassos~1]
def duplicate_target() -> Trace.LassoTrace<4n, 8n, 3n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    TracesExamples.f4_0(),
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_1(),
      TracesExamples.phase_live_2(), TracesExamples.phase_live_3()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      dup_phase_deref_0(), TracesExamples.mats0_4_8(),
      TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())
  }

def duplicate_target_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{duplicate_target(), Nil{}, Nil{}}

# Malformed root witness: identities with root := 1 instead of 0.
# [utest->req~behavioral-finite-checker~1]
def bad_root_cycle() -> Trace.LassoTrace<4n, 8n, 3n>:
  +p: Trace.Identities<4n, 8n> = TracesExamples.pool()
  +bad_ids: Trace.Identities<4n, 8n> = Trace.Identities{
    TracesExamples.f8_1(),
    Trace.ids_head(4n, 8n, p),
    Trace.ids_parent(4n, 8n, p)
  }
  Trace.LassoTrace{
    bad_ids,
    TracesExamples.f4_0(),
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_1(),
      TracesExamples.phase_live_2(), TracesExamples.phase_live_3()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8(),
      TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())
  }

def bad_root_cycle_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{bad_root_cycle(), Nil{}, Nil{}}

# ---------------------------------------------------------------------------
# 2. Malformed RawLasso fixtures (out-of-range loop, parent/type switch)
# ---------------------------------------------------------------------------

def cycle_live_frames() -> FinLib.Vec(FinLib.Vec(Bool, 8n), 4n):
  TracesExamples.vec4(FinLib.Vec(Bool, 8n),
    TracesExamples.phase_live_0(), TracesExamples.phase_live_1(),
    TracesExamples.phase_live_2(), TracesExamples.phase_live_3())

def cycle_deref_frames() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n), 4n):
  TracesExamples.vec4(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
    TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8(),
    TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())

def pool_heads_ok() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 4n), 4n):
  +h: FinLib.Vec(FinLib.Vec(Bool, 8n), 4n) = Trace.ids_head(4n, 8n, TracesExamples.pool())
  TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 4n), h, h, h, h)

def pool_parents_ok() -> FinLib.Vec(FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n), 4n):
  +par: FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n) = Trace.ids_parent(4n, 8n, TracesExamples.pool())
  TracesExamples.vec4(FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n), par, par, par, par)

def switched_parent_frame() -> FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n):
  TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
    None{}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_2()},
    Some{TracesExamples.f8_1()}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()})

def switched_type_frame() -> FinLib.Vec(FinLib.Vec(Bool, 8n), 4n):
  TracesExamples.vec4(FinLib.Vec(Bool, 8n),
    TracesExamples.vec8(Bool, True{},  False{}, False{}, False{}, False{}, False{}, False{}, False{}),
    TracesExamples.vec8(Bool, False{}, True{},  True{},  True{},  False{}, False{}, False{}, True{}),
    TracesExamples.vec8(Bool, False{}, False{}, False{}, False{}, True{},  False{}, False{}, False{}),
    TracesExamples.vec8(Bool, False{}, False{}, False{}, False{}, False{}, True{},  True{},  False{}))

# [utest->req~behavioral-lassos~1]
def raw_bad_loop() -> Lasso.RawLasso<4n, 8n, 4n>:
  Lasso.RawLasso{
    TracesExamples.pool(), 4n, True{}, cycle_live_frames(), cycle_deref_frames()
  }

# [utest->req~behavioral-lassos~1]
def raw_bad_parent() -> Lasso.RawLasso<4n, 8n, 4n>:
  +p: Trace.Identities<4n, 8n> = TracesExamples.pool()
  +par: FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n) = Trace.ids_parent(4n, 8n, p)
  +bad_pars: FinLib.Vec(FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n), 4n) =
    TracesExamples.vec4(FinLib.Vec(Maybe<&2, FinLib.At(8n)>, 8n),
      par, par, par, switched_parent_frame())
  +mok: Bool = Lasso.frames_meta_ok(4n, 8n, 4n, p, pool_heads_ok(), bad_pars)
  Lasso.RawLasso{p, 0n, mok, cycle_live_frames(), cycle_deref_frames()}

# [utest->req~behavioral-lassos~1]
def raw_bad_type() -> Lasso.RawLasso<4n, 8n, 4n>:
  +p: Trace.Identities<4n, 8n> = TracesExamples.pool()
  +h: FinLib.Vec(FinLib.Vec(Bool, 8n), 4n) = Trace.ids_head(4n, 8n, p)
  +bad_hds: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 4n), 4n) =
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 4n),
      h, h, h, switched_type_frame())
  +mok: Bool = Lasso.frames_meta_ok(4n, 8n, 4n, p, bad_hds, pool_parents_ok())
  Lasso.RawLasso{p, 0n, mok, cycle_live_frames(), cycle_deref_frames()}

# ---------------------------------------------------------------------------
# 3. Core temporal formulas and evaluator helpers (LassoExamples)
# ---------------------------------------------------------------------------

def live_this() -> Formula.CoreFormula:
  Formula.CAtom{Formula.AInhabited{Formula.DThisLive{}}}

# Exact history-tracked starts = live(t) && !prev(live)(t), separating t = 0 from loop repeats.
# [utest->req~behavioral-lassos~1]
# [utest->req~behavioral-past-verification~1]
def core_starts() -> Formula.CoreFormula:
  Formula.CAnd{
    Formula.CAtom{Formula.AIsLiveThis{}},
    Formula.CNot{Formula.CPrevious{Formula.CAtom{Formula.AIsLiveThis{}}}}}

# Exact ends = live(t) && !next(live)(t).
def core_ends() -> Formula.CoreFormula:
  Formula.CAnd{
    Formula.CAtom{Formula.AIsLiveThis{}},
    Formula.CNot{Formula.CNext{Formula.CAtom{Formula.AIsLiveThis{}}}}}

def core_eventually(+p: Formula.CoreFormula) -> Formula.CoreFormula:
  Formula.CUntil{Formula.CTruth{}, p}

def core_always(+p: Formula.CoreFormula) -> Formula.CoreFormula:
  Formula.CWeakUntil{p, Formula.CNot{Formula.CTruth{}}}

def f_never() -> Formula.CoreFormula:
  core_eventually(
    Formula.COr{Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}},
      Formula.CNot{Formula.CTruth{}}})

def g_true() -> Formula.CoreFormula:
  Formula.CWeakUntil{
    Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, Formula.CTruth{}},
    Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}}

def weak_until_absent() -> Formula.CoreFormula:
  Formula.CWeakUntil{
    Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, Formula.CNot{live_this()}},
    Formula.CNot{Formula.CAtom{Formula.AParentPresent{}}}}

# Captured head re-dereferences across step vs captured target retains prior value.
# [utest->req~behavioral-finite-checker~1]
def captured_head() -> Formula.CoreFormula:
  Formula.CLetSet{Formula.DThisLive{},
    Formula.CNext{
      Formula.CAtom{Formula.ADomEq{
        Formula.DDerefOf{2n, Formula.DLocal{0n}},
        Formula.DDerefOf{2n, Formula.DThisLive{}}}}}}

def captured_target() -> Formula.CoreFormula:
  Formula.CLetSet{Formula.DDerefOf{2n, Formula.DThisLive{}},
    Formula.CNext{
      Formula.CAtom{Formula.ADomEq{
        Formula.DLocal{0n},
        Formula.DDerefOf{2n, Formula.DThisLive{}}}}}}

def eval_cycle(+lp: FinLib.At(4n), +c: Formula.CoreFormula, +x: FinLib.At(8n), +t: Nat) -> Bool:
  FiniteEval.eval_core_machine(4n, 8n, 3n, cycle_ctx(lp), env8(x), c, t)

# ---------------------------------------------------------------------------
# 4. PastIntegrationExamples fixtures (singleState, history, partial previous, guarded init)
# ---------------------------------------------------------------------------

def single_state_ctx() -> Formula.ObsCtx<1n, 1n, 0n>:
  Formula.ObsCtx{TracesExamples.single_state_trace(), [TracesExamples.sig1_true()], Nil{}}

def eval_single(+c: Formula.CoreFormula, +t: Nat) -> Bool:
  FiniteEval.eval_core_machine(1n, 1n, 0n, single_state_ctx(), Composition.smoke_env_root(), c, t)

def history_ids() -> Trace.Identities<1n, 3n>:
  Trace.Identities{
    TracesExamples.f3_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 3n),
      TracesExamples.vec3(Bool, True{}, True{}, True{})),
    TracesExamples.vec3(Maybe<&2, FinLib.At(3n)>,
      None{}, Some{TracesExamples.f3_0()}, Some{TracesExamples.f3_1()})
  }

def history_mat0() -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n), 1n):
  +z3: FinLib.Vec(Bool, 3n) = TracesExamples.vec3(Bool, False{}, False{}, False{})
  TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n),
    TracesExamples.vec3(FinLib.Vec(Bool, 3n), z3, z3, z3))

# Parent-gap vs persistent-parent history trace (PastIntegrationExamples.history).
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-past-verification~1]
def history_trace(+persistent_parent: Bool) -> Trace.LassoTrace<1n, 3n, 2n>:
  +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n), 1n) = history_mat0()
  Trace.LassoTrace{
    history_ids(),
    TracesExamples.f3_2(),
    TracesExamples.vec3(FinLib.Vec(Bool, 3n),
      TracesExamples.vec3(Bool, True{}, True{}, False{}),
      TracesExamples.vec3(Bool, True{}, persistent_parent, False{}),
      TracesExamples.vec3(Bool, True{}, True{}, True{})),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 3n), 3n), 1n), d0, d0, d0)
  }

def history_ctx(+persistent_parent: Bool) -> Formula.ObsCtx<1n, 3n, 2n>:
  Formula.ObsCtx{
    history_trace(persistent_parent),
    [TracesExamples.vec3(Bool, True{}, False{}, False{})],
    Nil{}
  }

# Lowered parent-bounded once(atom 0) (PastIntegrationExamples.parentOnce).
# [utest->req~behavioral-past-formulas~1]
def parent_once_core() -> Formula.CoreFormula:
  NormLower.lower(Formula.FOnce{Formula.FAtom{Formula.AInTable{0n}}})

def is_parent_once_shape(+c: Formula.CoreFormula) -> Bool:
  match c:
    case Formula.CSince{Formula.CAtom{Formula.AParentPresent{}},
           Formula.CAnd{Formula.CAtom{Formula.AParentPresent{}}, Formula.CAtom{Formula.AInTable{0n}}}}:
      True{}
    case _: False{}

# Partial previous positive and negative programs (PastIntegrationExamples.previousProgram / negativePreviousProgram).
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-past-verification~1]
def prev_prog() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PPrevious{Partial.PAtom{0n}})

def neg_prev_prog() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PNot{Partial.PPrevious{Partial.PAtom{0n}}})

# Guarded initializer lowering accepting a later-undefined RHS (PastIntegrationExamples.lowered_initializer_keeps_inactive_guard).
# [utest->req~behavioral-past-formulas~1]
def init_undef_later_pctx() -> Partial.PartCtx<1n, 1n, 1n>:
  Partial.PartCtx{
    Composition.smoke_tr_two(),
    [FormulaExamples.vec2(Maybe<&2, Bool>, Some{True{}}, None{})],
    Nil{}
  }

def init_guarded_prog() -> Composition.FormulaProgram:
  Composition.Prog{
    Formula.COr{Formula.CNot{core_starts()}, Formula.CNot{Formula.CAtom{Formula.AInTable{1n}}}},
    Formula.COr{Formula.CNot{core_starts()}, Formula.CAtom{Formula.AInTable{0n}}}
  }

def prod_undef_later_init_holds() -> Bool:
  Bool.and(
    Composition.constraint_check(1n, 1n, 1n, init_undef_later_pctx(),
      Composition.FCRoot{init_guarded_prog()}),
    InitLowering.check_obligation(9n, 1n, ObsExamples.f2_1(), InitExamples.prod_fixed_view(),
      Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICInstanceBirth{}, 3n}))

# ---------------------------------------------------------------------------
# 5. QualificationExamples fixtures (cancellationModel, inheritedModel, Partial)
# ---------------------------------------------------------------------------

def never_pformula() -> Partial.PFormula:
  Partial.PEventually{Partial.PNot{Partial.PTruth{}}}

# Composed behavioral model with both signs of `F false` nested at decl 2 (QualificationExamples.cancellationModel).
# [utest->req~behavioral-qualification~1]
def cancellation_model() -> Composition.FiniteModel<4n>:
  Composition.FiniteModel{
    TracesExamples.model(),
    [Composition.FCNested{TracesExamples.f4_2(), Composition.program_of_pformula(never_pformula())},
     Composition.FCNested{TracesExamples.f4_2(), Composition.program_of_pformula(Partial.PNot{never_pformula()})}]
  }

# Fixed inherited finality trace (ModifierExamples.fixedInherited) reusing ObsExamples.struct_ids.
# [utest->req~behavioral-qualification~1]
def fixed_inherited_trace() -> Trace.LassoTrace<8n, 7n, 1n>:
  +d5: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n) =
    ObsExamples.struct_slot_derefs(False{}, ObsExamples.struct_deref_mat_5())
  Trace.LassoTrace{
    ObsExamples.struct_ids(),
    ObsExamples.f2_0(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 7n),
      Lifetime.vec_const(7n, True{}), Lifetime.vec_const(7n, True{})),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 7n), 7n), 8n), d5, d5)
  }

def inherited_final_mods() -> FinLib.Vec(Modifiers.ModSet, 8n):
  +e: Modifiers.ModSet = Modifiers.mod_set_empty()
  +fin: Modifiers.ModSet = Modifiers.ModSet{False{}, True{}, False{}, False{}}
  TracesExamples.vec8(Modifiers.ModSet, e, e, e, e, e, e, e, fin)

# Partial table over cycle 0 (QualificationExamples.Partial.table missingAfter truth).
# [utest->req~behavioral-qualification~1]
def partial_atom_vec(+missing_after: Nat, +truth: Bool) -> Partial.PartAtomSig(3n):
  match missing_after:
    case 0n: TracesExamples.vec4(Maybe<&2, Bool>, None{}, None{}, None{}, None{})
    case 1n: TracesExamples.vec4(Maybe<&2, Bool>, Some{truth}, None{}, None{}, None{})
    case 2n: TracesExamples.vec4(Maybe<&2, Bool>, Some{truth}, Some{truth}, None{}, None{})
    case _: TracesExamples.vec4(Maybe<&2, Bool>, Some{truth}, Some{truth}, Some{truth}, None{})

def partial_table_pctx(+missing_after: Nat, +truth: Bool) -> Partial.PartCtx<4n, 8n, 3n>:
  +emp: Maybe<&2, FinLib.Vec(Bool, 8n)> = Some{TracesExamples.z8()}
  Partial.PartCtx{
    cycle(TracesExamples.f4_0()),
    [partial_atom_vec(missing_after, truth)],
    [TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>, emp, emp, emp, emp)]
  }

# Missing quantifier domain (QualificationExamples.Partial.missingDomain).
# [utest->req~behavioral-qualification~1]
def missing_domain_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  Partial.PartCtx{
    cycle(TracesExamples.f4_0()),
    [partial_atom_vec(3n, True{})],
    [TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>, None{}, None{}, None{}, None{})]
  }

# Partially undefined quantifier domain {3, 4} where member 3 is Some{True} and member 4 is None{}.
# [utest->req~behavioral-qualification~1]
def mixed_members_pctx() -> Partial.PartCtx<4n, 8n, 3n>:
  +m34: Maybe<&2, FinLib.Vec(Bool, 8n)> = Some{InitExamples.mask8_34()}
  Partial.PartCtx{
    cycle(TracesExamples.f4_0()),
    Nil{},
    [TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>, m34, m34, m34, m34)]
  }

def prog_atom0() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PAtom{0n})

def prog_ev_atom0() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PEventually{Partial.PAtom{0n}})

def prog_not_ev_atom0() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PNot{Partial.PEventually{Partial.PAtom{0n}}})

def prog_quant_all_truth() -> Composition.FormulaProgram:
  Composition.program_of_pformula(Partial.PQuant{Formula.QAll{}, 0n, Partial.PTruth{}})

# Strict partial program for `some x in {3, 4} | atom(x)` where atom(3) = Some{True}, atom(4) = None{}.
# domain_core demands dom 0 defined AND all x in {3, 4} have x != 4 (False{});
# value_core checks some x in {3, 4} has x != 4 (True{}).
# [utest->req~behavioral-qualification~1]
def prog_quant_some_mixed() -> Composition.FormulaProgram:
  +member_ok: Formula.CoreFormula = Formula.CNot{Formula.CAtom{Formula.ALocalHasObj{0n, 4n}}}
  Composition.Prog{
    Formula.CAnd{
      Formula.CNot{Formula.CAtom{Formula.AInTable{2n}}},
      Formula.CQuant{Formula.QAll{}, Formula.DInTable{0n}, member_ok}},
    Formula.CQuant{Formula.QSome{}, Formula.DInTable{0n}, member_ok}
  }
