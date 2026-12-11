import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Integers.bend as Integers
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ../Observation/References.bend as Refs
import ../Observation/Structural.bend as Structural
import ../Observation/Primitives.bend as Primitives
import ../Observation/Examples.bend as ObsExamples
import ../Patterns/Modifiers.bend as Modifiers
import ../Patterns/Examples.bend as PatternsExamples
import ./Transport.bend as Transport
import ./Bounds.bend as Bounds
import ./Classification.bend as Classification
import ./Lowering.bend as Lowering

# Canonical finite behavioral initializer and modifier-lowering witnesses
# mirroring:
#   Clafer/Behavioral/InitializerTransportExamples.lean
#   Clafer/Behavioral/InitializerLegacy.lean
#   Clafer/Behavioral/InitializerCandidateExamples.lean
#   Clafer/Behavioral/InitializerClassification.lean
#   Clafer/Behavioral/InitializerContractExamples.lean
#   Clafer/Behavioral/InitializerLifecycleExamples.lean
#   Clafer/Behavioral/InitializerProductionExamples.lean
#   Clafer/Behavioral/InitializerReplacementExamples.lean
#   Clafer/Behavioral/InitializerSimultaneousExamples.lean
#   Clafer/Behavioral/InitializerSourceExamples.lean
#   Clafer/Behavioral/InitializerClockExamples.lean
#   Clafer/Behavioral/InitializerClockBoundaryExamples.lean
#   Clafer/Behavioral/ModifierLoweringExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# 1. Small finite index, mask, range, and vector helpers (100% Data-first)
# ---------------------------------------------------------------------------

def range_0_3() -> NatLib.Range:
  NatLib.Range{0n, NatLib.Finite{3n}}

def range_2_2() -> NatLib.Range:
  NatLib.Range{2n, NatLib.Finite{2n}}

def range_1_inf() -> NatLib.Range:
  NatLib.Range{1n, NatLib.Unbounded{}}

def range_2_1() -> NatLib.Range:
  NatLib.Range{2n, NatLib.Finite{1n}}

def f11_3() -> FinLib.At(11n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def mask8_0() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_0())

def mask8_1() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_1())

def mask8_2() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_2())

def mask8_3() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_3())

def mask8_4() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_4())

def mask8_5() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_5())

def mask8_6() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_6())

def mask8_34() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool,
    False{}, False{}, False{}, True{}, True{}, False{}, False{}, False{})

def mask9_0() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_0())

def mask9_1() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_1())

def mask9_3() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_3())

def mask9_4() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_4())

def mask9_5() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_5())

def mask9_6() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_6())

def mask9_7() -> FinLib.Vec(Bool, 9n):
  Environment.singleton_mask(9n, PatternsExamples.f9_7())

def mask9_35() -> FinLib.Vec(Bool, 9n):
  PatternsExamples.vec9(Bool,
    False{}, False{}, False{}, True{}, False{}, True{}, False{}, False{}, False{})

def mask9_234() -> FinLib.Vec(Bool, 9n):
  PatternsExamples.vec9(Bool,
    False{}, False{}, True{}, True{}, True{}, False{}, False{}, False{}, False{})

def mask9_345() -> FinLib.Vec(Bool, 9n):
  PatternsExamples.vec9(Bool,
    False{}, False{}, False{}, True{}, True{}, True{}, False{}, False{}, False{})

def mask9_67() -> FinLib.Vec(Bool, 9n):
  PatternsExamples.vec9(Bool,
    False{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})

def mask11_0() -> FinLib.Vec(Bool, 11n):
  PatternsExamples.r11_0()

def mask11_1() -> FinLib.Vec(Bool, 11n):
  PatternsExamples.vec11(Bool,
    False{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

def mask11_3456() -> FinLib.Vec(Bool, 11n):
  PatternsExamples.vec11(Bool,
    False{}, False{}, False{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{})

def heads8_at1(+m: FinLib.Vec(Bool, 8n)) -> FinLib.Vec(FinLib.Vec(Bool, 8n), 8n):
  TracesExamples.vec8(FinLib.Vec(Bool, 8n),
    TracesExamples.z8(), m, TracesExamples.z8(), TracesExamples.z8(),
    TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())

def heads8_at2(+m: FinLib.Vec(Bool, 8n)) -> FinLib.Vec(FinLib.Vec(Bool, 8n), 8n):
  TracesExamples.vec8(FinLib.Vec(Bool, 8n),
    TracesExamples.z8(), TracesExamples.z8(), m, TracesExamples.z8(),
    TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())

def heads9_at0(+m: FinLib.Vec(Bool, 9n)) -> FinLib.Vec(FinLib.Vec(Bool, 9n), 9n):
  PatternsExamples.vec9(FinLib.Vec(Bool, 9n),
    m, PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9(),
    PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9())

def heads9_at1(+m: FinLib.Vec(Bool, 9n)) -> FinLib.Vec(FinLib.Vec(Bool, 9n), 9n):
  PatternsExamples.vec9(FinLib.Vec(Bool, 9n),
    PatternsExamples.z9(), m, PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9(),
    PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9(), PatternsExamples.z9())

def heads11_at1(+m: FinLib.Vec(Bool, 11n)) -> FinLib.Vec(FinLib.Vec(Bool, 11n), 11n):
  PatternsExamples.vec11(FinLib.Vec(Bool, 11n),
    PatternsExamples.z11(), m, PatternsExamples.z11(), PatternsExamples.z11(), PatternsExamples.z11(),
    PatternsExamples.z11(), PatternsExamples.z11(), PatternsExamples.z11(), PatternsExamples.z11(),
    PatternsExamples.z11(), PatternsExamples.z11())

def tgts8_const(+y: FinLib.At(8n)) -> FinLib.Vec(FinLib.At(8n), 8n):
  Formula.vec_repeat(FinLib.At(8n), 8n, y)

def tgts9_const(+y: FinLib.At(9n)) -> FinLib.Vec(FinLib.At(9n), 9n):
  Formula.vec_repeat(FinLib.At(9n), 9n, y)

def tgts11_const(+y: FinLib.At(11n)) -> FinLib.Vec(FinLib.At(11n), 11n):
  Formula.vec_repeat(FinLib.At(11n), 11n, y)

def maybe_int_eq(+a: Maybe<&2, IntLib.Integer>, +b: Maybe<&2, IntLib.Integer>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: IntLib.int_eq(x, y)
    case _ _: False{}

def maybe_int_to_mask6(+m: Maybe<&2, IntLib.Integer>) -> Maybe<&2, FinLib.Vec(Bool, 6n)>:
  match m:
    case None{}: None{}
    case Some{_}: Some{ObsExamples.z6()}

# ---------------------------------------------------------------------------
# 2. InitializerTransportExamples: Box/x disappearing trace & frame transport
# ---------------------------------------------------------------------------

# Box 1 and child x 3 live at t = 0 (phase 0) and disappear at t >= 1 (phase 2).
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
def disappearing_trace() -> Trace.LassoTrace<4n, 8n, 1n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_0(), TracesExamples.phase_live_2()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.phase_deref_0(), TracesExamples.mats0_4_8())
  }

def disappearing_ctx() -> Formula.ObsCtx<4n, 8n, 1n>:
  Formula.ObsCtx{disappearing_trace(), Nil{}, Nil{}}

# Resolved flag condition `X (some child2)` evaluated in original Box context vs naive child x.
# [utest->req~behavioral-formula-denotation~1]
def flag_condition() -> Formula.SourceFormula:
  Formula.FNext{Formula.FAtom{Formula.AInhabited{Formula.DDeclLive{2n}}}}

# Transported frame moving Box 1 into child x 3 and restoring original Box 1 context.
# [utest->req~behavioral-environments~1]
def moved_box1_to_x3_env() -> Environment.ListEnv<8n>:
  Transport.restore_list_env(8n, 0n,
    Transport.move_frame(8n, 0n,
      Environment.closed_env(8n, TracesExamples.f8_1()), TracesExamples.f8_3()))

# Transported frame retaining captured {3} across absence when moved into child 4.
# [utest->req~behavioral-environments~1]
def moved_captured_box1_to_x4_env() -> Environment.ListEnv<8n>:
  Transport.restore_list_env(8n, 1n,
    Transport.move_frame(8n, 1n,
      Environment.push_env(8n, 0n,
        Environment.closed_env(8n, TracesExamples.f8_1()), mask8_3()),
      TracesExamples.f8_4()))

# Strict partial conditional RHS returning Some{1} if cond holds, Some{2} otherwise.
# [utest->req~behavioral-reference-atoms~1]
def transport_cond_rhs(+env: Environment.ListEnv<8n>, +f: Formula.SourceFormula, +t: Nat) ->
    Maybe<&2, IntLib.Integer>:
  Transport.choose_opt(IntLib.Integer,
    Some{Formula.eval_at(4n, 8n, 1n, disappearing_ctx(), True{}, env, f, t)},
    Some{FormulaExamples.z_1()}, Some{FormulaExamples.z_2()})

# ---------------------------------------------------------------------------
# 3. InitializerCandidateExamples & InitializerLegacy
# ---------------------------------------------------------------------------

# Parent 1 stays live; heads 3, 4 first appear at t = 1 targeting 6 (phase 1 -> phase 3).
# [utest->req~behavioral-initializer-contract~1]
def delayed_trace() -> Trace.LassoTrace<4n, 8n, 1n>:
  Trace.LassoTrace{
    TracesExamples.pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n),
      TracesExamples.phase_live_1(), TracesExamples.phase_live_3()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 4n),
      TracesExamples.mats0_4_8(), TracesExamples.phase_deref_3())
  }

# Delayed view: rhs 0 = None everywhere; rhs 1 = None at t=0, Some{{6}} at t>=1.
# [utest->req~behavioral-initializer-contract~1]
def delayed_view() -> Lowering.FinView<8n, 1n>:
  Lowering.FinView{
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_1(), mask8_1()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      TracesExamples.mat0_8(), heads8_at1(mask8_34())),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), TracesExamples.z8(), mask8_3()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.At(8n), 8n),
      tgts8_const(TracesExamples.f8_6()), tgts8_const(TracesExamples.f8_6())),
    [FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 8n)>, None{}, None{}),
     FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 8n)>, None{}, Some{mask8_6()})]
  }

# Never-present single head (phase 1 constant) with undefined RHS.
# [utest->req~behavioral-initializer-contract~1]
def never_present_view() -> Lowering.FinView<8n, 0n>:
  Lowering.FinView{
    TracesExamples.vec1(FinLib.Vec(Bool, 8n), mask8_1()),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), TracesExamples.mat0_8()),
    TracesExamples.vec1(FinLib.Vec(Bool, 8n), TracesExamples.z8()),
    TracesExamples.vec1(FinLib.Vec(FinLib.At(8n), 8n), tgts8_const(TracesExamples.f8_6())),
    [TracesExamples.vec1(Maybe<&2, FinLib.Vec(Bool, 8n)>, None{})]
  }

# Cycling rebirth witness: head 3 targets 5 at t=0, dies at t=1,2, and is reborn at t=3 with target 6.
# [utest->req~behavioral-initializer-birth-test~1]
def rebirth_view() -> Lowering.FinView<8n, 3n>:
  Lowering.FinView{
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      mask8_1(), mask8_1(), TracesExamples.z8(), mask8_1()),
    TracesExamples.vec4(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      heads8_at1(mask8_34()), TracesExamples.mat0_8(), TracesExamples.mat0_8(), heads8_at1(mask8_34())),
    TracesExamples.vec4(FinLib.Vec(Bool, 8n),
      mask8_3(), TracesExamples.z8(), TracesExamples.z8(), mask8_3()),
    TracesExamples.vec4(FinLib.Vec(FinLib.At(8n), 8n),
      tgts8_const(TracesExamples.f8_5()), tgts8_const(TracesExamples.f8_6()),
      tgts8_const(TracesExamples.f8_6()), tgts8_const(TracesExamples.f8_6())),
    [TracesExamples.vec4(Maybe<&2, FinLib.Vec(Bool, 8n)>,
       Some{mask8_5()}, Some{mask8_5()}, Some{mask8_5()}, Some{mask8_5()})]
  }

# Actual partial division by zero `6 / 0` evaluated through Primitives.eval_int -> None{}.
# [utest->req~behavioral-reference-atoms~1]
def zero_div_rhs() -> Maybe<&2, FinLib.Vec(Bool, 6n)>:
  maybe_int_to_mask6(
    Primitives.eval_int(6n, PatternsExamples.int_witness_state(),
      Primitives.closed_cap_env(6n, FormulaExamples.f6_0()),
      Primitives.IBin{Integers.BDiv{},
        Primitives.ILit{FormulaExamples.z_6()}, Primitives.ILit{FormulaExamples.z_0()}}))

# ---------------------------------------------------------------------------
# 4. InitializerContractExamples & InitializerLifecycleExamples
# ---------------------------------------------------------------------------

# Leaf scalar certificate tables matching ContractExamples.scalar_admission_examples:
#   0: literal 1 (True), 1: literal 2 (True), 2: extent 0 (False / True), 3: integer 1/0 (True).
def scalar_leaves_uncert() -> List<&2, Bool>:
  [True{}, True{}, False{}, True{}]

def scalar_leaves_cert() -> List<&2, Bool>:
  [True{}, True{}, True{}, True{}]

# LifecycleExamples static identity pool (5 decls, 9 objects):
#   directType: 0->0, 1,2->1, 3,4,5->2 (super=4), 6,7,8->3
#   parent: 0->None, 1,2->Some 0, 3,4->Some 1, 5->Some 2, 6,7,8->Some 0.
# [utest->req~behavioral-initializer-contract~1]
def lc_pool() -> Trace.Identities<5n, 9n>:
  +h0: FinLib.Vec(Bool, 9n) = mask9_0()
  +h12: FinLib.Vec(Bool, 9n) =
    PatternsExamples.vec9(Bool, False{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{})
  +h345: FinLib.Vec(Bool, 9n) = mask9_345()
  +h678: FinLib.Vec(Bool, 9n) =
    PatternsExamples.vec9(Bool, False{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, True{})
  Trace.Identities{
    PatternsExamples.f9_0(),
    ObsExamples.vec5(FinLib.Vec(Bool, 9n), h0, h12, h345, h678, h345),
    PatternsExamples.vec9(Maybe<&2, FinLib.At(9n)>,
      None{}, Some{PatternsExamples.f9_0()}, Some{PatternsExamples.f9_0()},
      Some{PatternsExamples.f9_1()}, Some{PatternsExamples.f9_1()}, Some{PatternsExamples.f9_2()},
      Some{PatternsExamples.f9_0()}, Some{PatternsExamples.f9_0()}, Some{PatternsExamples.f9_0()})
  }

type LCCase is Data:
  LCLateOne{}
  LCLateTwo{}
  LCRemove{}
  LCReplace{}
  LCCross{}
  LCLateParent{}

def lc_heads_slot(+c: LCCase, +is_zero: Bool) -> FinLib.Vec(Bool, 9n):
  match c is_zero:
    case LCLateOne{} True{}: PatternsExamples.z9()
    case LCLateOne{} False{}: mask9_3()
    case LCLateTwo{} True{}: PatternsExamples.z9()
    case LCLateTwo{} False{}: mask9_3()
    case LCRemove{} True{}: mask9_3()
    case LCRemove{} False{}: PatternsExamples.z9()
    case LCReplace{} True{}: mask9_3()
    case LCReplace{} False{}: mask9_4()
    case LCCross{} _: mask9_35()
    case LCLateParent{} True{}: PatternsExamples.z9()
    case LCLateParent{} False{}: mask9_5()

def lc_tgt_cross() -> FinLib.Vec(FinLib.At(9n), 9n):
  PatternsExamples.vec9(FinLib.At(9n),
    PatternsExamples.f9_7(), PatternsExamples.f9_7(), PatternsExamples.f9_7(),
    PatternsExamples.f9_6(), PatternsExamples.f9_7(), PatternsExamples.f9_7(),
    PatternsExamples.f9_7(), PatternsExamples.f9_7(), PatternsExamples.f9_7())

def lc_targets_slot(+c: LCCase, +is_zero: Bool) -> FinLib.Vec(FinLib.At(9n), 9n):
  match c is_zero:
    case LCLateOne{} _: tgts9_const(PatternsExamples.f9_6())
    case LCRemove{} _: tgts9_const(PatternsExamples.f9_6())
    case LCLateTwo{} _: tgts9_const(PatternsExamples.f9_7())
    case LCReplace{} True{}: tgts9_const(PatternsExamples.f9_6())
    case LCReplace{} False{}: tgts9_const(PatternsExamples.f9_8())
    case LCCross{} _: lc_tgt_cross()
    case LCLateParent{} _: tgts9_const(PatternsExamples.f9_8())

# Parentless global view `ClockExamples.globalView c` over the 3-slot LifecycleExamples lasso.
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~initializer-clock-selection~1]
def lc_global_view(+c: LCCase, +rhs0: Maybe<&2, FinLib.Vec(Bool, 9n)>) -> Lowering.FinView<9n, 2n>:
  +g0: FinLib.Vec(Bool, 9n) = lc_heads_slot(c, True{})
  +g1: FinLib.Vec(Bool, 9n) = lc_heads_slot(c, False{})
  +t0: FinLib.Vec(FinLib.At(9n), 9n) = lc_targets_slot(c, True{})
  +t1: FinLib.Vec(FinLib.At(9n), 9n) = lc_targets_slot(c, False{})
  Lowering.FinView{
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_0(), mask9_0(), mask9_0()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n),
      heads9_at0(g0), heads9_at0(g1), heads9_at0(g1)),
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), g0, g1, g1),
    TracesExamples.vec3(FinLib.Vec(FinLib.At(9n), 9n), t0, t1, t1),
    [TracesExamples.vec3(Maybe<&2, FinLib.Vec(Bool, 9n)>, rhs0, rhs0, rhs0)]
  }

def lc_late_two_view() -> Lowering.FinView<9n, 2n>:
  lc_global_view(LCLateTwo{}, Some{mask9_6()})

def lc_cross_view() -> Lowering.FinView<9n, 2n>:
  lc_global_view(LCCross{}, Some{mask9_67()})

# ClockExamples.late_separates view: empty at t=0, head 5 born at t=1 targeting 8, rhs = {6}.
# [utest->req~initializer-clock-selection~1]
def clock_late_parent_view() -> Lowering.FinView<9n, 2n>:
  lc_global_view(LCLateParent{}, Some{mask9_6()})

# Target assignment vectors for the 9-object exact-3 bag fixtures (heads 2,3,4 / 3,4,5).
def mb_tgt_667() -> FinLib.Vec(FinLib.At(9n), 9n):
  PatternsExamples.vec9(FinLib.At(9n),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6(),
    PatternsExamples.f9_6(), PatternsExamples.f9_7(), PatternsExamples.f9_6(),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6())

def mb_tgt_677() -> FinLib.Vec(FinLib.At(9n), 9n):
  PatternsExamples.vec9(FinLib.At(9n),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6(),
    PatternsExamples.f9_7(), PatternsExamples.f9_7(), PatternsExamples.f9_6(),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6())

def mb_tgt_767() -> FinLib.Vec(FinLib.At(9n), 9n):
  PatternsExamples.vec9(FinLib.At(9n),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_7(),
    PatternsExamples.f9_6(), PatternsExamples.f9_7(), PatternsExamples.f9_6(),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6())

def mb_tgt_778() -> FinLib.Vec(FinLib.At(9n), 9n):
  PatternsExamples.vec9(FinLib.At(9n),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_7(),
    PatternsExamples.f9_7(), PatternsExamples.f9_8(), PatternsExamples.f9_6(),
    PatternsExamples.f9_6(), PatternsExamples.f9_6(), PatternsExamples.f9_6())

# ContractExamples.Bags.restart .bag 0: constant 1-slot trace at MBBag slot 0.
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~behavioral-snapshot-bridge~1]
def restart_bag_0_trace() -> Trace.LassoTrace<5n, 9n, 0n>:
  +src: Trace.LassoTrace<5n, 9n, 2n> = PatternsExamples.mb_fixture(True{}, PatternsExamples.MBBag{})
  Trace.LassoTrace{
    Trace.trace_ids(5n, 9n, 2n, src),
    TracesExamples.f1_0(),
    TracesExamples.vec1(FinLib.Vec(Bool, 9n),
      FinLib.get(FinLib.Vec(Bool, 9n), 3n, Trace.trace_live(5n, 9n, 2n, src), TracesExamples.f3_0())),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n),
      FinLib.get(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), 5n), 3n,
        Trace.trace_deref(5n, 9n, 2n, src), TracesExamples.f3_0()))
  }

# Constant exact-3 bag view: heads {2,3,4} -> {6,6,7}, rhs = {6,7}.
# Aggregate (ICParentBirth/ICEveryLive) holds; per-instance (ICInstanceBirth) fails!
# [utest->req~initializer-clock-selection~1]
# [utest->req~behavioral-initializer-contract~1]
def restart_bag_0_view() -> Lowering.FinView<9n, 0n>:
  Lowering.FinView{
    TracesExamples.vec1(FinLib.Vec(Bool, 9n), mask9_1()),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), heads9_at1(mask9_234())),
    TracesExamples.vec1(FinLib.Vec(Bool, 9n), mask9_234()),
    TracesExamples.vec1(FinLib.Vec(FinLib.At(9n), 9n), mb_tgt_667()),
    [TracesExamples.vec1(Maybe<&2, FinLib.Vec(Bool, 9n)>, Some{mask9_67()})]
  }

# Observed heads & targets of MBLoseTarget at slot 1 under parent 1 (heads={3,4,5}, targets={7}).
# [utest->req~behavioral-initializer-contract~1]
def lose_target_1_guarded_67() -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, PatternsExamples.mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +obs: Refs.ObsConfig<5n, 9n> =
    Refs.obs_of_slot(5n, 9n, 2n, core,
      PatternsExamples.mb_fixture(True{}, PatternsExamples.MBLoseTarget{}), TracesExamples.f3_1())
  +hds: FinLib.Vec(Bool, 9n) = Refs.obs_heads(5n, 9n, obs, ObsExamples.f5_2(), PatternsExamples.f9_1())
  +tgts: FinLib.Vec(Bool, 9n) = Modifiers.inh_targets_mask(5n, 9n, fam, obs, ObsExamples.f5_2(), PatternsExamples.f9_1())
  Bounds.guarded_bool(9n, hds, tgts, Some{mask9_67()})

# ---------------------------------------------------------------------------
# 5. InitializerProductionExamples: changing RHS & distinct root/parent contexts
# ---------------------------------------------------------------------------

# ProductionExamples.fixedView (2 slots, loop = 1):
#   rhs 0 = {6}, rhs 1 = {7}, rhs 2 = changing ({6} -> {7}), rhs 3 = undefinedLater ({6} -> None).
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-initializer-contract~1]
def prod_fixed_view() -> Lowering.FinView<9n, 1n>:
  Lowering.FinView{
    FormulaExamples.vec2(FinLib.Vec(Bool, 9n), mask9_0(), mask9_0()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n),
      heads9_at0(mask9_3()), heads9_at0(mask9_3())),
    FormulaExamples.vec2(FinLib.Vec(Bool, 9n), mask9_3(), mask9_3()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.At(9n), 9n),
      tgts9_const(PatternsExamples.f9_6()), tgts9_const(PatternsExamples.f9_6())),
    [FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 9n)>, Some{mask9_6()}, Some{mask9_6()}),
     FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 9n)>, Some{mask9_7()}, Some{mask9_7()}),
     FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 9n)>, Some{mask9_6()}, Some{mask9_7()}),
     FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 9n)>, Some{mask9_6()}, None{})]
  }

def pick_context_mask(+is_root: Bool) -> Maybe<&2, FinLib.Vec(Bool, 9n)>:
  match is_root:
    case True{}: Some{mask9_6()}
    case False{}: Some{mask9_7()}

def eval_context_source(+mo: Maybe<&2, FinLib.At(9n)>) -> Maybe<&2, FinLib.Vec(Bool, 9n)>:
  match mo:
    case None{}: None{}
    case Some{o}: pick_context_mask(FinLib.fin_eq(9n, o, PatternsExamples.f9_0()))

# ProductionExamples.contextSource resolved via Transport.original_obj on lc_pool() for head 3:
#   ORoot{}   -> original = 0 -> Some{{6}} (matches head 3 target 6)
#   OParent{} -> original = 1 -> Some{{7}} (conflicts with head 3 target 6).
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-initializer-contract~1]
def prod_context_view(+orig: Transport.Origin) -> Lowering.FinView<9n, 0n>:
  +rhs0: Maybe<&2, FinLib.Vec(Bool, 9n)> =
    eval_context_source(Transport.original_obj(5n, 9n, lc_pool(), orig, PatternsExamples.f9_3()))
  Lowering.FinView{
    TracesExamples.vec1(FinLib.Vec(Bool, 9n), mask9_0()),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n), heads9_at0(mask9_3())),
    TracesExamples.vec1(FinLib.Vec(Bool, 9n), mask9_3()),
    TracesExamples.vec1(FinLib.Vec(FinLib.At(9n), 9n), tgts9_const(PatternsExamples.f9_6())),
    [TracesExamples.vec1(Maybe<&2, FinLib.Vec(Bool, 9n)>, rhs0)]
  }

# ---------------------------------------------------------------------------
# 6. InitializerReplacementExamples, SimultaneousExamples, SourceExamples
# ---------------------------------------------------------------------------

def repl_pool() -> Trace.Identities<5n, 8n>:
  +h0: FinLib.Vec(Bool, 8n) = mask8_0()
  +h127: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, False{}, True{}, True{}, False{}, False{}, False{}, False{}, True{})
  +h34: FinLib.Vec(Bool, 8n) = mask8_34()
  +h56: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})
  Trace.Identities{
    TracesExamples.f8_0(),
    ObsExamples.vec5(FinLib.Vec(Bool, 8n), h0, h127, h34, h56, TracesExamples.z8()),
    TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
      None{}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()},
      Some{TracesExamples.f8_1()}, Some{TracesExamples.f8_2()},
      Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()})
  }

def pick_repl_mask(+is_one: Bool) -> Maybe<&2, FinLib.Vec(Bool, 8n)>:
  match is_one:
    case True{}: Some{mask8_6()}
    case False{}: Some{mask8_5()}

def eval_repl_source(+mo: Maybe<&2, FinLib.At(8n)>) -> Maybe<&2, FinLib.Vec(Bool, 8n)>:
  match mo:
    case None{}: None{}
    case Some{p}: pick_repl_mask(FinLib.fin_eq(8n, p, TracesExamples.f8_1()))

# ReplacementExamples: Box 1 + child 3 (target 6) at t=0 replaced by Box 2 + child 4 (target 5) at t>=1.
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~behavioral-environments~1]
def repl_view() -> Lowering.FinView<8n, 1n>:
  +r0: Maybe<&2, FinLib.Vec(Bool, 8n)> =
    eval_repl_source(Transport.original_obj(5n, 8n, repl_pool(), Transport.OParent{}, TracesExamples.f8_3()))
  +r1: Maybe<&2, FinLib.Vec(Bool, 8n)> =
    eval_repl_source(Transport.original_obj(5n, 8n, repl_pool(), Transport.OParent{}, TracesExamples.f8_4()))
  Lowering.FinView{
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_1(), mask8_2()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      heads8_at1(mask8_3()), heads8_at2(mask8_4())),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_3(), mask8_4()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.At(8n), 8n),
      tgts8_const(TracesExamples.f8_6()), tgts8_const(TracesExamples.f8_5())),
    [FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 8n)>, r0, r1)]
  }

# SimultaneousExamples: x (head 3, decl 2) and y (head 4, decl 4) born together at target 6,
# then both change to target 5 while remaining live.
# [utest->req~behavioral-initializer-contract~1]
def simul_pool() -> Trace.Identities<5n, 8n>:
  +h0: FinLib.Vec(Bool, 8n) = mask8_0()
  +h127: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, False{}, True{}, True{}, False{}, False{}, False{}, False{}, True{})
  +h56: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})
  Trace.Identities{
    TracesExamples.f8_0(),
    ObsExamples.vec5(FinLib.Vec(Bool, 8n), h0, h127, mask8_3(), h56, mask8_4()),
    TracesExamples.vec8(Maybe<&2, FinLib.At(8n)>,
      None{}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()},
      Some{TracesExamples.f8_1()}, Some{TracesExamples.f8_1()},
      Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()}, Some{TracesExamples.f8_0()})
  }

def pick_simul_tgt(+is_first: Bool) -> FinLib.Vec(Bool, 8n):
  match is_first:
    case True{}: mask8_6()
    case False{}: mask8_5()

def simul_deref_slot(+is_first: Bool) -> FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 5n):
  +tgt: FinLib.Vec(Bool, 8n) = pick_simul_tgt(is_first)
  +m2: FinLib.Vec(FinLib.Vec(Bool, 8n), 8n) =
    TracesExamples.vec8(FinLib.Vec(Bool, 8n),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), tgt,
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())
  +m4: FinLib.Vec(FinLib.Vec(Bool, 8n), 8n) =
    TracesExamples.vec8(FinLib.Vec(Bool, 8n),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(),
      tgt, TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())
  ObsExamples.vec5(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
    TracesExamples.mat0_8(), TracesExamples.mat0_8(), m2, TracesExamples.mat0_8(), m4)

def simul_trace() -> Trace.LassoTrace<5n, 8n, 1n>:
  +lv: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, True{}, True{}, False{}, True{}, True{}, True{}, True{}, False{})
  Trace.LassoTrace{
    simul_pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), lv, lv),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 5n),
      simul_deref_slot(True{}), simul_deref_slot(False{}))
  }

def simul_x_view() -> Lowering.FinView<8n, 1n>:
  +ctx: Formula.ObsCtx<5n, 8n, 1n> = Formula.ObsCtx{simul_trace(), Nil{}, Nil{}}
  +y_dom: FinLib.Vec(FinLib.Vec(Bool, 8n), 2n) =
    Formula.eval_dom_sig(5n, 8n, 1n, ctx, FormulaExamples.machine_env(),
      Formula.DDerefOf{4n, Formula.DDeclLive{4n}})
  +y0: FinLib.Vec(Bool, 8n) = FinLib.get(FinLib.Vec(Bool, 8n), 2n, y_dom, ObsExamples.f2_0())
  +y1: FinLib.Vec(Bool, 8n) = FinLib.get(FinLib.Vec(Bool, 8n), 2n, y_dom, ObsExamples.f2_1())
  Lowering.FinView{
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_1(), mask8_1()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      heads8_at1(mask8_3()), heads8_at1(mask8_3())),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_3(), mask8_3()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.At(8n), 8n),
      tgts8_const(TracesExamples.f8_6()), tgts8_const(TracesExamples.f8_5())),
    [FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 8n)>, Some{y0}, Some{y1})]
  }

# SourceExamples: Box (1) + x (3, target 6) vanish at t=1; flag (decl 4) is never live.
# Transported condition `X (some flag)` is False -> conditional RHS chooses target {6}.
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~behavioral-formula-denotation~1]
def source_ex_trace() -> Trace.LassoTrace<5n, 8n, 1n>:
  +lv0: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, True{}, True{}, False{}, True{}, False{}, True{}, True{}, False{})
  +lv1: FinLib.Vec(Bool, 8n) =
    TracesExamples.vec8(Bool, True{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})
  +m2: FinLib.Vec(FinLib.Vec(Bool, 8n), 8n) =
    TracesExamples.vec8(FinLib.Vec(Bool, 8n),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), mask8_6(),
      TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8(), TracesExamples.z8())
  +d0: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 5n) =
    ObsExamples.vec5(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      TracesExamples.mat0_8(), TracesExamples.mat0_8(), m2, TracesExamples.mat0_8(), TracesExamples.mat0_8())
  +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 5n) =
    ObsExamples.vec5(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      TracesExamples.mat0_8(), TracesExamples.mat0_8(), TracesExamples.mat0_8(),
      TracesExamples.mat0_8(), TracesExamples.mat0_8())
  Trace.LassoTrace{
    simul_pool(),
    ObsExamples.f2_1(),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), lv0, lv1),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n), 5n), d0, d1)
  }

def source_ex_cond() -> Formula.SourceFormula:
  Formula.FNext{Formula.FAtom{Formula.AInhabited{Formula.DDeclLive{4n}}}}

def source_ex_rhs_at(+t: Nat) -> Maybe<&2, FinLib.Vec(Bool, 8n)>:
  +ctx: Formula.ObsCtx<5n, 8n, 1n> = Formula.ObsCtx{source_ex_trace(), Nil{}, Nil{}}
  Transport.choose_opt(FinLib.Vec(Bool, 8n),
    Some{Formula.eval_at(5n, 8n, 1n, ctx, True{}, moved_box1_to_x3_env(), source_ex_cond(), t)},
    Some{mask8_5()}, Some{mask8_6()})

def source_x_view() -> Lowering.FinView<8n, 1n>:
  Lowering.FinView{
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_1(), TracesExamples.z8()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.Vec(Bool, 8n), 8n),
      heads8_at1(mask8_3()), TracesExamples.mat0_8()),
    FormulaExamples.vec2(FinLib.Vec(Bool, 8n), mask8_3(), TracesExamples.z8()),
    FormulaExamples.vec2(FinLib.Vec(FinLib.At(8n), 8n),
      tgts8_const(TracesExamples.f8_6()), tgts8_const(TracesExamples.f8_6())),
    [FormulaExamples.vec2(Maybe<&2, FinLib.Vec(Bool, 8n)>, source_ex_rhs_at(0n), source_ex_rhs_at(1n))]
  }

# ---------------------------------------------------------------------------
# 7. InitializerClockBoundaryExamples & ModifierLoweringExamples
# ---------------------------------------------------------------------------

# ClockBoundaryExamples.head_rebirth_rechecks: head 2 dies at slot 1 and is reborn at slot 2 with 7.
# [utest->req~initializer-clock-selection~1]
def mb_head_gap_view() -> Lowering.FinView<9n, 2n>:
  Lowering.FinView{
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_1(), mask9_1(), mask9_1()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n),
      heads9_at1(mask9_234()), heads9_at1(mask9_345()), heads9_at1(mask9_234())),
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_234(), mask9_345(), mask9_234()),
    TracesExamples.vec3(FinLib.Vec(FinLib.At(9n), 9n), mb_tgt_667(), mb_tgt_667(), mb_tgt_767()),
    [TracesExamples.vec3(Maybe<&2, FinLib.Vec(Bool, 9n)>,
       Some{mask9_6()}, Some{mask9_6()}, Some{mask9_6()})]
  }

# ClockBoundaryExamples.parent_rebirth_rechecks: parent 1 dies at slot 1 and is reborn at slot 2
# with target image {7, 8} != {6, 7}.
# [utest->req~initializer-clock-selection~1]
def mb_parent_gap_view() -> Lowering.FinView<9n, 2n>:
  Lowering.FinView{
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_1(), PatternsExamples.z9(), mask9_1()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n),
      heads9_at1(mask9_234()), PatternsExamples.mat0_9(), heads9_at1(mask9_234())),
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_234(), PatternsExamples.z9(), mask9_234()),
    TracesExamples.vec3(FinLib.Vec(FinLib.At(9n), 9n),
      mb_tgt_667(), tgts9_const(PatternsExamples.f9_6()), mb_tgt_778()),
    [TracesExamples.vec3(Maybe<&2, FinLib.Vec(Bool, 9n)>,
       Some{mask9_67()}, Some{mask9_67()}, Some{mask9_67()})]
  }

# ClockBoundaryExamples.duplicate_bag_collection: {6,6,7} -> {6,7,7} keeps target image {6,7}.
# [utest->req~initializer-clock-selection~1]
def mb_bag_view() -> Lowering.FinView<9n, 2n>:
  Lowering.FinView{
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_1(), mask9_1(), mask9_1()),
    TracesExamples.vec3(FinLib.Vec(FinLib.Vec(Bool, 9n), 9n),
      heads9_at1(mask9_234()), heads9_at1(mask9_234()), heads9_at1(mask9_234())),
    TracesExamples.vec3(FinLib.Vec(Bool, 9n), mask9_234(), mask9_234(), mask9_234()),
    TracesExamples.vec3(FinLib.Vec(FinLib.At(9n), 9n), mb_tgt_667(), mb_tgt_677(), mb_tgt_677()),
    [TracesExamples.vec3(Maybe<&2, FinLib.Vec(Bool, 9n)>,
       Some{mask9_67()}, Some{mask9_67()}, Some{mask9_67()})]
  }

# ClockBoundaryExamples.Plural.each_duplicate_targets: 4 concrete heads {3,4,5,6} all targeting 0.
# [utest->req~initializer-clock-selection~1]
def plural_dup_view() -> Lowering.FinView<11n, 0n>:
  Lowering.FinView{
    TracesExamples.vec1(FinLib.Vec(Bool, 11n), mask11_1()),
    TracesExamples.vec1(FinLib.Vec(FinLib.Vec(Bool, 11n), 11n), heads11_at1(mask11_3456())),
    TracesExamples.vec1(FinLib.Vec(Bool, 11n), mask11_3456()),
    TracesExamples.vec1(FinLib.Vec(FinLib.At(11n), 11n), tgts11_const(PatternsExamples.f11_0())),
    [TracesExamples.vec1(Maybe<&2, FinLib.Vec(Bool, 11n)>, Some{mask11_0()})]
  }

# Anchor-free own-life stability core formula matching ModifierLowering.lean::stabilityExpansion.
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-past-formulas~1]
def own_life_stable_core(+dom_id: Nat) -> Formula.CoreFormula:
  Lowering.lower_init_core(
    Formula.FLetSet{Formula.DInTable{dom_id},
      Formula.FNext{
        Formula.FImplies{Formula.FAtom{Formula.AIsLiveThis{}},
          Formula.FAtom{Formula.ADomEq{Formula.DLocal{0n}, Formula.DInTable{dom_id}}}}}})

# Evaluates the anchor-free lowered stability core for parent 1's target image across all live slots.
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-qualification~1]
def check_mb_targets_lowered_core(+c: PatternsExamples.MBCase) -> Bool:
  +core: MCS.EffectiveCore<5n> = Structural.struct_core(5n, PatternsExamples.mb_model(True{}))
  +fam: MCS.Family<5n> = MCS.core_family(5n, core)
  +tr: Trace.LassoTrace<5n, 9n, 2n> = PatternsExamples.mb_fixture(True{}, c)
  +t0: FinLib.Vec(Bool, 9n) =
    Modifiers.inh_targets_mask(5n, 9n, fam,
      Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_0()),
      ObsExamples.f5_2(), PatternsExamples.f9_1())
  +t1: FinLib.Vec(Bool, 9n) =
    Modifiers.inh_targets_mask(5n, 9n, fam,
      Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_1()),
      ObsExamples.f5_2(), PatternsExamples.f9_1())
  +t2: FinLib.Vec(Bool, 9n) =
    Modifiers.inh_targets_mask(5n, 9n, fam,
      Refs.obs_of_slot(5n, 9n, 2n, core, tr, TracesExamples.f3_2()),
      ObsExamples.f5_2(), PatternsExamples.f9_1())
  +ctx: Formula.ObsCtx<5n, 9n, 2n> =
    Formula.ObsCtx{tr, Nil{}, [TracesExamples.vec3(FinLib.Vec(Bool, 9n), t0, t1, t2)]}
  +cf: Formula.CoreFormula = own_life_stable_core(0n)
  +sig: Lifetime.Sig(2n) =
    Formula.core_eval_sig(5n, 9n, 2n, ctx, Environment.closed_list_env(9n, PatternsExamples.f9_1()), cf)
  +lv: Lifetime.Sig(2n) = Formula.live_sig_of(5n, 9n, 2n, tr, PatternsExamples.f9_1())
  Bool.and(Lowering.core_anchor_free(cf),
    FinLib.vec_all_true(3n, Lifetime.sig_imp(2n, lv, sig)))
