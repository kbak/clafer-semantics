import Base
import ../../../Common/Nat.bend as NatLib
import ../../Core/Syntax.bend as Syntax
import ../TracesLifetime/Examples.bend as TracesExamples
import ./Classification.bend as Classification
import ./Lowering.bend as Lowering
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-10 behavioral
# initializers, explicit clock selection, and modifier-lowering gate.
# Single-site mutation toggle: when False{}, explicit clock selection is erased
# and elaboration falls back to multiplicity shorthand (`None{}`), simultaneously
# flipping:
#   - obs_18 (`check_bounded_explicit_collection`: 1 -> 0, DParentlessMult),
#   - obs_19 (`check_bounded_explicit_instance`:   1 -> 0, DParentlessMult),
#   - obs_20 (`check_constant_bag_explicit_instance`: 0 -> 1, ICParentBirth).
# [impl->req~initializer-clock-selection~1]
def honor_explicit_clock() -> Bool:
  True{}

def select_choice(+honor: Bool, +choice: Maybe<&2, Classification.ClockChoice>) ->
    Maybe<&2, Classification.ClockChoice>:
  match honor:
    case True{}: choice
    case False{}: None{}

# [impl->req~initializer-clock-selection~1]
# [impl->req~behavioral-initializer-contract~1]
def elaborate_case(+decl_id: Nat, +form: Classification.InitForm,
    +meta: Classification.DeclMeta, +scalar_rhs: Bool, +rhs_id: Nat,
    +choice: Maybe<&2, Classification.ClockChoice>) ->
    Classification.ClassOutcome<Classification.Obligation>:
  Classification.elaborate(decl_id, form, meta, scalar_rhs, rhs_id,
    select_choice(honor_explicit_clock(), choice))

def eval_bounded_collection(+res: Classification.ClassOutcome<Classification.Obligation>) -> Bool:
  match res:
    case Classification.CErr{_}: False{}
    case Classification.COk{o}:
      Bool.and(
        Classification.oblig_eq(o,
          Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICGlobalZero{}, 0n}),
        Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(),
          Examples.clock_late_parent_view(), o))

def eval_bounded_instance(+res: Classification.ClassOutcome<Classification.Obligation>) -> Bool:
  match res:
    case Classification.CErr{_}: False{}
    case Classification.COk{o}:
      Bool.and(
        Classification.oblig_eq(o,
          Classification.Oblig{4n, Classification.OKRoot{}, Classification.ICInstanceBirth{}, 0n}),
        Bool.not(Lowering.check_obligation(9n, 2n, TracesExamples.f3_2(),
          Examples.clock_late_parent_view(), o)))

def eval_constant_bag_instance(+res: Classification.ClassOutcome<Classification.Obligation>) -> Bool:
  match res:
    case Classification.CErr{_}: False{}
    case Classification.COk{o}:
      Lowering.check_obligation(9n, 0n, TracesExamples.f1_0(),
        Examples.restart_bag_0_view(), o)

# Mutation witness 1 (obs_18, 1 -> 0): parentless abstract `0..3` with explicit
# `Some{SelColl{}}` elaborates to `ICGlobalZero{}` and holds on `.lateParent`.
# [impl->req~initializer-clock-selection~1]
def check_bounded_explicit_collection() -> Bool:
  +meta: Classification.DeclMeta =
    Classification.DeclMeta{True{}, False{}, Some{Examples.range_0_3()}, Syntax.GOpt{}}
  eval_bounded_collection(
    elaborate_case(4n, Classification.FormInit{}, meta, False{}, 0n,
      Some{Classification.SelColl{}}))

# Mutation witness 2 (obs_19, 1 -> 0): parentless abstract `0..3` with explicit
# `Some{SelInst{}}` elaborates to `ICInstanceBirth{}` and rejects `.lateParent`.
# [impl->req~initializer-clock-selection~1]
def check_bounded_explicit_instance() -> Bool:
  +meta: Classification.DeclMeta =
    Classification.DeclMeta{True{}, False{}, Some{Examples.range_0_3()}, Syntax.GOpt{}}
  eval_bounded_instance(
    elaborate_case(4n, Classification.FormInit{}, meta, True{}, 0n,
      Some{Classification.SelInst{}}))

# Mutation witness 3 (obs_20, 0 -> 1): constant exact-3 concrete bag `{6, 6, 7}`
# with explicit `Some{SelInst{}}` rejects `{6, 7}` (`False{}`), whereas mutating
# to shorthand classifies exact-3 plural as `ICParentBirth{}` (`True{}`).
# [impl->req~initializer-clock-selection~1]
def check_constant_bag_explicit_instance() -> Bool:
  +meta: Classification.DeclMeta =
    Classification.DeclMeta{False{}, True{}, Some{NatLib.exact_range(3n)},
      Syntax.GBounds{NatLib.exact_range(3n)}}
  eval_constant_bag_instance(
    elaborate_case(2n, Classification.FormInit{}, meta, False{}, 0n,
      Some{Classification.SelInst{}}))
