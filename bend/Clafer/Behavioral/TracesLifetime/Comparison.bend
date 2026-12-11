import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Examples.bend as VerifExamples
import ./Trace.bend as Trace
import ./Lifetime.bend as Lifetime
import ./Past.bend as Past
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 20-element observation vector matching
# tests/bend_behavioral_traces_comparison.lean.
# Expected: [1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1]
# Mutated:  [1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1]

# ---------------------------------------------------------------------------
# Local Data-first equality helpers for Identities and Lasso Clocks
# ---------------------------------------------------------------------------

def vec_vec_bool_eq(+m: Nat, +nu: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +ys: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Bool.and(Semantics.vec_bool_eq(nu, hx, hy), vec_vec_bool_eq(k, nu, tx, ty))

def vec_maybe_fin_eq(+nu: Nat, +m: Nat,
    +xs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m),
    +ys: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Bool.and(MCS.maybe_fin_eq(nu, hx, hy), vec_maybe_fin_eq(nu, k, tx, ty))

def identities_eq(+n: Nat, +nu: Nat,
    +a: Trace.Identities<n, nu>, +b: Trace.Identities<n, nu>) -> Bool:
  match a b:
    case Trace.Identities{ra, ha, pa} Trace.Identities{rb, hb, pb}:
      Bool.and(FinLib.fin_eq(nu, ra, rb),
        Bool.and(vec_vec_bool_eq(n, nu, ha, hb),
          vec_maybe_fin_eq(nu, nu, pa, pb)))

def clock_eq(+last: Nat, +c1: Lifetime.Clock(last), +c2: Lifetime.Clock(last)) -> Bool:
  match c1:
    case (s1, p1):
      match c2:
        case (s2, p2):
          Bool.and(FinLib.fin_eq(1n+last, s1, s2), MCS.maybe_fin_eq(1n+last, p1, p2))

# ---------------------------------------------------------------------------
# 20 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. `cycling` trace is admissible for `Examples.model`
def obs_00() -> Nat:
  Logic.bool_to_nat(
    Trace.trace_admissible_bool(4n, 8n, 3n, Examples.model(), Examples.cycling()))

# 1. Bag head 3 starts at 0, ends at 0, and starts again on reappearance at 3
def obs_01() -> Nat:
  +tr: Trace.LassoTrace<4n, 8n, 3n> = Examples.cycling()
  Logic.bool_to_nat(
    Bool.and(Trace.starts_at(4n, 8n, 3n, tr, 0n, Examples.f8_3()),
      Bool.and(Trace.ends_at(4n, 8n, 3n, tr, 0n, Examples.f8_3()),
        Trace.starts_at(4n, 8n, 3n, tr, 3n, Examples.f8_3()))))

# 2. Head 3 keeps parent 1 across reappearance while changing deref target 5 -> 6
def obs_02() -> Nat:
  +tr: Trace.LassoTrace<4n, 8n, 3n> = Examples.cycling()
  Logic.bool_to_nat(
    Bool.and(Trace.parent_at(4n, 8n, 3n, tr, 0n, Examples.f8_1(), Examples.f8_3()),
      Bool.and(Trace.parent_at(4n, 8n, 3n, tr, 3n, Examples.f8_1(), Examples.f8_3()),
        Bool.and(Trace.deref_at(4n, 8n, 3n, tr, 0n, Examples.f4_2(), Examples.f8_3(), Examples.f8_5()),
          Bool.and(Trace.deref_at(4n, 8n, 3n, tr, 3n, Examples.f4_2(), Examples.f8_3(), Examples.f8_6()),
            Bool.not(Trace.deref_at(4n, 8n, 3n, tr, 3n, Examples.f4_2(), Examples.f8_3(), Examples.f8_5())))))))

# 3. Parent 2 replaces parent 1 at time 2 (child 3 absent); parent 1 returns at time 3
def obs_03() -> Nat:
  +tr: Trace.LassoTrace<4n, 8n, 3n> = Examples.cycling()
  Logic.bool_to_nat(
    Bool.and(Trace.starts_at(4n, 8n, 3n, tr, 2n, Examples.f8_2()),
      Bool.and(Trace.ends_at(4n, 8n, 3n, tr, 2n, Examples.f8_2()),
        Bool.and(Trace.starts_at(4n, 8n, 3n, tr, 3n, Examples.f8_1()),
          Bool.and(Bool.not(Trace.is_live_at(4n, 8n, 3n, tr, 2n, Examples.f8_1())),
            Bool.and(Trace.is_live_at(4n, 8n, 3n, tr, 2n, Examples.f8_2()),
              Bool.not(Trace.is_live_at(4n, 8n, 3n, tr, 2n, Examples.f8_3()))))))))

# 4. Orphan trace (child 3 live at time 2 while parent 1 is absent) is invalid
def obs_04() -> Nat:
  Logic.bool_to_nat(
    Trace.trace_valid_bool(4n, 8n, 3n, Examples.model(), Examples.orphan()))

# 5. Dangling dereference trace (absent head 3 to unused target 7 at time 1) is invalid
def obs_05() -> Nat:
  Logic.bool_to_nat(
    Trace.trace_valid_bool(4n, 8n, 3n, Examples.model(), Examples.dangling()))

# 6. Constant bag correspondence, admissibility, starts only at 0, and never ends
def obs_06() -> Nat:
  +tr: Trace.LassoTrace<3n, 4n, 0n> = Examples.constant_bag_trace()
  Logic.bool_to_nat(
    Bool.and(identities_eq(3n, 4n, Trace.trace_ids(3n, 4n, 0n, tr), Examples.constant_bag_ids()),
      Bool.and(Trace.trace_admissible_bool(3n, 4n, 0n, VerifExamples.refs_bag(), tr),
        Bool.and(Trace.starts_at(3n, 4n, 0n, tr, 0n, Examples.f4_2()),
          Bool.and(Bool.not(Trace.starts_at(3n, 4n, 0n, tr, 1n, Examples.f4_2())),
            Bool.not(Trace.ends_at(3n, 4n, 0n, tr, 0n, Examples.f4_2())))))))

# 7. Constant inheritance correspondence and admissibility
def obs_07() -> Nat:
  +tr: Trace.LassoTrace<6n, 4n, 0n> = Examples.constant_inheritance_trace()
  Logic.bool_to_nat(
    Bool.and(
      identities_eq(6n, 4n, Trace.trace_ids(6n, 4n, 0n, tr), Examples.constant_inheritance_ids()),
      Trace.trace_admissible_bool(6n, 4n, 0n, VerifExamples.core_inheritance(), tr)))

# 8. Strong previous fails at time zero
def obs_08() -> Nat:
  Logic.bool_to_nat(
    Past.life_previous(2n, Examples.past_loop(),
      Examples.sig3_true(), Examples.sig3_true(), 0n))

# 9. Weak previous holds vacuously at time zero
def obs_09() -> Nat:
  Logic.bool_to_nat(
    Past.life_weak_previous(2n, Examples.past_loop(),
      Examples.sig3_true(), Examples.sig3_false(), 0n))

# 10. `once` includes current time 0
def obs_10() -> Nat:
  Logic.bool_to_nat(
    Past.life_once(2n, Examples.past_loop(),
      Examples.sig3_true(), Examples.sig3_eq0(), 0n))

# 11. `historically` includes current time 0 (fails when body fails at 0)
def obs_11() -> Nat:
  Logic.bool_to_nat(
    Past.life_historically(2n, Examples.past_loop(),
      Examples.sig3_true(), Examples.sig3_ne0(), 0n))

# 12. `since` and `triggered` include current time 0
def obs_12() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.and(
      Past.life_since(2n, lp, Examples.sig3_true(), Examples.sig3_false(), Examples.sig3_eq0(), 0n),
      Bool.not(
        Past.life_triggered(2n, lp, Examples.sig3_true(), Examples.sig3_true(), Examples.sig3_false(), 0n))))

# 13. Late-born child observes parent history before child birth
def obs_13() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.and(
      Past.life_once(2n, lp, Examples.sig3_true(), Examples.sig3_eq0(), 2n),
      Bool.not(Past.life_once(2n, lp, Examples.sig3_ge2(), Examples.sig3_eq0(), 2n))))

# 14. Strong previous resets at parent birth
def obs_14() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.or(
      Past.life_previous(2n, lp, Examples.sig3_ne1(), Examples.sig3_eq1(), 2n),
      Bool.not(Past.previous_at(2n, lp, Examples.sig3_eq1(), 2n))))

# 15. Mutation witness (`1 -> 0`): parent-bounded `always` stops at parent gap (t=2),
# while naive global implication fails at t=3 after parent reappearance
def obs_15() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Candidate.eval_always_across_gap(),
      Bool.not(
        Lifetime.global_imp_always(3n, FinLib.ZeroIndex{},
          Examples.gap_parent_sig(), Examples.gap_prop_sig(), 0n))))

# 16. `once` forgets old lifetime across parent absence
def obs_16() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.or(
      Past.life_once(2n, lp, Examples.sig3_ne1(), Examples.sig3_eq0(), 2n),
      Bool.not(Past.once_at(2n, lp, Examples.sig3_eq0(), 2n))))

# 17. `since` forgets old lifetime across parent absence
def obs_17() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.or(
      Past.life_since(2n, lp, Examples.sig3_ne1(), Examples.sig3_true(), Examples.sig3_eq0(), 2n),
      Bool.not(Past.since_at(2n, lp, Examples.sig3_true(), Examples.sig3_eq0(), 2n))))

# 18. `historically` and `triggered` forget old lifetime across parent absence
def obs_18() -> Nat:
  +lp: FinLib.At(3n) = Examples.past_loop()
  Logic.bool_to_nat(
    Bool.and(
      Past.life_historically(2n, lp, Examples.sig3_ne1(), Examples.sig3_ne0(), 2n),
      Past.life_triggered(2n, lp, Examples.sig3_ne1(), Examples.sig3_false(), Examples.sig3_ne0(), 2n)))

# 19. Equal single-predecessor lasso clock states can still have different nested past
def obs_19() -> Nat:
  +lp: FinLib.At(1n) = Trace.trace_loop(1n, 1n, 0n, Examples.single_state_trace())
  Logic.bool_to_nat(
    Bool.and(
      clock_eq(0n, Lifetime.clock_at(0n, lp, 1n), Lifetime.clock_at(0n, lp, 2n)),
      Bool.and(
        Bool.not(Past.previous2_at(0n, lp, Examples.sig1_true(), 1n)),
        Past.previous2_at(0n, lp, Examples.sig1_true(), 2n))))

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-traces~1]
# [utest->req~behavioral-identities~1]
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-past-foundation~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19()]
