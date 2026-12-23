import Base
import ../../../Common/Logic.bend as Logic
import ./GuardedSafety.bend as GS
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Direct Bend observation vector compared against canonical Lean 4 oracle
# `tests/bend_behavioral_guarded_safety_comparison.lean` (8 observations).

# 0. ADS deceleration assertion holds across valid deceleration step (15 -> 12 under mrmActive)
def obs_00() -> Nat:
  Logic.bool_to_nat(GS.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_decel_next()))

# 1. ADS deceleration assertion fails across violating acceleration step (15 -> 20 under mrmActive)
def obs_01() -> Nat:
  Logic.bool_to_nat(GS.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_bad_accel()))

# 2. Signed T2 cancellation of `!(X p)` on parent death (mutation-sensitive observation!)
def obs_02() -> Nat:
  Logic.bool_to_nat(Candidate.check_neg_next_parent_dead())

# 3. Signed T2 cancellation of `X undef => X undef` on parent death (strictly Defined + True)
def obs_03() -> Nat:
  Logic.bool_to_nat(GS.eval_os_sat(Examples.form_next_undef_imp(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_parent_dead()))

# 4. Strict Defined rejects `X undef => X undef` when parent survives
def obs_04() -> Nat:
  Logic.bool_to_nat(GS.eval_os_def(Examples.form_next_undef_imp(), Nil{},
    Examples.st_parent_alive(), Examples.st_parent_alive()))

# 5. `X p => X q` fails when parent survives with p = True and q = False
def obs_05() -> Nat:
  Logic.bool_to_nat(GS.eval_os_sat(Examples.form_next_p_imp_q(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_only_ego()))

# 6. `X p => X q` holds when parent survives with p = True and q = True
def obs_06() -> Nat:
  Logic.bool_to_nat(GS.eval_os_sat(Examples.form_next_p_imp_q(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_parent_alive()))

# 7. Nested `all` + nested `let` + `ite` over `X (stateLocal)` holds while undefined guard is rejected
def obs_07() -> Nat:
  +ok_nested: Bool = GS.eval_os_sat(Examples.form_nested_all_let_ite(), True{}, Nil{},
    Examples.st_parent_alive(), Examples.st_decel_next())
  +bad_guard: Bool = GS.eval_os_def(Examples.form_undef_guard(), Nil{},
    Examples.st_parent_alive(), Examples.st_decel_next())
  Logic.bool_to_nat(Bool.and(ok_nested, Bool.not(bad_guard)))

# [utest->req~behavioral-k-induction~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(), obs_06(), obs_07()]
