import Base
import ../../../Common/Logic.bend as Logic
import ./GuardedSafety.bend as GS
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Direct Bend observation vector compared 1-to-1 against canonical Lean 4 oracle
# `tests/bend_behavioral_guarded_safety_comparison.lean` (11 identical 2-state checks).

# 0. ADS deceleration holds on valid braking step (15 -> 14 under mrmActive && braking)
def obs_00() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
    Examples.st_15(), Examples.st_14()))

# 1. ADS deceleration fails on violating accelerating step (15 -> 20 under mrmActive)
def obs_01() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{},
    Examples.st_15(), Examples.st_20()))

# 2. Strict extraction rejects ADS deceleration when speed is absent at t (even with mrm = false)
def obs_02() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_def(GS.ads_decel_assertion(), Nil{},
    Examples.st_absent_quiet(), Examples.st_14()))

# 3. Strict extraction rejects ADS deceleration when speed = 15 at t and absent at t + 1 (parent alive)
def obs_03() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_def(GS.ads_decel_assertion(), Nil{},
    Examples.st_15(), Examples.st_absent_quiet()))

# 4. Signed T2 cancellation of `!(X p)` on parent death (mutation-sensitive observation!)
def obs_04() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_neg_next_p(), True{}, Nil{},
    Examples.st_15(), Examples.st_parent_dead()))

# 5. Signed T2 cancellation of `X undef => X undef` on parent death (strictly Defined + True)
def obs_05() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_next_undef_imp(), True{}, Nil{},
    Examples.st_15(), Examples.st_parent_dead()))

# 6. Strict Defined rejects `X undef => X undef` when parent survives
def obs_06() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_def(Examples.form_next_undef_imp(), Nil{},
    Examples.st_15(), Examples.st_15()))

# 7. `X p => X q` fails when parent survives with p = True and q = False
def obs_07() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_next_p_imp_q(), True{}, Nil{},
    Examples.st_15(), Examples.st_parent_alive_p_only()))

# 8. `X p => X q` holds when parent survives with p = True and q = True
def obs_08() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_next_p_imp_q(), True{}, Nil{},
    Examples.st_15(), Examples.st_15()))

# 9. Nested 2-element `all {15, 8}` + nested `let` + `ite` holds on 15 -> 9 (both branches)
def obs_09() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_nested_all_let_ite(), True{}, Nil{},
    Examples.st_15(), Examples.st_9()))

# 10. Nested 2-element `all {15, 8}` + nested `let` + `ite` fails on 15 -> 12 (x = 8 fails)
def obs_10() -> Nat:
  Logic.bool_to_nat(Candidate.eval_os_sat(Examples.form_nested_all_let_ite(), True{}, Nil{},
    Examples.st_15(), Examples.st_12()))

# [utest->req~behavioral-k-induction~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(), obs_06(), obs_07(), obs_08(), obs_09(), obs_10()]
