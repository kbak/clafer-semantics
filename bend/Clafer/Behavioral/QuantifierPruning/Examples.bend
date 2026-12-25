import Base
import ../../../Common/Nat.bend as NatLib
import ./QuantifierPruning.bend as QP

# Concrete witnesses matching Clafer/Behavioral/QuantifierPruningExamples.lean (#445).

# 1. Elementary predicates evaluated on Nat pairs
def pred_sum_gt_2(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.bool_to_res(NatLib.is_lt(2n, Nat.add(u, v)))

def pred_sum_eq_5(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.bool_to_res(NatLib.nat_eq(Nat.add(u, v), 5n))

def pred_sum_eq_10(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.bool_to_res(NatLib.nat_eq(Nat.add(u, v), 10n))

def pred_sum_eq_3_bool(+u: Nat, +v: Nat) -> Bool:
  NatLib.nat_eq(Nat.add(u, v), 3n)

def div_ten_res(+u: Nat) -> QP.EvalRes:
  match u:
    case 0n: QP.Undefined{}
    case 1n+p: QP.bool_to_res(NatLib.nat_eq(Nat.div(10n, 1n+p), 10n))

def pred_asymm_def(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.res_or(div_ten_res(u), QP.DefTrue{})

def pred_round_mul10_eq_1(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.bool_to_res(NatLib.nat_eq(QP.round_mul10(QP.round_mul10(u, 6n), v), 1n))

def div_diff_of_eq(+is_eq: Bool) -> QP.EvalRes:
  match is_eq:
    case True{}: QP.Undefined{}
    case False{}: QP.DefTrue{}

def pred_div_diff(+u: Nat, +v: Nat) -> QP.EvalRes:
  div_diff_of_eq(NatLib.nat_eq(u, v))

def pred_neq_imp_div_diff(+u: Nat, +v: Nat) -> QP.EvalRes:
  QP.res_imp(QP.bool_to_res(Bool.not(NatLib.nat_eq(u, v))), pred_div_diff(u, v))

# 2. Materialized Data-first matrices over {1, 2, 3}, {1, 2}, {1, 0}, {4, 7}

# 3x3 matrix of `u + v > 2` on [1, 2, 3]
def mat_sum_gt_2_123() -> QP.EvalMatrix:
  QP.EMCons{
    pred_sum_gt_2(1n, 1n),
    [pred_sum_gt_2(1n, 2n), pred_sum_gt_2(1n, 3n)],
    [pred_sum_gt_2(2n, 1n), pred_sum_gt_2(3n, 1n)],
    QP.EMCons{
      pred_sum_gt_2(2n, 2n),
      [pred_sum_gt_2(2n, 3n)],
      [pred_sum_gt_2(3n, 2n)],
      QP.EMCons{pred_sum_gt_2(3n, 3n), [], [], QP.EMNil{}}}}

# 3x3 matrix of `u + v = 5` on [1, 2, 3]
def mat_sum_eq_5_123() -> QP.EvalMatrix:
  QP.EMCons{
    pred_sum_eq_5(1n, 1n),
    [pred_sum_eq_5(1n, 2n), pred_sum_eq_5(1n, 3n)],
    [pred_sum_eq_5(2n, 1n), pred_sum_eq_5(3n, 1n)],
    QP.EMCons{
      pred_sum_eq_5(2n, 2n),
      [pred_sum_eq_5(2n, 3n)],
      [pred_sum_eq_5(3n, 2n)],
      QP.EMCons{pred_sum_eq_5(3n, 3n), [], [], QP.EMNil{}}}}

# 3x3 matrix of `u + v = 10` on [1, 2, 3]
def mat_sum_eq_10_123() -> QP.EvalMatrix:
  QP.EMCons{
    pred_sum_eq_10(1n, 1n),
    [pred_sum_eq_10(1n, 2n), pred_sum_eq_10(1n, 3n)],
    [pred_sum_eq_10(2n, 1n), pred_sum_eq_10(3n, 1n)],
    QP.EMCons{
      pred_sum_eq_10(2n, 2n),
      [pred_sum_eq_10(2n, 3n)],
      [pred_sum_eq_10(3n, 2n)],
      QP.EMCons{pred_sum_eq_10(3n, 3n), [], [], QP.EMNil{}}}}

# 2x2 Boolean matrix of `u + v = 3` on [1, 2]
def mat_sum_eq_3_12() -> QP.BoolMatrix:
  QP.BMCons{
    pred_sum_eq_3_bool(1n, 1n),
    [pred_sum_eq_3_bool(1n, 2n)],
    [pred_sum_eq_3_bool(2n, 1n)],
    QP.BMCons{pred_sum_eq_3_bool(2n, 2n), [], [], QP.BMNil{}}}

# 2x2 matrix of `(10 / u = 10) || True` on [1, 0] (truth-symmetric, definedness-asymmetric)
def mat_asymm_def_10() -> QP.EvalMatrix:
  QP.EMCons{
    pred_asymm_def(1n, 1n),
    [pred_asymm_def(1n, 0n)],
    [pred_asymm_def(0n, 1n)],
    QP.EMCons{pred_asymm_def(0n, 0n), [], [], QP.EMNil{}}}

# 2x2 matrix of `round_mul10(round_mul10(u, 6), v) = 1` on [4, 7]
def mat_round_mul10_47() -> QP.EvalMatrix:
  QP.EMCons{
    pred_round_mul10_eq_1(4n, 4n),
    [pred_round_mul10_eq_1(4n, 7n)],
    [pred_round_mul10_eq_1(7n, 4n)],
    QP.EMCons{pred_round_mul10_eq_1(7n, 7n), [], [], QP.EMNil{}}}

# 2x2 matrices of `10 / (u - v) = 10 / (u - v)` (direct vs. guarded) on [1, 2]
def mat_div_diff_12() -> QP.EvalMatrix:
  QP.EMCons{
    pred_div_diff(1n, 1n),
    [pred_div_diff(1n, 2n)],
    [pred_div_diff(2n, 1n)],
    QP.EMCons{pred_div_diff(2n, 2n), [], [], QP.EMNil{}}}

def mat_neq_imp_div_diff_12() -> QP.EvalMatrix:
  QP.EMCons{
    pred_neq_imp_div_diff(1n, 1n),
    [pred_neq_imp_div_diff(1n, 2n)],
    [pred_neq_imp_div_diff(2n, 1n)],
    QP.EMCons{pred_neq_imp_div_diff(2n, 2n), [], [], QP.EMNil{}}}
