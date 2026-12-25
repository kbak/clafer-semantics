import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ./QuantifierPruning.bend as QP
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Direct Bend observation vector compared against canonical Lean 4 oracle
# `tests/bend_behavioral_quantifier_pruning_comparison.lean` (12 observations).

# 0. Dead-branch `implies` with defined body (`DefFalse{} => DefTrue{}`): agrees with truth in both signs
def obs_00() -> Nat:
  +r: QP.EvalRes = Candidate.short_circuit_imp_false(QP.DefTrue{})
  +pos_ok: Bool = Bool.and(QP.res_satisfies(True{}, r), QP.res_satisfies(True{}, QP.DefTrue{}))
  +neg_ok: Bool = Bool.and(Bool.not(QP.res_satisfies(False{}, r)), Bool.not(QP.res_satisfies(False{}, QP.DefTrue{})))
  Logic.bool_to_nat(Bool.and(pos_ok, neg_ok))

# 1. Dead-branch `implies` with undefined body (`DefFalse{} => Undefined{}`): MUTATION-SENSITIVE (0 original, 1 mutant!)
def obs_01() -> Nat:
  Logic.bool_to_nat(Candidate.check_dead_implies_undef())

# 2. Dead-branch `and` (`DefFalse{} && b`): defined agrees with !truth (satisfies false), undefined fails false
def obs_02() -> Nat:
  +r_def: QP.EvalRes = QP.res_and(QP.DefFalse{}, QP.DefTrue{})
  +r_undef: QP.EvalRes = QP.res_and(QP.DefFalse{}, QP.Undefined{})
  +ok_def: Bool = Bool.and(Bool.not(QP.res_satisfies(True{}, r_def)), QP.res_satisfies(False{}, r_def))
  +ok_undef: Bool = Bool.and(Bool.not(QP.res_satisfies(True{}, r_undef)), Bool.not(QP.res_satisfies(False{}, r_undef)))
  Logic.bool_to_nat(Bool.and(ok_def, ok_undef))

# 3. Dead-branch `or` (`DefTrue{} || b`): defined agrees with truth (satisfies true), undefined fails true
def obs_03() -> Nat:
  +r_def: QP.EvalRes = QP.res_or(QP.DefTrue{}, QP.DefTrue{})
  +r_undef: QP.EvalRes = QP.res_or(QP.DefTrue{}, QP.Undefined{})
  +ok_def: Bool = Bool.and(QP.res_satisfies(True{}, r_def), Bool.not(QP.res_satisfies(False{}, r_def)))
  +ok_undef: Bool = Bool.and(Bool.not(QP.res_satisfies(True{}, r_undef)), Bool.not(QP.res_satisfies(False{}, r_undef)))
  Logic.bool_to_nat(Bool.and(ok_def, ok_undef))

# 4. Static singleton inequality with at least one non-empty (`{1} = {2}` and `{1} = empty` are False, guarded !truth holds)
def obs_04() -> Nat:
  +eq_12: Bool = QP.opt_eq(QP.SSome{1n}, QP.SSome{2n})
  +eq_1e: Bool = QP.opt_eq(QP.SSome{1n}, QP.SEmpty{})
  +imp_12: Bool = QP.res_satisfies(True{}, QP.res_imp(QP.bool_to_res(eq_12), QP.DefFalse{}))
  +imp_1e: Bool = QP.res_satisfies(True{}, QP.res_imp(QP.bool_to_res(eq_1e), QP.DefFalse{}))
  Logic.bool_to_nat(Bool.and(Bool.not(eq_12), Bool.and(Bool.not(eq_1e), Bool.and(imp_12, imp_1e))))

# 5. Optional empty singleton boundary (`empty = empty` is True despite distinct static targets `1 != 2`, guarded !truth fails)
def obs_05() -> Nat:
  +eq_ee: Bool = QP.opt_eq(QP.SEmpty{}, QP.SEmpty{})
  +imp_ee: Bool = QP.res_satisfies(True{}, QP.res_imp(QP.bool_to_res(eq_ee), QP.DefFalse{}))
  Logic.bool_to_nat(Bool.and(eq_ee, Bool.not(imp_ee)))

# 6. 3-element `{1, 2, 3}` symmetric-pair folding for `all` (`disj` holds, non-`disj` fails on `(1, 1)`), full == fold
def obs_06() -> Nat:
  +d_full: Bool = QP.res_satisfies(True{}, QP.all_disj_full(Examples.mat_sum_gt_2_123()))
  +d_fold: Bool = QP.res_satisfies(True{}, QP.all_disj_fold(Examples.mat_sum_gt_2_123()))
  +n_full: Bool = QP.res_satisfies(True{}, QP.all_non_disj_full(Examples.mat_sum_gt_2_123()))
  +n_fold: Bool = QP.res_satisfies(True{}, QP.all_non_disj_fold(Examples.mat_sum_gt_2_123()))
  Logic.bool_to_nat(Bool.and(d_full, Bool.and(d_fold, Bool.and(Bool.not(n_full), Bool.not(n_fold)))))

# 7. 3-element `{1, 2, 3}` symmetric-pair folding for `some` (`u + v = 5`, holds) and `no` (`u + v = 10`, holds)
def obs_07() -> Nat:
  +s_full: Bool = QP.res_satisfies(True{}, QP.some_disj_full(Examples.mat_sum_eq_5_123()))
  +s_fold: Bool = QP.res_satisfies(True{}, QP.some_disj_fold(Examples.mat_sum_eq_5_123()))
  +no_full: Bool = QP.res_satisfies(True{}, QP.no_disj_full(Examples.mat_sum_eq_10_123()))
  +no_fold: Bool = QP.res_satisfies(True{}, QP.no_disj_fold(Examples.mat_sum_eq_10_123()))
  Logic.bool_to_nat(Bool.and(s_full, Bool.and(s_fold, Bool.and(no_full, no_fold))))

# 8. Boundary 1: `one` and `lone` on `{1, 2}` with symmetric `u + v = 3`: full fails (2 pairs), folded succeeds (1 pair)
def obs_08() -> Nat:
  +o_full: Bool = QP.one_disj_full(Examples.mat_sum_eq_3_12())
  +o_fold: Bool = QP.one_disj_fold(Examples.mat_sum_eq_3_12())
  +l_full: Bool = QP.lone_disj_full(Examples.mat_sum_eq_3_12())
  +l_fold: Bool = QP.lone_disj_fold(Examples.mat_sum_eq_3_12())
  Logic.bool_to_nat(Bool.and(Bool.not(o_full), Bool.and(o_fold, Bool.and(Bool.not(l_full), l_fold))))

# 9. Boundary 2: truth-symmetric, definedness-asymmetric `(10 / u = 10) || True` on `{1, 0}`: fold passes, full undefined
def obs_09() -> Nat:
  +f_fold: Bool = QP.res_satisfies(True{}, QP.all_disj_fold(Examples.mat_asymm_def_10()))
  +f_full_pos: Bool = QP.res_satisfies(True{}, QP.all_disj_full(Examples.mat_asymm_def_10()))
  +f_full_neg: Bool = QP.res_satisfies(False{}, QP.all_disj_full(Examples.mat_asymm_def_10()))
  Logic.bool_to_nat(Bool.and(f_fold, Bool.and(Bool.not(f_full_pos), Bool.not(f_full_neg))))

# 10. Boundary 3: non-associative decimal rounding product `(4 * 6) * 7 = 1` vs `(7 * 6) * 4 = 2` on `{4, 7}`
def obs_10() -> Nat:
  +v1: Bool = NatLib.nat_eq(QP.round_mul10(QP.round_mul10(4n, 6n), 7n), 1n)
  +v2: Bool = NatLib.nat_eq(QP.round_mul10(QP.round_mul10(7n, 6n), 4n), 2n)
  +f_fold: Bool = QP.res_satisfies(True{}, QP.all_disj_fold(Examples.mat_round_mul10_47()))
  +f_full: Bool = QP.res_satisfies(True{}, QP.all_disj_full(Examples.mat_round_mul10_47()))
  Logic.bool_to_nat(Bool.and(v1, Bool.and(v2, Bool.and(f_fold, Bool.not(f_full)))))

# 11. Diagonal boundary: domain-restricted `disj` and folded `i < j` hold on `10 / (u - v)`, guarded `u != v => body` undefined
def obs_11() -> Nat:
  +d_full: Bool = QP.res_satisfies(True{}, QP.all_disj_full(Examples.mat_div_diff_12()))
  +d_fold: Bool = QP.res_satisfies(True{}, QP.all_disj_fold(Examples.mat_div_diff_12()))
  +g_pos: Bool = QP.res_satisfies(True{}, QP.all_non_disj_full(Examples.mat_neq_imp_div_diff_12()))
  +g_neg: Bool = QP.res_satisfies(False{}, QP.all_non_disj_full(Examples.mat_neq_imp_div_diff_12()))
  Logic.bool_to_nat(Bool.and(d_full, Bool.and(d_fold, Bool.and(Bool.not(g_pos), Bool.not(g_neg)))))

# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-formula-denotation~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(),
   obs_06(), obs_07(), obs_08(), obs_09(), obs_10(), obs_11()]
