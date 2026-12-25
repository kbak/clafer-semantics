import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ./QuantifierPruning.bend as QP
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/QuantifierPruning semantic laws (#445).

# [proof->req~behavioral-reference-atoms~1]
law undefined_satisfies_neither:
  for +sign: Bool
  {QP.res_satisfies(sign, QP.Undefined{}) == False{} : Bool}

# [proof->req~behavioral-reference-atoms~1]
law res_imp_defined_iff:
  for +a: QP.EvalRes
  for +b: QP.EvalRes
  {QP.res_defined(QP.res_imp(a, b)) ==
   Bool.and(QP.res_defined(a), QP.res_defined(b)) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law res_and_defined_iff:
  for +a: QP.EvalRes
  for +b: QP.EvalRes
  {QP.res_defined(QP.res_and(a, b)) ==
   Bool.and(QP.res_defined(a), QP.res_defined(b)) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law res_or_defined_iff:
  for +a: QP.EvalRes
  for +b: QP.EvalRes
  {QP.res_defined(QP.res_or(a, b)) ==
   Bool.and(QP.res_defined(a), QP.res_defined(b)) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law imp_false_short_circuit_of_defined:
  for +b: QP.EvalRes
  for hdef: {QP.res_defined(b) == True{} : Bool}
  {QP.res_imp(QP.DefFalse{}, b) == QP.DefTrue{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law imp_false_undef_diverges:
  {QP.res_imp(QP.DefFalse{}, QP.Undefined{}) == QP.Undefined{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law and_false_short_circuit_of_defined:
  for +b: QP.EvalRes
  for hdef: {QP.res_defined(b) == True{} : Bool}
  {QP.res_and(QP.DefFalse{}, b) == QP.DefFalse{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law and_false_undef_diverges:
  {QP.res_and(QP.DefFalse{}, QP.Undefined{}) == QP.Undefined{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law or_true_short_circuit_of_defined:
  for +b: QP.EvalRes
  for hdef: {QP.res_defined(b) == True{} : Bool}
  {QP.res_or(QP.DefTrue{}, b) == QP.DefTrue{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law or_true_undef_diverges:
  {QP.res_or(QP.DefTrue{}, QP.Undefined{}) == QP.Undefined{} : QP.EvalRes}

# [proof->req~behavioral-reference-atoms~1]
law static_singleton_ne_of_nonempty:
  for +a: QP.OptSing
  for +b: QP.OptSing
  for +x: Nat
  for +y: Nat
  for ha: {QP.opt_within(a, x) == True{} : Bool}
  for hb: {QP.opt_within(b, y) == True{} : Bool}
  for hxy: {NatLib.nat_eq(x, y) == False{} : Bool}
  for hne: {Bool.or(QP.opt_nonempty(a), QP.opt_nonempty(b)) == True{} : Bool}
  {QP.opt_eq(a, b) == False{} : Bool}

# [proof->req~behavioral-reference-atoms~1]
law optional_both_empty_eq_true:
  for +x: Nat
  for +y: Nat
  Logic.And({QP.opt_within(QP.SEmpty{}, x) == True{} : Bool},
    Logic.And({QP.opt_within(QP.SEmpty{}, y) == True{} : Bool},
      {QP.opt_eq(QP.SEmpty{}, QP.SEmpty{}) == True{} : Bool}))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
law all_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.all_disj_full(m) == QP.all_disj_fold(m) : QP.EvalRes}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
law all_non_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.all_non_disj_full(m) == QP.all_non_disj_fold(m) : QP.EvalRes}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
law some_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.some_disj_full(m) == QP.some_disj_fold(m) : QP.EvalRes}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-reference-atoms~1]
law some_non_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.some_non_disj_full(m) == QP.some_non_disj_fold(m) : QP.EvalRes}

# [proof->req~behavioral-formula-denotation~1]
law no_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.no_disj_full(m) == QP.no_disj_fold(m) : QP.EvalRes}

# [proof->req~behavioral-formula-denotation~1]
law no_non_disj_symm_fold:
  for +m: QP.EvalMatrix
  for +hsym: {QP.eval_matrix_symm(m) == True{} : Bool}
  {QP.no_non_disj_full(m) == QP.no_non_disj_fold(m) : QP.EvalRes}

# Universal even-count theorem showing `one disj` is always impossible for symmetric matrices.
# [proof->req~behavioral-formula-denotation~1]
law count_disj_symm_even:
  for +m: QP.BoolMatrix
  for +hsym: {QP.bool_matrix_symm(m) == True{} : Bool}
  {QP.count_disj_full(m) ==
   Nat.add(QP.count_disj_fold(m), QP.count_disj_fold(m)) : Nat}

# Boundary 1: `one` and `lone` fail under symmetric-pair folding on `{1, 2}`.
# [proof->req~behavioral-formula-denotation~1]
law one_lone_disj_fold_diverges:
  Logic.And({QP.one_disj_full(Examples.mat_sum_eq_3_12()) == False{} : Bool},
    Logic.And({QP.one_disj_fold(Examples.mat_sum_eq_3_12()) == True{} : Bool},
      Logic.And({QP.lone_disj_full(Examples.mat_sum_eq_3_12()) == False{} : Bool},
        {QP.lone_disj_fold(Examples.mat_sum_eq_3_12()) == True{} : Bool})))

# Boundary 2: truth-symmetric yet definedness-asymmetric body fails under folding on `{1, 0}`.
# [proof->req~behavioral-reference-atoms~1]
law defined_asymm_fold_diverges:
  Logic.And({QP.all_disj_fold(Examples.mat_asymm_def_10()) == QP.DefTrue{} : QP.EvalRes},
    {QP.all_disj_full(Examples.mat_asymm_def_10()) == QP.Undefined{} : QP.EvalRes})

# Boundary 3a: `round_mul10` is commutative.
# [proof->req~behavioral-formula-denotation~1]
law round_mul10_comm:
  for +x: Nat
  for +y: Nat
  {QP.round_mul10(x, y) == QP.round_mul10(y, x) : Nat}

# Boundary 3b: non-associative decimal rounding product breaks swap symmetry & folding on `{4, 7}`.
# [proof->req~behavioral-formula-denotation~1]
law round_mul10_non_assoc_and_fold_diverges:
  Logic.And({QP.round_mul10(QP.round_mul10(4n, 6n), 7n) == 1n : Nat},
    Logic.And({QP.round_mul10(QP.round_mul10(7n, 6n), 4n) == 2n : Nat},
      Logic.And({QP.all_disj_fold(Examples.mat_round_mul10_47()) == QP.DefTrue{} : QP.EvalRes},
        {QP.all_disj_full(Examples.mat_round_mul10_47()) == QP.DefFalse{} : QP.EvalRes})))

# Mutation-sensitive universal strict-definedness law: dropping the `b_defined` check
# in `Candidate.short_circuit_imp_false` fails here (on `b = Undefined{}`).
# [proof->req~behavioral-reference-atoms~1]
law candidate_dead_branch_sound:
  for +b: QP.EvalRes
  {Candidate.short_circuit_imp_false(b) == QP.res_imp(QP.DefFalse{}, b) : QP.EvalRes}

# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-formula-denotation~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n] : List<&2, Nat>}
