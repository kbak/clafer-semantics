import Base
import ./QuantifierPruning.bend as QP
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.undefined_satisfies_neither(sign):
  QP.undefined_satisfies_neither(sign)

def Laws.res_imp_defined_iff(a, b):
  QP.res_imp_defined_iff(a, b)

def Laws.res_and_defined_iff(a, b):
  QP.res_and_defined_iff(a, b)

def Laws.res_or_defined_iff(a, b):
  QP.res_or_defined_iff(a, b)

def Laws.imp_false_short_circuit_of_defined(b, hdef):
  QP.imp_false_short_circuit_of_defined(b, hdef)

def Laws.imp_false_undef_diverges():
  QP.imp_false_undef_diverges()

def Laws.and_false_short_circuit_of_defined(b, hdef):
  QP.and_false_short_circuit_of_defined(b, hdef)

def Laws.and_false_undef_diverges():
  QP.and_false_undef_diverges()

def Laws.or_true_short_circuit_of_defined(b, hdef):
  QP.or_true_short_circuit_of_defined(b, hdef)

def Laws.or_true_undef_diverges():
  QP.or_true_undef_diverges()

def Laws.static_singleton_ne_of_nonempty(a, b, x, y, ha, hb, hxy, hne):
  QP.static_singleton_ne_of_nonempty(a, b, x, y, ha, hb, hxy, hne)

def Laws.optional_both_empty_eq_true(x, y):
  QP.optional_both_empty_eq_true(x, y)

def Laws.all_disj_symm_fold(m, hsym):
  QP.all_disj_symm_fold(m, hsym)

def Laws.all_non_disj_symm_fold(m, hsym):
  QP.all_non_disj_symm_fold(m, hsym)

def Laws.some_disj_symm_fold(m, hsym):
  QP.some_disj_symm_fold(m, hsym)

def Laws.some_non_disj_symm_fold(m, hsym):
  QP.some_non_disj_symm_fold(m, hsym)

def Laws.no_disj_symm_fold(m, hsym):
  QP.no_disj_symm_fold(m, hsym)

def Laws.no_non_disj_symm_fold(m, hsym):
  QP.no_non_disj_symm_fold(m, hsym)

def Laws.count_disj_symm_even(m, hsym):
  QP.count_disj_symm_even(m, hsym)

def Laws.one_lone_disj_fold_diverges():
  ({==}, ({==}, ({==}, {==})))

def Laws.defined_asymm_fold_diverges():
  ({==}, {==})

def Laws.round_mul10_comm(x, y):
  QP.round_mul10_comm(x, y)

def Laws.round_mul10_non_assoc_and_fold_diverges():
  ({==}, ({==}, ({==}, {==})))

def Laws.candidate_dead_branch_sound(b):
  match b:
    case QP.Undefined{}: {==}
    case QP.DefFalse{}: {==}
    case QP.DefTrue{}: {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
