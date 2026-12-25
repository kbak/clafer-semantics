import Base
import ./QuantifierPruning.bend as QP

# Pure executable candidate module (zero proofs) for the #445 quantifier-pruning gate.
# Single-site mutation toggle: when True{}, dead-branch short-circuiting of
# `DefFalse{} => b` checks `QP.res_defined(b)` before returning `DefTrue{}`
# (preserving strict D3 semantics). When mutated to False{}, it drops the
# `b_defined` check and unconditionally returns `DefTrue{}`, unsoundly flipping
# `(1 = 2) => (10 / 0 > 0)` from Undefined{} (False{}) to DefTrue{} (True{}).
# [impl->req~behavioral-reference-atoms~1]
def guard_dead_branch_defined() -> Bool:
  True{}

# Candidate dead-branch short-circuiting for `DefFalse{} => b`.
def short_circuit_checked(+def_b: Bool) -> QP.EvalRes:
  match def_b:
    case True{}: QP.DefTrue{}
    case False{}: QP.Undefined{}

def short_circuit_imp_false_with(+strict: Bool, +b: QP.EvalRes) -> QP.EvalRes:
  match strict:
    case True{}: short_circuit_checked(QP.res_defined(b))
    case False{}: QP.DefTrue{}

# [impl->req~behavioral-reference-atoms~1]
def short_circuit_imp_false(+b: QP.EvalRes) -> QP.EvalRes:
  short_circuit_imp_false_with(guard_dead_branch_defined(), b)

# Evaluates `(1 = 2) => (10 / 0 > 0)` through the candidate short-circuiting
# optimizer: False{} under strict D3, flips to True{} under the mutant.
# [impl->req~behavioral-reference-atoms~1]
def check_dead_implies_undef() -> Bool:
  QP.res_satisfies(True{}, short_circuit_imp_false(QP.Undefined{}))
