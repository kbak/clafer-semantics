import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./Rewrite.bend as Rewrite
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Direct Bend observation vector compared against canonical Lean 4 oracle
# `tests/bend_behavioral_let_rewrite_comparison.lean` (12 observations).

# 0. Scalar increment transition (5 -> 6): `all` and `let` agree and satisfy
def obs_00() -> Nat:
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_5(), Examples.body_inc(), Examples.int_domain()))
  +l: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_5(), Examples.body_inc()))
  Logic.bool_to_nat(Bool.and(Logic.bool_eq(q, l), l))

# 1. Guarded immediate transition (v > 0 => X (this = v + 1)): `all` and `let` agree and satisfy
def obs_01() -> Nat:
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_5(), Examples.body_guarded_inc(), Examples.int_domain()))
  +l: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_5(), Examples.body_guarded_inc()))
  Logic.bool_to_nat(Bool.and(Logic.bool_eq(q, l), l))

# 2. Eventual transition persistence (5 -> 6 -> 7): keeping `x = v` matches `all` (fails), dropping unsoundly passes
def obs_02() -> Nat:
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_5(), Examples.body_eventual_keep(), Examples.int_domain()))
  +lk: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_5(), Examples.body_eventual_keep()))
  +ld: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_5(), Examples.body_eventual_drop()))
  Logic.bool_to_nat(Bool.and(Logic.bool_eq(q, lk), Bool.and(Bool.not(lk), ld)))

# 3. Absent LHS (no x) under EqRel: `all` and `some => let` satisfy, bare `let` fails
def obs_03() -> Nat:
  +b1: Rewrite.BodyForm<7n> = Rewrite.BRelEqLit{IntLib.of_nat(1n)}
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_empty(), b1, Examples.int_domain()))
  +g: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_some_let(7n, Examples.int_tags(), Examples.mask_empty(), b1))
  +lb: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_empty(), b1))
  Logic.bool_to_nat(Bool.and(q, Bool.and(g, Bool.not(lb))))

# 4. Absent LHS (no x) under EqCoerce: binds v = 0 (matches `let coerce`, fails on v = 1, disagrees with `some => let`)
def obs_04() -> Nat:
  +b0: Rewrite.BodyForm<7n> = Rewrite.BRelEqLit{IntLib.of_nat(0n)}
  +b1: Rewrite.BodyForm<7n> = Rewrite.BRelEqLit{IntLib.of_nat(1n)}
  +q0: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqCoerce{}, 7n,
      Examples.int_tags(), Examples.mask_empty(), b0, Examples.int_domain()))
  +lc0: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_coerce(7n, Examples.int_tags(), Examples.mask_empty(), b0))
  +q1: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqCoerce{}, 7n,
      Examples.int_tags(), Examples.mask_empty(), b1, Examples.int_domain()))
  +g1: Bool = Rewrite.res_satisfies(True{},
    Rewrite.res_imp(Rewrite.DefFalse{},
      Rewrite.eval_let_coerce(7n, Examples.int_tags(), Examples.mask_empty(), b1)))
  Logic.bool_to_nat(Bool.and(q0, Bool.and(lc0, Bool.and(Bool.not(q1), g1))))

# 5. Absent LHS (no x) under EqExtract: `all`, `let extract`, and `some => let extract` are all undefined
def obs_05() -> Nat:
  +qd: Bool = Rewrite.res_defined(
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqExtract{}, 7n,
      Examples.int_tags(), Examples.mask_empty(), Rewrite.BTruth{}, Examples.int_domain()))
  +ld: Bool = Rewrite.res_defined(
    Rewrite.eval_let_extract(7n, Examples.int_tags(), Examples.mask_empty(), Rewrite.BTruth{}))
  +gd: Bool = Rewrite.res_defined(
    Rewrite.eval_some_let_extract(7n, Examples.int_tags(), Examples.mask_empty(), Rewrite.BTruth{}))
  Logic.bool_to_nat(Bool.and(Bool.not(qd), Bool.and(Bool.not(ld), Bool.not(gd))))

# 6. Multi-valued LHS {1, 2} under EqRel: `all` vacuous True, both bare `let` and `some => let` fail
def obs_06() -> Nat:
  +b7: Rewrite.BodyForm<7n> = Rewrite.BRelEqLit{IntLib.of_nat(7n)}
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_12(), b7, Examples.int_domain()))
  +lb: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_12(), b7))
  +g: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_some_let(7n, Examples.int_tags(), Examples.mask_12(), b7))
  Logic.bool_to_nat(Bool.and(q, Bool.and(Bool.not(lb), Bool.not(g))))

# 7. Multi-valued LHS {1, 2} under EqCoerce/EqExtract: coerce binds sum 3 (differs from bare let), extract undefined
def obs_07() -> Nat:
  +b3: Rewrite.BodyForm<7n> = Rewrite.BRelEqLit{IntLib.of_nat(3n)}
  +qc: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqCoerce{}, 7n,
      Examples.int_tags(), Examples.mask_12(), b3, Examples.int_domain()))
  +lc: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_coerce(7n, Examples.int_tags(), Examples.mask_12(), b3))
  +lb: Bool = Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_12(), b3))
  +qed: Bool = Rewrite.res_defined(
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqExtract{}, 7n,
      Examples.int_tags(), Examples.mask_12(), Rewrite.BTruth{}, Examples.int_domain()))
  Logic.bool_to_nat(Bool.and(qc, Bool.and(lc, Bool.and(Bool.not(lb), Bool.not(qed)))))

# 8. Strict Defined gap (10 / v > 0 at x = {5}): `let` satisfies True
def obs_08() -> Nat:
  Logic.bool_to_nat(Rewrite.res_satisfies(True{},
    Rewrite.eval_let_bare(7n, Examples.int_tags(), Examples.mask_5(), Examples.body_div_ten())))

# 9. Strict Defined gap (10 / v > 0 at x = {5}): `all` is undefined (mutation-sensitive observation!)
def obs_09() -> Nat:
  Logic.bool_to_nat(Candidate.check_div_zero_quant())

# 10. Reverse strict Defined gap (extract(v) = extract(v) at x = empty): `all` satisfies, `some => let` undefined
def obs_10() -> Nat:
  +q: Bool = Rewrite.res_satisfies(True{},
    Candidate.eval_quant_list(Candidate.strict_quant_implication(), Rewrite.EqRel{}, 7n,
      Examples.int_tags(), Examples.mask_empty(), Examples.body_extract_self(),
      Examples.int_domain()))
  +gd: Bool = Rewrite.res_defined(
    Rewrite.eval_some_let(7n, Examples.int_tags(), Examples.mask_empty(), Examples.body_extract_self()))
  Logic.bool_to_nat(Bool.and(q, Bool.not(gd)))

# 11. Rewrite precondition gate rejects partial division, absent, multi-valued, and non-integer cases
def obs_11() -> Nat:
  +ok_inc: Bool = Rewrite.can_rewrite_rel_to_let(7n, Examples.int_tags(),
    Examples.int_domain(), Examples.mask_5(), Examples.body_inc())
  +bad_div: Bool = Rewrite.can_rewrite_rel_to_let(7n, Examples.int_tags(),
    Examples.int_domain(), Examples.mask_5(), Examples.body_div_ten())
  +bad_empty: Bool = Rewrite.can_rewrite_rel_to_let(7n, Examples.int_tags(),
    Examples.int_domain(), Examples.mask_empty(), Examples.body_inc())
  +bad_multi: Bool = Rewrite.can_rewrite_rel_to_let(7n, Examples.int_tags(),
    Examples.int_domain(), Examples.mask_12(), Examples.body_inc())
  +bad_nonint: Bool = Rewrite.can_rewrite_rel_to_let(7n, Examples.tags_with_nonint(),
    Examples.int_domain(), Examples.mask_5(), Rewrite.BTruth{})
  Logic.bool_to_nat(Bool.and(ok_inc,
    Bool.and(Bool.not(bad_div),
      Bool.and(Bool.not(bad_empty), Bool.and(Bool.not(bad_multi), Bool.not(bad_nonint))))))

# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-integer-coercion~1]
# [utest->req~behavioral-transition-sugar~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(), obs_05(),
   obs_06(), obs_07(), obs_08(), obs_09(), obs_10(), obs_11()]
