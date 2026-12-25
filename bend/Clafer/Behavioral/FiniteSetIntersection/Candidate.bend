import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ./FiniteSetIntersection.bend as FSI
import ./Examples.bend as Ex

# Pure executable candidate pass (zero proofs) for the #447 monotonic lookup
# comparison rewrite and guarded PB lowering gate.
#
# Single-site mutation target: replacing `FSI.is_strict_mono_vec(n, tbl)` with
# `FSI.is_weak_mono_vec(n, tbl)` in `is_safe_increasing_table` accepts non-strict
# monotonic plateau tables such as `[5, 5, 10]`, unsoundly rewriting
# `f(0) < f(1)` to `0 < 1` (`True{}` instead of `False{}`), which flips
# observation 11 from `0n` to `1n` and breaks the universal BendTT law
# `Laws.candidate_mono_rewrite_sound`.

# [impl->req~behavioral-reference-atoms~1]
def is_safe_increasing_table(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:
  FSI.is_strict_mono_vec(n, tbl)

def rewrite_compare_branch(+ok: Bool, +n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +op: FSI.CardOp, +i: FinLib.At(n), +j: FinLib.At(n)) -> Bool:
  match ok:
    case True{}:
      FSI.card_op_eval(op,
        IntLib.of_nat(FinLib.fin_to_nat(n, i)),
        IntLib.of_nat(FinLib.fin_to_nat(n, j)))
    case False{}:
      FSI.card_op_eval(op,
        FinLib.get(IntLib.Integer, n, tbl, i),
        FinLib.get(IntLib.Integer, n, tbl, j))

# Candidate `recordMonotonicSearchCompare` rewrite pass.
# [impl->req~behavioral-reference-atoms~1]
def rewrite_compare_increasing(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +op: FSI.CardOp, +i: FinLib.At(n), +j: FinLib.At(n)) -> Bool:
  rewrite_compare_branch(is_safe_increasing_table(n, tbl), n, tbl, op, i, j)

# Candidate guarded PB lowering: checks both operand definedness and domain
# coverage before using `pb_count`, falling back to true cardinality otherwise.
# [impl->req~behavioral-reference-atoms~1]
def lower_inter_card_checked(+cov: Bool, +n: Nat, +dom: FinLib.Vec(Bool, n),
    +op: FSI.CardOp, +k: IntLib.Integer,
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match cov:
    case True{}: FSI.card_op_eval(op, IntLib.of_nat(FSI.pb_count(n, dom, a, b)), k)
    case False{}: FSI.card_op_eval(op, IntLib.of_nat(FSI.true_inter_card(n, a, b)), k)

def lower_inter_card(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +op: FSI.CardOp, +k: IntLib.Integer,
    +oa: Maybe<&2, FinLib.Vec(Bool, n)>, +ob: Maybe<&2, FinLib.Vec(Bool, n)>) ->
    Maybe<&2, Bool>:
  match oa ob:
    case Some{a} Some{b}:
      Some{lower_inter_card_checked(FSI.covered_inter(n, dom, a, b), n, dom, op, k, a, b)}
    case _ _: None{}

# Mutation-sensitive plateau observation: `f(0) < f(1)` on `[5, 5, 10]`.
# Original evaluates `False{}` (0n); weak-monotonicity mutant unsoundly rewrites
# to `0 < 1 = True{}` (1n).
def check_plateau_lt_0_1() -> Bool:
  rewrite_compare_increasing(3n, Ex.plateau_table(), FSI.OpLt{}, Ex.f3_0(), Ex.f3_1())
