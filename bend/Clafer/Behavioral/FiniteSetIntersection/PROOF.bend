import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ./FiniteSetIntersection.bend as FSI
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.pb_count_eq_true_card(n, dom, a, b, hcov):
  FSI.pb_count_eq_true_card(n, dom, a, b, hcov)

def Laws.pb_count_le_dom_card(n, dom, a, b):
  FSI.pb_count_le_dom_card(n, dom, a, b)

def Laws.pb_no_2sat_eq_zero(n, dom, a, b):
  FSI.pb_no_2sat_eq_zero(n, dom, a, b)

def Laws.pb_some_eq_ge_one(n, dom, a, b):
  FSI.pb_some_eq_ge_one(n, dom, a, b)

def Laws.pb_lone_eq_le_one(n, dom, a, b):
  FSI.pb_lone_eq_le_one(n, dom, a, b)

def Laws.pb_one_eq_one(n, dom, a, b):
  FSI.pb_one_eq_one(n, dom, a, b)

def Laws.partial_inter_card_none_l(n, op, k, ob):
  FSI.partial_inter_card_none_l(n, op, k, ob)

def Laws.partial_inter_card_none_r(n, op, k, oa):
  FSI.partial_inter_card_none_r(n, op, k, oa)

def Laws.partial_inter_card_eq_guarded_pb(n, dom, op, k, a, b, hcov):
  FSI.partial_inter_card_eq_guarded_pb(n, dom, op, k, a, b, hcov)

def Laws.pb_card_le_neg_false(c, k):
  FSI.pb_card_le_neg_false(c, k)

def Laws.disjoint_clique_sum_le_dom_card(n, dom, sets, hsub, hdisj):
  FSI.disjoint_clique_sum_le_dom_card(n, dom, sets, hsub, hdisj)

def Laws.disjoint_clique_exact_cover(n, dom, sets, hsub, hdisj, hsum):
  FSI.disjoint_clique_exact_cover(n, dom, sets, hsub, hdisj, hsum)

def Laws.strict_mono_preserves_card_op(n, tbl, op, i, j, hm):
  FSI.strict_mono_preserves_card_op(n, tbl, op, i, j, hm)

def Laws.strict_anti_flips_card_op(n, tbl, op, i, j, hm):
  FSI.strict_anti_flips_card_op(n, tbl, op, i, j, hm)

def lower_checked_sound(+cov: Bool, +n: Nat, +dom: FinLib.Vec(Bool, n),
    +op: FSI.CardOp, +k: IntLib.Integer,
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +hcov: {FSI.covered_inter(n, dom, a, b) == cov : Bool}) ->
    {Candidate.lower_inter_card_checked(cov, n, dom, op, k, a, b) ==
     FSI.card_op_eval(op, IntLib.of_nat(FSI.true_inter_card(n, a, b)), k) : Bool}:
  match cov:
    case True{}:
      Equal.cong(Nat, Bool, c => FSI.card_op_eval(op, IntLib.of_nat(c), k),
        FSI.pb_count(n, dom, a, b), FSI.true_inter_card(n, a, b),
        FSI.pb_count_eq_true_card(n, dom, a, b, hcov))
    case False{}: {==}

def Laws.candidate_lower_inter_card_sound(n, dom, op, k, oa, ob):
  match oa ob:
    case None{} None{}: {==}
    case None{} Some{_}: {==}
    case Some{_} None{}: {==}
    case Some{a} Some{b}:
      Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v},
        Candidate.lower_inter_card_checked(FSI.covered_inter(n, dom, a, b), n, dom, op, k, a, b),
        FSI.card_op_eval(op, IntLib.of_nat(FSI.true_inter_card(n, a, b)), k),
        lower_checked_sound(FSI.covered_inter(n, dom, a, b), n, dom, op, k, a, b, {==}))

def rewrite_branch_sound(+ok: Bool, +n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +op: FSI.CardOp, +i: FinLib.At(n), +j: FinLib.At(n),
    +hok: {FSI.is_strict_mono_vec(n, tbl) == ok : Bool}) ->
    {Candidate.rewrite_compare_branch(ok, n, tbl, op, i, j) ==
     FSI.card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
       FinLib.get(IntLib.Integer, n, tbl, j)) : Bool}:
  match ok:
    case True{}:
      Equal.sym(Bool,
        FSI.card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
          FinLib.get(IntLib.Integer, n, tbl, j)),
        FSI.card_op_eval(op, IntLib.of_nat(FinLib.fin_to_nat(n, i)),
          IntLib.of_nat(FinLib.fin_to_nat(n, j))),
        FSI.strict_mono_preserves_card_op(n, tbl, op, i, j, hok))
    case False{}: {==}

def Laws.candidate_mono_rewrite_sound(n, tbl, op, i, j):
  rewrite_branch_sound(Candidate.is_safe_increasing_table(n, tbl), n, tbl, op, i, j, {==})

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
