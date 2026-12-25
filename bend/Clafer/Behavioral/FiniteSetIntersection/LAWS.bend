import Base
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ./FiniteSetIntersection.bend as FSI
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/FiniteSetIntersection semantic laws (#447).

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
law pb_count_eq_true_card:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  for +hcov: {FSI.covered_inter(n, dom, a, b) == True{} : Bool}
  {FSI.pb_count(n, dom, a, b) == FSI.true_inter_card(n, a, b) : Nat}

# [proof->req~behavioral-reference-atoms~1]
law pb_count_le_dom_card:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  NatLib.Le(FSI.pb_count(n, dom, a, b), FinLib.count_true(n, dom))

# [proof->req~behavioral-reference-atoms~1]
law pb_no_2sat_eq_zero:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  {FSI.pb_no_2sat(n, dom, a, b) == NatLib.nat_eq(FSI.pb_count(n, dom, a, b), 0n) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law pb_some_eq_ge_one:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  {FSI.pb_some(n, dom, a, b) == NatLib.is_le(1n, FSI.pb_count(n, dom, a, b)) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law pb_lone_eq_le_one:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  {FSI.pb_lone_pairwise(n, dom, a, b) == NatLib.is_le(FSI.pb_count(n, dom, a, b), 1n) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law pb_one_eq_one:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  {FSI.pb_one(n, dom, a, b) == NatLib.nat_eq(FSI.pb_count(n, dom, a, b), 1n) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law partial_inter_card_none_l:
  for +n: Nat
  for +op: FSI.CardOp
  for +k: IntLib.Integer
  for +ob: Maybe<&2, FinLib.Vec(Bool, n)>
  {FSI.partial_inter_card(n, op, k, None{}, ob) == None{} : Maybe<&2, Bool>}

# [proof->req~behavioral-reference-atoms~1]
law partial_inter_card_none_r:
  for +n: Nat
  for +op: FSI.CardOp
  for +k: IntLib.Integer
  for +oa: Maybe<&2, FinLib.Vec(Bool, n)>
  {FSI.partial_inter_card(n, op, k, oa, None{}) == None{} : Maybe<&2, Bool>}

# [proof->req~behavioral-reference-atoms~1]
law partial_inter_card_eq_guarded_pb:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +op: FSI.CardOp
  for +k: IntLib.Integer
  for +a: FinLib.Vec(Bool, n)
  for +b: FinLib.Vec(Bool, n)
  for +hcov: {FSI.covered_inter(n, dom, a, b) == True{} : Bool}
  {FSI.partial_inter_card(n, op, k, Some{a}, Some{b}) ==
   FSI.guarded_pb_inter_card(n, dom, op, k, Some{a}, Some{b}) : Maybe<&2, Bool>}

# [proof->req~behavioral-reference-atoms~1]
law pb_card_le_neg_false:
  for +c: Nat
  for +k: Nat
  {FSI.card_op_eval(FSI.OpLe{}, IntLib.of_nat(c), IntLib.neg_succ(k)) == False{} : Bool}

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
law disjoint_clique_sum_le_dom_card:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +sets: List<&2, FinLib.Vec(Bool, n)>
  for +hsub: {FSI.all_subsets_in_dom(n, dom, sets) == True{} : Bool}
  for +hdisj: {FSI.pairwise_disjoint(n, sets) == True{} : Bool}
  NatLib.Le(FSI.sum_cards(n, sets), FinLib.count_true(n, dom))

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
law disjoint_clique_exact_cover:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +sets: List<&2, FinLib.Vec(Bool, n)>
  for +hsub: {FSI.all_subsets_in_dom(n, dom, sets) == True{} : Bool}
  for +hdisj: {FSI.pairwise_disjoint(n, sets) == True{} : Bool}
  for +hsum: {FSI.sum_cards(n, sets) == FinLib.count_true(n, dom) : Nat}
  {FSI.union_all(n, sets) == dom : FinLib.Vec(Bool, n)}

# [proof->req~behavioral-reference-atoms~1]
law strict_mono_preserves_card_op:
  for +n: Nat
  for +tbl: FinLib.Vec(IntLib.Integer, n)
  for +op: FSI.CardOp
  for +i: FinLib.At(n)
  for +j: FinLib.At(n)
  for +hm: {FSI.is_strict_mono_vec(n, tbl) == True{} : Bool}
  {FSI.card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
     FinLib.get(IntLib.Integer, n, tbl, j)) ==
   FSI.card_op_eval(op, IntLib.of_nat(FinLib.fin_to_nat(n, i)),
     IntLib.of_nat(FinLib.fin_to_nat(n, j))) : Bool}

# [proof->req~behavioral-reference-atoms~1]
law strict_anti_flips_card_op:
  for +n: Nat
  for +tbl: FinLib.Vec(IntLib.Integer, n)
  for +op: FSI.CardOp
  for +i: FinLib.At(n)
  for +j: FinLib.At(n)
  for +hm: {FSI.is_strict_anti_vec(n, tbl) == True{} : Bool}
  {FSI.card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
     FinLib.get(IntLib.Integer, n, tbl, j)) ==
   FSI.card_op_eval(FSI.flip_op(op), IntLib.of_nat(FinLib.fin_to_nat(n, i)),
     IntLib.of_nat(FinLib.fin_to_nat(n, j))) : Bool}

# Universal candidate PB-lowering soundness (strict D3 + coverage guard).
# [proof->req~behavioral-reference-atoms~1]
law candidate_lower_inter_card_sound:
  for +n: Nat
  for +dom: FinLib.Vec(Bool, n)
  for +op: FSI.CardOp
  for +k: IntLib.Integer
  for +oa: Maybe<&2, FinLib.Vec(Bool, n)>
  for +ob: Maybe<&2, FinLib.Vec(Bool, n)>
  {Candidate.lower_inter_card(n, dom, op, k, oa, ob) ==
   FSI.partial_inter_card(n, op, k, oa, ob) : Maybe<&2, Bool>}

# Mutation-sensitive universal law: candidate monotonic comparison rewrite
# must agree with direct table lookup on EVERY table, operator, and index pair.
# Replacing `is_strict_mono_vec` with `is_weak_mono_vec` fails here!
# [proof->req~behavioral-reference-atoms~1]
law candidate_mono_rewrite_sound:
  for +n: Nat
  for +tbl: FinLib.Vec(IntLib.Integer, n)
  for +op: FSI.CardOp
  for +i: FinLib.At(n)
  for +j: FinLib.At(n)
  {Candidate.rewrite_compare_increasing(n, tbl, op, i, j) ==
   FSI.card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
     FinLib.get(IntLib.Integer, n, tbl, j)) : Bool}

# [utest->req~behavioral-reference-atoms~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 1n, 1n, 1n, 0n, 1n] : List<&2, Nat>}
