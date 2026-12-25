import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ./FiniteSetIntersection.bend as FSI

# Concrete finite-domain witnesses and counterexamples matching
# `Clafer/Behavioral/FiniteSetIntersectionExamples.lean` (#447).

def mask4(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool) -> FinLib.Vec(Bool, 4n):
  FinLib.Cell{b0, FinLib.Cell{b1, FinLib.Cell{b2, FinLib.Cell{b3, FinLib.VNil{}}}}}

def dom4() -> FinLib.Vec(Bool, 4n): mask4(True{}, True{}, True{}, True{})
def dom3() -> FinLib.Vec(Bool, 4n): mask4(True{}, True{}, True{}, False{})

def set_a() -> FinLib.Vec(Bool, 4n): mask4(True{}, False{}, True{}, False{})
def set_b() -> FinLib.Vec(Bool, 4n): mask4(False{}, True{}, True{}, True{})

def set_a0() -> FinLib.Vec(Bool, 4n): mask4(True{}, True{}, False{}, False{})
def set_b0() -> FinLib.Vec(Bool, 4n): mask4(False{}, False{}, True{}, True{})

def set_b2() -> FinLib.Vec(Bool, 4n): mask4(True{}, False{}, True{}, True{})

def set_a_uncov() -> FinLib.Vec(Bool, 4n): mask4(True{}, False{}, True{}, True{})
def set_b_uncov() -> FinLib.Vec(Bool, 4n): mask4(False{}, False{}, True{}, True{})

def set_s0() -> FinLib.Vec(Bool, 4n): mask4(True{}, False{}, False{}, False{})
def set_s12() -> FinLib.Vec(Bool, 4n): mask4(False{}, True{}, True{}, False{})
def set_s3() -> FinLib.Vec(Bool, 4n): mask4(False{}, False{}, False{}, True{})

def set_ov0() -> FinLib.Vec(Bool, 4n): mask4(True{}, True{}, False{}, False{})
def set_ov1() -> FinLib.Vec(Bool, 4n): mask4(False{}, True{}, True{}, False{})
def set_ov2() -> FinLib.Vec(Bool, 4n): mask4(False{}, False{}, True{}, True{})

def clique_slack() -> List<&2, FinLib.Vec(Bool, 4n)>:
  [set_s0(), set_s12()]

def clique_exact() -> List<&2, FinLib.Vec(Bool, 4n)>:
  [set_s0(), set_s12(), set_s3()]

def clique_overlap() -> List<&2, FinLib.Vec(Bool, 4n)>:
  [set_ov0(), set_ov1(), set_ov2()]

def inc_table() -> FinLib.Vec(IntLib.Integer, 4n):
  FinLib.Cell{IntLib.of_nat(10n),
  FinLib.Cell{IntLib.of_nat(20n),
  FinLib.Cell{IntLib.of_nat(35n),
  FinLib.Cell{IntLib.of_nat(50n), FinLib.VNil{}}}}}

def dec_table() -> FinLib.Vec(IntLib.Integer, 4n):
  FinLib.Cell{IntLib.of_nat(50n),
  FinLib.Cell{IntLib.of_nat(35n),
  FinLib.Cell{IntLib.of_nat(20n),
  FinLib.Cell{IntLib.of_nat(10n), FinLib.VNil{}}}}}

def plateau_table() -> FinLib.Vec(IntLib.Integer, 3n):
  FinLib.Cell{IntLib.of_nat(5n),
  FinLib.Cell{IntLib.of_nat(5n),
  FinLib.Cell{IntLib.of_nat(10n), FinLib.VNil{}}}}

def f4_0() -> FinLib.At(4n): FinLib.ZeroIndex{}
def f4_1() -> FinLib.At(4n): FinLib.NextIndex{FinLib.ZeroIndex{}}
def f4_2() -> FinLib.At(4n): FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}
def f4_3() -> FinLib.At(4n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f3_0() -> FinLib.At(3n): FinLib.ZeroIndex{}
def f3_1() -> FinLib.At(3n): FinLib.NextIndex{FinLib.ZeroIndex{}}
def f3_2() -> FinLib.At(3n): FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def all_ops() -> List<&2, FSI.CardOp>:
  [FSI.OpLe{}, FSI.OpLt{}, FSI.OpGe{}, FSI.OpGt{}, FSI.OpEq{}, FSI.OpNe{}]

def all_ks() -> List<&2, IntLib.Integer>:
  [IntLib.neg_succ(0n), IntLib.of_nat(0n), IntLib.of_nat(1n), IntLib.of_nat(5n)]

def check_one_op_ks(+op: FSI.CardOp, +ks: List<&2, IntLib.Integer>,
    +c1: Nat, +c2: Nat) -> Bool:
  match ks:
    case Nil{}: True{}
    case k <> rks:
      Bool.and(
        Logic.bool_eq(
          FSI.card_op_eval(op, IntLib.of_nat(c1), k),
          FSI.card_op_eval(op, IntLib.of_nat(c2), k)),
        check_one_op_ks(op, rks, c1, c2))

def check_ops_ks(+ops: List<&2, FSI.CardOp>, +ks: List<&2, IntLib.Integer>,
    +c1: Nat, +c2: Nat) -> Bool:
  match ops:
    case Nil{}: True{}
    case op <> rops:
      Bool.and(check_one_op_ks(op, ks, c1, c2), check_ops_ks(rops, ks, c1, c2))

def check_table_pairs_mono(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +ops: List<&2, FSI.CardOp>, +i: FinLib.At(4n), +j: FinLib.At(4n)) -> Bool:
  match ops:
    case Nil{}: True{}
    case op <> rest:
      Bool.and(
        Logic.bool_eq(
          FSI.card_op_eval(op, FinLib.get(IntLib.Integer, 4n, tbl, i),
            FinLib.get(IntLib.Integer, 4n, tbl, j)),
          FSI.card_op_eval(op, IntLib.of_nat(FinLib.fin_to_nat(4n, i)),
            IntLib.of_nat(FinLib.fin_to_nat(4n, j)))),
        check_table_pairs_mono(tbl, rest, i, j))

def check_table_pairs_anti(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +ops: List<&2, FSI.CardOp>, +i: FinLib.At(4n), +j: FinLib.At(4n)) -> Bool:
  match ops:
    case Nil{}: True{}
    case op <> rest:
      Bool.and(
        Logic.bool_eq(
          FSI.card_op_eval(op, FinLib.get(IntLib.Integer, 4n, tbl, i),
            FinLib.get(IntLib.Integer, 4n, tbl, j)),
          FSI.card_op_eval(FSI.flip_op(op), IntLib.of_nat(FinLib.fin_to_nat(4n, i)),
            IntLib.of_nat(FinLib.fin_to_nat(4n, j)))),
        check_table_pairs_anti(tbl, rest, i, j))

def check_row_f4_mono(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +i: FinLib.At(4n), +ys: List<&2, FinLib.At(4n)>) -> Bool:
  match ys:
    case Nil{}: True{}
    case j <> rj:
      Bool.and(check_table_pairs_mono(tbl, all_ops(), i, j),
        check_row_f4_mono(tbl, i, rj))

def check_all_f4_mono(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +xs: List<&2, FinLib.At(4n)>, +ys: List<&2, FinLib.At(4n)>) -> Bool:
  match xs:
    case Nil{}: True{}
    case i <> ri:
      Bool.and(check_row_f4_mono(tbl, i, ys), check_all_f4_mono(tbl, ri, ys))

def check_row_f4_anti(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +i: FinLib.At(4n), +ys: List<&2, FinLib.At(4n)>) -> Bool:
  match ys:
    case Nil{}: True{}
    case j <> rj:
      Bool.and(check_table_pairs_anti(tbl, all_ops(), i, j),
        check_row_f4_anti(tbl, i, rj))

def check_all_f4_anti(+tbl: FinLib.Vec(IntLib.Integer, 4n),
    +xs: List<&2, FinLib.At(4n)>, +ys: List<&2, FinLib.At(4n)>) -> Bool:
  match xs:
    case Nil{}: True{}
    case i <> ri:
      Bool.and(check_row_f4_anti(tbl, i, ys), check_all_f4_anti(tbl, ri, ys))

def all_f4() -> List<&2, FinLib.At(4n)>:
  [f4_0(), f4_1(), f4_2(), f4_3()]

# [impl->req~behavioral-reference-atoms~1]
def obs_pb_all_thresholds() -> Bool:
  +tc: Nat = FSI.true_inter_card(4n, set_a(), set_b())
  +pc: Nat = FSI.pb_count(4n, dom4(), set_a(), set_b())
  Bool.and(
    Bool.and(FSI.both_covered(4n, dom4(), set_a(), set_b()), NatLib.nat_eq(pc, 1n)),
    Bool.and(
      check_ops_ks(all_ops(), all_ks(), tc, pc),
      Bool.and(
        Bool.not(FSI.card_op_eval(FSI.OpLe{}, IntLib.of_nat(pc), IntLib.neg_succ(0n))),
        Bool.and(
          FSI.card_op_eval(FSI.OpGt{}, IntLib.of_nat(pc), IntLib.of_nat(0n)),
          FSI.card_op_eval(FSI.OpLt{}, IntLib.of_nat(pc), IntLib.of_nat(5n))))))

def obs_no_two_sat() -> Bool:
  Bool.and(
    FSI.both_covered(4n, dom4(), set_a0(), set_b0()),
    Bool.and(
      FSI.pb_no_2sat(4n, dom4(), set_a0(), set_b0()),
      NatLib.nat_eq(FSI.pb_count(4n, dom4(), set_a0(), set_b0()), 0n)))

def obs_quantifiers_012() -> Bool:
  +q0: Bool = Bool.and(
    Bool.not(FSI.pb_some(4n, dom4(), set_a0(), set_b0())),
    Bool.and(
      FSI.pb_lone_pairwise(4n, dom4(), set_a0(), set_b0()),
      Bool.not(FSI.pb_one(4n, dom4(), set_a0(), set_b0()))))
  +q1: Bool = Bool.and(
    FSI.pb_some(4n, dom4(), set_a(), set_b()),
    Bool.and(
      FSI.pb_lone_pairwise(4n, dom4(), set_a(), set_b()),
      FSI.pb_one(4n, dom4(), set_a(), set_b())))
  +q2: Bool = Bool.and(
    FSI.pb_some(4n, dom4(), set_a(), set_b2()),
    Bool.and(
      Bool.not(FSI.pb_lone_pairwise(4n, dom4(), set_a(), set_b2())),
      Bool.not(FSI.pb_one(4n, dom4(), set_a(), set_b2()))))
  Bool.and(q0, Bool.and(q1, q2))

def obs_missing_domain_coverage() -> Bool:
  +pc: Nat = FSI.pb_count(4n, dom3(), set_a_uncov(), set_b_uncov())
  +tc: Nat = FSI.true_inter_card(4n, set_a_uncov(), set_b_uncov())
  Bool.and(
    Bool.not(FSI.covered_inter(4n, dom3(), set_a_uncov(), set_b_uncov())),
    Bool.and(
      Bool.and(NatLib.nat_eq(pc, 1n), NatLib.nat_eq(tc, 2n)),
      Bool.and(
        FSI.card_op_eval(FSI.OpLe{}, IntLib.of_nat(pc), IntLib.of_nat(1n)),
        Bool.not(FSI.card_op_eval(FSI.OpLe{}, IntLib.of_nat(tc), IntLib.of_nat(1n))))))

def is_some_bool(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def obs_undefined_operand_defined() -> Bool:
  is_some_bool(FSI.partial_inter_card(4n, FSI.OpLe{}, IntLib.of_nat(1n), None{}, Some{set_s0()}))

def obs_clique_slack() -> Bool:
  Bool.and(
    Bool.and(
      FSI.all_subsets_in_dom(4n, dom4(), clique_slack()),
      FSI.pairwise_disjoint(4n, clique_slack())),
    Bool.and(
      NatLib.is_le(FSI.sum_cards(4n, clique_slack()), FinLib.count_true(4n, dom4())),
      Bool.not(FinLib.get(Bool, 4n, FSI.union_all(4n, clique_slack()), f4_3()))))

def obs_clique_exact() -> Bool:
  Bool.and(
    Bool.and(
      FSI.all_subsets_in_dom(4n, dom4(), clique_exact()),
      FSI.pairwise_disjoint(4n, clique_exact())),
    Bool.and(
      NatLib.nat_eq(FSI.sum_cards(4n, clique_exact()), FinLib.count_true(4n, dom4())),
      FinLib.vec_all_true(4n, FSI.union_all(4n, clique_exact()))))

def obs_clique_over_capacity_feasible() -> Bool:
  NatLib.is_le(Nat.add(2n, Nat.add(2n, 1n)), FinLib.count_true(4n, dom4()))

def obs_clique_non_disjoint() -> Bool:
  Bool.and(
    FSI.all_subsets_in_dom(4n, dom4(), clique_overlap()),
    Bool.and(
      NatLib.is_lt(FinLib.count_true(4n, dom4()), FSI.sum_cards(4n, clique_overlap())),
      Bool.not(FSI.pairwise_disjoint(4n, clique_overlap()))))

def obs_strict_inc_table() -> Bool:
  Bool.and(
    FSI.is_strict_mono_vec(4n, inc_table()),
    check_all_f4_mono(inc_table(), all_f4(), all_f4()))

def obs_strict_dec_table() -> Bool:
  Bool.and(
    FSI.is_strict_anti_vec(4n, dec_table()),
    check_all_f4_anti(dec_table(), all_f4(), all_f4()))

def obs_plateau_breaks_all_six() -> Bool:
  +t: FinLib.Vec(IntLib.Integer, 3n) = plateau_table()
  +v0: IntLib.Integer = FinLib.get(IntLib.Integer, 3n, t, f3_0())
  +v1: IntLib.Integer = FinLib.get(IntLib.Integer, 3n, t, f3_1())
  +k0: IntLib.Integer = IntLib.of_nat(0n)
  +k1: IntLib.Integer = IntLib.of_nat(1n)
  Bool.and(
    Bool.and(FSI.is_weak_mono_vec(3n, t), Bool.not(FSI.is_strict_mono_vec(3n, t))),
    Bool.and(
      Bool.and(
        Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpLt{}, v0, v1), FSI.card_op_eval(FSI.OpLt{}, k0, k1))),
        Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpLe{}, v1, v0), FSI.card_op_eval(FSI.OpLe{}, k1, k0)))),
      Bool.and(
        Bool.and(
          Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpEq{}, v0, v1), FSI.card_op_eval(FSI.OpEq{}, k0, k1))),
          Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpNe{}, v0, v1), FSI.card_op_eval(FSI.OpNe{}, k0, k1)))),
        Bool.and(
          Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpGt{}, v1, v0), FSI.card_op_eval(FSI.OpGt{}, k1, k0))),
          Bool.not(Logic.bool_eq(FSI.card_op_eval(FSI.OpGe{}, v0, v1), FSI.card_op_eval(FSI.OpGe{}, k0, k1)))))))
