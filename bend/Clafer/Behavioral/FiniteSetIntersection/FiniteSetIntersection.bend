import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib

# Clafer/Behavioral/FiniteSetIntersection: Data-first Bend 2 companion for
# finite-domain set-intersection PB lowering, exact disjoint clique-cover bounds,
# and strictly monotonic lookup comparison rewrites (#447; chocosolver#194 / PR #222).

# ---------------------------------------------------------------------------
# 1. Comparison operators (`CardOp`) and order lemmas on Nat / Integer
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
type CardOp is Data:
  OpLe{}
  OpLt{}
  OpGe{}
  OpGt{}
  OpEq{}
  OpNe{}

# [impl->req~behavioral-reference-atoms~1]
def flip_op(+op: CardOp) -> CardOp:
  match op:
    case OpLe{}: OpGe{}
    case OpLt{}: OpGt{}
    case OpGe{}: OpLe{}
    case OpGt{}: OpLt{}
    case OpEq{}: OpEq{}
    case OpNe{}: OpNe{}

# [impl->req~behavioral-reference-atoms~1]
def card_op_eval(+op: CardOp, +a: IntLib.Integer, +b: IntLib.Integer) -> Bool:
  match op:
    case OpLe{}: IntLib.int_le_bool(a, b)
    case OpLt{}: IntLib.int_lt_bool(a, b)
    case OpGe{}: IntLib.int_le_bool(b, a)
    case OpGt{}: IntLib.int_lt_bool(b, a)
    case OpEq{}: IntLib.int_eq(a, b)
    case OpNe{}: Bool.not(IntLib.int_eq(a, b))

def nat_lt_irrefl(+a: Nat) -> {NatLib.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: nat_lt_irrefl(p)

def nat_lt_trans(+a: Nat, +b: Nat, +c: Nat,
    hab: {NatLib.is_lt(a, b) == True{} : Bool},
    hbc: {NatLib.is_lt(b, c) == True{} : Bool}) ->
    {NatLib.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _: Logic.false_eq_true_absurd(hab, {NatLib.is_lt(0n, c) == True{} : Bool})
    case 0n 1n+_ 0n: Logic.false_eq_true_absurd(hbc, {False{} == True{} : Bool})
    case 0n 1n+_ 1n+_: {==}
    case 1n+ap 0n _: Logic.false_eq_true_absurd(hab, {NatLib.is_lt(1n+ap, c) == True{} : Bool})
    case 1n+ap 1n+bp 0n: Logic.false_eq_true_absurd(hbc, {False{} == True{} : Bool})
    case 1n+ap 1n+bp 1n+cp: nat_lt_trans(ap, bp, cp, hab, hbc)

def nat_lt_asymm(+a: Nat, +b: Nat,
    hab: {NatLib.is_lt(a, b) == True{} : Bool}) ->
    {NatLib.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n: Logic.false_eq_true_absurd(hab, {False{} == False{} : Bool})
    case 0n 1n+_: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(hab, {NatLib.is_lt(0n, 1n+ap) == False{} : Bool})
    case 1n+ap 1n+bp: nat_lt_asymm(ap, bp, hab)

def nat_le_eq_not_lt(+a: Nat, +b: Nat) ->
    {NatLib.is_le(a, b) == Bool.not(NatLib.is_lt(b, a)) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_le_eq_not_lt(ap, bp)

def nat_eq_eq_not_lt_and(+a: Nat, +b: Nat) ->
    {NatLib.nat_eq(a, b) ==
     Bool.and(Bool.not(NatLib.is_lt(a, b)), Bool.not(NatLib.is_lt(b, a))) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_eq_eq_not_lt_and(ap, bp)

def int_lt_irrefl(+a: IntLib.Integer) -> {IntLib.int_lt_bool(a, a) == False{} : Bool}:
  match a:
    case IntLib.Nonnegative{m}: nat_lt_irrefl(m)
    case IntLib.Negative{m}: nat_lt_irrefl(m)

def int_lt_trans(+a: IntLib.Integer, +b: IntLib.Integer, +c: IntLib.Integer,
    hab: {IntLib.int_lt_bool(a, b) == True{} : Bool},
    hbc: {IntLib.int_lt_bool(b, c) == True{} : Bool}) ->
    {IntLib.int_lt_bool(a, c) == True{} : Bool}:
  match a b c:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n} IntLib.Nonnegative{k}:
      nat_lt_trans(m, n, k, hab, hbc)
    case IntLib.Nonnegative{_} IntLib.Nonnegative{_} IntLib.Negative{_}:
      hbc
    case IntLib.Nonnegative{m} IntLib.Negative{_} IntLib.Nonnegative{k}:
      Logic.false_eq_true_absurd(hab, {NatLib.is_lt(m, k) == True{} : Bool})
    case IntLib.Nonnegative{_} IntLib.Negative{_} IntLib.Negative{_}:
      hab
    case IntLib.Negative{_} IntLib.Nonnegative{_} IntLib.Nonnegative{_}:
      {==}
    case IntLib.Negative{m} IntLib.Nonnegative{_} IntLib.Negative{k}:
      Logic.false_eq_true_absurd(hbc, {NatLib.is_lt(k, m) == True{} : Bool})
    case IntLib.Negative{_} IntLib.Negative{_} IntLib.Nonnegative{_}:
      {==}
    case IntLib.Negative{m} IntLib.Negative{n} IntLib.Negative{k}:
      nat_lt_trans(k, n, m, hbc, hab)

def int_lt_asymm(+a: IntLib.Integer, +b: IntLib.Integer,
    hab: {IntLib.int_lt_bool(a, b) == True{} : Bool}) ->
    {IntLib.int_lt_bool(b, a) == False{} : Bool}:
  match a b:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n}: nat_lt_asymm(m, n, hab)
    case IntLib.Negative{m} IntLib.Negative{n}: nat_lt_asymm(n, m, hab)
    case IntLib.Negative{_} IntLib.Nonnegative{_}: {==}
    case IntLib.Nonnegative{_} IntLib.Negative{_}:
      Logic.false_eq_true_absurd(hab, {True{} == False{} : Bool})

def int_le_eq_not_lt(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {IntLib.int_le_bool(a, b) == Bool.not(IntLib.int_lt_bool(b, a)) : Bool}:
  match a b:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n}: nat_le_eq_not_lt(m, n)
    case IntLib.Negative{m} IntLib.Negative{n}: nat_le_eq_not_lt(n, m)
    case IntLib.Negative{_} IntLib.Nonnegative{_}: {==}
    case IntLib.Nonnegative{_} IntLib.Negative{_}: {==}

def nat_eq_sym(+a: Nat, +b: Nat) -> {NatLib.nat_eq(a, b) == NatLib.nat_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_eq_sym(ap, bp)

def bool_and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def le_succ_self(+n: Nat) -> NatLib.Le(n, 1n+n):
  match n:
    case 0n: {==}
    case 1n+p: le_succ_self(p)

def not_le_succ_self(+n: Nat, h: NatLib.Le(1n+n, n)) -> Empty:
  match n:
    case 0n: Logic.false_eq_true_absurd(h, Empty)
    case 1n+p: not_le_succ_self(p, h)

def int_eq_eq_not_lt_and(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {IntLib.int_eq(a, b) ==
     Bool.and(Bool.not(IntLib.int_lt_bool(a, b)), Bool.not(IntLib.int_lt_bool(b, a))) : Bool}:
  match a b:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n}: nat_eq_eq_not_lt_and(m, n)
    case IntLib.Negative{m} IntLib.Negative{n}:
      Equal.trans(Bool, NatLib.nat_eq(m, n), NatLib.nat_eq(n, m),
        Bool.and(Bool.not(NatLib.is_lt(n, m)), Bool.not(NatLib.is_lt(m, n))),
        nat_eq_sym(m, n),
        nat_eq_eq_not_lt_and(n, m))
    case IntLib.Negative{_} IntLib.Nonnegative{_}: {==}
    case IntLib.Nonnegative{_} IntLib.Negative{_}: {==}

# ---------------------------------------------------------------------------
# 2. Finite-domain set-intersection PB indicator lowering & quantifiers
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def vec_false(+n: Nat) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{False{}, vec_false(p)}

# [impl->req~behavioral-reference-atoms~1]
def vec_and(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.and(ha, hb), vec_and(p, ta, tb)}

# [impl->req~behavioral-reference-atoms~1]
def vec_or(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.or(ha, hb), vec_or(p, ta, tb)}

# [impl->req~behavioral-reference-atoms~1]
def vec_subset(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.imp_bool(ha, hb), vec_subset(p, ta, tb))

# [impl->req~behavioral-reference-atoms~1]
def vec_disjoint(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  Bool.not(FinLib.vec_any_true(n, vec_and(n, a, b)))

# Domain coverage for intersection `A ∩ B ⊆ D` and `allTermsInDomain` (`A ⊆ D ∧ B ⊆ D`).
# [impl->req~behavioral-reference-atoms~1]
def covered_inter(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  vec_subset(n, vec_and(n, a, b), dom)

# [impl->req~behavioral-reference-atoms~1]
def both_covered(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  Bool.and(vec_subset(n, a, dom), vec_subset(n, b, dom))

# True intersection cardinality `#(A ∩ B)` over the full ambient universe.
# [impl->req~behavioral-reference-atoms~1]
def true_inter_card(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Nat:
  FinLib.count_true(n, vec_and(n, a, b))

# Pseudo-Boolean indicator sum restricted to domain `dom`:
# `∑_{x ∈ dom} [inA[x] ∧ inB[x]]`.
# [impl->req~behavioral-reference-atoms~1]
def pb_count(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Nat:
  FinLib.count_true(n, vec_and(n, dom, vec_and(n, a, b)))

# 2-SAT clause lowering for `no (A ∩ B)`: `∀ x ∈ dom, !inA[x] ∨ !inB[x]`.
# [impl->req~behavioral-reference-atoms~1]
def pb_no_2sat(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{hd, td} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(
            Logic.imp_bool(hd, Bool.or(Bool.not(ha), Bool.not(hb))),
            pb_no_2sat(p, td, ta, tb))

# Existential lowering for `some (A ∩ B)`: `∃ x ∈ dom, inA[x] ∧ inB[x]`.
# [impl->req~behavioral-reference-atoms~1]
def pb_some(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: False{}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{hd, td} FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.or(
            Bool.and(hd, Bool.and(ha, hb)),
            pb_some(p, td, ta, tb))

# Pairwise at-most-one lowering for `lone (A ∩ B)`:
# `∀ i < j in dom, ¬(both[i] ∧ both[j])`.
# [impl->req~behavioral-reference-atoms~1]
def pb_lone_pairwise(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{False{}, td} FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          pb_lone_pairwise(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}:
          pb_lone_pairwise(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          pb_lone_pairwise(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}:
          pb_no_2sat(p, td, ta, tb)

# Exact-one lowering for `one (A ∩ B)`: `some ∧ lone`.
# [impl->req~behavioral-reference-atoms~1]
def pb_one(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  Bool.and(pb_some(n, dom, a, b), pb_lone_pairwise(n, dom, a, b))

# D3 strict partial intersection-cardinality comparison over `Maybe` operands.
# [impl->req~behavioral-reference-atoms~1]
def partial_inter_card(+n: Nat, +op: CardOp, +k: IntLib.Integer,
    +oa: Maybe<&2, FinLib.Vec(Bool, n)>, +ob: Maybe<&2, FinLib.Vec(Bool, n)>) ->
    Maybe<&2, Bool>:
  match oa ob:
    case Some{a} Some{b}:
      Some{card_op_eval(op, IntLib.of_nat(true_inter_card(n, a, b)), k)}
    case _ _: None{}

# Guarded PB indicator lowering over `Maybe` operands.
# [impl->req~behavioral-reference-atoms~1]
def guarded_pb_inter_card(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +op: CardOp, +k: IntLib.Integer,
    +oa: Maybe<&2, FinLib.Vec(Bool, n)>, +ob: Maybe<&2, FinLib.Vec(Bool, n)>) ->
    Maybe<&2, Bool>:
  match oa ob:
    case Some{a} Some{b}:
      Some{card_op_eval(op, IntLib.of_nat(pb_count(n, dom, a, b)), k)}
    case _ _: None{}

# --- Universal BendTT proofs for Section 2 ---

def vec_and_subset_eq(+n: Nat, +u: FinLib.Vec(Bool, n), +d: FinLib.Vec(Bool, n),
    +hsub: {vec_subset(n, u, d) == True{} : Bool}) ->
    {vec_and(n, d, u) == u : FinLib.Vec(Bool, n)}:
  match n:
    case 0n:
      match u d:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match u d:
        case FinLib.Cell{False{}, tu} FinLib.Cell{False{}, td}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, vec_and(p, td, tu), tu,
            vec_and_subset_eq(p, tu, td, hsub))
        case FinLib.Cell{False{}, tu} FinLib.Cell{True{}, td}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, vec_and(p, td, tu), tu,
            vec_and_subset_eq(p, tu, td, hsub))
        case FinLib.Cell{True{}, tu} FinLib.Cell{True{}, td}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{True{}, t}, vec_and(p, td, tu), tu,
            vec_and_subset_eq(p, tu, td, hsub))
        case FinLib.Cell{True{}, tu} FinLib.Cell{False{}, td}:
          Logic.false_eq_true_absurd(hsub,
            {FinLib.Cell{False{}, vec_and(p, td, tu)} == FinLib.Cell{True{}, tu} :
             FinLib.Vec(Bool, 1n+p)})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
def pb_count_eq_true_card(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +hcov: {covered_inter(n, dom, a, b) == True{} : Bool}) ->
    {pb_count(n, dom, a, b) == true_inter_card(n, a, b) : Nat}:
  Equal.cong(FinLib.Vec(Bool, n), Nat, v => FinLib.count_true(n, v),
    vec_and(n, dom, vec_and(n, a, b)), vec_and(n, a, b),
    vec_and_subset_eq(n, vec_and(n, a, b), dom, hcov))

def vec_and_subset_left(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    {vec_subset(n, vec_and(n, a, b), a) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{False{}, ta} FinLib.Cell{False{}, tb}: vec_and_subset_left(p, ta, tb)
        case FinLib.Cell{False{}, ta} FinLib.Cell{True{}, tb}: vec_and_subset_left(p, ta, tb)
        case FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}: vec_and_subset_left(p, ta, tb)
        case FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}: vec_and_subset_left(p, ta, tb)

def subset_count_le(+n: Nat, +u: FinLib.Vec(Bool, n), +d: FinLib.Vec(Bool, n),
    +hsub: {vec_subset(n, u, d) == True{} : Bool}) ->
    NatLib.Le(FinLib.count_true(n, u), FinLib.count_true(n, d)):
  match n:
    case 0n: {==}
    case 1n+p:
      match u d:
        case FinLib.Cell{False{}, tu} FinLib.Cell{False{}, td}: subset_count_le(p, tu, td, hsub)
        case FinLib.Cell{False{}, tu} FinLib.Cell{True{}, td}:
          NatLib.le_trans(FinLib.count_true(p, tu), FinLib.count_true(p, td),
            1n+FinLib.count_true(p, td),
            subset_count_le(p, tu, td, hsub),
            le_succ_self(FinLib.count_true(p, td)))
        case FinLib.Cell{True{}, tu} FinLib.Cell{True{}, td}: subset_count_le(p, tu, td, hsub)
        case FinLib.Cell{True{}, tu} FinLib.Cell{False{}, td}:
          Logic.false_eq_true_absurd(hsub,
            NatLib.Le(1n+FinLib.count_true(p, tu), FinLib.count_true(p, td)))

# [proof->req~behavioral-reference-atoms~1]
def pb_count_le_dom_card(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    NatLib.Le(pb_count(n, dom, a, b), FinLib.count_true(n, dom)):
  subset_count_le(n, vec_and(n, dom, vec_and(n, a, b)), dom,
    vec_and_subset_left(n, dom, vec_and(n, a, b)))

# [proof->req~behavioral-reference-atoms~1]
def pb_no_2sat_eq_zero(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    {pb_no_2sat(n, dom, a, b) == NatLib.nat_eq(pb_count(n, dom, a, b), 0n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{False{}, td} FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          pb_no_2sat_eq_zero(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}:
          pb_no_2sat_eq_zero(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          pb_no_2sat_eq_zero(p, td, ta, tb)
        case FinLib.Cell{True{}, _} FinLib.Cell{True{}, _} FinLib.Cell{True{}, _}:
          {==}

# [proof->req~behavioral-reference-atoms~1]
def pb_some_eq_ge_one(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    {pb_some(n, dom, a, b) == NatLib.is_le(1n, pb_count(n, dom, a, b)) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{False{}, td} FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          pb_some_eq_ge_one(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}:
          pb_some_eq_ge_one(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          pb_some_eq_ge_one(p, td, ta, tb)
        case FinLib.Cell{True{}, _} FinLib.Cell{True{}, _} FinLib.Cell{True{}, _}:
          {==}

def is_le_zero_eq_nat_eq_zero(+k: Nat) ->
    {NatLib.is_le(k, 0n) == NatLib.nat_eq(k, 0n) : Bool}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

# [proof->req~behavioral-reference-atoms~1]
def pb_lone_eq_le_one(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    {pb_lone_pairwise(n, dom, a, b) == NatLib.is_le(pb_count(n, dom, a, b), 1n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match dom a b:
        case FinLib.Cell{False{}, td} FinLib.Cell{_, ta} FinLib.Cell{_, tb}:
          pb_lone_eq_le_one(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, ta} FinLib.Cell{_, tb}:
          pb_lone_eq_le_one(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          pb_lone_eq_le_one(p, td, ta, tb)
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}:
          Equal.trans(Bool,
            pb_no_2sat(p, td, ta, tb),
            NatLib.nat_eq(pb_count(p, td, ta, tb), 0n),
            NatLib.is_le(pb_count(p, td, ta, tb), 0n),
            pb_no_2sat_eq_zero(p, td, ta, tb),
            Equal.sym(Bool,
              NatLib.is_le(pb_count(p, td, ta, tb), 0n),
              NatLib.nat_eq(pb_count(p, td, ta, tb), 0n),
              is_le_zero_eq_nat_eq_zero(pb_count(p, td, ta, tb))))

def ge_one_and_le_one_eq_one(+k: Nat) ->
    {Bool.and(NatLib.is_le(1n, k), NatLib.is_le(k, 1n)) == NatLib.nat_eq(k, 1n) : Bool}:
  match k:
    case 0n: {==}
    case 1n+0n: {==}
    case 1n+1n+_: {==}

# [proof->req~behavioral-reference-atoms~1]
def pb_one_eq_one(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    {pb_one(n, dom, a, b) == NatLib.nat_eq(pb_count(n, dom, a, b), 1n) : Bool}:
  +hs: {pb_some(n, dom, a, b) == NatLib.is_le(1n, pb_count(n, dom, a, b)) : Bool} =
    pb_some_eq_ge_one(n, dom, a, b)
  +hl: {pb_lone_pairwise(n, dom, a, b) == NatLib.is_le(pb_count(n, dom, a, b), 1n) : Bool} =
    pb_lone_eq_le_one(n, dom, a, b)
  +c: Nat = pb_count(n, dom, a, b)
  %Equal.sym(Bool, pb_some(n, dom, a, b), NatLib.is_le(1n, c), hs) :
    {Bool.and(_, pb_lone_pairwise(n, dom, a, b)) == NatLib.nat_eq(c, 1n) : Bool}
  %Equal.sym(Bool, pb_lone_pairwise(n, dom, a, b), NatLib.is_le(c, 1n), hl) :
    {Bool.and(NatLib.is_le(1n, c), _) == NatLib.nat_eq(c, 1n) : Bool}
  ge_one_and_le_one_eq_one(c)

# [proof->req~behavioral-reference-atoms~1]
def partial_inter_card_none_l(+n: Nat, +op: CardOp, +k: IntLib.Integer,
    +ob: Maybe<&2, FinLib.Vec(Bool, n)>) ->
    {partial_inter_card(n, op, k, None{}, ob) == None{} : Maybe<&2, Bool>}:
  match ob:
    case None{}: {==}
    case Some{_}: {==}

# [proof->req~behavioral-reference-atoms~1]
def partial_inter_card_none_r(+n: Nat, +op: CardOp, +k: IntLib.Integer,
    +oa: Maybe<&2, FinLib.Vec(Bool, n)>) ->
    {partial_inter_card(n, op, k, oa, None{}) == None{} : Maybe<&2, Bool>}:
  match oa:
    case None{}: {==}
    case Some{_}: {==}

# [proof->req~behavioral-reference-atoms~1]
def partial_inter_card_eq_guarded_pb(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +op: CardOp, +k: IntLib.Integer,
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +hcov: {covered_inter(n, dom, a, b) == True{} : Bool}) ->
    {partial_inter_card(n, op, k, Some{a}, Some{b}) ==
     guarded_pb_inter_card(n, dom, op, k, Some{a}, Some{b}) : Maybe<&2, Bool>}:
  Equal.cong(Nat, Maybe<&2, Bool>, c => Some{card_op_eval(op, IntLib.of_nat(c), k)},
    true_inter_card(n, a, b), pb_count(n, dom, a, b),
    Equal.sym(Nat, pb_count(n, dom, a, b), true_inter_card(n, a, b),
      pb_count_eq_true_card(n, dom, a, b, hcov)))

# [proof->req~behavioral-reference-atoms~1]
def pb_card_le_neg_false(+c: Nat, +k: Nat) ->
    {card_op_eval(OpLe{}, IntLib.of_nat(c), IntLib.neg_succ(k)) == False{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# 3. Exact disjoint clique-cover bounds (`FiniteSetEncoding.finishSearch()`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def all_subsets_in_dom(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>) -> Bool:
  match sets:
    case Nil{}: True{}
    case s <> rest: Bool.and(vec_subset(n, s, dom), all_subsets_in_dom(n, dom, rest))

# [impl->req~behavioral-reference-atoms~1]
def disjoint_from_all(+n: Nat, +s: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>) -> Bool:
  match sets:
    case Nil{}: True{}
    case t <> rest: Bool.and(vec_disjoint(n, s, t), disjoint_from_all(n, s, rest))

# [impl->req~behavioral-reference-atoms~1]
def pairwise_disjoint(+n: Nat, +sets: List<&2, FinLib.Vec(Bool, n)>) -> Bool:
  match sets:
    case Nil{}: True{}
    case s <> rest: Bool.and(disjoint_from_all(n, s, rest), pairwise_disjoint(n, rest))

# [impl->req~behavioral-reference-atoms~1]
def sum_cards(+n: Nat, +sets: List<&2, FinLib.Vec(Bool, n)>) -> Nat:
  match sets:
    case Nil{}: 0n
    case s <> rest: Nat.add(FinLib.count_true(n, s), sum_cards(n, rest))

# [impl->req~behavioral-reference-atoms~1]
def union_all(+n: Nat, +sets: List<&2, FinLib.Vec(Bool, n)>) -> FinLib.Vec(Bool, n):
  match sets:
    case Nil{}: vec_false(n)
    case s <> rest: vec_or(n, s, union_all(n, rest))

def count_vec_false(+n: Nat) -> {FinLib.count_true(n, vec_false(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: count_vec_false(p)

def vec_false_subset(+n: Nat, +d: FinLib.Vec(Bool, n)) ->
    {vec_subset(n, vec_false(n), d) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match d:
        case FinLib.Cell{_, td}: vec_false_subset(p, td)

def vec_or_subset(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +d: FinLib.Vec(Bool, n),
    +ha: {vec_subset(n, a, d) == True{} : Bool},
    +hb: {vec_subset(n, b, d) == True{} : Bool}) ->
    {vec_subset(n, vec_or(n, a, b), d) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b d:
        case FinLib.Cell{False{}, tua} FinLib.Cell{False{}, tub} FinLib.Cell{False{}, td}:
          vec_or_subset(p, tua, tub, td, ha, hb)
        case FinLib.Cell{False{}, tua} FinLib.Cell{False{}, tub} FinLib.Cell{True{}, td}:
          vec_or_subset(p, tua, tub, td, ha, hb)
        case FinLib.Cell{False{}, tua} FinLib.Cell{True{}, tub} FinLib.Cell{True{}, td}:
          vec_or_subset(p, tua, tub, td, ha, hb)
        case FinLib.Cell{True{}, tua} FinLib.Cell{False{}, tub} FinLib.Cell{True{}, td}:
          vec_or_subset(p, tua, tub, td, ha, hb)
        case FinLib.Cell{True{}, tua} FinLib.Cell{True{}, tub} FinLib.Cell{True{}, td}:
          vec_or_subset(p, tua, tub, td, ha, hb)
        case FinLib.Cell{True{}, tua} FinLib.Cell{_, tub} FinLib.Cell{False{}, td}:
          Logic.false_eq_true_absurd(ha,
            {Bool.and(False{}, vec_subset(p, vec_or(p, tua, tub), td)) == True{} : Bool})
        case FinLib.Cell{False{}, tua} FinLib.Cell{True{}, tub} FinLib.Cell{False{}, td}:
          Logic.false_eq_true_absurd(hb,
            {Bool.and(False{}, vec_subset(p, vec_or(p, tua, tub), td)) == True{} : Bool})

def union_all_subset(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>,
    +hall: {all_subsets_in_dom(n, dom, sets) == True{} : Bool}) ->
    {vec_subset(n, union_all(n, sets), dom) == True{} : Bool}:
  match sets:
    case Nil{}: vec_false_subset(n, dom)
    case s <> rest:
      +hs: {vec_subset(n, s, dom) == True{} : Bool} =
        Logic.and_left(vec_subset(n, s, dom), all_subsets_in_dom(n, dom, rest), hall)
      +hr: {all_subsets_in_dom(n, dom, rest) == True{} : Bool} =
        Logic.and_right(vec_subset(n, s, dom), all_subsets_in_dom(n, dom, rest), hall)
      vec_or_subset(n, s, union_all(n, rest), dom, hs, union_all_subset(n, dom, rest, hr))

def vec_disjoint_false_r(+n: Nat, +s: FinLib.Vec(Bool, n)) ->
    {vec_disjoint(n, s, vec_false(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match s:
        case FinLib.Cell{hs, ts}:
          match hs:
            case False{}: vec_disjoint_false_r(p, ts)
            case True{}: vec_disjoint_false_r(p, ts)

def vec_disjoint_or_r(+n: Nat, +s: FinLib.Vec(Bool, n),
    +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +ha: {vec_disjoint(n, s, a) == True{} : Bool},
    +hb: {vec_disjoint(n, s, b) == True{} : Bool}) ->
    {vec_disjoint(n, s, vec_or(n, a, b)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match s a b:
        case FinLib.Cell{False{}, ts} FinLib.Cell{_, tua} FinLib.Cell{_, tub}:
          vec_disjoint_or_r(p, ts, tua, tub, ha, hb)
        case FinLib.Cell{True{}, ts} FinLib.Cell{False{}, tua} FinLib.Cell{False{}, tub}:
          vec_disjoint_or_r(p, ts, tua, tub, ha, hb)
        case FinLib.Cell{True{}, ts} FinLib.Cell{True{}, tua} FinLib.Cell{hub, tub}:
          Logic.false_eq_true_absurd(ha,
            {vec_disjoint(1n+p, FinLib.Cell{True{}, ts},
               vec_or(1n+p, FinLib.Cell{True{}, tua}, FinLib.Cell{hub, tub})) == True{} : Bool})
        case FinLib.Cell{True{}, ts} FinLib.Cell{False{}, tua} FinLib.Cell{True{}, tub}:
          Logic.false_eq_true_absurd(hb,
            {vec_disjoint(1n+p, FinLib.Cell{True{}, ts},
               vec_or(1n+p, FinLib.Cell{False{}, tua}, FinLib.Cell{True{}, tub})) == True{} : Bool})

def disjoint_from_union_all(+n: Nat, +s: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>,
    +h: {disjoint_from_all(n, s, sets) == True{} : Bool}) ->
    {vec_disjoint(n, s, union_all(n, sets)) == True{} : Bool}:
  match sets:
    case Nil{}: vec_disjoint_false_r(n, s)
    case t <> rest:
      +h1: {vec_disjoint(n, s, t) == True{} : Bool} =
        Logic.and_left(vec_disjoint(n, s, t), disjoint_from_all(n, s, rest), h)
      +h2: {disjoint_from_all(n, s, rest) == True{} : Bool} =
        Logic.and_right(vec_disjoint(n, s, t), disjoint_from_all(n, s, rest), h)
      vec_disjoint_or_r(n, s, t, union_all(n, rest), h1, disjoint_from_union_all(n, s, rest, h2))

def disjoint_union_count(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +hdisj: {vec_disjoint(n, a, b) == True{} : Bool}) ->
    {FinLib.count_true(n, vec_or(n, a, b)) ==
     Nat.add(FinLib.count_true(n, a), FinLib.count_true(n, b)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case FinLib.Cell{False{}, ta} FinLib.Cell{False{}, tb}:
          disjoint_union_count(p, ta, tb, hdisj)
        case FinLib.Cell{True{}, ta} FinLib.Cell{False{}, tb}:
          Equal.cong(Nat, Nat, k => 1n+k,
            FinLib.count_true(p, vec_or(p, ta, tb)),
            Nat.add(FinLib.count_true(p, ta), FinLib.count_true(p, tb)),
            disjoint_union_count(p, ta, tb, hdisj))
        case FinLib.Cell{False{}, ta} FinLib.Cell{True{}, tb}:
          Equal.trans(Nat,
            1n+FinLib.count_true(p, vec_or(p, ta, tb)),
            1n+Nat.add(FinLib.count_true(p, ta), FinLib.count_true(p, tb)),
            Nat.add(FinLib.count_true(p, ta), 1n+FinLib.count_true(p, tb)),
            Equal.cong(Nat, Nat, k => 1n+k,
              FinLib.count_true(p, vec_or(p, ta, tb)),
              Nat.add(FinLib.count_true(p, ta), FinLib.count_true(p, tb)),
              disjoint_union_count(p, ta, tb, hdisj)),
            Equal.sym(Nat,
              Nat.add(FinLib.count_true(p, ta), 1n+FinLib.count_true(p, tb)),
              1n+Nat.add(FinLib.count_true(p, ta), FinLib.count_true(p, tb)),
              NatLib.add_succ_r(FinLib.count_true(p, ta), FinLib.count_true(p, tb))))
        case FinLib.Cell{True{}, ta} FinLib.Cell{True{}, tb}:
          Logic.false_eq_true_absurd(hdisj,
            {1n+FinLib.count_true(p, vec_or(p, ta, tb)) ==
             1n+Nat.add(FinLib.count_true(p, ta), 1n+FinLib.count_true(p, tb)) : Nat})

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
def disjoint_clique_sum_eq_union_card(+n: Nat,
    +sets: List<&2, FinLib.Vec(Bool, n)>,
    +hdisj: {pairwise_disjoint(n, sets) == True{} : Bool}) ->
    {sum_cards(n, sets) == FinLib.count_true(n, union_all(n, sets)) : Nat}:
  match sets:
    case Nil{}:
      Equal.sym(Nat, FinLib.count_true(n, vec_false(n)), 0n, count_vec_false(n))
    case s <> rest:
      +hd1: {disjoint_from_all(n, s, rest) == True{} : Bool} =
        Logic.and_left(disjoint_from_all(n, s, rest), pairwise_disjoint(n, rest), hdisj)
      +hd2: {pairwise_disjoint(n, rest) == True{} : Bool} =
        Logic.and_right(disjoint_from_all(n, s, rest), pairwise_disjoint(n, rest), hdisj)
      +ih: {sum_cards(n, rest) == FinLib.count_true(n, union_all(n, rest)) : Nat} =
        disjoint_clique_sum_eq_union_card(n, rest, hd2)
      +hu: {FinLib.count_true(n, vec_or(n, s, union_all(n, rest))) ==
            Nat.add(FinLib.count_true(n, s), FinLib.count_true(n, union_all(n, rest))) : Nat} =
        disjoint_union_count(n, s, union_all(n, rest),
          disjoint_from_union_all(n, s, rest, hd1))
      Equal.trans(Nat,
        Nat.add(FinLib.count_true(n, s), sum_cards(n, rest)),
        Nat.add(FinLib.count_true(n, s), FinLib.count_true(n, union_all(n, rest))),
        FinLib.count_true(n, vec_or(n, s, union_all(n, rest))),
        Equal.cong(Nat, Nat, k => Nat.add(FinLib.count_true(n, s), k),
          sum_cards(n, rest), FinLib.count_true(n, union_all(n, rest)), ih),
        Equal.sym(Nat,
          FinLib.count_true(n, vec_or(n, s, union_all(n, rest))),
          Nat.add(FinLib.count_true(n, s), FinLib.count_true(n, union_all(n, rest))),
          hu))

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
def disjoint_clique_sum_le_dom_card(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>,
    +hsub: {all_subsets_in_dom(n, dom, sets) == True{} : Bool},
    +hdisj: {pairwise_disjoint(n, sets) == True{} : Bool}) ->
    NatLib.Le(sum_cards(n, sets), FinLib.count_true(n, dom)):
  +heq: {sum_cards(n, sets) == FinLib.count_true(n, union_all(n, sets)) : Nat} =
    disjoint_clique_sum_eq_union_card(n, sets, hdisj)
  %Equal.sym(Nat, sum_cards(n, sets), FinLib.count_true(n, union_all(n, sets)), heq) :
    NatLib.Le(_, FinLib.count_true(n, dom))
  subset_count_le(n, union_all(n, sets), dom, union_all_subset(n, dom, sets, hsub))

def subset_eq_of_count_eq(+n: Nat, +u: FinLib.Vec(Bool, n), +d: FinLib.Vec(Bool, n),
    +hsub: {vec_subset(n, u, d) == True{} : Bool},
    +heq: {FinLib.count_true(n, u) == FinLib.count_true(n, d) : Nat}) ->
    {u == d : FinLib.Vec(Bool, n)}:
  match n:
    case 0n:
      match u d:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match u d:
        case FinLib.Cell{False{}, tu} FinLib.Cell{False{}, td}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, tu, td, subset_eq_of_count_eq(p, tu, td, hsub, heq))
        case FinLib.Cell{True{}, tu} FinLib.Cell{True{}, td}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{True{}, t}, tu, td,
            subset_eq_of_count_eq(p, tu, td, hsub,
              NatLib.nat_succ_inj(FinLib.count_true(p, tu), FinLib.count_true(p, td), heq)))
        case FinLib.Cell{True{}, tu} FinLib.Cell{False{}, td}:
          Logic.false_eq_true_absurd(hsub,
            {FinLib.Cell{True{}, tu} == FinLib.Cell{False{}, td} : FinLib.Vec(Bool, 1n+p)})
        case FinLib.Cell{False{}, tu} FinLib.Cell{True{}, td}:
          +hle: NatLib.Le(FinLib.count_true(p, tu), FinLib.count_true(p, td)) =
            subset_count_le(p, tu, td, hsub)
          +hbad: NatLib.Le(1n+FinLib.count_true(p, td), FinLib.count_true(p, td)) =
            Equal.trans(Bool,
              NatLib.is_le(1n+FinLib.count_true(p, td), FinLib.count_true(p, td)),
              NatLib.is_le(FinLib.count_true(p, tu), FinLib.count_true(p, td)),
              True{},
              Equal.cong(Nat, Bool, k => NatLib.is_le(k, FinLib.count_true(p, td)),
                1n+FinLib.count_true(p, td), FinLib.count_true(p, tu),
                Equal.sym(Nat, FinLib.count_true(p, tu), 1n+FinLib.count_true(p, td), heq)),
              hle)
          Empty.absurd(
            {FinLib.Cell{False{}, tu} == FinLib.Cell{True{}, td} : FinLib.Vec(Bool, 1n+p)},
            not_le_succ_self(FinLib.count_true(p, td), hbad))

# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-integer-aggregates~1]
def disjoint_clique_exact_cover(+n: Nat, +dom: FinLib.Vec(Bool, n),
    +sets: List<&2, FinLib.Vec(Bool, n)>,
    +hsub: {all_subsets_in_dom(n, dom, sets) == True{} : Bool},
    +hdisj: {pairwise_disjoint(n, sets) == True{} : Bool},
    +hsum: {sum_cards(n, sets) == FinLib.count_true(n, dom) : Nat}) ->
    {union_all(n, sets) == dom : FinLib.Vec(Bool, n)}:
  +hcard: {FinLib.count_true(n, union_all(n, sets)) == FinLib.count_true(n, dom) : Nat} =
    Equal.trans(Nat,
      FinLib.count_true(n, union_all(n, sets)),
      sum_cards(n, sets),
      FinLib.count_true(n, dom),
      Equal.sym(Nat, sum_cards(n, sets), FinLib.count_true(n, union_all(n, sets)),
        disjoint_clique_sum_eq_union_card(n, sets, hdisj)),
      hsum)
  subset_eq_of_count_eq(n, union_all(n, sets), dom, union_all_subset(n, dom, sets, hsub), hcard)

# ---------------------------------------------------------------------------
# 4. Strictly monotonic lookup comparison rewrites (`recordMonotonicSearchCompare()`)
# ---------------------------------------------------------------------------

def is_strict_mono_from(+p: Nat, +prev: IntLib.Integer, +tl: FinLib.Vec(IntLib.Integer, p)) -> Bool:
  match p:
    case 0n: True{}
    case 1n+q:
      match tl:
        case FinLib.Cell{hd, rest}:
          Bool.and(IntLib.int_lt_bool(prev, hd), is_strict_mono_from(q, hd, rest))

# [impl->req~behavioral-reference-atoms~1]
def is_strict_mono_vec(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match tbl:
        case FinLib.Cell{hd, tl}: is_strict_mono_from(p, hd, tl)

def is_strict_anti_from(+p: Nat, +prev: IntLib.Integer, +tl: FinLib.Vec(IntLib.Integer, p)) -> Bool:
  match p:
    case 0n: True{}
    case 1n+q:
      match tl:
        case FinLib.Cell{hd, rest}:
          Bool.and(IntLib.int_lt_bool(hd, prev), is_strict_anti_from(q, hd, rest))

# [impl->req~behavioral-reference-atoms~1]
def is_strict_anti_vec(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match tbl:
        case FinLib.Cell{hd, tl}: is_strict_anti_from(p, hd, tl)

def is_weak_mono_from(+p: Nat, +prev: IntLib.Integer, +tl: FinLib.Vec(IntLib.Integer, p)) -> Bool:
  match p:
    case 0n: True{}
    case 1n+q:
      match tl:
        case FinLib.Cell{hd, rest}:
          Bool.and(IntLib.int_le_bool(prev, hd), is_weak_mono_from(q, hd, rest))

# Non-strict (`<=`) monotonicity predicate — insufficient for strict comparison rewrites!
# [impl->req~behavioral-reference-atoms~1]
def is_weak_mono_vec(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match tbl:
        case FinLib.Cell{hd, tl}: is_weak_mono_from(p, hd, tl)

def strict_mono_head_lt_tail(+p: Nat, +hd: IntLib.Integer,
    +tl: FinLib.Vec(IntLib.Integer, p), +j: FinLib.At(p),
    +hm: {is_strict_mono_from(p, hd, tl) == True{} : Bool}) ->
    {IntLib.int_lt_bool(hd, FinLib.get(IntLib.Integer, p, tl, j)) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd(
        {IntLib.int_lt_bool(hd, FinLib.get(IntLib.Integer, 0n, tl, j)) == True{} : Bool}, j)
    case 1n+q:
      match tl j:
        case FinLib.Cell{h2, rest} FinLib.ZeroIndex{}:
          Logic.and_left(IntLib.int_lt_bool(hd, h2), is_strict_mono_from(q, h2, rest), hm)
        case FinLib.Cell{h2, rest} FinLib.NextIndex{jp}:
          +h12: {IntLib.int_lt_bool(hd, h2) == True{} : Bool} =
            Logic.and_left(IntLib.int_lt_bool(hd, h2), is_strict_mono_from(q, h2, rest), hm)
          +hr: {is_strict_mono_from(q, h2, rest) == True{} : Bool} =
            Logic.and_right(IntLib.int_lt_bool(hd, h2), is_strict_mono_from(q, h2, rest), hm)
          int_lt_trans(hd, h2, FinLib.get(IntLib.Integer, q, rest, jp), h12,
            strict_mono_head_lt_tail(q, h2, rest, jp, hr))

def strict_mono_tail(+p: Nat, +hd: IntLib.Integer, +tl: FinLib.Vec(IntLib.Integer, p),
    +hm: {is_strict_mono_from(p, hd, tl) == True{} : Bool}) ->
    {is_strict_mono_vec(p, tl) == True{} : Bool}:
  match p:
    case 0n: {==}
    case 1n+q:
      match tl:
        case FinLib.Cell{h2, rest}:
          Logic.and_right(IntLib.int_lt_bool(hd, h2), is_strict_mono_from(q, h2, rest), hm)

# [proof->req~behavioral-reference-atoms~1]
def strict_mono_preserves_lt(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +i: FinLib.At(n), +j: FinLib.At(n),
    +hm: {is_strict_mono_vec(n, tbl) == True{} : Bool}) ->
    {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, n, tbl, i),
       FinLib.get(IntLib.Integer, n, tbl, j)) ==
     NatLib.is_lt(FinLib.fin_to_nat(n, i), FinLib.fin_to_nat(n, j)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, 0n, tbl, i),
           FinLib.get(IntLib.Integer, 0n, tbl, j)) ==
         NatLib.is_lt(FinLib.fin_to_nat(0n, i), FinLib.fin_to_nat(0n, j)) : Bool}, i)
    case 1n+p:
      match tbl:
        case FinLib.Cell{hd, tl}:
          match i j:
            case FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
              int_lt_irrefl(hd)
            case FinLib.ZeroIndex{} FinLib.NextIndex{jp}:
              strict_mono_head_lt_tail(p, hd, tl, jp, hm)
            case FinLib.NextIndex{ip} FinLib.ZeroIndex{}:
              int_lt_asymm(hd, FinLib.get(IntLib.Integer, p, tl, ip),
                strict_mono_head_lt_tail(p, hd, tl, ip, hm))
            case FinLib.NextIndex{ip} FinLib.NextIndex{jp}:
              strict_mono_preserves_lt(p, tl, ip, jp, strict_mono_tail(p, hd, tl, hm))

def eq_from_lt_mono(+fi: IntLib.Integer, +fj: IntLib.Integer, +ni: Nat, +nj: Nat,
    +hij: {IntLib.int_lt_bool(fi, fj) == NatLib.is_lt(ni, nj) : Bool},
    +hji: {IntLib.int_lt_bool(fj, fi) == NatLib.is_lt(nj, ni) : Bool}) ->
    {IntLib.int_eq(fi, fj) == NatLib.nat_eq(ni, nj) : Bool}:
  %Equal.sym(Bool, IntLib.int_eq(fi, fj),
     Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))),
     int_eq_eq_not_lt_and(fi, fj)) :
    {_ == NatLib.nat_eq(ni, nj) : Bool}
  %Equal.sym(Bool, NatLib.nat_eq(ni, nj),
     Bool.and(Bool.not(NatLib.is_lt(ni, nj)), Bool.not(NatLib.is_lt(nj, ni))),
     nat_eq_eq_not_lt_and(ni, nj)) :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) == _ : Bool}
  %hij :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) ==
     Bool.and(Bool.not(_), Bool.not(NatLib.is_lt(nj, ni))) : Bool}
  %hji :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) ==
     Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(_)) : Bool}
  {==}

def card_op_from_lt_mono(+op: CardOp, +fi: IntLib.Integer, +fj: IntLib.Integer,
    +ni: Nat, +nj: Nat,
    +hij: {IntLib.int_lt_bool(fi, fj) == NatLib.is_lt(ni, nj) : Bool},
    +hji: {IntLib.int_lt_bool(fj, fi) == NatLib.is_lt(nj, ni) : Bool}) ->
    {card_op_eval(op, fi, fj) == card_op_eval(op, IntLib.of_nat(ni), IntLib.of_nat(nj)) : Bool}:
  match op:
    case OpLt{}: hij
    case OpGt{}: hji
    case OpLe{}:
      Equal.trans(Bool,
        IntLib.int_le_bool(fi, fj),
        Bool.not(IntLib.int_lt_bool(fj, fi)),
        NatLib.is_le(ni, nj),
        int_le_eq_not_lt(fi, fj),
        Equal.trans(Bool,
          Bool.not(IntLib.int_lt_bool(fj, fi)),
          Bool.not(NatLib.is_lt(nj, ni)),
          NatLib.is_le(ni, nj),
          Equal.cong(Bool, Bool, Bool.not, IntLib.int_lt_bool(fj, fi), NatLib.is_lt(nj, ni), hji),
          Equal.sym(Bool, NatLib.is_le(ni, nj), Bool.not(NatLib.is_lt(nj, ni)),
            nat_le_eq_not_lt(ni, nj))))
    case OpGe{}:
      Equal.trans(Bool,
        IntLib.int_le_bool(fj, fi),
        Bool.not(IntLib.int_lt_bool(fi, fj)),
        NatLib.is_le(nj, ni),
        int_le_eq_not_lt(fj, fi),
        Equal.trans(Bool,
          Bool.not(IntLib.int_lt_bool(fi, fj)),
          Bool.not(NatLib.is_lt(ni, nj)),
          NatLib.is_le(nj, ni),
          Equal.cong(Bool, Bool, Bool.not, IntLib.int_lt_bool(fi, fj), NatLib.is_lt(ni, nj), hij),
          Equal.sym(Bool, NatLib.is_le(nj, ni), Bool.not(NatLib.is_lt(ni, nj)),
            nat_le_eq_not_lt(nj, ni))))
    case OpEq{}: eq_from_lt_mono(fi, fj, ni, nj, hij, hji)
    case OpNe{}:
      Equal.cong(Bool, Bool, Bool.not, IntLib.int_eq(fi, fj), NatLib.nat_eq(ni, nj),
        eq_from_lt_mono(fi, fj, ni, nj, hij, hji))

# [proof->req~behavioral-reference-atoms~1]
def strict_mono_preserves_card_op(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +op: CardOp, +i: FinLib.At(n), +j: FinLib.At(n),
    +hm: {is_strict_mono_vec(n, tbl) == True{} : Bool}) ->
    {card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
       FinLib.get(IntLib.Integer, n, tbl, j)) ==
     card_op_eval(op, IntLib.of_nat(FinLib.fin_to_nat(n, i)),
       IntLib.of_nat(FinLib.fin_to_nat(n, j))) : Bool}:
  card_op_from_lt_mono(op,
    FinLib.get(IntLib.Integer, n, tbl, i),
    FinLib.get(IntLib.Integer, n, tbl, j),
    FinLib.fin_to_nat(n, i),
    FinLib.fin_to_nat(n, j),
    strict_mono_preserves_lt(n, tbl, i, j, hm),
    strict_mono_preserves_lt(n, tbl, j, i, hm))

def strict_anti_head_gt_tail(+p: Nat, +hd: IntLib.Integer,
    +tl: FinLib.Vec(IntLib.Integer, p), +j: FinLib.At(p),
    +hm: {is_strict_anti_from(p, hd, tl) == True{} : Bool}) ->
    {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, p, tl, j), hd) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd(
        {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, 0n, tl, j), hd) == True{} : Bool}, j)
    case 1n+q:
      match tl j:
        case FinLib.Cell{h2, rest} FinLib.ZeroIndex{}:
          Logic.and_left(IntLib.int_lt_bool(h2, hd), is_strict_anti_from(q, h2, rest), hm)
        case FinLib.Cell{h2, rest} FinLib.NextIndex{jp}:
          +h21: {IntLib.int_lt_bool(h2, hd) == True{} : Bool} =
            Logic.and_left(IntLib.int_lt_bool(h2, hd), is_strict_anti_from(q, h2, rest), hm)
          +hr: {is_strict_anti_from(q, h2, rest) == True{} : Bool} =
            Logic.and_right(IntLib.int_lt_bool(h2, hd), is_strict_anti_from(q, h2, rest), hm)
          int_lt_trans(FinLib.get(IntLib.Integer, q, rest, jp), h2, hd,
            strict_anti_head_gt_tail(q, h2, rest, jp, hr), h21)

def strict_anti_tail(+p: Nat, +hd: IntLib.Integer, +tl: FinLib.Vec(IntLib.Integer, p),
    +hm: {is_strict_anti_from(p, hd, tl) == True{} : Bool}) ->
    {is_strict_anti_vec(p, tl) == True{} : Bool}:
  match p:
    case 0n: {==}
    case 1n+q:
      match tl:
        case FinLib.Cell{h2, rest}:
          Logic.and_right(IntLib.int_lt_bool(h2, hd), is_strict_anti_from(q, h2, rest), hm)

# [proof->req~behavioral-reference-atoms~1]
def strict_anti_flips_lt(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +i: FinLib.At(n), +j: FinLib.At(n),
    +hm: {is_strict_anti_vec(n, tbl) == True{} : Bool}) ->
    {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, n, tbl, i),
       FinLib.get(IntLib.Integer, n, tbl, j)) ==
     NatLib.is_lt(FinLib.fin_to_nat(n, j), FinLib.fin_to_nat(n, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {IntLib.int_lt_bool(FinLib.get(IntLib.Integer, 0n, tbl, i),
           FinLib.get(IntLib.Integer, 0n, tbl, j)) ==
         NatLib.is_lt(FinLib.fin_to_nat(0n, j), FinLib.fin_to_nat(0n, i)) : Bool}, i)
    case 1n+p:
      match tbl:
        case FinLib.Cell{hd, tl}:
          match i j:
            case FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
              int_lt_irrefl(hd)
            case FinLib.ZeroIndex{} FinLib.NextIndex{jp}:
              int_lt_asymm(FinLib.get(IntLib.Integer, p, tl, jp), hd,
                strict_anti_head_gt_tail(p, hd, tl, jp, hm))
            case FinLib.NextIndex{ip} FinLib.ZeroIndex{}:
              strict_anti_head_gt_tail(p, hd, tl, ip, hm)
            case FinLib.NextIndex{ip} FinLib.NextIndex{jp}:
              strict_anti_flips_lt(p, tl, ip, jp, strict_anti_tail(p, hd, tl, hm))

def eq_from_lt_anti(+fi: IntLib.Integer, +fj: IntLib.Integer, +ni: Nat, +nj: Nat,
    +hij: {IntLib.int_lt_bool(fi, fj) == NatLib.is_lt(nj, ni) : Bool},
    +hji: {IntLib.int_lt_bool(fj, fi) == NatLib.is_lt(ni, nj) : Bool}) ->
    {IntLib.int_eq(fi, fj) == NatLib.nat_eq(ni, nj) : Bool}:
  %Equal.sym(Bool, IntLib.int_eq(fi, fj),
     Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))),
     int_eq_eq_not_lt_and(fi, fj)) :
    {_ == NatLib.nat_eq(ni, nj) : Bool}
  %Equal.sym(Bool, NatLib.nat_eq(ni, nj),
     Bool.and(Bool.not(NatLib.is_lt(ni, nj)), Bool.not(NatLib.is_lt(nj, ni))),
     nat_eq_eq_not_lt_and(ni, nj)) :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) == _ : Bool}
  %bool_and_comm(Bool.not(NatLib.is_lt(nj, ni)), Bool.not(NatLib.is_lt(ni, nj))) :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) == _ : Bool}
  %hij :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) ==
     Bool.and(Bool.not(_), Bool.not(NatLib.is_lt(ni, nj))) : Bool}
  %hji :
    {Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(IntLib.int_lt_bool(fj, fi))) ==
     Bool.and(Bool.not(IntLib.int_lt_bool(fi, fj)), Bool.not(_)) : Bool}
  {==}

def card_op_from_lt_anti(+op: CardOp, +fi: IntLib.Integer, +fj: IntLib.Integer,
    +ni: Nat, +nj: Nat,
    +hij: {IntLib.int_lt_bool(fi, fj) == NatLib.is_lt(nj, ni) : Bool},
    +hji: {IntLib.int_lt_bool(fj, fi) == NatLib.is_lt(ni, nj) : Bool}) ->
    {card_op_eval(op, fi, fj) ==
     card_op_eval(flip_op(op), IntLib.of_nat(ni), IntLib.of_nat(nj)) : Bool}:
  match op:
    case OpLt{}: hij
    case OpGt{}: hji
    case OpLe{}:
      Equal.trans(Bool,
        IntLib.int_le_bool(fi, fj),
        Bool.not(IntLib.int_lt_bool(fj, fi)),
        NatLib.is_le(nj, ni),
        int_le_eq_not_lt(fi, fj),
        Equal.trans(Bool,
          Bool.not(IntLib.int_lt_bool(fj, fi)),
          Bool.not(NatLib.is_lt(ni, nj)),
          NatLib.is_le(nj, ni),
          Equal.cong(Bool, Bool, Bool.not, IntLib.int_lt_bool(fj, fi), NatLib.is_lt(ni, nj), hji),
          Equal.sym(Bool, NatLib.is_le(nj, ni), Bool.not(NatLib.is_lt(ni, nj)),
            nat_le_eq_not_lt(nj, ni))))
    case OpGe{}:
      Equal.trans(Bool,
        IntLib.int_le_bool(fj, fi),
        Bool.not(IntLib.int_lt_bool(fi, fj)),
        NatLib.is_le(ni, nj),
        int_le_eq_not_lt(fj, fi),
        Equal.trans(Bool,
          Bool.not(IntLib.int_lt_bool(fi, fj)),
          Bool.not(NatLib.is_lt(nj, ni)),
          NatLib.is_le(ni, nj),
          Equal.cong(Bool, Bool, Bool.not, IntLib.int_lt_bool(fi, fj), NatLib.is_lt(nj, ni), hij),
          Equal.sym(Bool, NatLib.is_le(ni, nj), Bool.not(NatLib.is_lt(nj, ni)),
            nat_le_eq_not_lt(ni, nj))))
    case OpEq{}: eq_from_lt_anti(fi, fj, ni, nj, hij, hji)
    case OpNe{}:
      Equal.cong(Bool, Bool, Bool.not, IntLib.int_eq(fi, fj), NatLib.nat_eq(ni, nj),
        eq_from_lt_anti(fi, fj, ni, nj, hij, hji))

# [proof->req~behavioral-reference-atoms~1]
def strict_anti_flips_card_op(+n: Nat, +tbl: FinLib.Vec(IntLib.Integer, n),
    +op: CardOp, +i: FinLib.At(n), +j: FinLib.At(n),
    +hm: {is_strict_anti_vec(n, tbl) == True{} : Bool}) ->
    {card_op_eval(op, FinLib.get(IntLib.Integer, n, tbl, i),
       FinLib.get(IntLib.Integer, n, tbl, j)) ==
     card_op_eval(flip_op(op), IntLib.of_nat(FinLib.fin_to_nat(n, i)),
       IntLib.of_nat(FinLib.fin_to_nat(n, j))) : Bool}:
  card_op_from_lt_anti(op,
    FinLib.get(IntLib.Integer, n, tbl, i),
    FinLib.get(IntLib.Integer, n, tbl, j),
    FinLib.fin_to_nat(n, i),
    FinLib.fin_to_nat(n, j),
    strict_anti_flips_lt(n, tbl, i, j, hm),
    strict_anti_flips_lt(n, tbl, j, i, hm))
