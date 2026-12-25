import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../../../Common/List.bend as ListLib

# Clafer/Behavioral/SetSumPartition: clean Data-first Bend 2 companion for
# set-reference weighted indicator sums (`sum s.r.attr`), bag-reference
# multiplicity decomposition, functional-partition `one`/`lone` duality
# (`owner : T -> Option P`), `IrBinPacking` load conservation, and
# optional-parent constraint guarding (#446).
#
# Canonical Lean references:
#   Clafer/Behavioral/SetSumPartition.lean
#   Clafer/Behavioral/SetSumPartitionExamples.lean

# ---------------------------------------------------------------------------
# 1. Signed IntLib.Integer abelian-group laws (`int_add_comm`, `int_add_assoc`)
# ---------------------------------------------------------------------------

def int_succ(+z: IntLib.Integer) -> IntLib.Integer:
  match z:
    case IntLib.Nonnegative{n}: IntLib.Nonnegative{1n+n}
    case IntLib.Negative{0n}: IntLib.Nonnegative{0n}
    case IntLib.Negative{1n+k}: IntLib.Negative{k}

def int_pred(+z: IntLib.Integer) -> IntLib.Integer:
  match z:
    case IntLib.Nonnegative{0n}: IntLib.Negative{0n}
    case IntLib.Nonnegative{1n+n}: IntLib.Nonnegative{n}
    case IntLib.Negative{k}: IntLib.Negative{1n+k}

def int_add_zero_l(+z: IntLib.Integer) -> {IntLib.int_add(IntLib.zero(), z) == z : IntLib.Integer}:
  match z:
    case IntLib.Nonnegative{_}: {==}
    case IntLib.Negative{_}: {==}

def int_add_zero_r(+z: IntLib.Integer) -> {IntLib.int_add(z, IntLib.zero()) == z : IntLib.Integer}:
  match z:
    case IntLib.Nonnegative{m}:
      Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
        Nat.add(m, 0n), m, NatLib.add_zero_r(m))
    case IntLib.Negative{_}: {==}

# [proof->req~behavioral-integer-aggregates~1]
def int_add_comm(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {IntLib.int_add(a, b) == IntLib.int_add(b, a) : IntLib.Integer}:
  match a b:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n}:
      Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
        Nat.add(m, n), Nat.add(n, m), NatLib.add_comm(m, n))
    case IntLib.Negative{m} IntLib.Negative{n}:
      Equal.cong(Nat, IntLib.Integer, x => IntLib.Negative{1n+x},
        Nat.add(m, n), Nat.add(n, m), NatLib.add_comm(m, n))
    case IntLib.Nonnegative{_} IntLib.Negative{_}: {==}
    case IntLib.Negative{_} IntLib.Nonnegative{_}: {==}

def int_succ_nat_sub_zero(+mp: Nat) ->
    {int_succ(IntLib.nat_sub_int(mp, 0n)) == IntLib.Nonnegative{1n+mp} : IntLib.Integer}:
  match mp:
    case 0n: {==}
    case 1n+_: {==}

def int_succ_nat_sub(+m: Nat, +n: Nat) ->
    {int_succ(IntLib.nat_sub_int(m, 1n+n)) == IntLib.nat_sub_int(m, n) : IntLib.Integer}:
  match m n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+mp 0n: int_succ_nat_sub_zero(mp)
    case 1n+mp 1n+np: int_succ_nat_sub(mp, np)

def int_pred_nat_sub(+m: Nat, +n: Nat) ->
    {int_pred(IntLib.nat_sub_int(1n+m, n)) == IntLib.nat_sub_int(m, n) : IntLib.Integer}:
  match m n:
    case 0n 0n: {==}
    case 0n 1n+np:
      match np:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+mp 1n+np: int_pred_nat_sub(mp, np)

def nat_sub_int_zero(+n: Nat) ->
    {IntLib.nat_sub_int(n, 0n) == IntLib.Nonnegative{n} : IntLib.Integer}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def int_add_succ_l(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {IntLib.int_add(int_succ(a), b) == int_succ(IntLib.int_add(a, b)) : IntLib.Integer}:
  match a b:
    case IntLib.Nonnegative{_} IntLib.Nonnegative{_}: {==}
    case IntLib.Nonnegative{m} IntLib.Negative{n}:
      Equal.sym(IntLib.Integer,
        int_succ(IntLib.nat_sub_int(m, 1n+n)), IntLib.nat_sub_int(m, n),
        int_succ_nat_sub(m, n))
    case IntLib.Negative{0n} IntLib.Nonnegative{n}:
      match n:
        case 0n: {==}
        case 1n+np:
          Equal.sym(IntLib.Integer,
            int_succ(IntLib.nat_sub_int(np, 0n)), IntLib.Nonnegative{1n+np},
            int_succ_nat_sub_zero(np))
    case IntLib.Negative{0n} IntLib.Negative{_}: {==}
    case IntLib.Negative{1n+kp} IntLib.Nonnegative{n}:
      Equal.sym(IntLib.Integer,
        int_succ(IntLib.nat_sub_int(n, 1n+(1n+kp))), IntLib.nat_sub_int(n, 1n+kp),
        int_succ_nat_sub(n, 1n+kp))
    case IntLib.Negative{1n+_} IntLib.Negative{_}: {==}

def int_add_pred_l(+a: IntLib.Integer, +b: IntLib.Integer) ->
    {IntLib.int_add(int_pred(a), b) == int_pred(IntLib.int_add(a, b)) : IntLib.Integer}:
  match a b:
    case IntLib.Nonnegative{0n} IntLib.Nonnegative{n}:
      match n:
        case 0n: {==}
        case 1n+np: nat_sub_int_zero(np)
    case IntLib.Nonnegative{0n} IntLib.Negative{_}: {==}
    case IntLib.Nonnegative{1n+mp} IntLib.Nonnegative{n}:
      match n:
        case 0n:
          Equal.cong(Nat, IntLib.Integer, x => IntLib.Nonnegative{x},
            Nat.add(mp, 0n), Nat.add(mp, 0n), {==})
        case 1n+_: {==}
    case IntLib.Nonnegative{1n+mp} IntLib.Negative{n}:
      Equal.sym(IntLib.Integer,
        int_pred(IntLib.nat_sub_int(1n+mp, 1n+n)), IntLib.nat_sub_int(mp, 1n+n),
        int_pred_nat_sub(mp, 1n+n))
    case IntLib.Negative{k} IntLib.Nonnegative{n}:
      match n:
        case 0n: {==}
        case 1n+np:
          Equal.sym(IntLib.Integer,
            int_pred(IntLib.nat_sub_int(1n+np, 1n+k)), IntLib.nat_sub_int(np, 1n+k),
            int_pred_nat_sub(np, 1n+k))
    case IntLib.Negative{_} IntLib.Negative{_}: {==}

def int_add_assoc_zero(+b: IntLib.Integer, +c: IntLib.Integer) ->
    {IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c) ==
     IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c)) : IntLib.Integer}:
  Equal.trans(IntLib.Integer,
    IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c),
    IntLib.int_add(b, c),
    IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c)),
    Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, c),
      IntLib.int_add(IntLib.Nonnegative{0n}, b), b, int_add_zero_l(b)),
    Equal.sym(IntLib.Integer,
      IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c)),
      IntLib.int_add(b, c), int_add_zero_l(IntLib.int_add(b, c))))

# [proof->req~behavioral-integer-aggregates~1]
def int_add_assoc(+a: IntLib.Integer, +b: IntLib.Integer, +c: IntLib.Integer) ->
    {IntLib.int_add(IntLib.int_add(a, b), c) ==
     IntLib.int_add(a, IntLib.int_add(b, c)) : IntLib.Integer}:
  match a:
    case IntLib.Nonnegative{0n}: int_add_assoc_zero(b, c)
    case IntLib.Nonnegative{1n+mp}:
      +p1: {IntLib.int_add(IntLib.int_add(int_succ(IntLib.Nonnegative{mp}), b), c) ==
            IntLib.int_add(int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, b)), c) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, c),
          IntLib.int_add(int_succ(IntLib.Nonnegative{mp}), b),
          int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, b)),
          int_add_succ_l(IntLib.Nonnegative{mp}, b))
      +p2: {IntLib.int_add(int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, b)), c) ==
            int_succ(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{mp}, b), c)) : IntLib.Integer} =
        int_add_succ_l(IntLib.int_add(IntLib.Nonnegative{mp}, b), c)
      +p3: {int_succ(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{mp}, b), c)) ==
            int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, IntLib.int_add(b, c))) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => int_succ(x),
          IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{mp}, b), c),
          IntLib.int_add(IntLib.Nonnegative{mp}, IntLib.int_add(b, c)),
          int_add_assoc(IntLib.Nonnegative{mp}, b, c))
      +p4: {int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, IntLib.int_add(b, c))) ==
            IntLib.int_add(int_succ(IntLib.Nonnegative{mp}), IntLib.int_add(b, c)) : IntLib.Integer} =
        Equal.sym(IntLib.Integer,
          IntLib.int_add(int_succ(IntLib.Nonnegative{mp}), IntLib.int_add(b, c)),
          int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, IntLib.int_add(b, c))),
          int_add_succ_l(IntLib.Nonnegative{mp}, IntLib.int_add(b, c)))
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{1n+mp}, b), c),
        IntLib.int_add(int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, b)), c),
        IntLib.int_add(IntLib.Nonnegative{1n+mp}, IntLib.int_add(b, c)),
        p1,
        Equal.trans(IntLib.Integer,
          IntLib.int_add(int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, b)), c),
          int_succ(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{mp}, b), c)),
          IntLib.int_add(IntLib.Nonnegative{1n+mp}, IntLib.int_add(b, c)),
          p2,
          Equal.trans(IntLib.Integer,
            int_succ(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{mp}, b), c)),
            int_succ(IntLib.int_add(IntLib.Nonnegative{mp}, IntLib.int_add(b, c))),
            IntLib.int_add(IntLib.Nonnegative{1n+mp}, IntLib.int_add(b, c)),
            p3, p4)))
    case IntLib.Negative{0n}:
      +p1: {IntLib.int_add(IntLib.int_add(int_pred(IntLib.Nonnegative{0n}), b), c) ==
            IntLib.int_add(int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, b)), c) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, c),
          IntLib.int_add(int_pred(IntLib.Nonnegative{0n}), b),
          int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, b)),
          int_add_pred_l(IntLib.Nonnegative{0n}, b))
      +p2: {IntLib.int_add(int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, b)), c) ==
            int_pred(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c)) : IntLib.Integer} =
        int_add_pred_l(IntLib.int_add(IntLib.Nonnegative{0n}, b), c)
      +p3: {int_pred(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c)) ==
            int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c))) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => int_pred(x),
          IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c),
          IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c)),
          int_add_assoc_zero(b, c))
      +p4: {int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c))) ==
            IntLib.int_add(int_pred(IntLib.Nonnegative{0n}), IntLib.int_add(b, c)) : IntLib.Integer} =
        Equal.sym(IntLib.Integer,
          IntLib.int_add(int_pred(IntLib.Nonnegative{0n}), IntLib.int_add(b, c)),
          int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c))),
          int_add_pred_l(IntLib.Nonnegative{0n}, IntLib.int_add(b, c)))
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.int_add(IntLib.Negative{0n}, b), c),
        IntLib.int_add(int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, b)), c),
        IntLib.int_add(IntLib.Negative{0n}, IntLib.int_add(b, c)),
        p1,
        Equal.trans(IntLib.Integer,
          IntLib.int_add(int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, b)), c),
          int_pred(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c)),
          IntLib.int_add(IntLib.Negative{0n}, IntLib.int_add(b, c)),
          p2,
          Equal.trans(IntLib.Integer,
            int_pred(IntLib.int_add(IntLib.int_add(IntLib.Nonnegative{0n}, b), c)),
            int_pred(IntLib.int_add(IntLib.Nonnegative{0n}, IntLib.int_add(b, c))),
            IntLib.int_add(IntLib.Negative{0n}, IntLib.int_add(b, c)),
            p3, p4)))
    case IntLib.Negative{1n+kp}:
      +p1: {IntLib.int_add(IntLib.int_add(int_pred(IntLib.Negative{kp}), b), c) ==
            IntLib.int_add(int_pred(IntLib.int_add(IntLib.Negative{kp}, b)), c) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, c),
          IntLib.int_add(int_pred(IntLib.Negative{kp}), b),
          int_pred(IntLib.int_add(IntLib.Negative{kp}, b)),
          int_add_pred_l(IntLib.Negative{kp}, b))
      +p2: {IntLib.int_add(int_pred(IntLib.int_add(IntLib.Negative{kp}, b)), c) ==
            int_pred(IntLib.int_add(IntLib.int_add(IntLib.Negative{kp}, b), c)) : IntLib.Integer} =
        int_add_pred_l(IntLib.int_add(IntLib.Negative{kp}, b), c)
      +p3: {int_pred(IntLib.int_add(IntLib.int_add(IntLib.Negative{kp}, b), c)) ==
            int_pred(IntLib.int_add(IntLib.Negative{kp}, IntLib.int_add(b, c))) : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, x => int_pred(x),
          IntLib.int_add(IntLib.int_add(IntLib.Negative{kp}, b), c),
          IntLib.int_add(IntLib.Negative{kp}, IntLib.int_add(b, c)),
          int_add_assoc(IntLib.Negative{kp}, b, c))
      +p4: {int_pred(IntLib.int_add(IntLib.Negative{kp}, IntLib.int_add(b, c))) ==
            IntLib.int_add(int_pred(IntLib.Negative{kp}), IntLib.int_add(b, c)) : IntLib.Integer} =
        Equal.sym(IntLib.Integer,
          IntLib.int_add(int_pred(IntLib.Negative{kp}), IntLib.int_add(b, c)),
          int_pred(IntLib.int_add(IntLib.Negative{kp}, IntLib.int_add(b, c))),
          int_add_pred_l(IntLib.Negative{kp}, IntLib.int_add(b, c)))
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.int_add(IntLib.Negative{1n+kp}, b), c),
        IntLib.int_add(int_pred(IntLib.int_add(IntLib.Negative{kp}, b)), c),
        IntLib.int_add(IntLib.Negative{1n+kp}, IntLib.int_add(b, c)),
        p1,
        Equal.trans(IntLib.Integer,
          IntLib.int_add(int_pred(IntLib.int_add(IntLib.Negative{kp}, b)), c),
          int_pred(IntLib.int_add(IntLib.int_add(IntLib.Negative{kp}, b), c)),
          IntLib.int_add(IntLib.Negative{1n+kp}, IntLib.int_add(b, c)),
          p2,
          Equal.trans(IntLib.Integer,
            int_pred(IntLib.int_add(IntLib.int_add(IntLib.Negative{kp}, b), c)),
            int_pred(IntLib.int_add(IntLib.Negative{kp}, IntLib.int_add(b, c))),
            IntLib.int_add(IntLib.Negative{1n+kp}, IntLib.int_add(b, c)),
            p3, p4)))

def int_add_left_comm(+a: IntLib.Integer, +b: IntLib.Integer, +c: IntLib.Integer) ->
    {IntLib.int_add(a, IntLib.int_add(b, c)) ==
     IntLib.int_add(b, IntLib.int_add(a, c)) : IntLib.Integer}:
  Equal.trans(IntLib.Integer,
    IntLib.int_add(a, IntLib.int_add(b, c)),
    IntLib.int_add(IntLib.int_add(a, b), c),
    IntLib.int_add(b, IntLib.int_add(a, c)),
    Equal.sym(IntLib.Integer,
      IntLib.int_add(IntLib.int_add(a, b), c),
      IntLib.int_add(a, IntLib.int_add(b, c)),
      int_add_assoc(a, b, c)),
    Equal.trans(IntLib.Integer,
      IntLib.int_add(IntLib.int_add(a, b), c),
      IntLib.int_add(IntLib.int_add(b, a), c),
      IntLib.int_add(b, IntLib.int_add(a, c)),
      Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, c),
        IntLib.int_add(a, b), IntLib.int_add(b, a), int_add_comm(a, b)),
      int_add_assoc(b, a, c)))

def maybe_int_add(+ma: Maybe<&2, IntLib.Integer>, +mb: Maybe<&2, IntLib.Integer>) ->
    Maybe<&2, IntLib.Integer>:
  match ma:
    case None{}: None{}
    case Some{a}:
      match mb:
        case None{}: None{}
        case Some{b}: Some{IntLib.int_add(a, b)}

def maybe_int_add_left_comm(+ma: Maybe<&2, IntLib.Integer>,
    +mb: Maybe<&2, IntLib.Integer>, +mc: Maybe<&2, IntLib.Integer>) ->
    {maybe_int_add(ma, maybe_int_add(mb, mc)) ==
     maybe_int_add(mb, maybe_int_add(ma, mc)) : Maybe<&2, IntLib.Integer>}:
  match ma mb mc:
    case None{} None{} _: {==}
    case None{} Some{_} None{}: {==}
    case None{} Some{_} Some{_}: {==}
    case Some{_} None{} _: {==}
    case Some{_} Some{_} None{}: {==}
    case Some{a} Some{b} Some{c}:
      Equal.cong(IntLib.Integer, Maybe<&2, IntLib.Integer>, x => Some{x},
        IntLib.int_add(a, IntLib.int_add(b, c)),
        IntLib.int_add(b, IntLib.int_add(a, c)),
        int_add_left_comm(a, b, c))

def maybe_int_scale(+k: Nat, +m: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match m:
    case None{}: None{}
    case Some{z}: Some{IntLib.int_mul(IntLib.of_nat(k), z)}

# ---------------------------------------------------------------------------
# 2. Set-reference weighted indicator sum vs occurrence fold & bag multiplicity
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-aggregates~1]
type RefKind is Data:
  SetRef{}
  BagRef{}

# [impl->req~behavioral-integer-aggregates~1]
type RefHead is Data:
  RefHead{+hid: Nat, +tid: Nat}

# [impl->req~behavioral-integer-aggregates~1]
type TargetEntry is Data:
  TargetEntry{+tid: Nat, +val: Maybe<&2, IntLib.Integer>}

def mem_head_target(+tid: Nat, +heads: List<&2, RefHead>) -> Bool:
  match heads:
    case Nil{}: False{}
    case RefHead{_, t} <> rest: Bool.or(NatLib.nat_eq(tid, t), mem_head_target(tid, rest))

def count_head_target(+tid: Nat, +heads: List<&2, RefHead>) -> Nat:
  match heads:
    case Nil{}: 0n
    case RefHead{_, t} <> rest:
      Nat.add(Logic.bool_to_nat(NatLib.nat_eq(tid, t)), count_head_target(tid, rest))

# Set-reference injectivity invariant (`Structural.Keys` for `.referenceSet`).
# [impl->req~behavioral-reference-atoms~1]
def distinct_targets(+heads: List<&2, RefHead>) -> Bool:
  match heads:
    case Nil{}: True{}
    case RefHead{_, t} <> rest:
      Bool.and(Bool.not(mem_head_target(t, rest)), distinct_targets(rest))

def heads_valid_for_kind(+kind: RefKind, +heads: List<&2, RefHead>) -> Bool:
  match kind:
    case SetRef{}: distinct_targets(heads)
    case BagRef{}: True{}

def mem_target_id(+tid: Nat, +targets: List<&2, TargetEntry>) -> Bool:
  match targets:
    case Nil{}: False{}
    case TargetEntry{t, _} <> rest: Bool.or(NatLib.nat_eq(tid, t), mem_target_id(tid, rest))

def nodup_target_ids(+targets: List<&2, TargetEntry>) -> Bool:
  match targets:
    case Nil{}: True{}
    case TargetEntry{t, _} <> rest:
      Bool.and(Bool.not(mem_target_id(t, rest)), nodup_target_ids(rest))

def all_heads_in_targets(+heads: List<&2, RefHead>,
    +targets: List<&2, TargetEntry>) -> Bool:
  match heads:
    case Nil{}: True{}
    case RefHead{_, t} <> rest:
      Bool.and(mem_target_id(t, targets), all_heads_in_targets(rest, targets))

def lookup_step(+eq: Bool, +val: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match eq:
    case True{}: val
    case False{}: rest

def lookup_attr(+tid: Nat, +targets: List<&2, TargetEntry>) -> Maybe<&2, IntLib.Integer>:
  match targets:
    case Nil{}: None{}
    case TargetEntry{t, val} <> rest:
      lookup_step(NatLib.nat_eq(tid, t), val, lookup_attr(tid, rest))

# Occurrence-indexed fold (`Aggregate.Fold.sum.eval` over reference heads).
# [impl->req~behavioral-integer-aggregates~1]
def fold_sum_heads(+heads: List<&2, RefHead>,
    +targets: List<&2, TargetEntry>) -> Maybe<&2, IntLib.Integer>:
  match heads:
    case Nil{}: Some{IntLib.zero()}
    case RefHead{_, t} <> rest:
      maybe_int_add(lookup_attr(t, targets), fold_sum_heads(rest, targets))

def indicator_step(+sel: Bool, +val: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match sel:
    case False{}: rest
    case True{}: maybe_int_add(val, rest)

# D3-partial weighted target-membership indicator sum: unselected targets do NOT
# inspect `val` (so unselected `None{}` never invalidates the sum).
# [impl->req~behavioral-integer-aggregates~1]
def indicator_sum_targets(+targets: List<&2, TargetEntry>,
    +heads: List<&2, RefHead>) -> Maybe<&2, IntLib.Integer>:
  match targets:
    case Nil{}: Some{IntLib.zero()}
    case TargetEntry{t, val} <> rest:
      indicator_step(mem_head_target(t, heads), val, indicator_sum_targets(rest, heads))

def mult_step(+cnt: Nat, +val: Maybe<&2, IntLib.Integer>,
    +rest: Maybe<&2, IntLib.Integer>) -> Maybe<&2, IntLib.Integer>:
  match cnt:
    case 0n: rest
    case 1n+cp: maybe_int_add(maybe_int_scale(1n+cp, val), rest)

# Multiplicity-weighted target sum (exact for bag references).
# [impl->req~behavioral-integer-aggregates~1]
def mult_sum_targets(+targets: List<&2, TargetEntry>,
    +heads: List<&2, RefHead>) -> Maybe<&2, IntLib.Integer>:
  match targets:
    case Nil{}: Some{IntLib.zero()}
    case TargetEntry{t, val} <> rest:
      mult_step(count_head_target(t, heads), val, mult_sum_targets(rest, heads))

# --- Proofs for Section 2 ---

def nat_eq_sym(+a: Nat, +b: Nat) -> {NatLib.nat_eq(a, b) == NatLib.nat_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_eq_sym(ap, bp)

def or_false_left(+a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) ->
    {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: Logic.bool_absurd(h, {True{} == False{} : Bool})

def or_false_right(+a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) ->
    {b == False{} : Bool}:
  match a:
    case False{}: h
    case True{}: Logic.bool_absurd(h, {b == False{} : Bool})

def bool_decide_or(+a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}) ->
    Logic.OrData({a == True{} : Bool}, Logic.And({a == False{} : Bool}, {b == True{} : Bool})):
  match a:
    case True{}: Inl{{==}}
    case False{}: Inr{({==}, h)}

def count_zero_of_not_mem(+tid: Nat, +heads: List<&2, RefHead>,
    +hnm: {mem_head_target(tid, heads) == False{} : Bool}) ->
    {count_head_target(tid, heads) == 0n : Nat}:
  match heads:
    case Nil{}: {==}
    case RefHead{_, t} <> rest:
      +heq: {NatLib.nat_eq(tid, t) == False{} : Bool} =
        or_false_left(NatLib.nat_eq(tid, t), mem_head_target(tid, rest), hnm)
      +hrest: {mem_head_target(tid, rest) == False{} : Bool} =
        or_false_right(NatLib.nat_eq(tid, t), mem_head_target(tid, rest), hnm)
      %Equal.sym(Bool, NatLib.nat_eq(tid, t), False{}, heq) :
        {Nat.add(Logic.bool_to_nat(_), count_head_target(tid, rest)) == 0n : Nat}
      count_zero_of_not_mem(tid, rest, hrest)

def count_distinct_step(+tid: Nat, +t: Nat, +rest: List<&2, RefHead>,
    +eqb: Bool, +heqb: {NatLib.nat_eq(tid, t) == eqb : Bool},
    +hnm: {mem_head_target(t, rest) == False{} : Bool},
    ih: {count_head_target(tid, rest) == Logic.bool_to_nat(mem_head_target(tid, rest)) : Nat}) ->
    {Nat.add(Logic.bool_to_nat(NatLib.nat_eq(tid, t)), count_head_target(tid, rest)) ==
     Logic.bool_to_nat(Bool.or(NatLib.nat_eq(tid, t), mem_head_target(tid, rest))) : Nat}:
  match eqb:
    case True{}:
      %Equal.sym(Bool, NatLib.nat_eq(tid, t), True{}, heqb) :
        {Nat.add(Logic.bool_to_nat(_), count_head_target(tid, rest)) ==
         Logic.bool_to_nat(Bool.or(_, mem_head_target(tid, rest))) : Nat}
      +hteq: {tid == t : Nat} = NatLib.nat_eq_sound(tid, t, heqb)
      +hnm_tid: {mem_head_target(tid, rest) == False{} : Bool} =
        %Equal.sym(Nat, tid, t, hteq) : {mem_head_target(_, rest) == False{} : Bool}
        hnm
      Equal.cong(Nat, Nat, x => 1n+x,
        count_head_target(tid, rest), 0n,
        count_zero_of_not_mem(tid, rest, hnm_tid))
    case False{}:
      %Equal.sym(Bool, NatLib.nat_eq(tid, t), False{}, heqb) :
        {Nat.add(Logic.bool_to_nat(_), count_head_target(tid, rest)) ==
         Logic.bool_to_nat(Bool.or(_, mem_head_target(tid, rest))) : Nat}
      ih

# [proof->req~behavioral-integer-aggregates~1]
def count_head_target_eq_bool_of_distinct(+tid: Nat, +heads: List<&2, RefHead>,
    +hdist: {distinct_targets(heads) == True{} : Bool}) ->
    {count_head_target(tid, heads) == Logic.bool_to_nat(mem_head_target(tid, heads)) : Nat}:
  match heads:
    case Nil{}: {==}
    case RefHead{_, t} <> rest:
      +hnm: {mem_head_target(t, rest) == False{} : Bool} =
        Logic.not_true_to_false(mem_head_target(t, rest),
          Logic.and_left(Bool.not(mem_head_target(t, rest)), distinct_targets(rest), hdist))
      +hrest: {distinct_targets(rest) == True{} : Bool} =
        Logic.and_right(Bool.not(mem_head_target(t, rest)), distinct_targets(rest), hdist)
      count_distinct_step(tid, t, rest, NatLib.nat_eq(tid, t), {==}, hnm,
        count_head_target_eq_bool_of_distinct(tid, rest, hrest))

def indicator_sum_nil(+targets: List<&2, TargetEntry>) ->
    {indicator_sum_targets(targets, Nil{}) == Some{IntLib.zero()} : Maybe<&2, IntLib.Integer>}:
  match targets:
    case Nil{}: {==}
    case TargetEntry{_, _} <> rest: indicator_sum_nil(rest)

def indicator_sum_cons_absent(+targets: List<&2, TargetEntry>, +hid: Nat, +t0: Nat,
    +rest: List<&2, RefHead>,
    +hnm: {mem_target_id(t0, targets) == False{} : Bool}) ->
    {indicator_sum_targets(targets, RefHead{hid, t0} <> rest) ==
     indicator_sum_targets(targets, rest) : Maybe<&2, IntLib.Integer>}:
  match targets:
    case Nil{}: {==}
    case TargetEntry{tid, val} <> ts:
      +heq: {NatLib.nat_eq(t0, tid) == False{} : Bool} =
        or_false_left(NatLib.nat_eq(t0, tid), mem_target_id(t0, ts), hnm)
      +hrest: {mem_target_id(t0, ts) == False{} : Bool} =
        or_false_right(NatLib.nat_eq(t0, tid), mem_target_id(t0, ts), hnm)
      +heq_sym: {NatLib.nat_eq(tid, t0) == False{} : Bool} =
        Equal.trans(Bool, NatLib.nat_eq(tid, t0), NatLib.nat_eq(t0, tid), False{},
          nat_eq_sym(tid, t0), heq)
      %Equal.sym(Bool, NatLib.nat_eq(tid, t0), False{}, heq_sym) :
        {indicator_step(Bool.or(_, mem_head_target(tid, rest)), val,
           indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest)) :
         Maybe<&2, IntLib.Integer>}
      Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>,
        r => indicator_step(mem_head_target(tid, rest), val, r),
        indicator_sum_targets(ts, RefHead{hid, t0} <> rest),
        indicator_sum_targets(ts, rest),
        indicator_sum_cons_absent(ts, hid, t0, rest, hrest))

def indicator_step_comm(+sel: Bool, +val: Maybe<&2, IntLib.Integer>,
    +v0: Maybe<&2, IntLib.Integer>, +rest: Maybe<&2, IntLib.Integer>) ->
    {indicator_step(sel, val, maybe_int_add(v0, rest)) ==
     maybe_int_add(v0, indicator_step(sel, val, rest)) : Maybe<&2, IntLib.Integer>}:
  match sel:
    case False{}: {==}
    case True{}: maybe_int_add_left_comm(val, v0, rest)

def indicator_cons_fresh_dispatch(+hid: Nat, +t0: Nat, +tid: Nat,
    +val: Maybe<&2, IntLib.Integer>, +ts: List<&2, TargetEntry>,
    +rest: List<&2, RefHead>,
    hnd_tid: {mem_target_id(tid, ts) == False{} : Bool},
    hfresh: {mem_head_target(t0, rest) == False{} : Bool},
    branch: Logic.OrData({NatLib.nat_eq(t0, tid) == True{} : Bool},
      Logic.And({NatLib.nat_eq(t0, tid) == False{} : Bool},
        {mem_target_id(t0, ts) == True{} : Bool})),
    ih: @_: {mem_target_id(t0, ts) == True{} : Bool} ->
      {indicator_sum_targets(ts, RefHead{hid, t0} <> rest) ==
       maybe_int_add(lookup_attr(t0, ts), indicator_sum_targets(ts, rest)) :
       Maybe<&2, IntLib.Integer>}) ->
    {indicator_step(Bool.or(NatLib.nat_eq(tid, t0), mem_head_target(tid, rest)), val,
       indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
     maybe_int_add(lookup_step(NatLib.nat_eq(t0, tid), val, lookup_attr(t0, ts)),
       indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))) :
     Maybe<&2, IntLib.Integer>}:
  match branch:
    case Inl{heq}:
      +heqb: {NatLib.nat_eq(t0, tid) == True{} : Bool} = heq
      %Equal.sym(Bool, NatLib.nat_eq(t0, tid), True{}, heqb) :
        {indicator_step(Bool.or(NatLib.nat_eq(tid, t0), mem_head_target(tid, rest)), val,
           indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         maybe_int_add(lookup_step(_, val, lookup_attr(t0, ts)),
           indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))) :
         Maybe<&2, IntLib.Integer>}
      +hteq: {t0 == tid : Nat} = NatLib.nat_eq_sound(t0, tid, heqb)
      +heq_sym: {NatLib.nat_eq(tid, t0) == True{} : Bool} =
        Equal.trans(Bool, NatLib.nat_eq(tid, t0), NatLib.nat_eq(t0, tid), True{},
          nat_eq_sym(tid, t0), heqb)
      +hnm_ts: {mem_target_id(t0, ts) == False{} : Bool} =
        %Equal.sym(Nat, t0, tid, hteq) : {mem_target_id(_, ts) == False{} : Bool}
        hnd_tid
      +hfresh_tid: {mem_head_target(tid, rest) == False{} : Bool} =
        %hteq : {mem_head_target(_, rest) == False{} : Bool}
        hfresh
      %Equal.sym(Bool, NatLib.nat_eq(tid, t0), True{}, heq_sym) :
        {indicator_step(Bool.or(_, mem_head_target(tid, rest)), val,
           indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         maybe_int_add(val,
           indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))) :
         Maybe<&2, IntLib.Integer>}
      %Equal.sym(Bool, mem_head_target(tid, rest), False{}, hfresh_tid) :
        {maybe_int_add(val, indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         maybe_int_add(val, indicator_step(_, val, indicator_sum_targets(ts, rest))) :
         Maybe<&2, IntLib.Integer>}
      Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>,
        r => maybe_int_add(val, r),
        indicator_sum_targets(ts, RefHead{hid, t0} <> rest),
        indicator_sum_targets(ts, rest),
        indicator_sum_cons_absent(ts, hid, t0, rest, hnm_ts))
    case Inr{(heq, hin2)}:
      +heqb: {NatLib.nat_eq(t0, tid) == False{} : Bool} = heq
      %Equal.sym(Bool, NatLib.nat_eq(t0, tid), False{}, heqb) :
        {indicator_step(Bool.or(NatLib.nat_eq(tid, t0), mem_head_target(tid, rest)), val,
           indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         maybe_int_add(lookup_step(_, val, lookup_attr(t0, ts)),
           indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))) :
         Maybe<&2, IntLib.Integer>}
      +heq_sym: {NatLib.nat_eq(tid, t0) == False{} : Bool} =
        Equal.trans(Bool, NatLib.nat_eq(tid, t0), NatLib.nat_eq(t0, tid), False{},
          nat_eq_sym(tid, t0), heqb)
      %Equal.sym(Bool, NatLib.nat_eq(tid, t0), False{}, heq_sym) :
        {indicator_step(Bool.or(_, mem_head_target(tid, rest)), val,
           indicator_sum_targets(ts, RefHead{hid, t0} <> rest)) ==
         maybe_int_add(lookup_attr(t0, ts),
           indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))) :
         Maybe<&2, IntLib.Integer>}
      Equal.trans(Maybe<&2, IntLib.Integer>,
        indicator_step(mem_head_target(tid, rest), val,
          indicator_sum_targets(ts, RefHead{hid, t0} <> rest)),
        indicator_step(mem_head_target(tid, rest), val,
          maybe_int_add(lookup_attr(t0, ts), indicator_sum_targets(ts, rest))),
        maybe_int_add(lookup_attr(t0, ts),
          indicator_step(mem_head_target(tid, rest), val, indicator_sum_targets(ts, rest))),
        Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>,
          r => indicator_step(mem_head_target(tid, rest), val, r),
          indicator_sum_targets(ts, RefHead{hid, t0} <> rest),
          maybe_int_add(lookup_attr(t0, ts), indicator_sum_targets(ts, rest)),
          ih(hin2)),
        indicator_step_comm(mem_head_target(tid, rest), val,
          lookup_attr(t0, ts), indicator_sum_targets(ts, rest)))

def indicator_sum_cons_fresh(+targets: List<&2, TargetEntry>, +hid: Nat, +t0: Nat,
    +rest: List<&2, RefHead>,
    +hnd: {nodup_target_ids(targets) == True{} : Bool},
    +hin: {mem_target_id(t0, targets) == True{} : Bool},
    +hfresh: {mem_head_target(t0, rest) == False{} : Bool}) ->
    {indicator_sum_targets(targets, RefHead{hid, t0} <> rest) ==
     maybe_int_add(lookup_attr(t0, targets), indicator_sum_targets(targets, rest)) :
     Maybe<&2, IntLib.Integer>}:
  match targets:
    case Nil{}:
      Logic.false_eq_true_absurd(hin,
        {Some{IntLib.zero()} == None{} : Maybe<&2, IntLib.Integer>})
    case TargetEntry{tid, val} <> ts:
      +hnd_tid: {mem_target_id(tid, ts) == False{} : Bool} =
        Logic.not_true_to_false(mem_target_id(tid, ts),
          Logic.and_left(Bool.not(mem_target_id(tid, ts)), nodup_target_ids(ts), hnd))
      +hnd_ts: {nodup_target_ids(ts) == True{} : Bool} =
        Logic.and_right(Bool.not(mem_target_id(tid, ts)), nodup_target_ids(ts), hnd)
      indicator_cons_fresh_dispatch(hid, t0, tid, val, ts, rest, hnd_tid, hfresh,
        bool_decide_or(NatLib.nat_eq(t0, tid), mem_target_id(t0, ts), hin),
        hin2 => indicator_sum_cons_fresh(ts, hid, t0, rest, hnd_ts, hin2, hfresh))

# Universal set-reference weighted indicator sum theorem (exact Maybe<&2, Integer>
# agreement on both values and D3 partial definedness).
# [proof->req~behavioral-integer-aggregates~1]
# [proof->req~behavioral-reference-atoms~1]
def set_ref_fold_sum_eq_indicator_sum(+heads: List<&2, RefHead>,
    +targets: List<&2, TargetEntry>,
    +hdist: {distinct_targets(heads) == True{} : Bool},
    +hnd: {nodup_target_ids(targets) == True{} : Bool},
    +hall: {all_heads_in_targets(heads, targets) == True{} : Bool}) ->
    {fold_sum_heads(heads, targets) == indicator_sum_targets(targets, heads) :
     Maybe<&2, IntLib.Integer>}:
  match heads:
    case Nil{}:
      Equal.sym(Maybe<&2, IntLib.Integer>,
        indicator_sum_targets(targets, Nil{}), Some{IntLib.zero()},
        indicator_sum_nil(targets))
    case RefHead{hid, t0} <> rest:
      +hfresh: {mem_head_target(t0, rest) == False{} : Bool} =
        Logic.not_true_to_false(mem_head_target(t0, rest),
          Logic.and_left(Bool.not(mem_head_target(t0, rest)), distinct_targets(rest), hdist))
      +hdist_r: {distinct_targets(rest) == True{} : Bool} =
        Logic.and_right(Bool.not(mem_head_target(t0, rest)), distinct_targets(rest), hdist)
      +hin0: {mem_target_id(t0, targets) == True{} : Bool} =
        Logic.and_left(mem_target_id(t0, targets), all_heads_in_targets(rest, targets), hall)
      +hall_r: {all_heads_in_targets(rest, targets) == True{} : Bool} =
        Logic.and_right(mem_target_id(t0, targets), all_heads_in_targets(rest, targets), hall)
      Equal.trans(Maybe<&2, IntLib.Integer>,
        maybe_int_add(lookup_attr(t0, targets), fold_sum_heads(rest, targets)),
        maybe_int_add(lookup_attr(t0, targets), indicator_sum_targets(targets, rest)),
        indicator_sum_targets(targets, RefHead{hid, t0} <> rest),
        Equal.cong(Maybe<&2, IntLib.Integer>, Maybe<&2, IntLib.Integer>,
          r => maybe_int_add(lookup_attr(t0, targets), r),
          fold_sum_heads(rest, targets),
          indicator_sum_targets(targets, rest),
          set_ref_fold_sum_eq_indicator_sum(rest, targets, hdist_r, hnd, hall_r)),
        Equal.sym(Maybe<&2, IntLib.Integer>,
          indicator_sum_targets(targets, RefHead{hid, t0} <> rest),
          maybe_int_add(lookup_attr(t0, targets), indicator_sum_targets(targets, rest)),
          indicator_sum_cons_fresh(targets, hid, t0, rest, hnd, hin0, hfresh)))

# Unselected `None{}` irrelevance: an unselected head target entry can hold any
# `Maybe<&2, Integer>` (including `None{}`) without affecting `indicator_sum_targets`.
# [proof->req~behavioral-integer-aggregates~1]
def unselected_head_entry_irrelevant(+tid: Nat, +v1: Maybe<&2, IntLib.Integer>,
    +v2: Maybe<&2, IntLib.Integer>, +rest: List<&2, TargetEntry>,
    +heads: List<&2, RefHead>,
    hnm: {mem_head_target(tid, heads) == False{} : Bool}) ->
    {indicator_sum_targets(TargetEntry{tid, v1} <> rest, heads) ==
     indicator_sum_targets(TargetEntry{tid, v2} <> rest, heads) : Maybe<&2, IntLib.Integer>}:
  %Equal.sym(Bool, mem_head_target(tid, heads), False{}, hnm) :
    {indicator_step(_, v1, indicator_sum_targets(rest, heads)) ==
     indicator_step(_, v2, indicator_sum_targets(rest, heads)) : Maybe<&2, IntLib.Integer>}
  {==}

# ---------------------------------------------------------------------------
# 3. Functional-partition duality (`one`/`lone` <-> `owner : T -> Option P`)
# ---------------------------------------------------------------------------

def vec_false(+n: Nat) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{False{}, vec_false(p)}

def singleton_row(+n: Nat, +i: FinLib.At(n)) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: Empty.absurd(FinLib.Vec(Bool, 0n), i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: FinLib.Cell{True{}, vec_false(p)}
        case FinLib.NextIndex{j}: FinLib.Cell{False{}, singleton_row(p, j)}

# [impl->req~behavioral-integer-aggregates~1]
def row_of_owner(+nP: Nat, +own: Maybe<&2, FinLib.At(nP)>) -> FinLib.Vec(Bool, nP):
  match own:
    case None{}: vec_false(nP)
    case Some{s}: singleton_row(nP, s)

def map_next_maybe(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) -> Maybe<&2, FinLib.At(1n+p)>:
  match m:
    case None{}: None{}
    case Some{j}: Some{FinLib.NextIndex{j}}

# [impl->req~behavioral-integer-aggregates~1]
def owner_of_row(+nP: Nat, +row: FinLib.Vec(Bool, nP)) -> Maybe<&2, FinLib.At(nP)>:
  match nP:
    case 0n: None{}
    case 1n+p:
      match row:
        case FinLib.Cell{True{}, _}: Some{FinLib.ZeroIndex{}}
        case FinLib.Cell{False{}, tl}: map_next_maybe(p, owner_of_row(p, tl))

# [impl->req~behavioral-integer-aggregates~1]
def row_is_lone(+nP: Nat, +row: FinLib.Vec(Bool, nP)) -> Bool:
  NatLib.is_le(FinLib.count_true(nP, row), 1n)

# [impl->req~behavioral-integer-aggregates~1]
def row_is_one(+nP: Nat, +row: FinLib.Vec(Bool, nP)) -> Bool:
  NatLib.nat_eq(FinLib.count_true(nP, row), 1n)

def maybe_is_some(-A: Data, +m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

# Item-major lifting across `nT` targets.
def rel_of_owner(+nP: Nat, +nT: Nat,
    +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)) ->
    FinLib.Vec(FinLib.Vec(Bool, nP), nT):
  match nT:
    case 0n: FinLib.VNil{}
    case 1n+q:
      match owners:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{row_of_owner(nP, hd), rel_of_owner(nP, q, tl)}

def owner_of_rel(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)) ->
    FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT):
  match nT:
    case 0n: FinLib.VNil{}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{owner_of_row(nP, hd), owner_of_rel(nP, q, tl)}

def is_lone_partition(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)) -> Bool:
  match nT:
    case 0n: True{}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          Bool.and(row_is_lone(nP, hd), is_lone_partition(nP, q, tl))

def is_one_partition(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT)) -> Bool:
  match nT:
    case 0n: True{}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          Bool.and(row_is_one(nP, hd), is_one_partition(nP, q, tl))

def all_owners_some(+nP: Nat, +nT: Nat,
    +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)) -> Bool:
  match nT:
    case 0n: True{}
    case 1n+q:
      match owners:
        case FinLib.Cell{hd, tl}:
          Bool.and(maybe_is_some(FinLib.At(nP), hd), all_owners_some(nP, q, tl))

# --- Proofs for Section 3 ---

def count_true_vec_false(+n: Nat) -> {FinLib.count_true(n, vec_false(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: count_true_vec_false(p)

def count_true_singleton(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.count_true(n, singleton_row(n, i)) == 1n : Nat}:
  match n:
    case 0n: Empty.absurd({FinLib.count_true(0n, singleton_row(0n, i)) == 1n : Nat}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Nat, x => 1n+x, FinLib.count_true(p, vec_false(p)), 0n,
            count_true_vec_false(p))
        case FinLib.NextIndex{j}: count_true_singleton(p, j)

def count_true_zero_eq_false(+n: Nat, +row: FinLib.Vec(Bool, n),
    hz: {FinLib.count_true(n, row) == 0n : Nat}) ->
    {row == vec_false(n) : FinLib.Vec(Bool, n)}:
  match n:
    case 0n:
      match row:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match row:
        case FinLib.Cell{True{}, tl}:
          NatLib.nat_zero_succ_absurd(FinLib.count_true(p, tl),
            Equal.sym(Nat, 1n+FinLib.count_true(p, tl), 0n, hz),
            {FinLib.Cell{True{}, tl} == FinLib.Cell{False{}, vec_false(p)} : FinLib.Vec(Bool, 1n+p)})
        case FinLib.Cell{False{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{False{}, t}, tl, vec_false(p),
            count_true_zero_eq_false(p, tl, hz))

def le_zero_eq_zero(+k: Nat, h: NatLib.Le(k, 0n)) -> {k == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+kp: Logic.false_eq_true_absurd(h, {1n+kp == 0n : Nat})

def owner_of_vec_false(+n: Nat) ->
    {owner_of_row(n, vec_false(n)) == None{} : Maybe<&2, FinLib.At(n)>}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Maybe<&2, FinLib.At(p)>, Maybe<&2, FinLib.At(1n+p)>,
        m => map_next_maybe(p, m), owner_of_row(p, vec_false(p)), None{},
        owner_of_vec_false(p))

def owner_of_singleton(+n: Nat, +i: FinLib.At(n)) ->
    {owner_of_row(n, singleton_row(n, i)) == Some{i} : Maybe<&2, FinLib.At(n)>}:
  match n:
    case 0n:
      Empty.absurd(
        {owner_of_row(0n, singleton_row(0n, i)) == Some{i} : Maybe<&2, FinLib.At(0n)>}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.cong(Maybe<&2, FinLib.At(p)>, Maybe<&2, FinLib.At(1n+p)>,
            m => map_next_maybe(p, m), owner_of_row(p, singleton_row(p, j)), Some{j},
            owner_of_singleton(p, j))

# [proof->req~behavioral-integer-aggregates~1]
def owner_of_row_of_owner(+nP: Nat, +own: Maybe<&2, FinLib.At(nP)>) ->
    {owner_of_row(nP, row_of_owner(nP, own)) == own : Maybe<&2, FinLib.At(nP)>}:
  match own:
    case None{}: owner_of_vec_false(nP)
    case Some{s}: owner_of_singleton(nP, s)

def row_of_map_next(+p: Nat, +m: Maybe<&2, FinLib.At(p)>) ->
    {row_of_owner(1n+p, map_next_maybe(p, m)) ==
     FinLib.Cell{False{}, row_of_owner(p, m)} : FinLib.Vec(Bool, 1n+p)}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

# [proof->req~behavioral-integer-aggregates~1]
def row_of_owner_of_row(+nP: Nat, +row: FinLib.Vec(Bool, nP),
    hlone: {row_is_lone(nP, row) == True{} : Bool}) ->
    {row_of_owner(nP, owner_of_row(nP, row)) == row : FinLib.Vec(Bool, nP)}:
  match nP:
    case 0n:
      match row:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match row:
        case FinLib.Cell{True{}, tl}:
          Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
            t => FinLib.Cell{True{}, t}, vec_false(p), tl,
            Equal.sym(FinLib.Vec(Bool, p), tl, vec_false(p),
              count_true_zero_eq_false(p, tl, le_zero_eq_zero(FinLib.count_true(p, tl), hlone))))
        case FinLib.Cell{False{}, tl}:
          Equal.trans(FinLib.Vec(Bool, 1n+p),
            row_of_owner(1n+p, map_next_maybe(p, owner_of_row(p, tl))),
            FinLib.Cell{False{}, row_of_owner(p, owner_of_row(p, tl))},
            FinLib.Cell{False{}, tl},
            row_of_map_next(p, owner_of_row(p, tl)),
            Equal.cong(FinLib.Vec(Bool, p), FinLib.Vec(Bool, 1n+p),
              t => FinLib.Cell{False{}, t}, row_of_owner(p, owner_of_row(p, tl)), tl,
              row_of_owner_of_row(p, tl, hlone)))

# [proof->req~behavioral-integer-aggregates~1]
def row_of_owner_is_lone(+nP: Nat, +own: Maybe<&2, FinLib.At(nP)>) ->
    {row_is_lone(nP, row_of_owner(nP, own)) == True{} : Bool}:
  match own:
    case None{}:
      %Equal.sym(Nat, FinLib.count_true(nP, vec_false(nP)), 0n, count_true_vec_false(nP)) :
        {NatLib.is_le(_, 1n) == True{} : Bool}
      {==}
    case Some{s}:
      %Equal.sym(Nat, FinLib.count_true(nP, singleton_row(nP, s)), 1n, count_true_singleton(nP, s)) :
        {NatLib.is_le(_, 1n) == True{} : Bool}
      {==}

# [proof->req~behavioral-integer-aggregates~1]
def row_of_some_is_one(+nP: Nat, +s: FinLib.At(nP)) ->
    {row_is_one(nP, row_of_owner(nP, Some{s})) == True{} : Bool}:
  %Equal.sym(Nat, FinLib.count_true(nP, singleton_row(nP, s)), 1n, count_true_singleton(nP, s)) :
    {NatLib.nat_eq(_, 1n) == True{} : Bool}
  {==}

def maybe_is_some_map_next(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) ->
    {maybe_is_some(FinLib.At(1n+p), map_next_maybe(p, m)) ==
     maybe_is_some(FinLib.At(p), m) : Bool}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

# [proof->req~behavioral-integer-aggregates~1]
def owner_of_row_is_some_of_one(+nP: Nat, +row: FinLib.Vec(Bool, nP),
    hone: {row_is_one(nP, row) == True{} : Bool}) ->
    {maybe_is_some(FinLib.At(nP), owner_of_row(nP, row)) == True{} : Bool}:
  match nP:
    case 0n:
      Logic.false_eq_true_absurd(hone, {False{} == True{} : Bool})
    case 1n+p:
      match row:
        case FinLib.Cell{True{}, _}: {==}
        case FinLib.Cell{False{}, tl}:
          Equal.trans(Bool,
            maybe_is_some(FinLib.At(1n+p), map_next_maybe(p, owner_of_row(p, tl))),
            maybe_is_some(FinLib.At(p), owner_of_row(p, tl)),
            True{},
            maybe_is_some_map_next(p, owner_of_row(p, tl)),
            owner_of_row_is_some_of_one(p, tl, hone))

# Lifted full-partition round-trip laws over arbitrary `nP` bins and `nT` items.
# [proof->req~behavioral-integer-aggregates~1]
def owner_rel_roundtrip(+nP: Nat, +nT: Nat,
    +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)) ->
    {owner_of_rel(nP, nT, rel_of_owner(nP, nT, owners)) == owners :
     FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)}:
  match nT:
    case 0n:
      match owners:
        case FinLib.VNil{}: {==}
    case 1n+q:
      match owners:
        case FinLib.Cell{hd, tl}:
          FinLib.cell_congr(Maybe<&2, FinLib.At(nP)>,
            FinLib.Vec(Maybe<&2, FinLib.At(nP)>, q),
            owner_of_row(nP, row_of_owner(nP, hd)), hd,
            owner_of_rel(nP, q, rel_of_owner(nP, q, tl)), tl,
            owner_of_row_of_owner(nP, hd),
            owner_rel_roundtrip(nP, q, tl))

# [proof->req~behavioral-integer-aggregates~1]
def rel_owner_roundtrip(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT),
    +hlone: {is_lone_partition(nP, nT, rel) == True{} : Bool}) ->
    {rel_of_owner(nP, nT, owner_of_rel(nP, nT, rel)) == rel :
     FinLib.Vec(FinLib.Vec(Bool, nP), nT)}:
  match nT:
    case 0n:
      match rel:
        case FinLib.VNil{}: {==}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          +hhd: {row_is_lone(nP, hd) == True{} : Bool} =
            Logic.and_left(row_is_lone(nP, hd), is_lone_partition(nP, q, tl), hlone)
          +htl: {is_lone_partition(nP, q, tl) == True{} : Bool} =
            Logic.and_right(row_is_lone(nP, hd), is_lone_partition(nP, q, tl), hlone)
          FinLib.cell_congr(FinLib.Vec(Bool, nP),
            FinLib.Vec(FinLib.Vec(Bool, nP), q),
            row_of_owner(nP, owner_of_row(nP, hd)), hd,
            rel_of_owner(nP, q, owner_of_rel(nP, q, tl)), tl,
            row_of_owner_of_row(nP, hd, hhd),
            rel_owner_roundtrip(nP, q, tl, htl))

# [proof->req~behavioral-integer-aggregates~1]
def rel_of_owner_is_lone(+nP: Nat, +nT: Nat,
    +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT)) ->
    {is_lone_partition(nP, nT, rel_of_owner(nP, nT, owners)) == True{} : Bool}:
  match nT:
    case 0n: {==}
    case 1n+q:
      match owners:
        case FinLib.Cell{hd, tl}:
          Logic.and_join(row_is_lone(nP, row_of_owner(nP, hd)),
            is_lone_partition(nP, q, rel_of_owner(nP, q, tl)),
            row_of_owner_is_lone(nP, hd),
            rel_of_owner_is_lone(nP, q, tl))

# [proof->req~behavioral-integer-aggregates~1]
def rel_of_total_owner_is_one(+nP: Nat, +nT: Nat,
    +owners: FinLib.Vec(Maybe<&2, FinLib.At(nP)>, nT),
    hall: {all_owners_some(nP, nT, owners) == True{} : Bool}) ->
    {is_one_partition(nP, nT, rel_of_owner(nP, nT, owners)) == True{} : Bool}:
  match nT:
    case 0n: {==}
    case 1n+q:
      match owners:
        case FinLib.Cell{None{}, tl}:
          Logic.false_eq_true_absurd(hall,
            {Bool.and(row_is_one(nP, vec_false(nP)),
               is_one_partition(nP, q, rel_of_owner(nP, q, tl))) == True{} : Bool})
        case FinLib.Cell{Some{s}, tl}:
          Logic.and_join(row_is_one(nP, row_of_owner(nP, Some{s})),
            is_one_partition(nP, q, rel_of_owner(nP, q, tl)),
            row_of_some_is_one(nP, s),
            rel_of_total_owner_is_one(nP, q, tl, hall))

# [proof->req~behavioral-integer-aggregates~1]
def owner_of_one_is_total(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT),
    +hone: {is_one_partition(nP, nT, rel) == True{} : Bool}) ->
    {all_owners_some(nP, nT, owner_of_rel(nP, nT, rel)) == True{} : Bool}:
  match nT:
    case 0n: {==}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          +hhd: {row_is_one(nP, hd) == True{} : Bool} =
            Logic.and_left(row_is_one(nP, hd), is_one_partition(nP, q, tl), hone)
          +htl: {is_one_partition(nP, q, tl) == True{} : Bool} =
            Logic.and_right(row_is_one(nP, hd), is_one_partition(nP, q, tl), hone)
          Logic.and_join(maybe_is_some(FinLib.At(nP), owner_of_row(nP, hd)),
            all_owners_some(nP, q, owner_of_rel(nP, q, tl)),
            owner_of_row_is_some_of_one(nP, hd, hhd),
            owner_of_one_is_total(nP, q, tl, htl))

def row_is_one_implies_lone(+nP: Nat, +row: FinLib.Vec(Bool, nP),
    hone: {row_is_one(nP, row) == True{} : Bool}) ->
    {row_is_lone(nP, row) == True{} : Bool}:
  +heq: {FinLib.count_true(nP, row) == 1n : Nat} =
    NatLib.nat_eq_sound(FinLib.count_true(nP, row), 1n, hone)
  %Equal.sym(Nat, FinLib.count_true(nP, row), 1n, heq) :
    {NatLib.is_le(_, 1n) == True{} : Bool}
  {==}

# [proof->req~behavioral-integer-aggregates~1]
def is_one_implies_is_lone(+nP: Nat, +nT: Nat,
    +rel: FinLib.Vec(FinLib.Vec(Bool, nP), nT),
    +hone: {is_one_partition(nP, nT, rel) == True{} : Bool}) ->
    {is_lone_partition(nP, nT, rel) == True{} : Bool}:
  match nT:
    case 0n: {==}
    case 1n+q:
      match rel:
        case FinLib.Cell{hd, tl}:
          +hhd: {row_is_one(nP, hd) == True{} : Bool} =
            Logic.and_left(row_is_one(nP, hd), is_one_partition(nP, q, tl), hone)
          +htl: {is_one_partition(nP, q, tl) == True{} : Bool} =
            Logic.and_right(row_is_one(nP, hd), is_one_partition(nP, q, tl), hone)
          Logic.and_join(row_is_lone(nP, hd),
            is_lone_partition(nP, q, tl),
            row_is_one_implies_lone(nP, hd, hhd),
            is_one_implies_is_lone(nP, q, tl, htl))

# ---------------------------------------------------------------------------
# 4. `IrBinPacking` load conservation (`lone` + `Unused` bin, `one` total)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-aggregates~1]
type ItemAssign is Data:
  ItemAssign{+owner: Maybe<&2, Nat>, +weight: IntLib.Integer}

def add_if(+cond: Bool, +w: IntLib.Integer, +acc: IntLib.Integer) -> IntLib.Integer:
  match cond:
    case False{}: acc
    case True{}: IntLib.int_add(w, acc)

# [impl->req~behavioral-integer-aggregates~1]
def bin_load(+b: Nat, +items: List<&2, ItemAssign>) -> IntLib.Integer:
  match items:
    case Nil{}: IntLib.zero()
    case ItemAssign{None{}, _} <> rest: bin_load(b, rest)
    case ItemAssign{Some{ob}, w} <> rest: add_if(NatLib.nat_eq(ob, b), w, bin_load(b, rest))

# [impl->req~behavioral-integer-aggregates~1]
def sum_bin_loads(+bins: List<&2, Nat>, +items: List<&2, ItemAssign>) -> IntLib.Integer:
  match bins:
    case Nil{}: IntLib.zero()
    case b <> bs: IntLib.int_add(bin_load(b, items), sum_bin_loads(bs, items))

# [impl->req~behavioral-integer-aggregates~1]
def assigned_weight(+items: List<&2, ItemAssign>) -> IntLib.Integer:
  match items:
    case Nil{}: IntLib.zero()
    case ItemAssign{None{}, _} <> rest: assigned_weight(rest)
    case ItemAssign{Some{_}, w} <> rest: IntLib.int_add(w, assigned_weight(rest))

# [impl->req~behavioral-integer-aggregates~1]
def unused_weight(+items: List<&2, ItemAssign>) -> IntLib.Integer:
  match items:
    case Nil{}: IntLib.zero()
    case ItemAssign{None{}, w} <> rest: IntLib.int_add(w, unused_weight(rest))
    case ItemAssign{Some{_}, _} <> rest: unused_weight(rest)

# [impl->req~behavioral-integer-aggregates~1]
def total_weight(+items: List<&2, ItemAssign>) -> IntLib.Integer:
  match items:
    case Nil{}: IntLib.zero()
    case ItemAssign{_, w} <> rest: IntLib.int_add(w, total_weight(rest))

# Liveness scoping invariant: every assigned item's owner bin is in live `bins`.
# [impl->req~behavioral-integer-aggregates~1]
def all_owners_in(+bins: List<&2, Nat>, +items: List<&2, ItemAssign>) -> Bool:
  match items:
    case Nil{}: True{}
    case ItemAssign{None{}, _} <> rest: all_owners_in(bins, rest)
    case ItemAssign{Some{ob}, _} <> rest:
      Bool.and(ListLib.mem_nat(ob, bins), all_owners_in(bins, rest))

# Total (`one`) assignment predicate: no item maps to `None{}` (`Unused` bin).
# [impl->req~behavioral-integer-aggregates~1]
def all_assigned(+items: List<&2, ItemAssign>) -> Bool:
  match items:
    case Nil{}: True{}
    case ItemAssign{None{}, _} <> _: False{}
    case ItemAssign{Some{_}, _} <> rest: all_assigned(rest)

# --- Proofs for Section 4 ---

def sum_bin_loads_nil(+bins: List<&2, Nat>) ->
    {sum_bin_loads(bins, Nil{}) == IntLib.zero() : IntLib.Integer}:
  match bins:
    case Nil{}: {==}
    case _ <> bs:
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.zero(), sum_bin_loads(bs, Nil{})),
        sum_bin_loads(bs, Nil{}),
        IntLib.zero(),
        int_add_zero_l(sum_bin_loads(bs, Nil{})),
        sum_bin_loads_nil(bs))

def sum_bin_loads_cons_absent(+bins: List<&2, Nat>, +ob: Nat, +w: IntLib.Integer,
    +rest: List<&2, ItemAssign>,
    +hnm: {ListLib.mem_nat(ob, bins) == False{} : Bool}) ->
    {sum_bin_loads(bins, ItemAssign{Some{ob}, w} <> rest) ==
     sum_bin_loads(bins, rest) : IntLib.Integer}:
  match bins:
    case Nil{}: {==}
    case b <> bs:
      +heq: {NatLib.nat_eq(ob, b) == False{} : Bool} =
        or_false_left(NatLib.nat_eq(ob, b), ListLib.mem_nat(ob, bs), hnm)
      +hrest: {ListLib.mem_nat(ob, bs) == False{} : Bool} =
        or_false_right(NatLib.nat_eq(ob, b), ListLib.mem_nat(ob, bs), hnm)
      %Equal.sym(Bool, NatLib.nat_eq(ob, b), False{}, heq) :
        {IntLib.int_add(add_if(_, w, bin_load(b, rest)),
           sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)) ==
         IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest)) : IntLib.Integer}
      Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(bin_load(b, rest), x),
        sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest),
        sum_bin_loads(bs, rest),
        sum_bin_loads_cons_absent(bs, ob, w, rest, hrest))

def sum_bin_loads_cons_some_dispatch(+ob: Nat, +b: Nat, +bs: List<&2, Nat>,
    +w: IntLib.Integer, +rest: List<&2, ItemAssign>,
    hnd_b: {ListLib.mem_nat(b, bs) == False{} : Bool},
    branch: Logic.OrData({NatLib.nat_eq(ob, b) == True{} : Bool},
      Logic.And({NatLib.nat_eq(ob, b) == False{} : Bool},
        {ListLib.mem_nat(ob, bs) == True{} : Bool})),
    ih: @_: {ListLib.mem_nat(ob, bs) == True{} : Bool} ->
      {sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest) ==
       IntLib.int_add(w, sum_bin_loads(bs, rest)) : IntLib.Integer}) ->
    {IntLib.int_add(add_if(NatLib.nat_eq(ob, b), w, bin_load(b, rest)),
       sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)) ==
     IntLib.int_add(w, IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest))) :
     IntLib.Integer}:
  match branch:
    case Inl{heq}:
      +heqb: {NatLib.nat_eq(ob, b) == True{} : Bool} = heq
      %Equal.sym(Bool, NatLib.nat_eq(ob, b), True{}, heqb) :
        {IntLib.int_add(add_if(_, w, bin_load(b, rest)),
           sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)) ==
         IntLib.int_add(w, IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest))) :
         IntLib.Integer}
      +hobe: {ob == b : Nat} = NatLib.nat_eq_sound(ob, b, heqb)
      +hnm_bs: {ListLib.mem_nat(ob, bs) == False{} : Bool} =
        %Equal.sym(Nat, ob, b, hobe) : {ListLib.mem_nat(_, bs) == False{} : Bool}
        hnd_b
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.int_add(w, bin_load(b, rest)),
          sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)),
        IntLib.int_add(IntLib.int_add(w, bin_load(b, rest)), sum_bin_loads(bs, rest)),
        IntLib.int_add(w, IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest))),
        Equal.cong(IntLib.Integer, IntLib.Integer,
          x => IntLib.int_add(IntLib.int_add(w, bin_load(b, rest)), x),
          sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest),
          sum_bin_loads(bs, rest),
          sum_bin_loads_cons_absent(bs, ob, w, rest, hnm_bs)),
        int_add_assoc(w, bin_load(b, rest), sum_bin_loads(bs, rest)))
    case Inr{(heq, hin2)}:
      +heqb: {NatLib.nat_eq(ob, b) == False{} : Bool} = heq
      %Equal.sym(Bool, NatLib.nat_eq(ob, b), False{}, heqb) :
        {IntLib.int_add(add_if(_, w, bin_load(b, rest)),
           sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)) ==
         IntLib.int_add(w, IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest))) :
         IntLib.Integer}
      Equal.trans(IntLib.Integer,
        IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest)),
        IntLib.int_add(bin_load(b, rest), IntLib.int_add(w, sum_bin_loads(bs, rest))),
        IntLib.int_add(w, IntLib.int_add(bin_load(b, rest), sum_bin_loads(bs, rest))),
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(bin_load(b, rest), x),
          sum_bin_loads(bs, ItemAssign{Some{ob}, w} <> rest),
          IntLib.int_add(w, sum_bin_loads(bs, rest)),
          ih(hin2)),
        int_add_left_comm(bin_load(b, rest), w, sum_bin_loads(bs, rest)))

def sum_bin_loads_cons_some(+bins: List<&2, Nat>, +ob: Nat, +w: IntLib.Integer,
    +rest: List<&2, ItemAssign>,
    +hnd: {ListLib.nodup_nat(bins) == True{} : Bool},
    +hin: {ListLib.mem_nat(ob, bins) == True{} : Bool}) ->
    {sum_bin_loads(bins, ItemAssign{Some{ob}, w} <> rest) ==
     IntLib.int_add(w, sum_bin_loads(bins, rest)) : IntLib.Integer}:
  match bins:
    case Nil{}:
      Logic.false_eq_true_absurd(hin,
        {IntLib.zero() == IntLib.int_add(w, IntLib.zero()) : IntLib.Integer})
    case b <> bs:
      +hnd_b: {ListLib.mem_nat(b, bs) == False{} : Bool} =
        Logic.not_true_to_false(ListLib.mem_nat(b, bs),
          Logic.and_left(Bool.not(ListLib.mem_nat(b, bs)), ListLib.nodup_nat(bs), hnd))
      +hnd_bs: {ListLib.nodup_nat(bs) == True{} : Bool} =
        Logic.and_right(Bool.not(ListLib.mem_nat(b, bs)), ListLib.nodup_nat(bs), hnd)
      sum_bin_loads_cons_some_dispatch(ob, b, bs, w, rest, hnd_b,
        bool_decide_or(NatLib.nat_eq(ob, b), ListLib.mem_nat(ob, bs), hin),
        hin2 => sum_bin_loads_cons_some(bs, ob, w, rest, hnd_bs, hin2))

def sum_bin_loads_cons_none(+bins: List<&2, Nat>, +w: IntLib.Integer,
    +rest: List<&2, ItemAssign>) ->
    {sum_bin_loads(bins, ItemAssign{None{}, w} <> rest) ==
     sum_bin_loads(bins, rest) : IntLib.Integer}:
  match bins:
    case Nil{}: {==}
    case b <> bs:
      Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(bin_load(b, rest), x),
        sum_bin_loads(bs, ItemAssign{None{}, w} <> rest),
        sum_bin_loads(bs, rest),
        sum_bin_loads_cons_none(bs, w, rest))

# Universal `IrBinPacking` partial (`lone`) load conservation:
# `sum_bin_loads(bins, items) == assigned_weight(items)`.
# [proof->req~behavioral-integer-aggregates~1]
def bin_packing_partial_conservation(+bins: List<&2, Nat>,
    +items: List<&2, ItemAssign>,
    +hnd: {ListLib.nodup_nat(bins) == True{} : Bool},
    +hin: {all_owners_in(bins, items) == True{} : Bool}) ->
    {sum_bin_loads(bins, items) == assigned_weight(items) : IntLib.Integer}:
  match items:
    case Nil{}: sum_bin_loads_nil(bins)
    case ItemAssign{None{}, w} <> rest:
      Equal.trans(IntLib.Integer,
        sum_bin_loads(bins, ItemAssign{None{}, w} <> rest),
        sum_bin_loads(bins, rest),
        assigned_weight(rest),
        sum_bin_loads_cons_none(bins, w, rest),
        bin_packing_partial_conservation(bins, rest, hnd, hin))
    case ItemAssign{Some{ob}, w} <> rest:
      +hin0: {ListLib.mem_nat(ob, bins) == True{} : Bool} =
        Logic.and_left(ListLib.mem_nat(ob, bins), all_owners_in(bins, rest), hin)
      +hin_r: {all_owners_in(bins, rest) == True{} : Bool} =
        Logic.and_right(ListLib.mem_nat(ob, bins), all_owners_in(bins, rest), hin)
      Equal.trans(IntLib.Integer,
        sum_bin_loads(bins, ItemAssign{Some{ob}, w} <> rest),
        IntLib.int_add(w, sum_bin_loads(bins, rest)),
        IntLib.int_add(w, assigned_weight(rest)),
        sum_bin_loads_cons_some(bins, ob, w, rest, hnd, hin0),
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(w, x),
          sum_bin_loads(bins, rest), assigned_weight(rest),
          bin_packing_partial_conservation(bins, rest, hnd, hin_r)))

def assigned_plus_unused_eq_total(+items: List<&2, ItemAssign>) ->
    {IntLib.int_add(assigned_weight(items), unused_weight(items)) ==
     total_weight(items) : IntLib.Integer}:
  match items:
    case Nil{}: {==}
    case ItemAssign{None{}, w} <> rest:
      Equal.trans(IntLib.Integer,
        IntLib.int_add(assigned_weight(rest), IntLib.int_add(w, unused_weight(rest))),
        IntLib.int_add(w, IntLib.int_add(assigned_weight(rest), unused_weight(rest))),
        IntLib.int_add(w, total_weight(rest)),
        int_add_left_comm(assigned_weight(rest), w, unused_weight(rest)),
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(w, x),
          IntLib.int_add(assigned_weight(rest), unused_weight(rest)),
          total_weight(rest), assigned_plus_unused_eq_total(rest)))
    case ItemAssign{Some{_}, w} <> rest:
      Equal.trans(IntLib.Integer,
        IntLib.int_add(IntLib.int_add(w, assigned_weight(rest)), unused_weight(rest)),
        IntLib.int_add(w, IntLib.int_add(assigned_weight(rest), unused_weight(rest))),
        IntLib.int_add(w, total_weight(rest)),
        int_add_assoc(w, assigned_weight(rest), unused_weight(rest)),
        Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(w, x),
          IntLib.int_add(assigned_weight(rest), unused_weight(rest)),
          total_weight(rest), assigned_plus_unused_eq_total(rest)))

# Universal `lone` + `Unused` bin conservation:
# `sum_bin_loads(bins, items) + unused_weight(items) == total_weight(items)`.
# [proof->req~behavioral-integer-aggregates~1]
def bin_packing_unused_conservation(+bins: List<&2, Nat>,
    +items: List<&2, ItemAssign>,
    +hnd: {ListLib.nodup_nat(bins) == True{} : Bool},
    +hin: {all_owners_in(bins, items) == True{} : Bool}) ->
    {IntLib.int_add(sum_bin_loads(bins, items), unused_weight(items)) ==
     total_weight(items) : IntLib.Integer}:
  Equal.trans(IntLib.Integer,
    IntLib.int_add(sum_bin_loads(bins, items), unused_weight(items)),
    IntLib.int_add(assigned_weight(items), unused_weight(items)),
    total_weight(items),
    Equal.cong(IntLib.Integer, IntLib.Integer, x => IntLib.int_add(x, unused_weight(items)),
      sum_bin_loads(bins, items), assigned_weight(items),
      bin_packing_partial_conservation(bins, items, hnd, hin)),
    assigned_plus_unused_eq_total(items))

def unused_zero_of_all_assigned(+items: List<&2, ItemAssign>,
    hall: {all_assigned(items) == True{} : Bool}) ->
    {unused_weight(items) == IntLib.zero() : IntLib.Integer}:
  match items:
    case Nil{}: {==}
    case ItemAssign{None{}, w} <> rest:
      Logic.false_eq_true_absurd(hall,
        {IntLib.int_add(w, unused_weight(rest)) == IntLib.zero() : IntLib.Integer})
    case ItemAssign{Some{_}, _} <> rest:
      unused_zero_of_all_assigned(rest, hall)

# Universal `one` (total) bin-packing load conservation:
# `sum_bin_loads(bins, items) == total_weight(items)`.
# [proof->req~behavioral-integer-aggregates~1]
def bin_packing_total_conservation(+bins: List<&2, Nat>,
    +items: List<&2, ItemAssign>,
    +hnd: {ListLib.nodup_nat(bins) == True{} : Bool},
    +hin: {all_owners_in(bins, items) == True{} : Bool},
    +hall: {all_assigned(items) == True{} : Bool}) ->
    {sum_bin_loads(bins, items) == total_weight(items) : IntLib.Integer}:
  +hsum: {IntLib.int_add(sum_bin_loads(bins, items), unused_weight(items)) ==
          total_weight(items) : IntLib.Integer} =
    bin_packing_unused_conservation(bins, items, hnd, hin)
  +hzero: {unused_weight(items) == IntLib.zero() : IntLib.Integer} =
    unused_zero_of_all_assigned(items, hall)
  +h1: {IntLib.int_add(sum_bin_loads(bins, items), IntLib.zero()) ==
        total_weight(items) : IntLib.Integer} =
    %hzero : {IntLib.int_add(sum_bin_loads(bins, items), _) == total_weight(items) : IntLib.Integer}
    hsum
  Equal.trans(IntLib.Integer,
    sum_bin_loads(bins, items),
    IntLib.int_add(sum_bin_loads(bins, items), IntLib.zero()),
    total_weight(items),
    Equal.sym(IntLib.Integer,
      IntLib.int_add(sum_bin_loads(bins, items), IntLib.zero()),
      sum_bin_loads(bins, items), int_add_zero_r(sum_bin_loads(bins, items))),
    h1)

def bin_load_absent_step(+ob: Nat, +b: Nat, +bins: List<&2, Nat>,
    +w: IntLib.Integer, +rest: List<&2, ItemAssign>,
    +eqb: Bool, +heqb: {NatLib.nat_eq(ob, b) == eqb : Bool},
    +hin0: {ListLib.mem_nat(ob, bins) == True{} : Bool},
    +habs: {ListLib.mem_nat(b, bins) == False{} : Bool},
    ih: {bin_load(b, rest) == IntLib.zero() : IntLib.Integer}) ->
    {add_if(NatLib.nat_eq(ob, b), w, bin_load(b, rest)) == IntLib.zero() : IntLib.Integer}:
  match eqb:
    case True{}:
      +heq: {ob == b : Nat} = NatLib.nat_eq_sound(ob, b, heqb)
      +hcontra: {True{} == False{} : Bool} =
        Equal.trans(Bool, True{}, ListLib.mem_nat(b, bins), False{},
          Equal.sym(Bool, ListLib.mem_nat(b, bins), True{},
            %heq : {ListLib.mem_nat(_, bins) == True{} : Bool}
            hin0),
          habs)
      Logic.bool_absurd(hcontra,
        {add_if(NatLib.nat_eq(ob, b), w, bin_load(b, rest)) == IntLib.zero() : IntLib.Integer})
    case False{}:
      %Equal.sym(Bool, NatLib.nat_eq(ob, b), False{}, heqb) :
        {add_if(_, w, bin_load(b, rest)) == IntLib.zero() : IntLib.Integer}
      ih

# Absent (non-live) parent owns no items: its bin load is zero.
# [proof->req~behavioral-integer-aggregates~1]
def bin_load_absent_parent_zero(+bins: List<&2, Nat>, +items: List<&2, ItemAssign>,
    +b: Nat,
    +hin: {all_owners_in(bins, items) == True{} : Bool},
    +habs: {ListLib.mem_nat(b, bins) == False{} : Bool}) ->
    {bin_load(b, items) == IntLib.zero() : IntLib.Integer}:
  match items:
    case Nil{}: {==}
    case ItemAssign{None{}, _} <> rest:
      bin_load_absent_parent_zero(bins, rest, b, hin, habs)
    case ItemAssign{Some{ob}, w} <> rest:
      +hin0: {ListLib.mem_nat(ob, bins) == True{} : Bool} =
        Logic.and_left(ListLib.mem_nat(ob, bins), all_owners_in(bins, rest), hin)
      +hin_r: {all_owners_in(bins, rest) == True{} : Bool} =
        Logic.and_right(ListLib.mem_nat(ob, bins), all_owners_in(bins, rest), hin)
      bin_load_absent_step(ob, b, bins, w, rest, NatLib.nat_eq(ob, b), {==}, hin0, habs,
        bin_load_absent_parent_zero(bins, rest, b, hin_r, habs))

# ---------------------------------------------------------------------------
# 5. Optional-parent guarding boundary (downstream `concatRefs` optional-parent false-UNSAT boundary)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-properties~1]
type OptState is Data:
  OptState{+opt_live: Bool, +item_member: Bool}

# Guarded nested constraint (`Opt ?`: `opt_live -> !item_member`): holds vacuously
# whenever optional parent `Opt` is absent.
# [impl->req~behavioral-properties~1]
def guarded_not_member(+st: OptState) -> Bool:
  match st:
    case OptState{opt_live, item_member}: Logic.imp_bool(opt_live, Bool.not(item_member))

# Buggy unguarded lowering (drops `opt_live` guard and asserts `!item_member` globally).
# [impl->req~behavioral-properties~1]
def unguarded_not_member(+st: OptState) -> Bool:
  match st:
    case OptState{_, item_member}: Bool.not(item_member)

# [proof->req~behavioral-properties~1]
def guarded_vacuous_when_opt_absent(+item_member: Bool) ->
    {guarded_not_member(OptState{False{}, item_member}) == True{} : Bool}:
  {==}

# [proof->req~behavioral-properties~1]
def unguarded_false_unsat_when_item_mandatory(+opt_live: Bool) ->
    {unguarded_not_member(OptState{opt_live, True{}}) == False{} : Bool}:
  {==}
