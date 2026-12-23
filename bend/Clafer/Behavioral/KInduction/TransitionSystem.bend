import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib

# Clafer/Behavioral/KInduction/TransitionSystem: clean Data-first Bend 2
# companion for symbolic transition systems, constructive k-induction over Nat,
# observational congruence, bounded NoInitPath, generalized Buchi l2s,
# captured-previous history, and registered captured-next 1-step edge latches (PR #431).

# ---------------------------------------------------------------------------
# 0. Constructive k-induction soundness over `Nat` (plain and strengthened)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def all_true_bool(+ps: List<&2, Bool>) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> rest: Bool.and(p, all_true_bool(rest))

# Base obligation for depth `k`: every entry at index `< k` holds.
# [impl->req~behavioral-k-induction~1]
def prefix_true(+k: Nat, +ps: List<&2, Bool>) -> Bool:
  match k ps:
    case 0n _: True{}
    case 1n+_ Nil{}: True{}
    case 1n+kp p <> rest: Bool.and(p, prefix_true(kp, rest))

def nth_bool(+ps: List<&2, Bool>, +k: Nat) -> Maybe<&2, Bool>:
  match ps k:
    case Nil{} _: None{}
    case h <> _ 0n: Some{h}
    case _ <> t 1n+kp: nth_bool(t, kp)

def maybe_true_default(+m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}: True{}
    case Some{b}: b

# Inductive step obligation along every `k`-window of `ps`:
# whenever a window's first `k` entries hold, its `k`-th entry (if present) holds.
# [impl->req~behavioral-k-induction~1]
def k_step_holds_along(+k: Nat, +ps: List<&2, Bool>) -> Bool:
  match ps:
    case Nil{}: True{}
    case h <> t:
      Bool.and(
        Logic.imp_bool(prefix_true(k, h <> t), maybe_true_default(nth_bool(h <> t, k))),
        k_step_holds_along(k, t))

def prefix_true_extend(+n: Nat, +xs: List<&2, Bool>,
    +hpref: {prefix_true(n, xs) == True{} : Bool},
    +hnth: {maybe_true_default(nth_bool(xs, n)) == True{} : Bool}) ->
    {prefix_true(1n+n, xs) == True{} : Bool}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n x <> _:
      Logic.and_join(x, True{}, hnth, {==})
    case 1n+_ Nil{}: {==}
    case 1n+np x <> rest:
      +hx: {x == True{} : Bool} = Logic.and_left(x, prefix_true(np, rest), hpref)
      +hrest: {prefix_true(np, rest) == True{} : Bool} = Logic.and_right(x, prefix_true(np, rest), hpref)
      +hext: {prefix_true(1n+np, rest) == True{} : Bool} = prefix_true_extend(np, rest, hrest, hnth)
      Logic.and_join(x, prefix_true(1n+np, rest), hx, hext)

def k_induction_sound_aux(+ps: List<&2, Bool>, +k: Nat,
    +hbase: {prefix_true(k, ps) == True{} : Bool},
    +hstep: {k_step_holds_along(k, ps) == True{} : Bool}) ->
    {all_true_bool(ps) == True{} : Bool}:
  match ps k:
    case Nil{} _: {==}
    case h <> t 0n:
      +hwin: {Logic.imp_bool(True{}, h) == True{} : Bool} =
        Logic.and_left(Logic.imp_bool(True{}, h), k_step_holds_along(0n, t), hstep)
      +hstep_t: {k_step_holds_along(0n, t) == True{} : Bool} =
        Logic.and_right(Logic.imp_bool(True{}, h), k_step_holds_along(0n, t), hstep)
      +ht: {all_true_bool(t) == True{} : Bool} = k_induction_sound_aux(t, 0n, {==}, hstep_t)
      Logic.and_join(h, all_true_bool(t), hwin, ht)
    case h <> t 1n+kp:
      +hwin: {Logic.imp_bool(Bool.and(h, prefix_true(kp, t)), maybe_true_default(nth_bool(t, kp))) == True{} : Bool} =
        Logic.and_left(
          Logic.imp_bool(Bool.and(h, prefix_true(kp, t)), maybe_true_default(nth_bool(t, kp))),
          k_step_holds_along(1n+kp, t), hstep)
      +hstep_t: {k_step_holds_along(1n+kp, t) == True{} : Bool} =
        Logic.and_right(
          Logic.imp_bool(Bool.and(h, prefix_true(kp, t)), maybe_true_default(nth_bool(t, kp))),
          k_step_holds_along(1n+kp, t), hstep)
      +hnth: {maybe_true_default(nth_bool(t, kp)) == True{} : Bool} =
        Logic.imp_sound(Bool.and(h, prefix_true(kp, t)), maybe_true_default(nth_bool(t, kp)), hwin, hbase)
      +hh: {h == True{} : Bool} = Logic.and_left(h, prefix_true(kp, t), hbase)
      +hpt: {prefix_true(kp, t) == True{} : Bool} = Logic.and_right(h, prefix_true(kp, t), hbase)
      +hbase_t: {prefix_true(1n+kp, t) == True{} : Bool} = prefix_true_extend(kp, t, hpt, hnth)
      +ht: {all_true_bool(t) == True{} : Bool} = k_induction_sound_aux(t, 1n+kp, hbase_t, hstep_t)
      Logic.and_join(h, all_true_bool(t), hh, ht)

# Constructive k-induction soundness over arbitrary depth `k : Nat` and
# arbitrary finite trace prefix `ps : List<&2, Bool>`.
# [proof->req~behavioral-k-induction~1]
def k_induction_sound(+k: Nat, +ps: List<&2, Bool>,
    +hbase: {prefix_true(k, ps) == True{} : Bool},
    +hstep: {k_step_holds_along(k, ps) == True{} : Bool}) ->
    {all_true_bool(ps) == True{} : Bool}:
  k_induction_sound_aux(ps, k, hbase, hstep)

# Strengthened k-induction with auxiliary lemma `L`: proving `P && L` by
# k-induction yields `P` across the entire trace.
# [impl->req~behavioral-k-induction~1]
type PairBool is Data:
  PairBool{+p: Bool, +l: Bool}

def proj_p(+xs: List<&2, PairBool>) -> List<&2, Bool>:
  match xs:
    case Nil{}: Nil{}
    case PairBool{p, _} <> rest: p <> proj_p(rest)

def proj_both(+xs: List<&2, PairBool>) -> List<&2, Bool>:
  match xs:
    case Nil{}: Nil{}
    case PairBool{p, l} <> rest: Bool.and(p, l) <> proj_both(rest)

def all_true_both_implies_p(+xs: List<&2, PairBool>,
    +hboth: {all_true_bool(proj_both(xs)) == True{} : Bool}) ->
    {all_true_bool(proj_p(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case PairBool{p, l} <> rest:
      +hpl: {Bool.and(p, l) == True{} : Bool} =
        Logic.and_left(Bool.and(p, l), all_true_bool(proj_both(rest)), hboth)
      +hrest: {all_true_bool(proj_both(rest)) == True{} : Bool} =
        Logic.and_right(Bool.and(p, l), all_true_bool(proj_both(rest)), hboth)
      +hp: {p == True{} : Bool} = Logic.and_left(p, l, hpl)
      Logic.and_join(p, all_true_bool(proj_p(rest)), hp, all_true_both_implies_p(rest, hrest))

# [proof->req~behavioral-k-induction~1]
def k_induction_strengthened(+k: Nat, +xs: List<&2, PairBool>,
    +hbase: {prefix_true(k, proj_both(xs)) == True{} : Bool},
    +hstep: {k_step_holds_along(k, proj_both(xs)) == True{} : Bool}) ->
    {all_true_bool(proj_p(xs)) == True{} : Bool}:
  all_true_both_implies_p(xs, k_induction_sound(k, proj_both(xs), hbase, hstep))

# ---------------------------------------------------------------------------
# 1. Unbounded Int counter (`x0 = 0, x' = x + 1`): 1-induction and no-lasso
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def counter_init(+x: IntLib.Integer) -> Bool:
  IntLib.int_eq(x, IntLib.zero())

def counter_trans(+x: IntLib.Integer, +x_next: IntLib.Integer) -> Bool:
  IntLib.int_eq(x_next, IntLib.int_add(x, IntLib.one()))

def counter_step(+x: IntLib.Integer) -> IntLib.Integer:
  IntLib.int_add(x, IntLib.one())

# Iterated transition state of `counterTS` starting at `0`.
# [impl->req~behavioral-k-induction~1]
def counter_state(+t: Nat) -> IntLib.Integer:
  match t:
    case 0n: IntLib.zero()
    case 1n+p: counter_step(counter_state(p))

def counter_is_path_from(+rest: List<&2, IntLib.Integer>, +x: IntLib.Integer) -> Bool:
  match rest:
    case Nil{}: True{}
    case y <> tail: Bool.and(counter_trans(x, y), counter_is_path_from(tail, y))

def counter_is_init_path(+path: List<&2, IntLib.Integer>) -> Bool:
  match path:
    case Nil{}: True{}
    case x <> rest: Bool.and(counter_init(x), counter_is_path_from(rest, x))

def all_int_nonneg(+path: List<&2, IntLib.Integer>) -> Bool:
  match path:
    case Nil{}: True{}
    case x <> rest: Bool.and(IntLib.int_le_bool(IntLib.zero(), x), all_int_nonneg(rest))

# Genuine 1-induction step over unbounded `IntLib.Integer`:
# `0 <= x` and `x' == x + 1` implies `0 <= x'`.
# [proof->req~behavioral-k-induction~1]
def counter_step_nonneg(+x: IntLib.Integer, +x_next: IntLib.Integer,
    hx: {IntLib.int_le_bool(IntLib.zero(), x) == True{} : Bool},
    htr: {counter_trans(x, x_next) == True{} : Bool}) ->
    {IntLib.int_le_bool(IntLib.zero(), x_next) == True{} : Bool}:
  match x:
    case IntLib.Nonnegative{n}:
      +heq: {x_next == IntLib.Nonnegative{Nat.add(n, 1n)} : IntLib.Integer} =
        IntLib.int_eq_sound(x_next, IntLib.Nonnegative{Nat.add(n, 1n)}, htr)
      %Equal.sym(IntLib.Integer, x_next, IntLib.Nonnegative{Nat.add(n, 1n)}, heq) :
        {IntLib.int_le_bool(IntLib.zero(), _) == True{} : Bool}
      {==}
    case IntLib.Negative{_}:
      Logic.false_eq_true_absurd(hx, {IntLib.int_le_bool(IntLib.zero(), x_next) == True{} : Bool})

def counter_path_from_nonneg(+rest: List<&2, IntLib.Integer>, +x: IntLib.Integer,
    +hx: {IntLib.int_le_bool(IntLib.zero(), x) == True{} : Bool},
    +hp: {counter_is_path_from(rest, x) == True{} : Bool}) ->
    {all_int_nonneg(x <> rest) == True{} : Bool}:
  match rest:
    case Nil{}:
      Logic.and_join(IntLib.int_le_bool(IntLib.zero(), x), True{}, hx, {==})
    case y <> tail:
      +htr: {counter_trans(x, y) == True{} : Bool} =
        Logic.and_left(counter_trans(x, y), counter_is_path_from(tail, y), hp)
      +hpt: {counter_is_path_from(tail, y) == True{} : Bool} =
        Logic.and_right(counter_trans(x, y), counter_is_path_from(tail, y), hp)
      +hy: {IntLib.int_le_bool(IntLib.zero(), y) == True{} : Bool} =
        counter_step_nonneg(x, y, hx, htr)
      +htail: {all_int_nonneg(y <> tail) == True{} : Bool} =
        counter_path_from_nonneg(tail, y, hy, hpt)
      Logic.and_join(IntLib.int_le_bool(IntLib.zero(), x), all_int_nonneg(y <> tail), hx, htail)

# Every valid finite initial path of `counterTS` satisfies `x >= 0` at every state.
# [proof->req~behavioral-k-induction~1]
def counter_path_nonneg(+path: List<&2, IntLib.Integer>,
    +hinit: {counter_is_init_path(path) == True{} : Bool}) ->
    {all_int_nonneg(path) == True{} : Bool}:
  match path:
    case Nil{}: {==}
    case x <> rest:
      +hx0: {counter_init(x) == True{} : Bool} =
        Logic.and_left(counter_init(x), counter_is_path_from(rest, x), hinit)
      +hp: {counter_is_path_from(rest, x) == True{} : Bool} =
        Logic.and_right(counter_init(x), counter_is_path_from(rest, x), hinit)
      +heq0: {x == IntLib.zero() : IntLib.Integer} = IntLib.int_eq_sound(x, IntLib.zero(), hx0)
      +hx_nonneg: {IntLib.int_le_bool(IntLib.zero(), x) == True{} : Bool} =
        Equal.cong(IntLib.Integer, Bool, v => IntLib.int_le_bool(IntLib.zero(), v), x, IntLib.zero(), heq0)
      counter_path_from_nonneg(rest, x, hx_nonneg, hp)

def nat_add_one(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n,
    NatLib.add_succ_r(n, 0n),
    Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 0n), n, NatLib.add_zero_r(n)))

# Inductive characterization of the iterated counter transition `counter_state(t) == of_nat(t)`.
# [proof->req~behavioral-k-induction~1]
def counter_state_eq_of_nat(+t: Nat) -> {counter_state(t) == IntLib.of_nat(t) : IntLib.Integer}:
  match t:
    case 0n: {==}
    case 1n+p:
      +ih: {counter_state(p) == IntLib.of_nat(p) : IntLib.Integer} = counter_state_eq_of_nat(p)
      +hstep: {counter_step(counter_state(p)) == IntLib.Nonnegative{Nat.add(p, 1n)} : IntLib.Integer} =
        Equal.cong(IntLib.Integer, IntLib.Integer, v => counter_step(v), counter_state(p), IntLib.of_nat(p), ih)
      Equal.trans(IntLib.Integer, counter_step(counter_state(p)),
        IntLib.Nonnegative{Nat.add(p, 1n)}, IntLib.Nonnegative{1n+p},
        hstep,
        Equal.cong(Nat, IntLib.Integer, n => IntLib.Nonnegative{n}, Nat.add(p, 1n), 1n+p, nat_add_one(p)))

# 1-induction invariant `x >= 0` across all `t : Nat` on unbounded `Integer`.
# [proof->req~behavioral-k-induction~1]
def counter_nonneg(+t: Nat) ->
    {IntLib.int_le_bool(IntLib.zero(), counter_state(t)) == True{} : Bool}:
  Equal.cong(IntLib.Integer, Bool, v => IntLib.int_le_bool(IntLib.zero(), v),
    counter_state(t), IntLib.of_nat(t), counter_state_eq_of_nat(t))

def nat_eq_add_succ_false(+pref: Nat, +cyc: Nat) ->
    {NatLib.nat_eq(Nat.add(pref, 1n+cyc), pref) == False{} : Bool}:
  match pref:
    case 0n: {==}
    case 1n+pp: nat_eq_add_succ_false(pp, cyc)

# No lasso of any `(pref, cyc)` exists on `counterTS`.
# [proof->req~behavioral-k-induction~1]
def counter_no_lasso(+pref: Nat, +cyc: Nat) ->
    {IntLib.int_eq(counter_state(Nat.add(pref, 1n+cyc)), counter_state(pref)) == False{} : Bool}:
  +h1: {counter_state(Nat.add(pref, 1n+cyc)) == IntLib.of_nat(Nat.add(pref, 1n+cyc)) : IntLib.Integer} =
    counter_state_eq_of_nat(Nat.add(pref, 1n+cyc))
  +h2: {counter_state(pref) == IntLib.of_nat(pref) : IntLib.Integer} =
    counter_state_eq_of_nat(pref)
  Equal.trans(Bool,
    IntLib.int_eq(counter_state(Nat.add(pref, 1n+cyc)), counter_state(pref)),
    IntLib.int_eq(IntLib.of_nat(Nat.add(pref, 1n+cyc)), IntLib.of_nat(pref)),
    False{},
    Equal.trans(Bool,
      IntLib.int_eq(counter_state(Nat.add(pref, 1n+cyc)), counter_state(pref)),
      IntLib.int_eq(IntLib.of_nat(Nat.add(pref, 1n+cyc)), counter_state(pref)),
      IntLib.int_eq(IntLib.of_nat(Nat.add(pref, 1n+cyc)), IntLib.of_nat(pref)),
      Equal.cong(IntLib.Integer, Bool, v => IntLib.int_eq(v, counter_state(pref)),
        counter_state(Nat.add(pref, 1n+cyc)), IntLib.of_nat(Nat.add(pref, 1n+cyc)), h1),
      Equal.cong(IntLib.Integer, Bool, v => IntLib.int_eq(IntLib.of_nat(Nat.add(pref, 1n+cyc)), v),
        counter_state(pref), IntLib.of_nat(pref), h2)),
    nat_eq_add_succ_false(pref, cyc))

# ---------------------------------------------------------------------------
# 2. Unreachable self-loop (`loopTS`): SimplePath 2-induction vs plain step
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type LoopState is Data:
  InitOk{}
  UnreachLoop{}
  Bad{}

def loop_eq(+a: LoopState, +b: LoopState) -> Bool:
  match a b:
    case InitOk{} InitOk{}: True{}
    case UnreachLoop{} UnreachLoop{}: True{}
    case Bad{} Bad{}: True{}
    case _ _: False{}

def loop_init(+s: LoopState) -> Bool:
  match s:
    case InitOk{}: True{}
    case _: False{}

def loop_trans(+a: LoopState, +b: LoopState) -> Bool:
  match a b:
    case InitOk{} InitOk{}: True{}
    case UnreachLoop{} UnreachLoop{}: True{}
    case UnreachLoop{} Bad{}: True{}
    case _ _: False{}

def loop_ok(+s: LoopState) -> Bool:
  match s:
    case InitOk{}: True{}
    case UnreachLoop{}: True{}
    case Bad{}: False{}

def all_loop_states() -> List<&2, LoopState>:
  [InitOk{}, UnreachLoop{}, Bad{}]

def loop_base0_for(+xs: List<&2, LoopState>) -> Bool:
  match xs:
    case Nil{}: True{}
    case s0 <> rest:
      Bool.and(Logic.imp_bool(loop_init(s0), loop_ok(s0)), loop_base0_for(rest))

def loop_base1_inner(+s0: LoopState, +ys: List<&2, LoopState>) -> Bool:
  match ys:
    case Nil{}: True{}
    case s1 <> rest:
      Bool.and(
        Logic.imp_bool(Bool.and(loop_init(s0), loop_trans(s0, s1)), loop_ok(s1)),
        loop_base1_inner(s0, rest))

def loop_base1_for(+xs: List<&2, LoopState>) -> Bool:
  match xs:
    case Nil{}: True{}
    case s0 <> rest:
      Bool.and(loop_base1_inner(s0, all_loop_states()), loop_base1_for(rest))

def loop_base2_holds() -> Bool:
  Bool.and(loop_base0_for(all_loop_states()), loop_base1_for(all_loop_states()))

def loop_plain_step1_inner(+s0: LoopState, +ys: List<&2, LoopState>) -> Bool:
  match ys:
    case Nil{}: True{}
    case s1 <> rest:
      Bool.and(
        Logic.imp_bool(Bool.and(loop_trans(s0, s1), loop_ok(s0)), loop_ok(s1)),
        loop_plain_step1_inner(s0, rest))

def loop_plain_step1_for(+xs: List<&2, LoopState>) -> Bool:
  match xs:
    case Nil{}: True{}
    case s0 <> rest:
      Bool.and(loop_plain_step1_inner(s0, all_loop_states()), loop_plain_step1_for(rest))

# Exhaustive check of plain 1-induction step over all 9 pairs `(s0, s1) in LoopState^2`.
def loop_plain_step1_holds() -> Bool:
  loop_plain_step1_for(all_loop_states())

def loop_simple_step2_inner2(+s0: LoopState, +s1: LoopState, +zs: List<&2, LoopState>) -> Bool:
  match zs:
    case Nil{}: True{}
    case s2 <> rest:
      +hpath: Bool = Bool.and(loop_trans(s0, s1), loop_trans(s1, s2))
      +hsimp: Bool = Bool.and(Bool.not(loop_eq(s0, s1)),
        Bool.and(Bool.not(loop_eq(s1, s2)), Bool.not(loop_eq(s0, s2))))
      +hprev: Bool = Bool.and(loop_ok(s0), loop_ok(s1))
      Bool.and(
        Logic.imp_bool(Bool.and(hpath, Bool.and(hsimp, hprev)), loop_ok(s2)),
        loop_simple_step2_inner2(s0, s1, rest))

def loop_simple_step2_inner1(+s0: LoopState, +ys: List<&2, LoopState>) -> Bool:
  match ys:
    case Nil{}: True{}
    case s1 <> rest:
      Bool.and(loop_simple_step2_inner2(s0, s1, all_loop_states()),
        loop_simple_step2_inner1(s0, rest))

def loop_simple_step2_for(+xs: List<&2, LoopState>) -> Bool:
  match xs:
    case Nil{}: True{}
    case s0 <> rest:
      Bool.and(loop_simple_step2_inner1(s0, all_loop_states()), loop_simple_step2_for(rest))

# Exhaustive check of base (`m < 2`) and `SimplePath` 2-induction step over all
# 27 triples `(s0, s1, s2) in LoopState^3`.
def loop_simple_step2_holds() -> Bool:
  Bool.and(loop_base2_holds(), loop_simple_step2_for(all_loop_states()))

# SimplePath 2-induction step on `loopTS`: `ht0`, `ht1`, and `hsimp` (`s0 != s1`)
# already have no satisfying 2-step path, so `loop_ok(s2)` holds vacuously
# (even without requiring `loop_ok(s0)` or `loop_ok(s1)`).
# [proof->req~behavioral-k-induction~1]
def loop_simple_step2_sound(+s0: LoopState, +s1: LoopState, +s2: LoopState,
    ht0: {loop_trans(s0, s1) == True{} : Bool},
    ht1: {loop_trans(s1, s2) == True{} : Bool},
    hsimp: {loop_eq(s0, s1) == False{} : Bool}) ->
    {loop_ok(s2) == True{} : Bool}:
  match s0 s1 s2:
    case InitOk{} InitOk{} _:
      Logic.bool_absurd(hsimp, {loop_ok(s2) == True{} : Bool})
    case InitOk{} UnreachLoop{} _:
      Logic.false_eq_true_absurd(ht0, {loop_ok(s2) == True{} : Bool})
    case InitOk{} Bad{} _:
      Logic.false_eq_true_absurd(ht0, {loop_ok(s2) == True{} : Bool})
    case UnreachLoop{} InitOk{} _:
      Logic.false_eq_true_absurd(ht0, {loop_ok(s2) == True{} : Bool})
    case UnreachLoop{} UnreachLoop{} _:
      Logic.bool_absurd(hsimp, {loop_ok(s2) == True{} : Bool})
    case UnreachLoop{} Bad{} _:
      Logic.false_eq_true_absurd(ht1, {loop_ok(s2) == True{} : Bool})
    case Bad{} _ _:
      Logic.false_eq_true_absurd(ht0, {loop_ok(s2) == True{} : Bool})

# ---------------------------------------------------------------------------
# 3. Absent-slot observational congruence (`slotRefTS`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type SlotRefState is Data:
  SlotRefState{alive: Bool, ref: IntLib.Integer}

def slot_obs(+s: SlotRefState) -> Maybe<&2, IntLib.Integer>:
  match s:
    case SlotRefState{False{}, _}: None{}
    case SlotRefState{True{}, r}: Some{r}

def slot_init(+s: SlotRefState) -> Bool:
  match s:
    case SlotRefState{False{}, _}: False{}
    case SlotRefState{True{}, r}: IntLib.int_eq(r, IntLib.zero())

def slot_trans(+s: SlotRefState, +s_next: SlotRefState) -> Bool:
  match s s_next:
    case SlotRefState{True{}, _} SlotRefState{True{}, r1}: IntLib.int_eq(r1, IntLib.zero())
    case SlotRefState{True{}, _} SlotRefState{False{}, _}: False{}
    case SlotRefState{False{}, _} SlotRefState{False{}, _}: True{}
    case SlotRefState{False{}, _} SlotRefState{True{}, r1}: IntLib.int_eq(r1, IntLib.one())

def slot_prop(+s: SlotRefState) -> Bool:
  match s:
    case SlotRefState{False{}, _}: True{}
    case SlotRefState{True{}, r}: IntLib.int_eq(r, IntLib.zero())

# Equal `slot_obs` (collapsing arbitrary dead `Integer` payloads to `None{}`)
# preserves `slot_prop` identically (`ObsCongruence.pred`).
# [proof->req~behavioral-k-induction~1]
def slot_obs_congruence_prop(+s1: SlotRefState, +s2: SlotRefState,
    heq: {IntLib.maybe_int_eq(slot_obs(s1), slot_obs(s2)) == True{} : Bool}) ->
    {slot_prop(s1) == slot_prop(s2) : Bool}:
  match s1 s2:
    case SlotRefState{False{}, _} SlotRefState{False{}, _}: {==}
    case SlotRefState{False{}, _} SlotRefState{True{}, _}:
      Logic.false_eq_true_absurd(heq, {True{} == slot_prop(s2) : Bool})
    case SlotRefState{True{}, _} SlotRefState{False{}, _}:
      Logic.false_eq_true_absurd(heq, {slot_prop(s1) == True{} : Bool})
    case SlotRefState{True{}, r1} SlotRefState{True{}, r2}:
      +hr: {r1 == r2 : IntLib.Integer} = IntLib.int_eq_sound(r1, r2, heq)
      %hr : {IntLib.int_eq(r1, IntLib.zero()) == IntLib.int_eq(_, IntLib.zero()) : Bool}
      {==}

# Equal `slot_obs` preserves `slot_trans` identically (`ObsCongruence.trans`).
# [proof->req~behavioral-k-induction~1]
def slot_obs_congruence_trans(+s1: SlotRefState, +s2: SlotRefState, +s_next: SlotRefState,
    heq: {IntLib.maybe_int_eq(slot_obs(s1), slot_obs(s2)) == True{} : Bool}) ->
    {slot_trans(s1, s_next) == slot_trans(s2, s_next) : Bool}:
  match s1 s2 s_next:
    case SlotRefState{False{}, _} SlotRefState{False{}, _} SlotRefState{False{}, _}: {==}
    case SlotRefState{False{}, _} SlotRefState{False{}, _} SlotRefState{True{}, _}: {==}
    case SlotRefState{False{}, _} SlotRefState{True{}, _} _:
      Logic.false_eq_true_absurd(heq, {slot_trans(s1, s_next) == slot_trans(s2, s_next) : Bool})
    case SlotRefState{True{}, _} SlotRefState{False{}, _} _:
      Logic.false_eq_true_absurd(heq, {slot_trans(s1, s_next) == slot_trans(s2, s_next) : Bool})
    case SlotRefState{True{}, _} SlotRefState{True{}, _} SlotRefState{False{}, _}: {==}
    case SlotRefState{True{}, _} SlotRefState{True{}, _} SlotRefState{True{}, _}: {==}

# Observationally simple 2-induction step on `slotRefTS` over unbounded `Integer` payloads:
# collapsing dead references into `None{}` rules out `(False, r0) -> (False, r1) -> (True, 1)`.
# [proof->req~behavioral-k-induction~1]
def slot_obs_simple_step2_sound(+s0: SlotRefState, +s1: SlotRefState, +s2: SlotRefState,
    ht0: {slot_trans(s0, s1) == True{} : Bool},
    ht1: {slot_trans(s1, s2) == True{} : Bool},
    hsimp: {IntLib.maybe_int_eq(slot_obs(s0), slot_obs(s1)) == False{} : Bool}) ->
    {slot_prop(s2) == True{} : Bool}:
  match s0 s1 s2:
    case SlotRefState{True{}, _} SlotRefState{True{}, _} SlotRefState{True{}, _}: ht1
    case SlotRefState{True{}, _} SlotRefState{True{}, _} SlotRefState{False{}, _}: {==}
    case SlotRefState{True{}, _} SlotRefState{False{}, _} _:
      Logic.false_eq_true_absurd(ht0, {slot_prop(s2) == True{} : Bool})
    case SlotRefState{False{}, _} SlotRefState{False{}, _} _:
      Logic.bool_absurd(hsimp, {slot_prop(s2) == True{} : Bool})
    case SlotRefState{False{}, _} SlotRefState{True{}, _} SlotRefState{True{}, _}: ht1
    case SlotRefState{False{}, _} SlotRefState{True{}, _} SlotRefState{False{}, _}: {==}

# ---------------------------------------------------------------------------
# 4. Generalized Buchi `l2s` product (`buchiTrapTS` & `buchiReturnInfTS`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type BuchiSt is Data:
  BOk{}
  BGoal{}
  BTrap{}

def buchi_eq(+a: BuchiSt, +b: BuchiSt) -> Bool:
  match a b:
    case BOk{} BOk{}: True{}
    case BGoal{} BGoal{}: True{}
    case BTrap{} BTrap{}: True{}
    case _ _: False{}

def maybe_buchi_eq(+a: Maybe<&2, BuchiSt>, +b: Maybe<&2, BuchiSt>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: buchi_eq(x, y)
    case _ _: False{}

# Infinite-state product `Fin 3 x Int` matching Lean's `buchiReturnInfTS`.
# [impl->req~behavioral-k-induction~1]
type BuchiInfState is Data:
  BuchiInfState{+st: BuchiSt, +dead: IntLib.Integer}

def buchi_inf_obs(+p: BuchiInfState) -> BuchiSt:
  match p:
    case BuchiInfState{st, _}: st

def buchi_trap_trans(+a: BuchiSt, +b: BuchiSt) -> Bool:
  match a b:
    case BOk{} BGoal{}: True{}
    case BOk{} BTrap{}: True{}
    case BGoal{} BOk{}: True{}
    case BTrap{} BTrap{}: True{}
    case _ _: False{}

def buchi_return_trans(+a: BuchiSt, +b: BuchiSt) -> Bool:
  match a b:
    case BOk{} BGoal{}: True{}
    case BOk{} BTrap{}: True{}
    case BGoal{} BOk{}: True{}
    case BTrap{} BGoal{}: True{}
    case _ _: False{}

def buchi_return_inf_init(+p: BuchiInfState) -> Bool:
  match p:
    case BuchiInfState{st, dead}:
      Bool.and(buchi_eq(st, BOk{}), IntLib.int_eq(dead, IntLib.zero()))

def buchi_return_inf_trans(+p: BuchiInfState, +q: BuchiInfState) -> Bool:
  match p q:
    case BuchiInfState{s1, _} BuchiInfState{s2, _}:
      buchi_return_trans(s1, s2)

def buchi_fair(+s: BuchiSt) -> Bool:
  match s:
    case BGoal{}: True{}
    case _: False{}

def buchi_viol(+s: BuchiSt) -> Bool:
  match s:
    case BTrap{}: True{}
    case _: False{}

# `FairObsCongruence` on infinite-state `buchiReturnInfTS`: equal `buchi_inf_obs`
# preserves transitions, violation, and fairness regardless of the dead `Integer` slot.
# [proof->req~behavioral-k-induction~1]
def buchi_return_inf_fair_obs_congruence(+p1: BuchiInfState, +p2: BuchiInfState, +q: BuchiInfState,
    heq: {buchi_eq(buchi_inf_obs(p1), buchi_inf_obs(p2)) == True{} : Bool}) ->
    Logic.And(
      {buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
      Logic.And(
        {buchi_viol(buchi_inf_obs(p1)) == buchi_viol(buchi_inf_obs(p2)) : Bool},
        {buchi_fair(buchi_inf_obs(p1)) == buchi_fair(buchi_inf_obs(p2)) : Bool})):
  match p1 p2 q:
    case BuchiInfState{BOk{}, _} BuchiInfState{BOk{}, _} BuchiInfState{_, _}: ({==}, ({==}, {==}))
    case BuchiInfState{BGoal{}, _} BuchiInfState{BGoal{}, _} BuchiInfState{_, _}: ({==}, ({==}, {==}))
    case BuchiInfState{BTrap{}, _} BuchiInfState{BTrap{}, _} BuchiInfState{_, _}: ({==}, ({==}, {==}))
    case BuchiInfState{BOk{}, _} BuchiInfState{BGoal{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BOk{}) == buchi_viol(BGoal{}) : Bool},
            {buchi_fair(BOk{}) == buchi_fair(BGoal{}) : Bool})))
    case BuchiInfState{BOk{}, _} BuchiInfState{BTrap{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BOk{}) == buchi_viol(BTrap{}) : Bool},
            {buchi_fair(BOk{}) == buchi_fair(BTrap{}) : Bool})))
    case BuchiInfState{BGoal{}, _} BuchiInfState{BOk{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BGoal{}) == buchi_viol(BOk{}) : Bool},
            {buchi_fair(BGoal{}) == buchi_fair(BOk{}) : Bool})))
    case BuchiInfState{BGoal{}, _} BuchiInfState{BTrap{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BGoal{}) == buchi_viol(BTrap{}) : Bool},
            {buchi_fair(BGoal{}) == buchi_fair(BTrap{}) : Bool})))
    case BuchiInfState{BTrap{}, _} BuchiInfState{BOk{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BTrap{}) == buchi_viol(BOk{}) : Bool},
            {buchi_fair(BTrap{}) == buchi_fair(BOk{}) : Bool})))
    case BuchiInfState{BTrap{}, _} BuchiInfState{BGoal{}, _} _:
      Logic.false_eq_true_absurd(heq,
        Logic.And({buchi_return_inf_trans(p1, q) == buchi_return_inf_trans(p2, q) : Bool},
          Logic.And({buchi_viol(BTrap{}) == buchi_viol(BGoal{}) : Bool},
            {buchi_fair(BTrap{}) == buchi_fair(BGoal{}) : Bool})))

def zip_or_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case x <> tx y <> ty: Bool.or(x, y) <> zip_or_bool(tx, ty)

def false_list(+m: Nat) -> List<&2, Bool>:
  match m:
    case 0n: Nil{}
    case 1n+mp: False{} <> false_list(mp)

# Generalized multi-condition Buchi `l2s` product state tracking a finite list
# of per-fairness cycle latches (`seen_fair : List<&2, Bool>`) over observable
# projection `buchi_inf_obs`.
# [impl->req~behavioral-k-induction~1]
type L2SState is Data:
  L2SState{
    cur: BuchiInfState,
    saved: Bool,
    saved_obs: Maybe<&2, BuchiSt>,
    seen_viol: Bool,
    seen_fair: List<&2, Bool>
  }

def l2s_init(+s0: BuchiInfState, +num_fair: Nat) -> L2SState:
  L2SState{s0, False{}, None{}, False{}, false_list(num_fair)}

def buchi_trap_l2s_init() -> L2SState:
  l2s_init(BuchiInfState{BOk{}, IntLib.zero()}, 1n)

def l2s_bad(+st: L2SState) -> Bool:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      Bool.and(saved,
        Bool.and(seen_viol,
          Bool.and(maybe_buchi_eq(saved_obs, Some{buchi_inf_obs(cur)}), all_true_bool(seen_fair))))

# Shadow-state update for generalized Buchi `l2s` given `next_cur`, snapshot trigger
# `take_snap`, and the current state's fairness vector `cur_fair`.
# [impl->req~behavioral-k-induction~1]
def l2s_step(+st: L2SState, +next_cur: BuchiInfState, +take_snap: Bool,
    +cur_fair: List<&2, Bool>) -> L2SState:
  match st:
    case L2SState{cur, False{}, _, seen_viol, seen_fair}:
      match take_snap:
        case False{}:
          L2SState{next_cur, False{}, None{}, Bool.or(buchi_viol(buchi_inf_obs(cur)), seen_viol),
            seen_fair}
        case True{}:
          L2SState{next_cur, True{}, Some{buchi_inf_obs(cur)},
            Bool.or(buchi_viol(buchi_inf_obs(cur)), seen_viol), cur_fair}
    case L2SState{cur, True{}, saved_obs, seen_viol, seen_fair}:
      L2SState{next_cur, True{}, saved_obs,
        Bool.or(buchi_viol(buchi_inf_obs(cur)), seen_viol),
        zip_or_bool(seen_fair, cur_fair)}

# Transition-checked runners for `buchiTrapTS` and `buchiReturnInfTS`: return `None{}`
# whenever any step violates the underlying transition relation.
type L2STrapStep is Data:
  L2STrapStep{+next_st: BuchiSt, +take_snap: Bool}

type L2SInfStep is Data:
  L2SInfStep{+next_st: BuchiInfState, +take_snap: Bool}

def buchi_trap_step_state(+st: L2SState, +next_cur: BuchiSt, +snap: Bool) -> L2SState:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      l2s_step(L2SState{cur, saved, saved_obs, seen_viol, seen_fair},
        BuchiInfState{next_cur, IntLib.zero()}, snap, [buchi_fair(buchi_inf_obs(cur))])

def l2s_cur_obs(+st: L2SState) -> BuchiSt:
  match st:
    case L2SState{cur, _, _, _, _}: buchi_inf_obs(cur)

def l2s_check_flag(+ok: Bool, +next: L2SState) -> Maybe<&2, L2SState>:
  match ok:
    case False{}: None{}
    case True{}: Some{next}

def l2s_step_trap_checked(+st: L2SState, +next_cur: BuchiSt, +snap: Bool) -> Maybe<&2, L2SState>:
  l2s_check_flag(buchi_trap_trans(l2s_cur_obs(st), next_cur), buchi_trap_step_state(st, next_cur, snap))

def l2s_run_trap_opt(+steps: List<&2, L2STrapStep>, +mst: Maybe<&2, L2SState>) -> Maybe<&2, L2SState>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case L2STrapStep{next_cur, snap} <> rest Some{st}:
      l2s_run_trap_opt(rest, l2s_step_trap_checked(st, next_cur, snap))

def l2s_run_trap(+steps: List<&2, L2STrapStep>, +st: L2SState) -> Maybe<&2, L2SState>:
  l2s_run_trap_opt(steps, Some{st})

def l2s_step_return_inf_checked(+st: L2SState, +next_cur: BuchiInfState, +snap: Bool) -> Maybe<&2, L2SState>:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      l2s_check_flag(
        buchi_return_inf_trans(cur, next_cur),
        l2s_step(L2SState{cur, saved, saved_obs, seen_viol, seen_fair},
          next_cur, snap, [buchi_fair(buchi_inf_obs(cur))]))

def l2s_run_return_inf_opt(+steps: List<&2, L2SInfStep>, +mst: Maybe<&2, L2SState>) -> Maybe<&2, L2SState>:
  match steps mst:
    case Nil{} _: mst
    case _ None{}: None{}
    case L2SInfStep{next_cur, snap} <> rest Some{st}:
      l2s_run_return_inf_opt(rest, l2s_step_return_inf_checked(st, next_cur, snap))

def l2s_run_return_inf(+steps: List<&2, L2SInfStep>, +st: L2SState) -> Maybe<&2, L2SState>:
  l2s_run_return_inf_opt(steps, Some{st})

def first_is_false(+bs: List<&2, Bool>) -> Bool:
  match bs:
    case False{} <> _: True{}
    case _: False{}

# Inductive invariant for `buchiTrapTS`:
# (seen_viol => cur == BTrap) &&
# (saved && saved_obs == Some{BTrap} => cur == BTrap && first_is_false(seen_fair)).
# [impl->req~behavioral-k-induction~1]
def buchi_trap_inv(+st: L2SState) -> Bool:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      Bool.and(
        Logic.imp_bool(seen_viol, buchi_eq(buchi_inf_obs(cur), BTrap{})),
        Logic.imp_bool(Bool.and(saved, maybe_buchi_eq(saved_obs, Some{BTrap{}})),
          Bool.and(buchi_eq(buchi_inf_obs(cur), BTrap{}), first_is_false(seen_fair))))

# Base case of `buchi_trap_inv` on `buchi_trap_l2s_init()`.
# [proof->req~behavioral-k-induction~1]
def buchi_trap_inv_init() -> {buchi_trap_inv(buchi_trap_l2s_init()) == True{} : Bool}:
  {==}

def buchi_trap_inv_step_aux(+cur_st: BuchiSt, +next_st: BuchiSt, +saved: Bool, +snap: Bool,
    +seen_viol: Bool, +saved_obs: Maybe<&2, BuchiSt>, +seen_fair: List<&2, Bool>,
    +dead: IntLib.Integer,
    hinv: {buchi_trap_inv(L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair}) == True{} : Bool},
    htrans: {buchi_trap_trans(cur_st, next_st) == True{} : Bool}) ->
    {buchi_trap_inv(buchi_trap_step_state(
      L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair},
      next_st, snap)) == True{} : Bool}:
  match cur_st next_st:
    case BOk{} BGoal{}:
      match saved snap seen_viol saved_obs:
        case False{} False{} False{} _: {==}
        case False{} False{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BGoal{}, False{})) == True{} : Bool})
        case False{} True{} False{} _: {==}
        case False{} True{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BGoal{}, True{})) == True{} : Bool})
        case True{} _ False{} None{}: {==}
        case True{} _ False{} Some{BOk{}}: {==}
        case True{} _ False{} Some{BGoal{}}: {==}
        case True{} _ False{} Some{BTrap{}}:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, True{}, Some{BTrap{}}, False{}, seen_fair},
              BGoal{}, snap)) == True{} : Bool})
        case True{} _ True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, True{}, saved_obs, True{}, seen_fair},
              BGoal{}, snap)) == True{} : Bool})
    case BOk{} BTrap{}:
      match saved snap seen_viol saved_obs:
        case False{} False{} False{} _: {==}
        case False{} False{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BTrap{}, False{})) == True{} : Bool})
        case False{} True{} False{} _: {==}
        case False{} True{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BTrap{}, True{})) == True{} : Bool})
        case True{} _ False{} None{}: {==}
        case True{} _ False{} Some{BOk{}}: {==}
        case True{} _ False{} Some{BGoal{}}: {==}
        case True{} _ False{} Some{BTrap{}}:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, True{}, Some{BTrap{}}, False{}, seen_fair},
              BTrap{}, snap)) == True{} : Bool})
        case True{} _ True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BOk{}, dead}, True{}, saved_obs, True{}, seen_fair},
              BTrap{}, snap)) == True{} : Bool})
    case BGoal{} BOk{}:
      match saved snap seen_viol saved_obs:
        case False{} False{} False{} _: {==}
        case False{} False{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BGoal{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BOk{}, False{})) == True{} : Bool})
        case False{} True{} False{} _: {==}
        case False{} True{} True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BGoal{}, dead}, False{}, saved_obs, True{}, seen_fair},
              BOk{}, True{})) == True{} : Bool})
        case True{} _ False{} None{}: {==}
        case True{} _ False{} Some{BOk{}}: {==}
        case True{} _ False{} Some{BGoal{}}: {==}
        case True{} _ False{} Some{BTrap{}}:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BGoal{}, dead}, True{}, Some{BTrap{}}, False{}, seen_fair},
              BOk{}, snap)) == True{} : Bool})
        case True{} _ True{} _:
          Logic.false_eq_true_absurd(hinv,
            {buchi_trap_inv(buchi_trap_step_state(
              L2SState{BuchiInfState{BGoal{}, dead}, True{}, saved_obs, True{}, seen_fair},
              BOk{}, snap)) == True{} : Bool})
    case BTrap{} BTrap{}:
      match saved snap saved_obs seen_fair:
        case False{} False{} _ _: {==}
        case False{} True{} _ _: {==}
        case True{} _ None{} _: {==}
        case True{} _ Some{BOk{}} _: {==}
        case True{} _ Some{BGoal{}} _: {==}
        case True{} _ Some{BTrap{}} Nil{}:
          Logic.false_eq_true_absurd(
            Logic.and_right(Logic.imp_bool(seen_viol, True{}), False{}, hinv),
            {False{} == True{} : Bool})
        case True{} _ Some{BTrap{}} True{} <> _:
          Logic.false_eq_true_absurd(
            Logic.and_right(Logic.imp_bool(seen_viol, True{}), False{}, hinv),
            {False{} == True{} : Bool})
        case True{} _ Some{BTrap{}} False{} <> _: {==}
    case BOk{} BOk{}:
      Logic.false_eq_true_absurd(htrans,
        {buchi_trap_inv(buchi_trap_step_state(
          L2SState{BuchiInfState{BOk{}, dead}, saved, saved_obs, seen_viol, seen_fair},
          BOk{}, snap)) == True{} : Bool})
    case BGoal{} BGoal{}:
      Logic.false_eq_true_absurd(htrans,
        {buchi_trap_inv(buchi_trap_step_state(
          L2SState{BuchiInfState{BGoal{}, dead}, saved, saved_obs, seen_viol, seen_fair},
          BGoal{}, snap)) == True{} : Bool})
    case BGoal{} BTrap{}:
      Logic.false_eq_true_absurd(htrans,
        {buchi_trap_inv(buchi_trap_step_state(
          L2SState{BuchiInfState{BGoal{}, dead}, saved, saved_obs, seen_viol, seen_fair},
          BTrap{}, snap)) == True{} : Bool})
    case BTrap{} BOk{}:
      Logic.false_eq_true_absurd(htrans,
        {buchi_trap_inv(buchi_trap_step_state(
          L2SState{BuchiInfState{BTrap{}, dead}, saved, saved_obs, seen_viol, seen_fair},
          BOk{}, snap)) == True{} : Bool})
    case BTrap{} BGoal{}:
      Logic.false_eq_true_absurd(htrans,
        {buchi_trap_inv(buchi_trap_step_state(
          L2SState{BuchiInfState{BTrap{}, dead}, saved, saved_obs, seen_viol, seen_fair},
          BGoal{}, snap)) == True{} : Bool})

# Inductive step preservation of `buchi_trap_inv` under valid `buchi_trap_trans` transitions.
# [proof->req~behavioral-k-induction~1]
def buchi_trap_inv_step(+st: L2SState, +next_st: BuchiSt, +snap: Bool,
    hinv: {buchi_trap_inv(st) == True{} : Bool},
    htrans: {buchi_trap_trans(l2s_cur_obs(st), next_st) == True{} : Bool}) ->
    {buchi_trap_inv(buchi_trap_step_state(st, next_st, snap)) == True{} : Bool}:
  match st:
    case L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair}:
      buchi_trap_inv_step_aux(cur_st, next_st, saved, snap, seen_viol, saved_obs, seen_fair, dead, hinv, htrans)

def buchi_trap_inv_implies_not_bad_aux(+saved: Bool, +seen_viol: Bool,
    +cur_st: BuchiSt, +dead: IntLib.Integer, +saved_obs: Maybe<&2, BuchiSt>,
    +seen_fair: List<&2, Bool>,
    hinv: {buchi_trap_inv(L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair}) == True{} : Bool}) ->
    {l2s_bad(L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair}) == False{} : Bool}:
  match saved seen_viol cur_st saved_obs seen_fair:
    case False{} _ _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} BOk{} _ _:
      Logic.false_eq_true_absurd(hinv,
        {l2s_bad(L2SState{BuchiInfState{BOk{}, dead}, True{}, saved_obs, True{}, seen_fair}) == False{} : Bool})
    case True{} True{} BGoal{} _ _:
      Logic.false_eq_true_absurd(hinv,
        {l2s_bad(L2SState{BuchiInfState{BGoal{}, dead}, True{}, saved_obs, True{}, seen_fair}) == False{} : Bool})
    case True{} True{} BTrap{} None{} _: {==}
    case True{} True{} BTrap{} Some{BOk{}} _: {==}
    case True{} True{} BTrap{} Some{BGoal{}} _: {==}
    case True{} True{} BTrap{} Some{BTrap{}} Nil{}:
      Logic.false_eq_true_absurd(hinv, {True{} == False{} : Bool})
    case True{} True{} BTrap{} Some{BTrap{}} True{} <> _:
      Logic.false_eq_true_absurd(hinv,
        {l2s_bad(L2SState{BuchiInfState{BTrap{}, dead}, True{}, Some{BTrap{}}, True{}, seen_fair}) == False{} : Bool})
    case True{} True{} BTrap{} Some{BTrap{}} False{} <> _: {==}

# [proof->req~behavioral-k-induction~1]
def buchi_trap_inv_implies_not_bad(+st: L2SState,
    hinv: {buchi_trap_inv(st) == True{} : Bool}) ->
    {l2s_bad(st) == False{} : Bool}:
  match st:
    case L2SState{BuchiInfState{cur_st, dead}, saved, saved_obs, seen_viol, seen_fair}:
      buchi_trap_inv_implies_not_bad_aux(saved, seen_viol, cur_st, dead, saved_obs, seen_fair, hinv)

def maybe_buchi_trap_inv(+mst: Maybe<&2, L2SState>) -> Bool:
  match mst:
    case None{}: True{}
    case Some{st}: buchi_trap_inv(st)

def buchi_trap_step_checked_inv_aux(+ok: Bool, +st: L2SState, +next_cur: BuchiSt, +snap: Bool,
    hok: {buchi_trap_trans(l2s_cur_obs(st), next_cur) == ok : Bool},
    hinv: {buchi_trap_inv(st) == True{} : Bool}) ->
    {maybe_buchi_trap_inv(l2s_check_flag(ok, buchi_trap_step_state(st, next_cur, snap))) == True{} : Bool}:
  match ok:
    case False{}: {==}
    case True{}: buchi_trap_inv_step(st, next_cur, snap, hinv, hok)

def buchi_trap_step_checked_inv(+st: L2SState, +next_cur: BuchiSt, +snap: Bool,
    hinv: {buchi_trap_inv(st) == True{} : Bool}) ->
    {maybe_buchi_trap_inv(l2s_step_trap_checked(st, next_cur, snap)) == True{} : Bool}:
  buchi_trap_step_checked_inv_aux(buchi_trap_trans(l2s_cur_obs(st), next_cur),
    st, next_cur, snap, {==}, hinv)

def buchi_trap_run_opt_inv(+steps: List<&2, L2STrapStep>, +mst: Maybe<&2, L2SState>,
    hinv: {maybe_buchi_trap_inv(mst) == True{} : Bool}) ->
    {maybe_buchi_trap_inv(l2s_run_trap_opt(steps, mst)) == True{} : Bool}:
  match steps mst:
    case Nil{} None{}: {==}
    case Nil{} Some{_}: hinv
    case L2STrapStep{_, _} <> _ None{}: {==}
    case L2STrapStep{next_cur, snap} <> rest Some{st}:
      buchi_trap_run_opt_inv(rest, l2s_step_trap_checked(st, next_cur, snap),
        buchi_trap_step_checked_inv(st, next_cur, snap, hinv))

# Full reachability safety of `buchiTrapTS`: for ANY finite sequence of valid
# `buchi_trap_trans` transitions from `buchi_trap_l2s_init()`, `l2s_bad` is False.
# [proof->req~behavioral-k-induction~1]
def buchi_trap_l2s_never_bad(+steps: List<&2, L2STrapStep>, +end_st: L2SState,
    hrun: {l2s_run_trap(steps, buchi_trap_l2s_init()) == Some{end_st} : Maybe<&2, L2SState>}) ->
    {l2s_bad(end_st) == False{} : Bool}:
  +hinv_opt: {maybe_buchi_trap_inv(l2s_run_trap(steps, buchi_trap_l2s_init())) == True{} : Bool} =
    buchi_trap_run_opt_inv(steps, Some{buchi_trap_l2s_init()}, buchi_trap_inv_init())
  +hinv_end: {buchi_trap_inv(end_st) == True{} : Bool} =
    Equal.trans(Bool, buchi_trap_inv(end_st),
      maybe_buchi_trap_inv(l2s_run_trap(steps, buchi_trap_l2s_init())), True{},
      Equal.cong(Maybe<&2, L2SState>, Bool, m => maybe_buchi_trap_inv(m),
        Some{end_st}, l2s_run_trap(steps, buchi_trap_l2s_init()),
        Equal.sym(Maybe<&2, L2SState>, l2s_run_trap(steps, buchi_trap_l2s_init()), Some{end_st}, hrun)),
      hinv_opt)
  buchi_trap_inv_implies_not_bad(end_st, hinv_end)

# ---------------------------------------------------------------------------
# 5. Captured-`previous` history (`PrevState`, `prevReproTS`, `prevDecreaseTS`, `NoInitPath`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type PrevState is Data:
  PrevState{prev: Maybe<&2, Nat>, cur: Nat}

def maybe_nat_eq(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: NatLib.nat_eq(x, y)
    case _ _: False{}

def maybe_nat_eq_sound(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>,
    h: {maybe_nat_eq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, Nat>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{y}: Logic.false_eq_true_absurd(h, {None{} == Some{y} : Maybe<&2, Nat>})
    case Some{x} None{}: Logic.false_eq_true_absurd(h, {Some{x} == None{} : Maybe<&2, Nat>})
    case Some{x} Some{y}:
      Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, x, y, NatLib.nat_eq_sound(x, y, h))

def prev_obs_eq(+a: PrevState, +b: PrevState) -> Bool:
  match a b:
    case PrevState{p1, c1} PrevState{p2, c2}:
      Bool.and(maybe_nat_eq(p1, p2), NatLib.nat_eq(c1, c2))

# Every init state has `prev = None{}` while every successor state has `prev = Some{x}`;
# hence closing `prevObs` on any lasso forces `loop >= 1` (never closes back to `t = 0`).
# [proof->req~behavioral-k-induction~1]
def prev_init_ne_succ(+c0: Nat, +p: Nat, +c1: Nat) ->
    {prev_obs_eq(PrevState{None{}, c0}, PrevState{Some{p}, c1}) == False{} : Bool}:
  {==}

# History-dependent `prevReproTS` (`KInductionExamples.prevReproR`):
# `cur = 0` branches on `prev == Some{3n}` (`next = 1n`) vs otherwise (`next = 2n`).
# [impl->req~behavioral-k-induction~1]
def prev_repro_init(+st: PrevState) -> Bool:
  match st:
    case PrevState{None{}, 3n}: True{}
    case _: False{}

def prev_repro_R(+prev: Maybe<&2, Nat>, +cur: Nat, +next: Nat) -> Bool:
  match prev cur:
    case Some{3n} 0n: NatLib.nat_eq(next, 1n)
    case _ 0n: NatLib.nat_eq(next, 2n)
    case _ 1n: NatLib.nat_eq(next, 0n)
    case _ 2n: NatLib.nat_eq(next, 2n)
    case _ 3n: NatLib.nat_eq(next, 0n)
    case _ _: False{}

def prev_repro_trans(+st: PrevState, +st_next: PrevState) -> Bool:
  match st st_next:
    case PrevState{p, c} PrevState{p1, c1}:
      Bool.and(maybe_nat_eq(p1, Some{c}), prev_repro_R(p, c, c1))

def prev_state_congr(+p1: Maybe<&2, Nat>, +p2: Maybe<&2, Nat>, +c1: Nat, +c2: Nat,
    hp: {p1 == p2 : Maybe<&2, Nat>}, hc: {c1 == c2 : Nat}) ->
    {PrevState{p1, c1} == PrevState{p2, c2} : PrevState}:
  Equal.trans(PrevState, PrevState{p1, c1}, PrevState{p2, c1}, PrevState{p2, c2},
    Equal.cong(Maybe<&2, Nat>, PrevState, p => PrevState{p, c1}, p1, p2, hp),
    Equal.cong(Nat, PrevState, c => PrevState{p2, c}, c1, c2, hc))

# Recording `(hasPrev, prevObs)` via `prev_obs_eq` restores `ObsCongruence.trans` on `prevReproTS`.
# [proof->req~behavioral-k-induction~1]
def prev_repro_obs_congruence_trans(+s1: PrevState, +s2: PrevState, +s_next: PrevState,
    +heq: {prev_obs_eq(s1, s2) == True{} : Bool}) ->
    {prev_repro_trans(s1, s_next) == prev_repro_trans(s2, s_next) : Bool}:
  match s1 s2:
    case PrevState{p1, c1} PrevState{p2, c2}:
      +hp_b: {maybe_nat_eq(p1, p2) == True{} : Bool} =
        Logic.and_left(maybe_nat_eq(p1, p2), NatLib.nat_eq(c1, c2), heq)
      +hc_b: {NatLib.nat_eq(c1, c2) == True{} : Bool} =
        Logic.and_right(maybe_nat_eq(p1, p2), NatLib.nat_eq(c1, c2), heq)
      +hs: {PrevState{p1, c1} == PrevState{p2, c2} : PrevState} =
        prev_state_congr(p1, p2, c1, c2, maybe_nat_eq_sound(p1, p2, hp_b), NatLib.nat_eq_sound(c1, c2, hc_b))
      Equal.cong(PrevState, Bool, s => prev_repro_trans(s, s_next), PrevState{p1, c1}, PrevState{p2, c2}, hs)

# Strictly decreasing `prevDecreaseTS` over `Fin 2` (`Bit2`) exercising bounded `NoInitPath 2`.
# [impl->req~behavioral-k-induction~1]
type Bit2 is Data:
  B0{}
  B1{}

def bit2_eq(+a: Bit2, +b: Bit2) -> Bool:
  match a b:
    case B0{} B0{}: True{}
    case B1{} B1{}: True{}
    case _ _: False{}

def bit2_lt(+a: Bit2, +b: Bit2) -> Bool:
  match a b:
    case B0{} B1{}: True{}
    case _ _: False{}

def maybe_bit2_eq(+a: Maybe<&2, Bit2>, +b: Maybe<&2, Bit2>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: bit2_eq(x, y)
    case _ _: False{}

type PrevBitState is Data:
  PrevBitState{+prev: Maybe<&2, Bit2>, +cur: Bit2}

def prev_dec_init(+st: PrevBitState) -> Bool:
  match st:
    case PrevBitState{None{}, _}: True{}
    case PrevBitState{Some{_}, _}: False{}

def prev_dec_prev_ok(+p: Maybe<&2, Bit2>, +c: Bit2) -> Bool:
  match p:
    case None{}: True{}
    case Some{pv}: bit2_lt(c, pv)

def prev_dec_trans(+st: PrevBitState, +st_next: PrevBitState) -> Bool:
  match st st_next:
    case PrevBitState{p, c} PrevBitState{p1, c1}:
      Bool.and(bit2_lt(c1, c), Bool.and(maybe_bit2_eq(p1, Some{c}), prev_dec_prev_ok(p, c)))

def prev_dec_is_path_from(+rest: List<&2, PrevBitState>, +s0: PrevBitState) -> Bool:
  match rest:
    case Nil{}: True{}
    case s1 <> tail: Bool.and(prev_dec_trans(s0, s1), prev_dec_is_path_from(tail, s1))

def prev_dec_is_init_path(+path: List<&2, PrevBitState>) -> Bool:
  match path:
    case Nil{}: True{}
    case s0 <> rest: Bool.and(prev_dec_init(s0), prev_dec_is_path_from(rest, s0))

# Bounded `NoInitPath 2` on `prevDecreaseTS`: no valid initial path of 2 or more transitions exists
# (which also rules out every closed `prevObs` lasso since `loop >= 1` needs >= 2 transitions).
# [proof->req~behavioral-k-induction~1]
def prev_dec_no_init_path_2(+s0: PrevBitState, +s1: PrevBitState, +s2: PrevBitState,
    +rest: List<&2, PrevBitState>) ->
    {prev_dec_is_init_path(s0 <> (s1 <> (s2 <> rest))) == False{} : Bool}:
  match s0 s1 s2:
    case PrevBitState{Some{_}, _} _ _: {==}
    case PrevBitState{None{}, B0{}} PrevBitState{_, B0{}} _: {==}
    case PrevBitState{None{}, B0{}} PrevBitState{_, B1{}} _: {==}
    case PrevBitState{None{}, B1{}} PrevBitState{_, B1{}} _: {==}
    case PrevBitState{None{}, B1{}} PrevBitState{None{}, B0{}} _: {==}
    case PrevBitState{None{}, B1{}} PrevBitState{Some{B0{}}, B0{}} _: {==}
    case PrevBitState{None{}, B1{}} PrevBitState{Some{B1{}}, B0{}} PrevBitState{_, B0{}}: {==}
    case PrevBitState{None{}, B1{}} PrevBitState{Some{B1{}}, B0{}} PrevBitState{_, B1{}}: {==}

# ---------------------------------------------------------------------------
# 6. Registered 1-step captured-`next` edge latch (`edgeLatchSystem`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type NestedLatchState is Data:
  NestedLatchState{x: IntLib.Integer, inner: Bool, outer: Bool}

def nested_latch_step(+s: NestedLatchState, +s_next: NestedLatchState) -> Bool:
  match s s_next:
    case NestedLatchState{x, inner, outer} NestedLatchState{x1, inner1, _}:
      Bool.and(IntLib.int_eq(x, IntLib.zero()),
        Bool.and(IntLib.int_eq(x1, IntLib.zero()),
          Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)),
            Logic.bool_eq(outer, inner1))))

def nested_latch_obs_eq(+s: NestedLatchState, +s_next: NestedLatchState) -> Bool:
  match s s_next:
    case NestedLatchState{x, inner, outer} NestedLatchState{x1, inner1, outer1}:
      Bool.and(IntLib.int_eq(x, x1),
        Bool.and(Logic.bool_eq(inner, inner1), Logic.bool_eq(outer, outer1)))

def latch_outer(+s: NestedLatchState) -> Bool:
  match s:
    case NestedLatchState{_, _, outer}: outer

def bool_eq_true_of_step(+x: IntLib.Integer, +x1: IntLib.Integer,
    +inner: Bool, +outer: Bool, +inner1: Bool, +outer1: Bool,
    +hstep: {nested_latch_step(NestedLatchState{x, inner, outer}, NestedLatchState{x1, inner1, outer1}) == True{} : Bool},
    +hclose: {nested_latch_obs_eq(NestedLatchState{x, inner, outer}, NestedLatchState{x1, inner1, outer1}) == True{} : Bool}) ->
    {outer == True{} : Bool}:
  +hx0: {IntLib.int_eq(x, IntLib.zero()) == True{} : Bool} =
    Logic.and_left(IntLib.int_eq(x, IntLib.zero()),
      Bool.and(IntLib.int_eq(x1, IntLib.zero()),
        Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1))), hstep)
  +hrest1: {Bool.and(IntLib.int_eq(x1, IntLib.zero()),
      Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1))) == True{} : Bool} =
    Logic.and_right(IntLib.int_eq(x, IntLib.zero()),
      Bool.and(IntLib.int_eq(x1, IntLib.zero()),
        Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1))), hstep)
  +hx1_0: {IntLib.int_eq(x1, IntLib.zero()) == True{} : Bool} =
    Logic.and_left(IntLib.int_eq(x1, IntLib.zero()),
      Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1)), hrest1)
  +hrest2: {Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1)) == True{} : Bool} =
    Logic.and_right(IntLib.int_eq(x1, IntLib.zero()),
      Bool.and(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1)), hrest1)
  +hinner_eq: {Logic.bool_eq(inner, IntLib.int_eq(x1, x)) == True{} : Bool} =
    Logic.and_left(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1), hrest2)
  +houter_eq: {Logic.bool_eq(outer, inner1) == True{} : Bool} =
    Logic.and_right(Logic.bool_eq(inner, IntLib.int_eq(x1, x)), Logic.bool_eq(outer, inner1), hrest2)
  +hc_rest: {Bool.and(Logic.bool_eq(inner, inner1), Logic.bool_eq(outer, outer1)) == True{} : Bool} =
    Logic.and_right(IntLib.int_eq(x, x1),
      Bool.and(Logic.bool_eq(inner, inner1), Logic.bool_eq(outer, outer1)), hclose)
  +hc_inner: {Logic.bool_eq(inner, inner1) == True{} : Bool} =
    Logic.and_left(Logic.bool_eq(inner, inner1), Logic.bool_eq(outer, outer1), hc_rest)
  +hx_is_0: {x == IntLib.zero() : IntLib.Integer} = IntLib.int_eq_sound(x, IntLib.zero(), hx0)
  +hx1_is_0: {x1 == IntLib.zero() : IntLib.Integer} = IntLib.int_eq_sound(x1, IntLib.zero(), hx1_0)
  +hi_eq: {inner == IntLib.int_eq(x1, x) : Bool} = Logic.bool_eq_sound(inner, IntLib.int_eq(x1, x), hinner_eq)
  +ho_eq: {outer == inner1 : Bool} = Logic.bool_eq_sound(outer, inner1, houter_eq)
  +hii1: {inner == inner1 : Bool} = Logic.bool_eq_sound(inner, inner1, hc_inner)
  +hx1x: {IntLib.int_eq(x1, x) == True{} : Bool} =
    Equal.trans(Bool, IntLib.int_eq(x1, x), IntLib.int_eq(IntLib.zero(), IntLib.zero()), True{},
      Equal.trans(Bool, IntLib.int_eq(x1, x), IntLib.int_eq(IntLib.zero(), x), IntLib.int_eq(IntLib.zero(), IntLib.zero()),
        Equal.cong(IntLib.Integer, Bool, v => IntLib.int_eq(v, x), x1, IntLib.zero(), hx1_is_0),
        Equal.cong(IntLib.Integer, Bool, v => IntLib.int_eq(IntLib.zero(), v), x, IntLib.zero(), hx_is_0)),
      {==})
  +hinner_t: {inner == True{} : Bool} = Equal.trans(Bool, inner, IntLib.int_eq(x1, x), True{}, hi_eq, hx1x)
  +hinner1_t: {inner1 == True{} : Bool} = Equal.trans(Bool, inner1, inner, True{}, Equal.sym(Bool, inner, inner1, hii1), hinner_t)
  Equal.trans(Bool, outer, inner1, True{}, ho_eq, hinner1_t)

# Registered captured-`next` edge latch law: on any closed 1-step loop of
# `constZeroNestedTS` matching `(x, inner, outer)`, `outer == True{}` necessarily.
# [proof->req~behavioral-k-induction~1]
def registered_latch_loop_outer_true(+s: NestedLatchState, +s_next: NestedLatchState,
    +hstep: {nested_latch_step(s, s_next) == True{} : Bool},
    +hclose: {nested_latch_obs_eq(s, s_next) == True{} : Bool}) ->
    {latch_outer(s) == True{} : Bool}:
  match s s_next:
    case NestedLatchState{x, inner, outer} NestedLatchState{x1, inner1, outer1}:
      bool_eq_true_of_step(x, x1, inner, outer, inner1, outer1, hstep, hclose)
