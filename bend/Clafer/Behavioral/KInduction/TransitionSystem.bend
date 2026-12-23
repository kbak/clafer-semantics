import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib

# Clafer/Behavioral/KInduction/TransitionSystem: clean Data-first Bend 2
# companion for symbolic transition systems, k-induction, observational
# congruence, generalized Buchi l2s, captured-previous history, and
# registered captured-next 1-step edge latches (PR #431).

# ---------------------------------------------------------------------------
# 1. Unbounded Int counter (`x0 = 0, x' = x + 1`): 1-induction and no-lasso
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def counter_state(+t: Nat) -> IntLib.Integer:
  IntLib.of_nat(t)

# 1-induction invariant `x >= 0` across all `t : Nat` on unbounded `Integer`.
# [proof->req~behavioral-k-induction~1]
def counter_nonneg(+t: Nat) ->
    {IntLib.int_le_bool(IntLib.zero(), counter_state(t)) == True{} : Bool}:
  {==}

def nat_eq_add_succ_false(+pref: Nat, +cyc: Nat) ->
    {NatLib.nat_eq(Nat.add(pref, 1n+cyc), pref) == False{} : Bool}:
  match pref:
    case 0n: {==}
    case 1n+pp: nat_eq_add_succ_false(pp, cyc)

# No lasso of any `(pref, cyc)` exists on `counterTS`.
# [proof->req~behavioral-k-induction~1]
def counter_no_lasso(+pref: Nat, +cyc: Nat) ->
    {IntLib.int_eq(counter_state(Nat.add(pref, 1n+cyc)), counter_state(pref)) == False{} : Bool}:
  nat_eq_add_succ_false(pref, cyc)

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

# SimplePath 2-induction step on `loopTS`: every loop-free 2-step path
# `s0 -> s1 -> s2` with `s0 != s1`, `loop_ok(s0)`, `loop_ok(s1)` satisfies `loop_ok(s2)`.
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

def slot_prop(+s: SlotRefState) -> Bool:
  match s:
    case SlotRefState{False{}, _}: True{}
    case SlotRefState{True{}, r}: IntLib.int_eq(r, IntLib.zero())

# Equal `slot_obs` (collapsing arbitrary dead `Integer` payloads to `None{}`)
# preserves `slot_prop` identically.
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

def buchi_fair(+s: BuchiSt) -> Bool:
  match s:
    case BGoal{}: True{}
    case _: False{}

def buchi_viol(+s: BuchiSt) -> Bool:
  match s:
    case BTrap{}: True{}
    case _: False{}

# [impl->req~behavioral-k-induction~1]
type L2SState is Data:
  L2SState{
    cur: BuchiSt,
    saved: Bool,
    saved_obs: Maybe<&2, BuchiSt>,
    seen_viol: Bool,
    seen_fair: Bool
  }

def l2s_bad(+st: L2SState) -> Bool:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      Bool.and(saved,
        Bool.and(seen_viol,
          Bool.and(seen_fair, maybe_buchi_eq(saved_obs, Some{cur}))))

# One deterministic/nondeterministic `l2s` transition given `take_snap : Bool`.
def l2s_step(+st: L2SState, +next_cur: BuchiSt, +take_snap: Bool) -> L2SState:
  match st:
    case L2SState{cur, False{}, _, seen_viol, _}:
      match take_snap:
        case False{}:
          L2SState{next_cur, False{}, None{}, Bool.or(seen_viol, buchi_viol(cur)), False{}}
        case True{}:
          L2SState{next_cur, True{}, Some{cur}, Bool.or(seen_viol, buchi_viol(cur)), buchi_fair(cur)}
    case L2SState{cur, True{}, saved_obs, seen_viol, seen_fair}:
      L2SState{next_cur, True{}, saved_obs,
        Bool.or(seen_viol, buchi_viol(cur)),
        Bool.or(seen_fair, buchi_fair(cur))}

# Inductive invariant for `buchiTrapTS`:
# (seen_viol => cur == BTrap) && (saved && saved_obs == Some{BTrap} => cur == BTrap && !seen_fair).
def buchi_trap_inv(+st: L2SState) -> Bool:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      Bool.and(
        Logic.imp_bool(seen_viol, buchi_eq(cur, BTrap{})),
        Logic.imp_bool(Bool.and(saved, maybe_buchi_eq(saved_obs, Some{BTrap{}})),
          Bool.and(buchi_eq(cur, BTrap{}), Bool.not(seen_fair))))

def buchi_trap_inv_implies_not_bad_aux(+saved: Bool, +seen_viol: Bool, +seen_fair: Bool,
    +cur: BuchiSt, +saved_obs: Maybe<&2, BuchiSt>,
    hinv: {buchi_trap_inv(L2SState{cur, saved, saved_obs, seen_viol, seen_fair}) == True{} : Bool}) ->
    {l2s_bad(L2SState{cur, saved, saved_obs, seen_viol, seen_fair}) == False{} : Bool}:
  match saved seen_viol seen_fair cur saved_obs:
    case False{} _ _ _ _: {==}
    case True{} False{} _ _ _: {==}
    case True{} True{} False{} _ _: {==}
    case True{} True{} True{} BOk{} _:
      Logic.false_eq_true_absurd(hinv, {l2s_bad(L2SState{BOk{}, True{}, saved_obs, True{}, True{}}) == False{} : Bool})
    case True{} True{} True{} BGoal{} _:
      Logic.false_eq_true_absurd(hinv, {l2s_bad(L2SState{BGoal{}, True{}, saved_obs, True{}, True{}}) == False{} : Bool})
    case True{} True{} True{} BTrap{} None{}: {==}
    case True{} True{} True{} BTrap{} Some{BOk{}}: {==}
    case True{} True{} True{} BTrap{} Some{BGoal{}}: {==}
    case True{} True{} True{} BTrap{} Some{BTrap{}}:
      Logic.false_eq_true_absurd(hinv, {True{} == False{} : Bool})

# [proof->req~behavioral-k-induction~1]
def buchi_trap_inv_implies_not_bad(+st: L2SState,
    hinv: {buchi_trap_inv(st) == True{} : Bool}) ->
    {l2s_bad(st) == False{} : Bool}:
  match st:
    case L2SState{cur, saved, saved_obs, seen_viol, seen_fair}:
      buchi_trap_inv_implies_not_bad_aux(saved, seen_viol, seen_fair, cur, saved_obs, hinv)

# ---------------------------------------------------------------------------
# 5. Captured-`previous` history (`PrevState`, `loop >= 1`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type PrevState is Data:
  PrevState{prev: Maybe<&2, Nat>, cur: Nat}

def maybe_nat_eq(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: NatLib.nat_eq(x, y)
    case _ _: False{}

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
