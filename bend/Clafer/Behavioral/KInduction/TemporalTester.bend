import Base
import ../../../Common/Logic.bend as Logic

# Clafer/Behavioral/KInduction/TemporalTester: clean Data-first Bend 2
# companion for 1-step Pnueli-Zaks temporal testers, past-future safety
# duality (`X <-> Y`, `G <-> O`), T2 parent-lifetime cancellation, and the
# `one x | F p(x)` syntactic `F -> True` unsoundness witness (PR #431).

# ---------------------------------------------------------------------------
# 1. 1-step Pnueli-Zaks tester equations
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def prev_tester_step(+prev_a: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_next, prev_a)

def since_tester_step(+a_next: Bool, +b_next: Bool, +out_prev: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_next, Bool.or(b_next, Bool.and(a_next, out_prev)))

def next_tester_step(+out_cur: Bool, +a_next: Bool) -> Bool:
  Logic.bool_eq(out_cur, a_next)

def always_tester_step(+out_cur: Bool, +a_cur: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_cur, Bool.and(a_cur, out_next))

def weak_until_tester_step(+out_cur: Bool, +a_cur: Bool, +b_cur: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_cur, Bool.or(b_cur, Bool.and(a_cur, out_next)))

# Fairness-free soundness on positive safety `G`: if `always_tester_step` holds
# and `out_cur == True{}`, then `a_cur == True{}` AND `out_next == True{}`.
# [proof->req~behavioral-k-induction~1]
def always_tester_step_sound(+a_cur: Bool, +out_next: Bool,
    hstep: {always_tester_step(True{}, a_cur, out_next) == True{} : Bool}) ->
    {Bool.and(a_cur, out_next) == True{} : Bool}:
  match a_cur out_next:
    case True{} True{}: {==}
    case True{} False{}: Logic.false_eq_true_absurd(hstep, {False{} == True{} : Bool})
    case False{} True{}: Logic.false_eq_true_absurd(hstep, {False{} == True{} : Bool})
    case False{} False{}: Logic.false_eq_true_absurd(hstep, {False{} == True{} : Bool})

# ---------------------------------------------------------------------------
# 2. Past-future `SafetyDuality` (`X <-> Y` and `G <-> O`) over finite traces
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type GuardObs is Data:
  GuardObs{+g: Bool, +a: Bool}

# Future check: at every step `t` with successor `t+1`, `g[t] => a[t+1]`.
# [impl->req~behavioral-k-induction~1]
def all_next_guard_loop(+rest: List<&2, GuardObs>, +prev_g: Bool) -> Bool:
  match rest:
    case Nil{}: True{}
    case GuardObs{g_cur, a_cur} <> tail:
      Bool.and(Logic.imp_bool(prev_g, a_cur), all_next_guard_loop(tail, g_cur))

def all_next_guard(+tr: List<&2, GuardObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g0, _} <> rest: all_next_guard_loop(rest, g0)

# Past dual check: `Y g => a` with deterministic 1-step previous latch (`prev_g0 = False`).
# [impl->req~behavioral-k-induction~1]
def all_prev_guard_loop(+tr: List<&2, GuardObs>, +prev_g: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g_cur, a_cur} <> tail:
      Bool.and(Logic.imp_bool(prev_g, a_cur), all_prev_guard_loop(tail, g_cur))

def all_prev_guard(+tr: List<&2, GuardObs>) -> Bool:
  all_prev_guard_loop(tr, False{})

def next_prev_loop_eq(+tr: List<&2, GuardObs>, +prev_g: Bool) ->
    {all_next_guard_loop(tr, prev_g) == all_prev_guard_loop(tr, prev_g) : Bool}:
  match tr:
    case Nil{}: {==}
    case GuardObs{g_cur, a_cur} <> tail:
      %Equal.sym(Bool, all_next_guard_loop(tail, g_cur), all_prev_guard_loop(tail, g_cur),
        next_prev_loop_eq(tail, g_cur)) :
        {Bool.and(Logic.imp_bool(prev_g, a_cur), _) ==
         Bool.and(Logic.imp_bool(prev_g, a_cur), all_prev_guard_loop(tail, g_cur)) : Bool}
      {==}

# Exact `X <-> Y` safety duality over arbitrary finite trace prefixes.
# [proof->req~behavioral-k-induction~1]
def safety_duality_next_prev(+tr: List<&2, GuardObs>) ->
    {all_next_guard(tr) == all_prev_guard(tr) : Bool}:
  match tr:
    case Nil{}: {==}
    case GuardObs{g0, _} <> rest:
      next_prev_loop_eq(rest, g0)

# Future check for `G`: at every step `t`, `g[t] => (∀ j >= t, a[j])`.
def all_true_a(+tr: List<&2, GuardObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{_, a} <> rest: Bool.and(a, all_true_a(rest))

# [impl->req~behavioral-k-induction~1]
def all_always_guard(+tr: List<&2, GuardObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g, a} <> rest:
      Bool.and(Logic.imp_bool(g, Bool.and(a, all_true_a(rest))), all_always_guard(rest))

# Past dual check for `G`: `O g => a` with deterministic 1-step `once` latch.
# [impl->req~behavioral-k-induction~1]
def all_once_guard_loop(+tr: List<&2, GuardObs>, +seen_g: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g, a} <> rest:
      Bool.and(
        Logic.imp_bool(Bool.or(seen_g, g), a),
        all_once_guard_loop(rest, Bool.or(seen_g, g)))

def all_once_guard(+tr: List<&2, GuardObs>) -> Bool:
  all_once_guard_loop(tr, False{})

def once_true_eq_all_a(+tr: List<&2, GuardObs>) ->
    {all_once_guard_loop(tr, True{}) == all_true_a(tr) : Bool}:
  match tr:
    case Nil{}: {==}
    case GuardObs{_, a} <> rest:
      %Equal.sym(Bool, all_once_guard_loop(rest, True{}), all_true_a(rest),
        once_true_eq_all_a(rest)) :
        {Bool.and(a, _) == Bool.and(a, all_true_a(rest)) : Bool}
      {==}

def imp_true_r(+g: Bool, +b: Bool, hb: {b == True{} : Bool}) ->
    {Logic.imp_bool(g, b) == True{} : Bool}:
  match g:
    case False{}: {==}
    case True{}: hb

# Helper: if `all_true_a(rest)` holds, then `all_always_guard(rest)` is redundant.
def all_true_implies_always_guard(+rest: List<&2, GuardObs>,
    +ha: {all_true_a(rest) == True{} : Bool}) ->
    {all_always_guard(rest) == True{} : Bool}:
  match rest:
    case Nil{}: {==}
    case GuardObs{g, a} <> tail:
      +ha_head: {a == True{} : Bool} = Logic.and_left(a, all_true_a(tail), ha)
      +ha_tail: {all_true_a(tail) == True{} : Bool} = Logic.and_right(a, all_true_a(tail), ha)
      +hrec: {all_always_guard(tail) == True{} : Bool} = all_true_implies_always_guard(tail, ha_tail)
      +hand: {Bool.and(a, all_true_a(tail)) == True{} : Bool} =
        Logic.and_join(a, all_true_a(tail), ha_head, ha_tail)
      +himp: {Logic.imp_bool(g, Bool.and(a, all_true_a(tail))) == True{} : Bool} =
        imp_true_r(g, Bool.and(a, all_true_a(tail)), hand)
      Logic.and_join(
        Logic.imp_bool(g, Bool.and(a, all_true_a(tail))),
        all_always_guard(tail), himp, hrec)

def always_absorb_aux(+rest: List<&2, GuardObs>, +b: Bool,
    +hb: {all_true_a(rest) == b : Bool}) ->
    {Bool.and(b, all_always_guard(rest)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: all_true_implies_always_guard(rest, hb)

def always_true_step_eq(+a: Bool, +rest: List<&2, GuardObs>,
    h1: {all_once_guard_loop(rest, True{}) == all_true_a(rest) : Bool}) ->
    {Bool.and(Bool.and(a, all_true_a(rest)), all_always_guard(rest)) ==
     Bool.and(a, all_once_guard_loop(rest, True{})) : Bool}:
  match a:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool, all_once_guard_loop(rest, True{}), all_true_a(rest), h1) :
        {Bool.and(all_true_a(rest), all_always_guard(rest)) == _ : Bool}
      always_absorb_aux(rest, all_true_a(rest), {==})

# Exact `G <-> O` safety duality over arbitrary finite trace prefixes.
# [proof->req~behavioral-k-induction~1]
def safety_duality_always_once(+tr: List<&2, GuardObs>) ->
    {all_always_guard(tr) == all_once_guard(tr) : Bool}:
  match tr:
    case Nil{}: {==}
    case GuardObs{False{}, _} <> rest:
      safety_duality_always_once(rest)
    case GuardObs{True{}, a} <> rest:
      always_true_step_eq(a, rest, once_true_eq_all_a(rest))

# ---------------------------------------------------------------------------
# 3. Syntactic `F -> True` unsoundness under `one x : {a, b} | F p(x)`
# ---------------------------------------------------------------------------

# On domain `{a, b}` where `a` eventually satisfies `p` (`True{}`) and `b` never
# does (`False{}`): exact `one` evaluates to `True{}`, while blanket syntactic
# relaxation `F p(x) |-> True{}` makes both `a` and `b` satisfy the body, so
# `one` flips to `False{}` (losing a valid behavior).
# [impl->req~behavioral-k-induction~1]
def one_of_two(+pa: Bool, +pb: Bool) -> Bool:
  match pa pb:
    case True{} False{}: True{}
    case False{} True{}: True{}
    case _ _: False{}

# [proof->req~behavioral-k-induction~1]
def one_eventually_syntactic_relax_differs() ->
    {Logic.bool_eq(one_of_two(True{}, False{}), one_of_two(True{}, True{})) == False{} : Bool}:
  {==}
