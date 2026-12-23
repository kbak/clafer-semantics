import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Clafer/Behavioral/KInduction/TemporalTester: clean Data-first Bend 2
# companion for all 7 1-step Pnueli-Zaks temporal testers (Previous, Since,
# Next, Always, WeakUntil, Eventually, StrongUntil), exact past-future
# SafetyDuality (X <-> Y, G <-> O, W <-> S), T2 parent-lifetime dualities and
# cancellation, positive-monotone syntactic liveness relaxation, and the
# `one x | F p(x)` syntactic `F -> True` unsoundness witness (PR #431).

# ---------------------------------------------------------------------------
# 1. All 7 1-step Pnueli-Zaks temporal testers & finite-trace proofs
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

def eventually_tester_step(+out_cur: Bool, +a_cur: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_cur, Bool.or(a_cur, out_next))

def strong_until_tester_step(+out_cur: Bool, +a_cur: Bool, +b_cur: Bool, +out_next: Bool) -> Bool:
  Logic.bool_eq(out_cur, Bool.or(b_cur, Bool.and(a_cur, out_next)))

# Buchi fairness obligations for liveness testers:
# `Eventually`: `GF (!v || a)`; `StrongUntil`: `GF (!v || b)`.
def eventually_tester_fair(+out_cur: Bool, +a_cur: Bool) -> Bool:
  Bool.or(Bool.not(out_cur), a_cur)

def strong_until_tester_fair(+out_cur: Bool, +b_cur: Bool) -> Bool:
  Bool.or(Bool.not(out_cur), b_cur)

# Trace-step records pairing input signal(s) with tester variable `v`.
# [impl->req~behavioral-k-induction~1]
type AVStep is Data:
  AVStep{+a: Bool, +v: Bool}

type ABVStep is Data:
  ABVStep{+a: Bool, +b: Bool, +v: Bool}

def head_av_v(+tr: List<&2, AVStep>, +v_end: Bool) -> Bool:
  match tr:
    case Nil{}: v_end
    case AVStep{_, v} <> _: v

def head_abv_v(+tr: List<&2, ABVStep>, +v_end: Bool) -> Bool:
  match tr:
    case Nil{}: v_end
    case ABVStep{_, _, v} <> _: v

def all_av_a(+tr: List<&2, AVStep>) -> Bool:
  match tr:
    case Nil{}: True{}
    case AVStep{a, _} <> rest: Bool.and(a, all_av_a(rest))

def always_tester_trace_ok(+tr: List<&2, AVStep>, +v_end: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case AVStep{a, v} <> rest:
      Bool.and(
        always_tester_step(v, a, head_av_v(rest, v_end)),
        always_tester_trace_ok(rest, v_end))

def always_step_true(+a: Bool, +vn: Bool,
    h: {always_tester_step(True{}, a, vn) == True{} : Bool}) ->
    {Bool.and(a, vn) == True{} : Bool}:
  match a vn:
    case True{} True{}: {==}
    case True{} False{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case False{} True{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case False{} False{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})

def always_trace_join(+a: Bool, +rest: List<&2, AVStep>, +v_end: Bool,
    ha: {a == True{} : Bool},
    rec: Logic.And({all_av_a(rest) == True{} : Bool}, {v_end == True{} : Bool})) ->
    Logic.And({Bool.and(a, all_av_a(rest)) == True{} : Bool}, {v_end == True{} : Bool}):
  match rec:
    case (hrest_a, hvend):
      (Logic.and_join(a, all_av_a(rest), ha, hrest_a), hvend)

# Fairness-free soundness of `Always` tester unfolded over arbitrary finite traces:
# if `always_tester_trace_ok(tr, v_end)` holds and the initial tester bit is True,
# then `a` holds at EVERY step of `tr` (and the terminal bit `v_end` is True).
# [proof->req~behavioral-k-induction~1]
def always_tester_trace_sound(+tr: List<&2, AVStep>, +v_end: Bool,
    +hok: {always_tester_trace_ok(tr, v_end) == True{} : Bool},
    +hv0: {head_av_v(tr, v_end) == True{} : Bool}) ->
    Logic.And({all_av_a(tr) == True{} : Bool}, {v_end == True{} : Bool}):
  match tr:
    case Nil{}: ({==}, hv0)
    case AVStep{a, v} <> rest:
      +hstep_v: {always_tester_step(v, a, head_av_v(rest, v_end)) == True{} : Bool} =
        Logic.and_left(
          always_tester_step(v, a, head_av_v(rest, v_end)),
          always_tester_trace_ok(rest, v_end), hok)
      +hrest_ok: {always_tester_trace_ok(rest, v_end) == True{} : Bool} =
        Logic.and_right(
          always_tester_step(v, a, head_av_v(rest, v_end)),
          always_tester_trace_ok(rest, v_end), hok)
      +hstep_t: {always_tester_step(True{}, a, head_av_v(rest, v_end)) == True{} : Bool} =
        Equal.trans(Bool, always_tester_step(True{}, a, head_av_v(rest, v_end)),
          always_tester_step(v, a, head_av_v(rest, v_end)), True{},
          Equal.cong(Bool, Bool, x => always_tester_step(x, a, head_av_v(rest, v_end)),
            True{}, v, Equal.sym(Bool, v, True{}, hv0)),
          hstep_v)
      +hab: {Bool.and(a, head_av_v(rest, v_end)) == True{} : Bool} =
        always_step_true(a, head_av_v(rest, v_end), hstep_t)
      +ha: {a == True{} : Bool} = Logic.and_left(a, head_av_v(rest, v_end), hab)
      +hvn: {head_av_v(rest, v_end) == True{} : Bool} = Logic.and_right(a, head_av_v(rest, v_end), hab)
      always_trace_join(a, rest, v_end, ha, always_tester_trace_sound(rest, v_end, hrest_ok, hvn))

# Independent finite-prefix weak-until denotation on `ABVStep` traces.
def abv_weak_until_prefix(+tr: List<&2, ABVStep>) -> Bool:
  match tr:
    case Nil{}: True{}
    case ABVStep{a, b, _} <> rest: Bool.or(b, Bool.and(a, abv_weak_until_prefix(rest)))

def weak_until_tester_trace_ok(+tr: List<&2, ABVStep>, +v_end: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case ABVStep{a, b, v} <> rest:
      Bool.and(
        weak_until_tester_step(v, a, b, head_abv_v(rest, v_end)),
        weak_until_tester_trace_ok(rest, v_end))

def strong_until_tester_trace_ok(+tr: List<&2, ABVStep>, +v_end: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case ABVStep{a, b, v} <> rest:
      Bool.and(
        strong_until_tester_step(v, a, b, head_abv_v(rest, v_end)),
        strong_until_tester_trace_ok(rest, v_end))

def weak_until_step_true(+a: Bool, +b: Bool, +vn: Bool,
    h: {weak_until_tester_step(True{}, a, b, vn) == True{} : Bool}) ->
    {Bool.or(b, Bool.and(a, vn)) == True{} : Bool}:
  match a b vn:
    case _ True{} _: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case False{} False{} _: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})

# Fairness-free soundness of `WeakUntil` tester unfolded over arbitrary finite traces.
# [proof->req~behavioral-k-induction~1]
def weak_until_tester_trace_sound(+tr: List<&2, ABVStep>, +v_end: Bool,
    +hok: {weak_until_tester_trace_ok(tr, v_end) == True{} : Bool},
    +hv0: {head_abv_v(tr, v_end) == True{} : Bool}) ->
    {abv_weak_until_prefix(tr) == True{} : Bool}:
  match tr:
    case Nil{}: {==}
    case ABVStep{a, True{}, _} <> _: {==}
    case ABVStep{a, False{}, v} <> rest:
      +hstep_v: {weak_until_tester_step(v, a, False{}, head_abv_v(rest, v_end)) == True{} : Bool} =
        Logic.and_left(
          weak_until_tester_step(v, a, False{}, head_abv_v(rest, v_end)),
          weak_until_tester_trace_ok(rest, v_end), hok)
      +hrest_ok: {weak_until_tester_trace_ok(rest, v_end) == True{} : Bool} =
        Logic.and_right(
          weak_until_tester_step(v, a, False{}, head_abv_v(rest, v_end)),
          weak_until_tester_trace_ok(rest, v_end), hok)
      +hstep_t: {weak_until_tester_step(True{}, a, False{}, head_abv_v(rest, v_end)) == True{} : Bool} =
        Equal.trans(Bool, weak_until_tester_step(True{}, a, False{}, head_abv_v(rest, v_end)),
          weak_until_tester_step(v, a, False{}, head_abv_v(rest, v_end)), True{},
          Equal.cong(Bool, Bool, x => weak_until_tester_step(x, a, False{}, head_abv_v(rest, v_end)),
            True{}, v, Equal.sym(Bool, v, True{}, hv0)),
          hstep_v)
      +hav: {Bool.and(a, head_abv_v(rest, v_end)) == True{} : Bool} =
        weak_until_step_true(a, False{}, head_abv_v(rest, v_end), hstep_t)
      +ha: {a == True{} : Bool} = Logic.and_left(a, head_abv_v(rest, v_end), hav)
      +hvn: {head_abv_v(rest, v_end) == True{} : Bool} = Logic.and_right(a, head_abv_v(rest, v_end), hav)
      +hrec: {abv_weak_until_prefix(rest) == True{} : Bool} =
        weak_until_tester_trace_sound(rest, v_end, hrest_ok, hvn)
      Logic.and_join(a, abv_weak_until_prefix(rest), ha, hrec)

def strong_eq_weak_trace_ok(+tr: List<&2, ABVStep>, +v_end: Bool) ->
    {strong_until_tester_trace_ok(tr, v_end) == weak_until_tester_trace_ok(tr, v_end) : Bool}:
  match tr:
    case Nil{}: {==}
    case ABVStep{a, b, v} <> rest:
      %Equal.sym(Bool, strong_until_tester_trace_ok(rest, v_end), weak_until_tester_trace_ok(rest, v_end),
        strong_eq_weak_trace_ok(rest, v_end)) :
        {Bool.and(strong_until_tester_step(v, a, b, head_abv_v(rest, v_end)), _) ==
         Bool.and(weak_until_tester_step(v, a, b, head_abv_v(rest, v_end)), weak_until_tester_trace_ok(rest, v_end)) : Bool}
      {==}

# Dropping Buchi fairness on `StrongUntil` tester soundly implies `WeakUntil`
# over arbitrary finite traces (`Tester.strongUntil_relax_sound`).
# [proof->req~behavioral-k-induction~1]
def strong_until_relax_trace_sound(+tr: List<&2, ABVStep>, +v_end: Bool,
    +hok: {strong_until_tester_trace_ok(tr, v_end) == True{} : Bool},
    +hv0: {head_abv_v(tr, v_end) == True{} : Bool}) ->
    {abv_weak_until_prefix(tr) == True{} : Bool}:
  +hwok: {weak_until_tester_trace_ok(tr, v_end) == True{} : Bool} =
    Equal.trans(Bool, weak_until_tester_trace_ok(tr, v_end),
      strong_until_tester_trace_ok(tr, v_end), True{},
      Equal.sym(Bool, strong_until_tester_trace_ok(tr, v_end), weak_until_tester_trace_ok(tr, v_end),
        strong_eq_weak_trace_ok(tr, v_end)),
      hok)
  weak_until_tester_trace_sound(tr, v_end, hwok, hv0)

# Exactness of `Previous` 1-step tester over arbitrary finite traces.
def prev_tester_trace_loop(+tr: List<&2, AVStep>, +prev_a: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case AVStep{a, v} <> rest:
      Bool.and(prev_tester_step(prev_a, v), prev_tester_trace_loop(rest, a))

def prev_tester_trace_ok(+tr: List<&2, AVStep>) -> Bool:
  prev_tester_trace_loop(tr, False{})

def av_v_list(+tr: List<&2, AVStep>) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case AVStep{_, v} <> rest: v <> av_v_list(rest)

def prev_denote_loop(+tr: List<&2, AVStep>, +prev_a: Bool) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case AVStep{a, _} <> rest: prev_a <> prev_denote_loop(rest, a)

def prev_denote(+tr: List<&2, AVStep>) -> List<&2, Bool>:
  prev_denote_loop(tr, False{})

def prev_tester_loop_exact(+tr: List<&2, AVStep>, +prev_a: Bool,
    +hok: {prev_tester_trace_loop(tr, prev_a) == True{} : Bool}) ->
    {av_v_list(tr) == prev_denote_loop(tr, prev_a) : List<&2, Bool>}:
  match tr:
    case Nil{}: {==}
    case AVStep{a, v} <> rest:
      +hhead: {prev_tester_step(prev_a, v) == True{} : Bool} =
        Logic.and_left(prev_tester_step(prev_a, v), prev_tester_trace_loop(rest, a), hok)
      +htail: {prev_tester_trace_loop(rest, a) == True{} : Bool} =
        Logic.and_right(prev_tester_step(prev_a, v), prev_tester_trace_loop(rest, a), hok)
      +hv_eq: {v == prev_a : Bool} = Logic.bool_eq_sound(v, prev_a, hhead)
      +hrest_eq: {av_v_list(rest) == prev_denote_loop(rest, a) : List<&2, Bool>} =
        prev_tester_loop_exact(rest, a, htail)
      Equal.trans(List<&2, Bool>, v <> av_v_list(rest), prev_a <> av_v_list(rest),
        prev_a <> prev_denote_loop(rest, a),
        Equal.cong(Bool, List<&2, Bool>, x => x <> av_v_list(rest), v, prev_a, hv_eq),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, xs => prev_a <> xs, av_v_list(rest),
          prev_denote_loop(rest, a), hrest_eq))

# [proof->req~behavioral-k-induction~1]
def prev_tester_trace_exact(+tr: List<&2, AVStep>,
    +hok: {prev_tester_trace_ok(tr) == True{} : Bool}) ->
    {av_v_list(tr) == prev_denote(tr) : List<&2, Bool>}:
  prev_tester_loop_exact(tr, False{}, hok)

# Exactness of `Since` 1-step tester over arbitrary finite traces.
def since_tester_trace_loop(+tr: List<&2, ABVStep>, +out_prev: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case ABVStep{a, b, v} <> rest:
      Bool.and(since_tester_step(a, b, out_prev, v), since_tester_trace_loop(rest, v))

def since_tester_trace_ok(+tr: List<&2, ABVStep>) -> Bool:
  since_tester_trace_loop(tr, False{})

def abv_v_list(+tr: List<&2, ABVStep>) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case ABVStep{_, _, v} <> rest: v <> abv_v_list(rest)

def since_denote_loop(+tr: List<&2, ABVStep>, +out_prev: Bool) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case ABVStep{a, b, _} <> rest:
      Bool.or(b, Bool.and(a, out_prev)) <> since_denote_loop(rest, Bool.or(b, Bool.and(a, out_prev)))

def since_denote(+tr: List<&2, ABVStep>) -> List<&2, Bool>:
  since_denote_loop(tr, False{})

def since_tester_loop_exact(+tr: List<&2, ABVStep>, +out_prev: Bool,
    +hok: {since_tester_trace_loop(tr, out_prev) == True{} : Bool}) ->
    {abv_v_list(tr) == since_denote_loop(tr, out_prev) : List<&2, Bool>}:
  match tr:
    case Nil{}: {==}
    case ABVStep{a, b, v} <> rest:
      +hhead: {since_tester_step(a, b, out_prev, v) == True{} : Bool} =
        Logic.and_left(since_tester_step(a, b, out_prev, v), since_tester_trace_loop(rest, v), hok)
      +htail: {since_tester_trace_loop(rest, v) == True{} : Bool} =
        Logic.and_right(since_tester_step(a, b, out_prev, v), since_tester_trace_loop(rest, v), hok)
      +expected: Bool = Bool.or(b, Bool.and(a, out_prev))
      +hv_eq: {v == expected : Bool} = Logic.bool_eq_sound(v, expected, hhead)
      +htail_exp: {since_tester_trace_loop(rest, expected) == True{} : Bool} =
        Equal.trans(Bool, since_tester_trace_loop(rest, expected),
          since_tester_trace_loop(rest, v), True{},
          Equal.cong(Bool, Bool, x => since_tester_trace_loop(rest, x), expected, v,
            Equal.sym(Bool, v, expected, hv_eq)),
          htail)
      +hrest_eq: {abv_v_list(rest) == since_denote_loop(rest, expected) : List<&2, Bool>} =
        since_tester_loop_exact(rest, expected, htail_exp)
      Equal.trans(List<&2, Bool>, v <> abv_v_list(rest), expected <> abv_v_list(rest),
        expected <> since_denote_loop(rest, expected),
        Equal.cong(Bool, List<&2, Bool>, x => x <> abv_v_list(rest), v, expected, hv_eq),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, xs => expected <> xs, abv_v_list(rest),
          since_denote_loop(rest, expected), hrest_eq))

# [proof->req~behavioral-k-induction~1]
def since_tester_trace_exact(+tr: List<&2, ABVStep>,
    +hok: {since_tester_trace_ok(tr) == True{} : Bool}) ->
    {abv_v_list(tr) == since_denote(tr) : List<&2, Bool>}:
  since_tester_loop_exact(tr, False{}, hok)

# Exactness of `Next` 1-step tester over arbitrary finite traces (given terminal next-a).
def head_av_a(+tr: List<&2, AVStep>, +a_end: Bool) -> Bool:
  match tr:
    case Nil{}: a_end
    case AVStep{a, _} <> _: a

def next_tester_trace_ok(+tr: List<&2, AVStep>, +a_end: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case AVStep{_, v} <> rest:
      Bool.and(next_tester_step(v, head_av_a(rest, a_end)), next_tester_trace_ok(rest, a_end))

def next_denote(+tr: List<&2, AVStep>, +a_end: Bool) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case AVStep{_, _} <> rest: head_av_a(rest, a_end) <> next_denote(rest, a_end)

# [proof->req~behavioral-k-induction~1]
def next_tester_trace_exact(+tr: List<&2, AVStep>, +a_end: Bool,
    +hok: {next_tester_trace_ok(tr, a_end) == True{} : Bool}) ->
    {av_v_list(tr) == next_denote(tr, a_end) : List<&2, Bool>}:
  match tr:
    case Nil{}: {==}
    case AVStep{_, v} <> rest:
      +hhead: {next_tester_step(v, head_av_a(rest, a_end)) == True{} : Bool} =
        Logic.and_left(next_tester_step(v, head_av_a(rest, a_end)), next_tester_trace_ok(rest, a_end), hok)
      +htail: {next_tester_trace_ok(rest, a_end) == True{} : Bool} =
        Logic.and_right(next_tester_step(v, head_av_a(rest, a_end)), next_tester_trace_ok(rest, a_end), hok)
      +hv_eq: {v == head_av_a(rest, a_end) : Bool} = Logic.bool_eq_sound(v, head_av_a(rest, a_end), hhead)
      +hrest_eq: {av_v_list(rest) == next_denote(rest, a_end) : List<&2, Bool>} =
        next_tester_trace_exact(rest, a_end, htail)
      Equal.trans(List<&2, Bool>, v <> av_v_list(rest), head_av_a(rest, a_end) <> av_v_list(rest),
        head_av_a(rest, a_end) <> next_denote(rest, a_end),
        Equal.cong(Bool, List<&2, Bool>, x => x <> av_v_list(rest), v, head_av_a(rest, a_end), hv_eq),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, xs => head_av_a(rest, a_end) <> xs,
          av_v_list(rest), next_denote(rest, a_end), hrest_eq))

# Buchi fairness necessity witness for `Eventually` and `StrongUntil` testers:
# unfair 1-step equations admit stuttering `v = True` while `a = False` / `b = False`,
# whereas the Buchi fairness predicates reject those stuttering cycles.
# [proof->req~behavioral-k-induction~1]
def liveness_testers_stutter_rejected_by_fairness() ->
    {Bool.and(
      Bool.and(eventually_tester_step(True{}, False{}, True{}),
        Bool.not(eventually_tester_fair(True{}, False{}))),
      Bool.and(strong_until_tester_step(True{}, True{}, False{}, True{}),
        Bool.not(strong_until_tester_fair(True{}, False{})))) == True{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# 2. Past-future `SafetyDuality` (`X <-> Y`, `G <-> O`, `W <-> S`) & T2 lifetimes
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type GuardObs is Data:
  GuardObs{+g: Bool, +a: Bool}

def head_guard_a(+tr: List<&2, GuardObs>) -> Maybe<&2, Bool>:
  match tr:
    case Nil{}: None{}
    case GuardObs{_, a} <> _: Some{a}

def check_next_at(+g: Bool, +next_a: Maybe<&2, Bool>) -> Bool:
  match next_a:
    case None{}: True{}
    case Some{a1}: Logic.imp_bool(g, a1)

# Independent future lookahead for `X`: at every step `t` with successor `t+1`,
# `g[t] => a[t+1]` (inspects adjacent element directly; carries no past latch).
# [impl->req~behavioral-k-induction~1]
def all_next_guard(+tr: List<&2, GuardObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g0, _} <> rest:
      Bool.and(check_next_at(g0, head_guard_a(rest)), all_next_guard(rest))

# Past dual check: `Y g => a` with deterministic 1-step previous latch (`prev_g0 = False`).
# [impl->req~behavioral-k-induction~1]
def all_prev_guard_loop(+tr: List<&2, GuardObs>, +prev_g: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardObs{g_cur, a_cur} <> tail:
      Bool.and(Logic.imp_bool(prev_g, a_cur), all_prev_guard_loop(tail, g_cur))

def all_prev_guard(+tr: List<&2, GuardObs>) -> Bool:
  all_prev_guard_loop(tr, False{})

def next_prev_shift(+tr: List<&2, GuardObs>, +prev_g: Bool) ->
    {all_prev_guard_loop(tr, prev_g) ==
     Bool.and(check_next_at(prev_g, head_guard_a(tr)), all_next_guard(tr)) : Bool}:
  match tr:
    case Nil{}:
      match prev_g:
        case False{}: {==}
        case True{}: {==}
    case GuardObs{g0, a0} <> rest:
      %Equal.sym(Bool, all_prev_guard_loop(rest, g0),
        Bool.and(check_next_at(g0, head_guard_a(rest)), all_next_guard(rest)),
        next_prev_shift(rest, g0)) :
        {Bool.and(Logic.imp_bool(prev_g, a0), _) ==
         Bool.and(Logic.imp_bool(prev_g, a0),
           Bool.and(check_next_at(g0, head_guard_a(rest)), all_next_guard(rest))) : Bool}
      {==}

def check_next_false_true(+m: Maybe<&2, Bool>) -> {check_next_at(False{}, m) == True{} : Bool}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

# Exact `X <-> Y` safety duality over arbitrary finite trace prefixes (non-trivial
# equivalence between direct future lookahead and deterministic past latch).
# [proof->req~behavioral-k-induction~1]
def safety_duality_next_prev(+tr: List<&2, GuardObs>) ->
    {all_next_guard(tr) == all_prev_guard(tr) : Bool}:
  +hshift: {all_prev_guard_loop(tr, False{}) ==
      Bool.and(check_next_at(False{}, head_guard_a(tr)), all_next_guard(tr)) : Bool} =
    next_prev_shift(tr, False{})
  +hzero: {Bool.and(check_next_at(False{}, head_guard_a(tr)), all_next_guard(tr)) == all_next_guard(tr) : Bool} =
    Equal.cong(Bool, Bool, x => Bool.and(x, all_next_guard(tr)),
      check_next_at(False{}, head_guard_a(tr)), True{}, check_next_false_true(head_guard_a(tr)))
  Equal.sym(Bool, all_prev_guard_loop(tr, False{}), all_next_guard(tr),
    Equal.trans(Bool, all_prev_guard_loop(tr, False{}),
      Bool.and(check_next_at(False{}, head_guard_a(tr)), all_next_guard(tr)),
      all_next_guard(tr), hshift, hzero))

# Future check for `G`: at every step `t`, `g[t] => (forall j >= t, a[j])`.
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
# 2b. Exact `W <-> S` safety duality (`forall_weakUntil_iff_since`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type GuardAB is Data:
  GuardAB{+g: Bool, +a: Bool, +b: Bool}

def weak_until_future(+tr: List<&2, GuardAB>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardAB{_, a, b} <> rest:
      Bool.or(b, Bool.and(a, weak_until_future(rest)))

# Future specification: at every step `t`, `g[t] => (a W b)[t]`.
# [impl->req~behavioral-k-induction~1]
def all_weak_until_guard(+tr: List<&2, GuardAB>) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardAB{g, a, b} <> rest:
      Bool.and(
        Logic.imp_bool(g, Bool.or(b, Bool.and(a, weak_until_future(rest)))),
        all_weak_until_guard(rest))

# Past dual specification: `Temporal.since (!b) (g && !b) => a` via 1-step `since` latch.
# [impl->req~behavioral-k-induction~1]
def all_since_guard_loop(+tr: List<&2, GuardAB>, +active: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case GuardAB{g, a, b} <> rest:
      Bool.and(
        Logic.imp_bool(Bool.and(Bool.not(b), Bool.or(g, active)), a),
        all_since_guard_loop(rest, Bool.and(Bool.not(b), Bool.or(g, active))))

def all_since_guard(+tr: List<&2, GuardAB>) -> Bool:
  all_since_guard_loop(tr, False{})

def bool_and_assoc(+x: Bool, +y: Bool, +z: Bool) ->
    {Bool.and(Bool.and(x, y), z) == Bool.and(x, Bool.and(y, z)) : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def ws_absorb(+g: Bool, +x: Bool, +y: Bool, +z: Bool) ->
    {Bool.and(Bool.and(x, y), Bool.and(Logic.imp_bool(g, Bool.and(x, y)), z)) ==
     Bool.and(x, Bool.and(y, z)) : Bool}:
  match g x y:
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def imp_true_const(+g: Bool) -> {Logic.imp_bool(g, True{}) == True{} : Bool}:
  match g:
    case False{}: {==}
    case True{}: {==}

def ws_step_both(+g: Bool, +a: Bool, +b: Bool, +rest: List<&2, GuardAB>,
    ih: Logic.And(
      {all_weak_until_guard(rest) == all_since_guard_loop(rest, False{}) : Bool},
      {Bool.and(weak_until_future(rest), all_weak_until_guard(rest)) == all_since_guard_loop(rest, True{}) : Bool})) ->
    Logic.And(
      {all_weak_until_guard(GuardAB{g, a, b} <> rest) == all_since_guard_loop(GuardAB{g, a, b} <> rest, False{}) : Bool},
      {Bool.and(weak_until_future(GuardAB{g, a, b} <> rest), all_weak_until_guard(GuardAB{g, a, b} <> rest)) ==
       all_since_guard_loop(GuardAB{g, a, b} <> rest, True{}) : Bool}):
  match g b:
    case _ True{}:
      match ih:
        case (+ih_f, _):
          +himp: {Logic.imp_bool(g, True{}) == True{} : Bool} = imp_true_const(g)
          +h0: {Bool.and(Logic.imp_bool(g, True{}), all_weak_until_guard(rest)) == all_since_guard_loop(rest, False{}) : Bool} =
            Equal.trans(Bool,
              Bool.and(Logic.imp_bool(g, True{}), all_weak_until_guard(rest)),
              all_weak_until_guard(rest),
              all_since_guard_loop(rest, False{}),
              Equal.cong(Bool, Bool, x => Bool.and(x, all_weak_until_guard(rest)),
                Logic.imp_bool(g, True{}), True{}, himp),
              ih_f)
          (h0, h0)
    case False{} False{}:
      match ih:
        case (+ih_f, +ih_t):
          +ht: {Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest)) ==
                Bool.and(a, all_since_guard_loop(rest, True{})) : Bool} =
            Equal.trans(Bool,
              Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest)),
              Bool.and(a, Bool.and(weak_until_future(rest), all_weak_until_guard(rest))),
              Bool.and(a, all_since_guard_loop(rest, True{})),
              bool_and_assoc(a, weak_until_future(rest), all_weak_until_guard(rest)),
              Equal.cong(Bool, Bool, x => Bool.and(a, x),
                Bool.and(weak_until_future(rest), all_weak_until_guard(rest)),
                all_since_guard_loop(rest, True{}), ih_t))
          (ih_f, ht)
    case True{} False{}:
      match ih:
        case (_, +ih_t):
          +hf: {Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest)) ==
                Bool.and(a, all_since_guard_loop(rest, True{})) : Bool} =
            Equal.trans(Bool,
              Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest)),
              Bool.and(a, Bool.and(weak_until_future(rest), all_weak_until_guard(rest))),
              Bool.and(a, all_since_guard_loop(rest, True{})),
              bool_and_assoc(a, weak_until_future(rest), all_weak_until_guard(rest)),
              Equal.cong(Bool, Bool, x => Bool.and(a, x),
                Bool.and(weak_until_future(rest), all_weak_until_guard(rest)),
                all_since_guard_loop(rest, True{}), ih_t))
          +ht: {Bool.and(Bool.and(a, weak_until_future(rest)),
                  Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest))) ==
                Bool.and(a, all_since_guard_loop(rest, True{})) : Bool} =
            Equal.trans(Bool,
              Bool.and(Bool.and(a, weak_until_future(rest)),
                Bool.and(Bool.and(a, weak_until_future(rest)), all_weak_until_guard(rest))),
              Bool.and(a, Bool.and(weak_until_future(rest), all_weak_until_guard(rest))),
              Bool.and(a, all_since_guard_loop(rest, True{})),
              ws_absorb(True{}, a, weak_until_future(rest), all_weak_until_guard(rest)),
              Equal.cong(Bool, Bool, x => Bool.and(a, x),
                Bool.and(weak_until_future(rest), all_weak_until_guard(rest)),
                all_since_guard_loop(rest, True{}), ih_t))
          (hf, ht)

def safety_duality_ws_both(+tr: List<&2, GuardAB>) ->
    Logic.And(
      {all_weak_until_guard(tr) == all_since_guard_loop(tr, False{}) : Bool},
      {Bool.and(weak_until_future(tr), all_weak_until_guard(tr)) == all_since_guard_loop(tr, True{}) : Bool}):
  match tr:
    case Nil{}: ({==}, {==})
    case GuardAB{g, a, b} <> rest:
      ws_step_both(g, a, b, rest, safety_duality_ws_both(rest))

def fst_data(-A: Data, -B: Data, p: Logic.And(A, B)) -> A:
  match p:
    case (x, _): x

# Exact `W <-> S` safety duality over arbitrary finite trace prefixes.
# [proof->req~behavioral-k-induction~1]
def safety_duality_weak_until_since(+tr: List<&2, GuardAB>) ->
    {all_weak_until_guard(tr) == all_since_guard(tr) : Bool}:
  fst_data(
    {all_weak_until_guard(tr) == all_since_guard_loop(tr, False{}) : Bool},
    {Bool.and(weak_until_future(tr), all_weak_until_guard(tr)) == all_since_guard_loop(tr, True{}) : Bool},
    safety_duality_ws_both(tr))

# ---------------------------------------------------------------------------
# 2c. T2 parent-lifetime safety dualities (`forall_lifetime_{next,always}_iff`)
#     and parent-death cancellation
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type LifetimeObs is Data:
  LifetimeObs{+g: Bool, +p: Bool, +a: Bool}

def lift_lifetime_next(+tr: List<&2, LifetimeObs>) -> List<&2, GuardObs>:
  match tr:
    case Nil{}: Nil{}
    case LifetimeObs{g, p, a} <> rest:
      GuardObs{g, Logic.imp_bool(p, a)} <> lift_lifetime_next(rest)

def head_life_pa(+tr: List<&2, LifetimeObs>) -> Maybe<&2, Bool>:
  match tr:
    case Nil{}: None{}
    case LifetimeObs{_, p, a} <> _: Some{Logic.imp_bool(p, a)}

# Future T2 parent-bounded `X`: `g[t] => (p[t+1] => a[t+1])`.
# [impl->req~behavioral-k-induction~1]
def all_lifetime_next(+tr: List<&2, LifetimeObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case LifetimeObs{g0, _, _} <> rest:
      Bool.and(check_next_at(g0, head_life_pa(rest)), all_lifetime_next(rest))

# Past T2 dual: `(Y g && p) => a` via deterministic 1-step previous latch.
# [impl->req~behavioral-k-induction~1]
def all_lifetime_prev_loop(+tr: List<&2, LifetimeObs>, +prev_g: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case LifetimeObs{g, p, a} <> rest:
      Bool.and(Logic.imp_bool(Bool.and(prev_g, p), a), all_lifetime_prev_loop(rest, g))

def all_lifetime_prev(+tr: List<&2, LifetimeObs>) -> Bool:
  all_lifetime_prev_loop(tr, False{})

def imp_curry(+x: Bool, +y: Bool, +z: Bool) ->
    {Logic.imp_bool(x, Logic.imp_bool(y, z)) == Logic.imp_bool(Bool.and(x, y), z) : Bool}:
  match x y:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def head_life_eq(+tr: List<&2, LifetimeObs>) ->
    {head_life_pa(tr) == head_guard_a(lift_lifetime_next(tr)) : Maybe<&2, Bool>}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{_, _, _} <> _: {==}

def all_lifetime_next_eq_lift(+tr: List<&2, LifetimeObs>) ->
    {all_lifetime_next(tr) == all_next_guard(lift_lifetime_next(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{g0, _, _} <> rest:
      +h1: {check_next_at(g0, head_life_pa(rest)) == check_next_at(g0, head_guard_a(lift_lifetime_next(rest))) : Bool} =
        Equal.cong(Maybe<&2, Bool>, Bool, m => check_next_at(g0, m),
          head_life_pa(rest), head_guard_a(lift_lifetime_next(rest)), head_life_eq(rest))
      +h2: {all_lifetime_next(rest) == all_next_guard(lift_lifetime_next(rest)) : Bool} =
        all_lifetime_next_eq_lift(rest)
      Equal.trans(Bool,
        Bool.and(check_next_at(g0, head_life_pa(rest)), all_lifetime_next(rest)),
        Bool.and(check_next_at(g0, head_guard_a(lift_lifetime_next(rest))), all_lifetime_next(rest)),
        Bool.and(check_next_at(g0, head_guard_a(lift_lifetime_next(rest))), all_next_guard(lift_lifetime_next(rest))),
        Equal.cong(Bool, Bool, x => Bool.and(x, all_lifetime_next(rest)),
          check_next_at(g0, head_life_pa(rest)), check_next_at(g0, head_guard_a(lift_lifetime_next(rest))), h1),
        Equal.cong(Bool, Bool, y => Bool.and(check_next_at(g0, head_guard_a(lift_lifetime_next(rest))), y),
          all_lifetime_next(rest), all_next_guard(lift_lifetime_next(rest)), h2))

def all_lifetime_prev_eq_lift(+tr: List<&2, LifetimeObs>, +prev_g: Bool) ->
    {all_prev_guard_loop(lift_lifetime_next(tr), prev_g) == all_lifetime_prev_loop(tr, prev_g) : Bool}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{g, p, a} <> rest:
      +h1: {Logic.imp_bool(prev_g, Logic.imp_bool(p, a)) == Logic.imp_bool(Bool.and(prev_g, p), a) : Bool} =
        imp_curry(prev_g, p, a)
      +h2: {all_prev_guard_loop(lift_lifetime_next(rest), g) == all_lifetime_prev_loop(rest, g) : Bool} =
        all_lifetime_prev_eq_lift(rest, g)
      Equal.trans(Bool,
        Bool.and(Logic.imp_bool(prev_g, Logic.imp_bool(p, a)), all_prev_guard_loop(lift_lifetime_next(rest), g)),
        Bool.and(Logic.imp_bool(Bool.and(prev_g, p), a), all_prev_guard_loop(lift_lifetime_next(rest), g)),
        Bool.and(Logic.imp_bool(Bool.and(prev_g, p), a), all_lifetime_prev_loop(rest, g)),
        Equal.cong(Bool, Bool, x => Bool.and(x, all_prev_guard_loop(lift_lifetime_next(rest), g)),
          Logic.imp_bool(prev_g, Logic.imp_bool(p, a)), Logic.imp_bool(Bool.and(prev_g, p), a), h1),
        Equal.cong(Bool, Bool, y => Bool.and(Logic.imp_bool(Bool.and(prev_g, p), a), y),
          all_prev_guard_loop(lift_lifetime_next(rest), g), all_lifetime_prev_loop(rest, g), h2))

# Exact T2 parent-bounded `X <-> Y` duality (`SafetyDuality.forall_lifetime_next_iff`).
# [proof->req~behavioral-k-induction~1]
def safety_duality_lifetime_next(+tr: List<&2, LifetimeObs>) ->
    {all_lifetime_next(tr) == all_lifetime_prev(tr) : Bool}:
  Equal.trans(Bool, all_lifetime_next(tr), all_prev_guard(lift_lifetime_next(tr)), all_lifetime_prev(tr),
    Equal.trans(Bool, all_lifetime_next(tr), all_next_guard(lift_lifetime_next(tr)),
      all_prev_guard(lift_lifetime_next(tr)),
      all_lifetime_next_eq_lift(tr),
      safety_duality_next_prev(lift_lifetime_next(tr))),
    all_lifetime_prev_eq_lift(tr, False{}))

# T2 parent-bounded `G <-> O` (`SafetyDuality.forall_lifetime_always_iff`):
# `Lifetime.always p a` stops when parent `p` becomes False (equivalent to `a W (!p)`),
# while `Lifetime.once p g` resets its latch whenever parent `p` becomes False.
def lift_lifetime_always(+tr: List<&2, LifetimeObs>) -> List<&2, GuardAB>:
  match tr:
    case Nil{}: Nil{}
    case LifetimeObs{g, p, a} <> rest:
      GuardAB{g, a, Bool.not(p)} <> lift_lifetime_always(rest)

def lifetime_always_future(+tr: List<&2, LifetimeObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case LifetimeObs{_, p, a} <> rest:
      Bool.or(Bool.not(p), Bool.and(a, lifetime_always_future(rest)))

# [impl->req~behavioral-k-induction~1]
def all_lifetime_always(+tr: List<&2, LifetimeObs>) -> Bool:
  match tr:
    case Nil{}: True{}
    case LifetimeObs{g, p, a} <> rest:
      Bool.and(
        Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, lifetime_always_future(rest)))),
        all_lifetime_always(rest))

# [impl->req~behavioral-k-induction~1]
def all_lifetime_once_loop(+tr: List<&2, LifetimeObs>, +active: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case LifetimeObs{g, p, a} <> rest:
      Bool.and(
        Logic.imp_bool(Bool.and(p, Bool.or(g, active)), a),
        all_lifetime_once_loop(rest, Bool.and(p, Bool.or(g, active))))

def all_lifetime_once(+tr: List<&2, LifetimeObs>) -> Bool:
  all_lifetime_once_loop(tr, False{})

def not_not(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def lifetime_future_eq_lift(+tr: List<&2, LifetimeObs>) ->
    {lifetime_always_future(tr) == weak_until_future(lift_lifetime_always(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{_, p, a} <> rest:
      Equal.cong(Bool, Bool, x => Bool.or(Bool.not(p), Bool.and(a, x)),
        lifetime_always_future(rest), weak_until_future(lift_lifetime_always(rest)),
        lifetime_future_eq_lift(rest))

def all_lifetime_always_eq_lift(+tr: List<&2, LifetimeObs>) ->
    {all_lifetime_always(tr) == all_weak_until_guard(lift_lifetime_always(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{g, p, a} <> rest:
      +h1: {Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, lifetime_always_future(rest)))) ==
            Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, weak_until_future(lift_lifetime_always(rest))))) : Bool} =
        Equal.cong(Bool, Bool, x => Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, x))),
          lifetime_always_future(rest), weak_until_future(lift_lifetime_always(rest)),
          lifetime_future_eq_lift(rest))
      +h2: {all_lifetime_always(rest) == all_weak_until_guard(lift_lifetime_always(rest)) : Bool} =
        all_lifetime_always_eq_lift(rest)
      Equal.trans(Bool,
        Bool.and(Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, lifetime_always_future(rest)))), all_lifetime_always(rest)),
        Bool.and(Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, weak_until_future(lift_lifetime_always(rest))))), all_lifetime_always(rest)),
        Bool.and(Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, weak_until_future(lift_lifetime_always(rest))))), all_weak_until_guard(lift_lifetime_always(rest))),
        Equal.cong(Bool, Bool, x => Bool.and(x, all_lifetime_always(rest)),
          Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, lifetime_always_future(rest)))),
          Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, weak_until_future(lift_lifetime_always(rest))))), h1),
        Equal.cong(Bool, Bool, y => Bool.and(Logic.imp_bool(g, Bool.or(Bool.not(p), Bool.and(a, weak_until_future(lift_lifetime_always(rest))))), y),
          all_lifetime_always(rest), all_weak_until_guard(lift_lifetime_always(rest)), h2))

def all_lifetime_once_eq_lift(+tr: List<&2, LifetimeObs>, +active: Bool) ->
    {all_since_guard_loop(lift_lifetime_always(tr), active) == all_lifetime_once_loop(tr, active) : Bool}:
  match tr:
    case Nil{}: {==}
    case LifetimeObs{g, p, a} <> rest:
      +hnn: {Bool.not(Bool.not(p)) == p : Bool} = not_not(p)
      +hstep: {Bool.and(Logic.imp_bool(Bool.and(Bool.not(Bool.not(p)), Bool.or(g, active)), a),
                        all_since_guard_loop(lift_lifetime_always(rest), Bool.and(Bool.not(Bool.not(p)), Bool.or(g, active)))) ==
               Bool.and(Logic.imp_bool(Bool.and(p, Bool.or(g, active)), a),
                        all_since_guard_loop(lift_lifetime_always(rest), Bool.and(p, Bool.or(g, active)))) : Bool} =
        Equal.cong(Bool, Bool,
          x => Bool.and(Logic.imp_bool(Bool.and(x, Bool.or(g, active)), a),
                        all_since_guard_loop(lift_lifetime_always(rest), Bool.and(x, Bool.or(g, active)))),
          Bool.not(Bool.not(p)), p, hnn)
      +hrec: {all_since_guard_loop(lift_lifetime_always(rest), Bool.and(p, Bool.or(g, active))) ==
              all_lifetime_once_loop(rest, Bool.and(p, Bool.or(g, active))) : Bool} =
        all_lifetime_once_eq_lift(rest, Bool.and(p, Bool.or(g, active)))
      Equal.trans(Bool,
        Bool.and(Logic.imp_bool(Bool.and(Bool.not(Bool.not(p)), Bool.or(g, active)), a),
                 all_since_guard_loop(lift_lifetime_always(rest), Bool.and(Bool.not(Bool.not(p)), Bool.or(g, active)))),
        Bool.and(Logic.imp_bool(Bool.and(p, Bool.or(g, active)), a),
                 all_since_guard_loop(lift_lifetime_always(rest), Bool.and(p, Bool.or(g, active)))),
        Bool.and(Logic.imp_bool(Bool.and(p, Bool.or(g, active)), a),
                 all_lifetime_once_loop(rest, Bool.and(p, Bool.or(g, active)))),
        hstep,
        Equal.cong(Bool, Bool, y => Bool.and(Logic.imp_bool(Bool.and(p, Bool.or(g, active)), a), y),
          all_since_guard_loop(lift_lifetime_always(rest), Bool.and(p, Bool.or(g, active))),
          all_lifetime_once_loop(rest, Bool.and(p, Bool.or(g, active))), hrec))

# Exact T2 parent-bounded `G <-> O` duality (`SafetyDuality.forall_lifetime_always_iff`).
# [proof->req~behavioral-k-induction~1]
def safety_duality_lifetime_always(+tr: List<&2, LifetimeObs>) ->
    {all_lifetime_always(tr) == all_lifetime_once(tr) : Bool}:
  Equal.trans(Bool, all_lifetime_always(tr), all_since_guard(lift_lifetime_always(tr)), all_lifetime_once(tr),
    Equal.trans(Bool, all_lifetime_always(tr), all_weak_until_guard(lift_lifetime_always(tr)),
      all_since_guard(lift_lifetime_always(tr)),
      all_lifetime_always_eq_lift(tr),
      safety_duality_weak_until_since(lift_lifetime_always(tr))),
    all_lifetime_once_eq_lift(tr, False{}))

# T2 parent-lifetime cancellation law (`compiled_cancelModel_t2_cancellation`):
# when parent `p = False{}` at step `t = 1`, the `X a` obligation guarded by `g0` at `t = 0`
# is cancelled unconditionally regardless of `g0`, `a0`, `a1`, and any continuation `rest`.
# [proof->req~behavioral-k-induction~1]
def t2_parent_death_cancels_next(+g0: Bool, +a0: Bool, +g1: Bool, +a1: Bool,
    +rest: List<&2, LifetimeObs>) ->
    {all_lifetime_next(LifetimeObs{g0, True{}, a0} <> (LifetimeObs{g1, False{}, a1} <> rest)) ==
     all_lifetime_next(LifetimeObs{g1, False{}, a1} <> rest) : Bool}:
  match g0:
    case False{}: {==}
    case True{}: {==}

# ---------------------------------------------------------------------------
# 3. `MiniCore` syntactic liveness relaxation & `one x : {a, b} | F p(x)` witness
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type Elem2 is Data:
  ElemA{}
  ElemB{}

type QuantKind is Data:
  QAll{}
  QSome{}
  QOne{}

type TwoElemState is Data:
  TwoElemState{+live_a: Bool, +live_b: Bool}

type MiniCore is Data:
  MTruth{}
  MAtomLive{}
  MNot{+a: MiniCore}
  MAnd{+a: MiniCore, +b: MiniCore}
  MOr{+a: MiniCore, +b: MiniCore}
  MEventually{+a: MiniCore}
  MWeakUntil{+a: MiniCore, +b: MiniCore}
  MStrongUntil{+a: MiniCore, +b: MiniCore}
  MQuant{+q: QuantKind, +body: MiniCore}

def one_of_two(+pa: Bool, +pb: Bool) -> Bool:
  match pa pb:
    case True{} False{}: True{}
    case False{} True{}: True{}
    case _ _: False{}

def eval_quant_two(+q: QuantKind, +pa: Bool, +pb: Bool) -> Bool:
  match q:
    case QAll{}: Bool.and(pa, pb)
    case QSome{}: Bool.or(pa, pb)
    case QOne{}: one_of_two(pa, pb)

def const_true_sig(+tr: List<&2, TwoElemState>) -> List<&2, Bool>:
  match tr:
    case Nil{}: Nil{}
    case _ <> rest: True{} <> const_true_sig(rest)

def live_sig(+tr: List<&2, TwoElemState>, +x: Elem2) -> List<&2, Bool>:
  match tr x:
    case Nil{} _: Nil{}
    case TwoElemState{la, _} <> rest ElemA{}: la <> live_sig(rest, ElemA{})
    case TwoElemState{_, lb} <> rest ElemB{}: lb <> live_sig(rest, ElemB{})

def sig_not(+s: List<&2, Bool>) -> List<&2, Bool>:
  match s:
    case Nil{}: Nil{}
    case h <> t: Bool.not(h) <> sig_not(t)

def sig_and(+s1: List<&2, Bool>, +s2: List<&2, Bool>) -> List<&2, Bool>:
  match s1 s2:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case h1 <> t1 h2 <> t2: Bool.and(h1, h2) <> sig_and(t1, t2)

def sig_or(+s1: List<&2, Bool>, +s2: List<&2, Bool>) -> List<&2, Bool>:
  match s1 s2:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case h1 <> t1 h2 <> t2: Bool.or(h1, h2) <> sig_or(t1, t2)

def sig_quant(+q: QuantKind, +sa: List<&2, Bool>, +sb: List<&2, Bool>) -> List<&2, Bool>:
  match sa sb:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case ha <> ta hb <> tb: eval_quant_two(q, ha, hb) <> sig_quant(q, ta, tb)

def any_true_bool(+s: List<&2, Bool>) -> Bool:
  match s:
    case Nil{}: False{}
    case h <> t: Bool.or(h, any_true_bool(t))

def sig_eventually(+s: List<&2, Bool>) -> List<&2, Bool>:
  match s:
    case Nil{}: Nil{}
    case h <> t: Bool.or(h, any_true_bool(t)) <> sig_eventually(t)

def strong_until_at(+sa: List<&2, Bool>, +sb: List<&2, Bool>) -> Bool:
  match sa sb:
    case Nil{} _: False{}
    case _ Nil{}: False{}
    case ha <> ta hb <> tb: Bool.or(hb, Bool.and(ha, strong_until_at(ta, tb)))

def weak_until_at(+sa: List<&2, Bool>, +sb: List<&2, Bool>) -> Bool:
  match sa sb:
    case Nil{} _: True{}
    case _ Nil{}: True{}
    case ha <> ta hb <> tb: Bool.or(hb, Bool.and(ha, weak_until_at(ta, tb)))

def sig_strong_until(+sa: List<&2, Bool>, +sb: List<&2, Bool>) -> List<&2, Bool>:
  match sa sb:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case ha <> ta hb <> tb:
      Bool.or(hb, Bool.and(ha, strong_until_at(ta, tb))) <> sig_strong_until(ta, tb)

def sig_weak_until(+sa: List<&2, Bool>, +sb: List<&2, Bool>) -> List<&2, Bool>:
  match sa sb:
    case Nil{} _: Nil{}
    case _ Nil{}: Nil{}
    case ha <> ta hb <> tb:
      Bool.or(hb, Bool.and(ha, weak_until_at(ta, tb))) <> sig_weak_until(ta, tb)

# Signal-level evaluation of `MiniCore` over finite `TwoElemState` traces.
# [impl->req~behavioral-k-induction~1]
def eval_sig(+f: MiniCore, +x: Elem2, +tr: List<&2, TwoElemState>) -> List<&2, Bool>:
  match f:
    case MTruth{}: const_true_sig(tr)
    case MAtomLive{}: live_sig(tr, x)
    case MNot{a}: sig_not(eval_sig(a, x, tr))
    case MAnd{a, b}: sig_and(eval_sig(a, x, tr), eval_sig(b, x, tr))
    case MOr{a, b}: sig_or(eval_sig(a, x, tr), eval_sig(b, x, tr))
    case MEventually{a}: sig_eventually(eval_sig(a, x, tr))
    case MWeakUntil{a, b}: sig_weak_until(eval_sig(a, x, tr), eval_sig(b, x, tr))
    case MStrongUntil{a, b}: sig_strong_until(eval_sig(a, x, tr), eval_sig(b, x, tr))
    case MQuant{q, body}: sig_quant(q, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr))

def sig_head(+s: List<&2, Bool>) -> Bool:
  match s:
    case Nil{}: False{}
    case h <> _: h

def eval_mini(+f: MiniCore, +x: Elem2, +tr: List<&2, TwoElemState>) -> Bool:
  sig_head(eval_sig(f, x, tr))

# Syntactic liveness relaxation (`F a |-> True`, `a U b |-> a W b`), matching
# `CoreFragments.relaxLiveness` in Lean 4.
# [impl->req~behavioral-k-induction~1]
def relax_liveness(+f: MiniCore) -> MiniCore:
  match f:
    case MTruth{}: MTruth{}
    case MAtomLive{}: MAtomLive{}
    case MNot{a}: MNot{relax_liveness(a)}
    case MAnd{a, b}: MAnd{relax_liveness(a), relax_liveness(b)}
    case MOr{a, b}: MOr{relax_liveness(a), relax_liveness(b)}
    case MEventually{_}: MTruth{}
    case MWeakUntil{a, b}: MWeakUntil{relax_liveness(a), relax_liveness(b)}
    case MStrongUntil{a, b}: MWeakUntil{relax_liveness(a), relax_liveness(b)}
    case MQuant{q, body}: MQuant{q, relax_liveness(body)}

def is_liveness_free(+f: MiniCore) -> Bool:
  match f:
    case MTruth{}: True{}
    case MAtomLive{}: True{}
    case MNot{a}: is_liveness_free(a)
    case MAnd{a, b}: Bool.and(is_liveness_free(a), is_liveness_free(b))
    case MOr{a, b}: Bool.and(is_liveness_free(a), is_liveness_free(b))
    case MEventually{_}: False{}
    case MWeakUntil{a, b}: Bool.and(is_liveness_free(a), is_liveness_free(b))
    case MStrongUntil{_, _}: False{}
    case MQuant{_, body}: is_liveness_free(body)

def is_positive_monotone(+f: MiniCore) -> Bool:
  match f:
    case MTruth{}: True{}
    case MAtomLive{}: True{}
    case MNot{a}: is_liveness_free(a)
    case MAnd{a, b}: Bool.and(is_positive_monotone(a), is_positive_monotone(b))
    case MOr{a, b}: Bool.and(is_positive_monotone(a), is_positive_monotone(b))
    case MEventually{a}: is_positive_monotone(a)
    case MWeakUntil{a, b}: Bool.and(is_positive_monotone(a), is_positive_monotone(b))
    case MStrongUntil{a, b}: Bool.and(is_positive_monotone(a), is_positive_monotone(b))
    case MQuant{QAll{}, body}: is_positive_monotone(body)
    case MQuant{QSome{}, body}: is_positive_monotone(body)
    case MQuant{QOne{}, body}: is_liveness_free(body)

# Pointwise signal implication (`s1 <= s2` and same length).
def sig_le(+s1: List<&2, Bool>, +s2: List<&2, Bool>) -> Bool:
  match s1 s2:
    case Nil{} Nil{}: True{}
    case h1 <> t1 h2 <> t2: Bool.and(Logic.imp_bool(h1, h2), sig_le(t1, t2))
    case _ _: False{}

def sig_le_refl(+s: List<&2, Bool>) -> {sig_le(s, s) == True{} : Bool}:
  match s:
    case Nil{}: {==}
    case False{} <> t: sig_le_refl(t)
    case True{} <> t: sig_le_refl(t)

def sig_le_const_true(+s: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +hlen: {List.length(&2, Bool, s) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {sig_le(s, const_true_sig(tr)) == True{} : Bool}:
  match s tr:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), hlen, {False{} == True{} : Bool})
    case _ <> rs Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, rs),
        Equal.sym(Nat, 1n+List.length(&2, Bool, rs), 0n, hlen), {False{} == True{} : Bool})
    case h <> t _ <> rt:
      +hpred: {List.length(&2, Bool, t) == List.length(&2, TwoElemState, rt) : Nat} =
        NatLib.nat_succ_inj(List.length(&2, Bool, t), List.length(&2, TwoElemState, rt), hlen)
      Logic.and_join(Logic.imp_bool(h, True{}), sig_le(t, const_true_sig(rt)),
        imp_true_const(h), sig_le_const_true(t, rt, hpred))

def sig_not_len(+s: List<&2, Bool>) ->
    {List.length(&2, Bool, sig_not(s)) == List.length(&2, Bool, s) : Nat}:
  match s:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, sig_not(t)), List.length(&2, Bool, t), sig_not_len(t))

def sig_and_len(+s1: List<&2, Bool>, +s2: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +h1: {List.length(&2, Bool, s1) == List.length(&2, TwoElemState, tr) : Nat},
    +h2: {List.length(&2, Bool, s2) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {List.length(&2, Bool, sig_and(s1, s2)) == List.length(&2, TwoElemState, tr) : Nat}:
  match s1 s2 tr:
    case Nil{} Nil{} Nil{}: {==}
    case _ <> t1 _ <> t2 _ <> rt:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_and(t1, t2)), List.length(&2, TwoElemState, rt),
        sig_and_len(t1, t2, rt,
          NatLib.nat_succ_inj(List.length(&2, Bool, t1), List.length(&2, TwoElemState, rt), h1),
          NatLib.nat_succ_inj(List.length(&2, Bool, t2), List.length(&2, TwoElemState, rt), h2)))
    case Nil{} _ _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h1,
        {0n == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h2,
        {List.length(&2, Bool, sig_and(s1, Nil{})) == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ <> t1 _ Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t1),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t1), 0n, h1),
        {List.length(&2, Bool, sig_and(s1, s2)) == 0n : Nat})
    case Nil{} _ <> t2 Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t2),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t2), 0n, h2), {0n == 0n : Nat})

def sig_or_len(+s1: List<&2, Bool>, +s2: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +h1: {List.length(&2, Bool, s1) == List.length(&2, TwoElemState, tr) : Nat},
    +h2: {List.length(&2, Bool, s2) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {List.length(&2, Bool, sig_or(s1, s2)) == List.length(&2, TwoElemState, tr) : Nat}:
  match s1 s2 tr:
    case Nil{} Nil{} Nil{}: {==}
    case _ <> t1 _ <> t2 _ <> rt:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_or(t1, t2)), List.length(&2, TwoElemState, rt),
        sig_or_len(t1, t2, rt,
          NatLib.nat_succ_inj(List.length(&2, Bool, t1), List.length(&2, TwoElemState, rt), h1),
          NatLib.nat_succ_inj(List.length(&2, Bool, t2), List.length(&2, TwoElemState, rt), h2)))
    case Nil{} _ _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h1,
        {0n == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h2,
        {List.length(&2, Bool, sig_or(s1, Nil{})) == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ <> t1 _ Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t1),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t1), 0n, h1),
        {List.length(&2, Bool, sig_or(s1, s2)) == 0n : Nat})
    case Nil{} _ <> t2 Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t2),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t2), 0n, h2), {0n == 0n : Nat})

def sig_quant_len(+q: QuantKind, +s1: List<&2, Bool>, +s2: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +h1: {List.length(&2, Bool, s1) == List.length(&2, TwoElemState, tr) : Nat},
    +h2: {List.length(&2, Bool, s2) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {List.length(&2, Bool, sig_quant(q, s1, s2)) == List.length(&2, TwoElemState, tr) : Nat}:
  match s1 s2 tr:
    case Nil{} Nil{} Nil{}: {==}
    case _ <> t1 _ <> t2 _ <> rt:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_quant(q, t1, t2)), List.length(&2, TwoElemState, rt),
        sig_quant_len(q, t1, t2, rt,
          NatLib.nat_succ_inj(List.length(&2, Bool, t1), List.length(&2, TwoElemState, rt), h1),
          NatLib.nat_succ_inj(List.length(&2, Bool, t2), List.length(&2, TwoElemState, rt), h2)))
    case Nil{} _ _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h1,
        {0n == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h2,
        {List.length(&2, Bool, sig_quant(q, s1, Nil{})) == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ <> t1 _ Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t1),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t1), 0n, h1),
        {List.length(&2, Bool, sig_quant(q, s1, s2)) == 0n : Nat})
    case Nil{} _ <> t2 Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t2),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t2), 0n, h2), {0n == 0n : Nat})

def sig_eventually_len(+s: List<&2, Bool>) ->
    {List.length(&2, Bool, sig_eventually(s)) == List.length(&2, Bool, s) : Nat}:
  match s:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_eventually(t)), List.length(&2, Bool, t), sig_eventually_len(t))

def sig_weak_until_len(+s1: List<&2, Bool>, +s2: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +h1: {List.length(&2, Bool, s1) == List.length(&2, TwoElemState, tr) : Nat},
    +h2: {List.length(&2, Bool, s2) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {List.length(&2, Bool, sig_weak_until(s1, s2)) == List.length(&2, TwoElemState, tr) : Nat}:
  match s1 s2 tr:
    case Nil{} Nil{} Nil{}: {==}
    case _ <> t1 _ <> t2 _ <> rt:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_weak_until(t1, t2)), List.length(&2, TwoElemState, rt),
        sig_weak_until_len(t1, t2, rt,
          NatLib.nat_succ_inj(List.length(&2, Bool, t1), List.length(&2, TwoElemState, rt), h1),
          NatLib.nat_succ_inj(List.length(&2, Bool, t2), List.length(&2, TwoElemState, rt), h2)))
    case Nil{} _ _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h1,
        {0n == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h2,
        {List.length(&2, Bool, sig_weak_until(s1, Nil{})) == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ <> t1 _ Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t1),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t1), 0n, h1),
        {List.length(&2, Bool, sig_weak_until(s1, s2)) == 0n : Nat})
    case Nil{} _ <> t2 Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t2),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t2), 0n, h2), {0n == 0n : Nat})

def sig_strong_until_len(+s1: List<&2, Bool>, +s2: List<&2, Bool>, +tr: List<&2, TwoElemState>,
    +h1: {List.length(&2, Bool, s1) == List.length(&2, TwoElemState, tr) : Nat},
    +h2: {List.length(&2, Bool, s2) == List.length(&2, TwoElemState, tr) : Nat}) ->
    {List.length(&2, Bool, sig_strong_until(s1, s2)) == List.length(&2, TwoElemState, tr) : Nat}:
  match s1 s2 tr:
    case Nil{} Nil{} Nil{}: {==}
    case _ <> t1 _ <> t2 _ <> rt:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, sig_strong_until(t1, t2)), List.length(&2, TwoElemState, rt),
        sig_strong_until_len(t1, t2, rt,
          NatLib.nat_succ_inj(List.length(&2, Bool, t1), List.length(&2, TwoElemState, rt), h1),
          NatLib.nat_succ_inj(List.length(&2, Bool, t2), List.length(&2, TwoElemState, rt), h2)))
    case Nil{} _ _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h1,
        {0n == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ Nil{} _ <> rt:
      NatLib.nat_zero_succ_absurd(List.length(&2, TwoElemState, rt), h2,
        {List.length(&2, Bool, sig_strong_until(s1, Nil{})) == 1n+List.length(&2, TwoElemState, rt) : Nat})
    case _ <> t1 _ Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t1),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t1), 0n, h1),
        {List.length(&2, Bool, sig_strong_until(s1, s2)) == 0n : Nat})
    case Nil{} _ <> t2 Nil{}:
      NatLib.nat_zero_succ_absurd(List.length(&2, Bool, t2),
        Equal.sym(Nat, 1n+List.length(&2, Bool, t2), 0n, h2), {0n == 0n : Nat})

def const_true_len(+tr: List<&2, TwoElemState>) ->
    {List.length(&2, Bool, const_true_sig(tr)) == List.length(&2, TwoElemState, tr) : Nat}:
  match tr:
    case Nil{}: {==}
    case _ <> rest:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, const_true_sig(rest)), List.length(&2, TwoElemState, rest),
        const_true_len(rest))

def live_sig_len(+tr: List<&2, TwoElemState>, +x: Elem2) ->
    {List.length(&2, Bool, live_sig(tr, x)) == List.length(&2, TwoElemState, tr) : Nat}:
  match tr x:
    case Nil{} _: {==}
    case TwoElemState{_, _} <> rest ElemA{}:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, live_sig(rest, ElemA{})), List.length(&2, TwoElemState, rest),
        live_sig_len(rest, ElemA{}))
    case TwoElemState{_, _} <> rest ElemB{}:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, Bool, live_sig(rest, ElemB{})), List.length(&2, TwoElemState, rest),
        live_sig_len(rest, ElemB{}))

def eval_sig_len(+f: MiniCore, +x: Elem2, +tr: List<&2, TwoElemState>) ->
    {List.length(&2, Bool, eval_sig(f, x, tr)) == List.length(&2, TwoElemState, tr) : Nat}:
  match f:
    case MTruth{}: const_true_len(tr)
    case MAtomLive{}: live_sig_len(tr, x)
    case MNot{a}:
      Equal.trans(Nat, List.length(&2, Bool, sig_not(eval_sig(a, x, tr))),
        List.length(&2, Bool, eval_sig(a, x, tr)), List.length(&2, TwoElemState, tr),
        sig_not_len(eval_sig(a, x, tr)), eval_sig_len(a, x, tr))
    case MAnd{a, b}:
      sig_and_len(eval_sig(a, x, tr), eval_sig(b, x, tr), tr,
        eval_sig_len(a, x, tr), eval_sig_len(b, x, tr))
    case MOr{a, b}:
      sig_or_len(eval_sig(a, x, tr), eval_sig(b, x, tr), tr,
        eval_sig_len(a, x, tr), eval_sig_len(b, x, tr))
    case MEventually{a}:
      Equal.trans(Nat, List.length(&2, Bool, sig_eventually(eval_sig(a, x, tr))),
        List.length(&2, Bool, eval_sig(a, x, tr)), List.length(&2, TwoElemState, tr),
        sig_eventually_len(eval_sig(a, x, tr)), eval_sig_len(a, x, tr))
    case MWeakUntil{a, b}:
      sig_weak_until_len(eval_sig(a, x, tr), eval_sig(b, x, tr), tr,
        eval_sig_len(a, x, tr), eval_sig_len(b, x, tr))
    case MStrongUntil{a, b}:
      sig_strong_until_len(eval_sig(a, x, tr), eval_sig(b, x, tr), tr,
        eval_sig_len(a, x, tr), eval_sig_len(b, x, tr))
    case MQuant{q, body}:
      sig_quant_len(q, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr), tr,
        eval_sig_len(body, ElemA{}, tr), eval_sig_len(body, ElemB{}, tr))

def and_mono(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ha: {Logic.imp_bool(a1, a2) == True{} : Bool},
    hb: {Logic.imp_bool(b1, b2) == True{} : Bool}) ->
    {Logic.imp_bool(Bool.and(a1, b1), Bool.and(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case False{} _ _ _: {==}
    case True{} False{} _ _: Logic.false_eq_true_absurd(ha, {Logic.imp_bool(b1, False{}) == True{} : Bool})
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: Logic.false_eq_true_absurd(hb, {False{} == True{} : Bool})
    case True{} True{} True{} True{}: {==}

def or_mono(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ha: {Logic.imp_bool(a1, a2) == True{} : Bool},
    hb: {Logic.imp_bool(b1, b2) == True{} : Bool}) ->
    {Logic.imp_bool(Bool.or(a1, b1), Bool.or(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case False{} False{} False{} _: {==}
    case False{} False{} True{} False{}: Logic.false_eq_true_absurd(hb, {False{} == True{} : Bool})
    case False{} False{} True{} True{}: {==}
    case False{} True{} _ _: imp_true_const(b1)
    case True{} False{} _ _: Logic.false_eq_true_absurd(ha, {Bool.or(False{}, b2) == True{} : Bool})
    case True{} True{} _ _: {==}

def sig_and_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {sig_le(sig_and(a1, b1), sig_and(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      Logic.and_join(
        Logic.imp_bool(Bool.and(ha1, hb1), Bool.and(ha2, hb2)),
        sig_le(sig_and(ta1, tb1), sig_and(ta2, tb2)),
        and_mono(ha1, ha2, hb1, hb2,
          Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)),
        sig_and_mono(ta1, ta2, tb1, tb2,
          Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_and(a1, b1), sig_and(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_and(a1, b1), sig_and(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {sig_le(sig_and(a1, b1), sig_and(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {sig_le(sig_and(a1, b1), sig_and(a2, b2)) == True{} : Bool})

def sig_or_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {sig_le(sig_or(a1, b1), sig_or(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      Logic.and_join(
        Logic.imp_bool(Bool.or(ha1, hb1), Bool.or(ha2, hb2)),
        sig_le(sig_or(ta1, tb1), sig_or(ta2, tb2)),
        or_mono(ha1, ha2, hb1, hb2,
          Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)),
        sig_or_mono(ta1, ta2, tb1, tb2,
          Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_or(a1, b1), sig_or(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_or(a1, b1), sig_or(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {sig_le(sig_or(a1, b1), sig_or(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {sig_le(sig_or(a1, b1), sig_or(a2, b2)) == True{} : Bool})

def weak_until_at_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {Logic.imp_bool(weak_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      or_mono(hb1, hb2,
        Bool.and(ha1, weak_until_at(ta1, tb1)),
        Bool.and(ha2, weak_until_at(ta2, tb2)),
        Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb),
        and_mono(ha1, ha2, weak_until_at(ta1, tb1), weak_until_at(ta2, tb2),
          Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          weak_until_at_mono(ta1, ta2, tb1, tb2,
            Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
            Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb))))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {Logic.imp_bool(weak_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {Logic.imp_bool(weak_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {Logic.imp_bool(weak_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {Logic.imp_bool(weak_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})

def strong_to_weak_at_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {Logic.imp_bool(strong_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      or_mono(hb1, hb2,
        Bool.and(ha1, strong_until_at(ta1, tb1)),
        Bool.and(ha2, weak_until_at(ta2, tb2)),
        Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb),
        and_mono(ha1, ha2, strong_until_at(ta1, tb1), weak_until_at(ta2, tb2),
          Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
          strong_to_weak_at_mono(ta1, ta2, tb1, tb2,
            Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha),
            Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb))))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {Logic.imp_bool(strong_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {Logic.imp_bool(strong_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {Logic.imp_bool(strong_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {Logic.imp_bool(strong_until_at(a1, b1), weak_until_at(a2, b2)) == True{} : Bool})

def sig_weak_until_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {sig_le(sig_weak_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      +hha: {Logic.imp_bool(ha1, ha2) == True{} : Bool} = Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha)
      +hta: {sig_le(ta1, ta2) == True{} : Bool} = Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha)
      +hhb: {Logic.imp_bool(hb1, hb2) == True{} : Bool} = Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)
      +htb: {sig_le(tb1, tb2) == True{} : Bool} = Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)
      Logic.and_join(
        Logic.imp_bool(Bool.or(hb1, Bool.and(ha1, weak_until_at(ta1, tb1))),
          Bool.or(hb2, Bool.and(ha2, weak_until_at(ta2, tb2)))),
        sig_le(sig_weak_until(ta1, tb1), sig_weak_until(ta2, tb2)),
        or_mono(hb1, hb2, Bool.and(ha1, weak_until_at(ta1, tb1)), Bool.and(ha2, weak_until_at(ta2, tb2)),
          hhb, and_mono(ha1, ha2, weak_until_at(ta1, tb1), weak_until_at(ta2, tb2),
            hha, weak_until_at_mono(ta1, ta2, tb1, tb2, hta, htb))),
        sig_weak_until_mono(ta1, ta2, tb1, tb2, hta, htb))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_weak_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_weak_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {sig_le(sig_weak_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {sig_le(sig_weak_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})

def sig_strong_to_weak_mono(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>,
    +ha: {sig_le(a1, a2) == True{} : Bool},
    +hb: {sig_le(b1, b2) == True{} : Bool}) ->
    {sig_le(sig_strong_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool}:
  match a1 a2 b1 b2:
    case Nil{} Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} _ <> _ _ <> _: {==}
    case _ <> _ _ <> _ Nil{} Nil{}: {==}
    case ha1 <> ta1 ha2 <> ta2 hb1 <> tb1 hb2 <> tb2:
      +hha: {Logic.imp_bool(ha1, ha2) == True{} : Bool} = Logic.and_left(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha)
      +hta: {sig_le(ta1, ta2) == True{} : Bool} = Logic.and_right(Logic.imp_bool(ha1, ha2), sig_le(ta1, ta2), ha)
      +hhb: {Logic.imp_bool(hb1, hb2) == True{} : Bool} = Logic.and_left(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)
      +htb: {sig_le(tb1, tb2) == True{} : Bool} = Logic.and_right(Logic.imp_bool(hb1, hb2), sig_le(tb1, tb2), hb)
      Logic.and_join(
        Logic.imp_bool(Bool.or(hb1, Bool.and(ha1, strong_until_at(ta1, tb1))),
          Bool.or(hb2, Bool.and(ha2, weak_until_at(ta2, tb2)))),
        sig_le(sig_strong_until(ta1, tb1), sig_weak_until(ta2, tb2)),
        or_mono(hb1, hb2, Bool.and(ha1, strong_until_at(ta1, tb1)), Bool.and(ha2, weak_until_at(ta2, tb2)),
          hhb, and_mono(ha1, ha2, strong_until_at(ta1, tb1), weak_until_at(ta2, tb2),
            hha, strong_to_weak_at_mono(ta1, ta2, tb1, tb2, hta, htb))),
        sig_strong_to_weak_mono(ta1, ta2, tb1, tb2, hta, htb))
    case Nil{} _ <> _ _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_strong_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ <> _ Nil{} _ _: Logic.false_eq_true_absurd(ha, {sig_le(sig_strong_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ _ Nil{} _ <> _: Logic.false_eq_true_absurd(hb, {sig_le(sig_strong_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})
    case _ _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hb, {sig_le(sig_strong_until(a1, b1), sig_weak_until(a2, b2)) == True{} : Bool})

# `relax_liveness` is the identity on every `is_liveness_free` formula.
# [proof->req~behavioral-k-induction~1]
def relax_liveness_eq_of_liveness_free(+f: MiniCore,
    +hf: {is_liveness_free(f) == True{} : Bool}) ->
    {relax_liveness(f) == f : MiniCore}:
  match f:
    case MTruth{}: {==}
    case MAtomLive{}: {==}
    case MNot{a}:
      Equal.cong(MiniCore, MiniCore, x => MNot{x}, relax_liveness(a), a, relax_liveness_eq_of_liveness_free(a, hf))
    case MAnd{a, b}:
      +ha: {relax_liveness(a) == a : MiniCore} =
        relax_liveness_eq_of_liveness_free(a, Logic.and_left(is_liveness_free(a), is_liveness_free(b), hf))
      +hb: {relax_liveness(b) == b : MiniCore} =
        relax_liveness_eq_of_liveness_free(b, Logic.and_right(is_liveness_free(a), is_liveness_free(b), hf))
      Equal.trans(MiniCore, MAnd{relax_liveness(a), relax_liveness(b)}, MAnd{a, relax_liveness(b)}, MAnd{a, b},
        Equal.cong(MiniCore, MiniCore, x => MAnd{x, relax_liveness(b)}, relax_liveness(a), a, ha),
        Equal.cong(MiniCore, MiniCore, y => MAnd{a, y}, relax_liveness(b), b, hb))
    case MOr{a, b}:
      +ha: {relax_liveness(a) == a : MiniCore} =
        relax_liveness_eq_of_liveness_free(a, Logic.and_left(is_liveness_free(a), is_liveness_free(b), hf))
      +hb: {relax_liveness(b) == b : MiniCore} =
        relax_liveness_eq_of_liveness_free(b, Logic.and_right(is_liveness_free(a), is_liveness_free(b), hf))
      Equal.trans(MiniCore, MOr{relax_liveness(a), relax_liveness(b)}, MOr{a, relax_liveness(b)}, MOr{a, b},
        Equal.cong(MiniCore, MiniCore, x => MOr{x, relax_liveness(b)}, relax_liveness(a), a, ha),
        Equal.cong(MiniCore, MiniCore, y => MOr{a, y}, relax_liveness(b), b, hb))
    case MEventually{a}:
      Logic.false_eq_true_absurd(hf, {MTruth{} == MEventually{a} : MiniCore})
    case MWeakUntil{a, b}:
      +ha: {relax_liveness(a) == a : MiniCore} =
        relax_liveness_eq_of_liveness_free(a, Logic.and_left(is_liveness_free(a), is_liveness_free(b), hf))
      +hb: {relax_liveness(b) == b : MiniCore} =
        relax_liveness_eq_of_liveness_free(b, Logic.and_right(is_liveness_free(a), is_liveness_free(b), hf))
      Equal.trans(MiniCore, MWeakUntil{relax_liveness(a), relax_liveness(b)},
        MWeakUntil{a, relax_liveness(b)}, MWeakUntil{a, b},
        Equal.cong(MiniCore, MiniCore, x => MWeakUntil{x, relax_liveness(b)}, relax_liveness(a), a, ha),
        Equal.cong(MiniCore, MiniCore, y => MWeakUntil{a, y}, relax_liveness(b), b, hb))
    case MStrongUntil{a, b}:
      Logic.false_eq_true_absurd(hf, {MWeakUntil{relax_liveness(a), relax_liveness(b)} == MStrongUntil{a, b} : MiniCore})
    case MQuant{q, body}:
      Equal.cong(MiniCore, MiniCore, x => MQuant{q, x}, relax_liveness(body), body,
        relax_liveness_eq_of_liveness_free(body, hf))

def sig_quant_all_eq_and(+sa: List<&2, Bool>, +sb: List<&2, Bool>) ->
    {sig_quant(QAll{}, sa, sb) == sig_and(sa, sb) : List<&2, Bool>}:
  match sa sb:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> _: {==}
    case _ <> _ Nil{}: {==}
    case ha <> ta hb <> tb:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, rest => Bool.and(ha, hb) <> rest,
        sig_quant(QAll{}, ta, tb), sig_and(ta, tb), sig_quant_all_eq_and(ta, tb))

def sig_quant_some_eq_or(+sa: List<&2, Bool>, +sb: List<&2, Bool>) ->
    {sig_quant(QSome{}, sa, sb) == sig_or(sa, sb) : List<&2, Bool>}:
  match sa sb:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> _: {==}
    case _ <> _ Nil{}: {==}
    case ha <> ta hb <> tb:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, rest => Bool.or(ha, hb) <> rest,
        sig_quant(QSome{}, ta, tb), sig_or(ta, tb), sig_quant_some_eq_or(ta, tb))

def relax_liveness_sig_sound(+f: MiniCore, +x: Elem2, +tr: List<&2, TwoElemState>,
    +hm: {is_positive_monotone(f) == True{} : Bool}) ->
    {sig_le(eval_sig(f, x, tr), eval_sig(relax_liveness(f), x, tr)) == True{} : Bool}:
  match f:
    case MTruth{}: sig_le_refl(const_true_sig(tr))
    case MAtomLive{}: sig_le_refl(live_sig(tr, x))
    case MNot{a}:
      +heq: {relax_liveness(a) == a : MiniCore} = relax_liveness_eq_of_liveness_free(a, hm)
      Equal.trans(Bool,
        sig_le(sig_not(eval_sig(a, x, tr)), sig_not(eval_sig(relax_liveness(a), x, tr))),
        sig_le(sig_not(eval_sig(a, x, tr)), sig_not(eval_sig(a, x, tr))), True{},
        Equal.cong(MiniCore, Bool, m => sig_le(sig_not(eval_sig(a, x, tr)), sig_not(eval_sig(m, x, tr))),
          relax_liveness(a), a, heq),
        sig_le_refl(sig_not(eval_sig(a, x, tr))))
    case MAnd{a, b}:
      sig_and_mono(eval_sig(a, x, tr), eval_sig(relax_liveness(a), x, tr),
        eval_sig(b, x, tr), eval_sig(relax_liveness(b), x, tr),
        relax_liveness_sig_sound(a, x, tr, Logic.and_left(is_positive_monotone(a), is_positive_monotone(b), hm)),
        relax_liveness_sig_sound(b, x, tr, Logic.and_right(is_positive_monotone(a), is_positive_monotone(b), hm)))
    case MOr{a, b}:
      sig_or_mono(eval_sig(a, x, tr), eval_sig(relax_liveness(a), x, tr),
        eval_sig(b, x, tr), eval_sig(relax_liveness(b), x, tr),
        relax_liveness_sig_sound(a, x, tr, Logic.and_left(is_positive_monotone(a), is_positive_monotone(b), hm)),
        relax_liveness_sig_sound(b, x, tr, Logic.and_right(is_positive_monotone(a), is_positive_monotone(b), hm)))
    case MEventually{a}:
      sig_le_const_true(sig_eventually(eval_sig(a, x, tr)), tr,
        Equal.trans(Nat, List.length(&2, Bool, sig_eventually(eval_sig(a, x, tr))),
          List.length(&2, Bool, eval_sig(a, x, tr)), List.length(&2, TwoElemState, tr),
          sig_eventually_len(eval_sig(a, x, tr)), eval_sig_len(a, x, tr)))
    case MWeakUntil{a, b}:
      sig_weak_until_mono(eval_sig(a, x, tr), eval_sig(relax_liveness(a), x, tr),
        eval_sig(b, x, tr), eval_sig(relax_liveness(b), x, tr),
        relax_liveness_sig_sound(a, x, tr, Logic.and_left(is_positive_monotone(a), is_positive_monotone(b), hm)),
        relax_liveness_sig_sound(b, x, tr, Logic.and_right(is_positive_monotone(a), is_positive_monotone(b), hm)))
    case MStrongUntil{a, b}:
      sig_strong_to_weak_mono(eval_sig(a, x, tr), eval_sig(relax_liveness(a), x, tr),
        eval_sig(b, x, tr), eval_sig(relax_liveness(b), x, tr),
        relax_liveness_sig_sound(a, x, tr, Logic.and_left(is_positive_monotone(a), is_positive_monotone(b), hm)),
        relax_liveness_sig_sound(b, x, tr, Logic.and_right(is_positive_monotone(a), is_positive_monotone(b), hm)))
    case MQuant{QAll{}, body}:
      +hmono: {sig_le(sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                      sig_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))) == True{} : Bool} =
        sig_and_mono(eval_sig(body, ElemA{}, tr), eval_sig(relax_liveness(body), ElemA{}, tr),
          eval_sig(body, ElemB{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr),
          relax_liveness_sig_sound(body, ElemA{}, tr, hm),
          relax_liveness_sig_sound(body, ElemB{}, tr, hm))
      +hleft: {sig_quant(QAll{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)) ==
               sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)) : List<&2, Bool>} =
        sig_quant_all_eq_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr))
      +hright: {sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)) ==
                sig_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)) : List<&2, Bool>} =
        sig_quant_all_eq_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))
      Equal.trans(Bool,
        sig_le(sig_quant(QAll{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
        sig_le(sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
        True{},
        Equal.trans(Bool,
          sig_le(sig_quant(QAll{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          sig_le(sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          sig_le(sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          Equal.cong(List<&2, Bool>, Bool,
            s => sig_le(s, sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
            sig_quant(QAll{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
            sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)), hleft),
          Equal.cong(List<&2, Bool>, Bool,
            s => sig_le(sig_and(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)), s),
            sig_quant(QAll{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)),
            sig_and(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)), hright)),
        hmono)
    case MQuant{QSome{}, body}:
      +hmono: {sig_le(sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                      sig_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))) == True{} : Bool} =
        sig_or_mono(eval_sig(body, ElemA{}, tr), eval_sig(relax_liveness(body), ElemA{}, tr),
          eval_sig(body, ElemB{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr),
          relax_liveness_sig_sound(body, ElemA{}, tr, hm),
          relax_liveness_sig_sound(body, ElemB{}, tr, hm))
      +hleft: {sig_quant(QSome{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)) ==
               sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)) : List<&2, Bool>} =
        sig_quant_some_eq_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr))
      +hright: {sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)) ==
                sig_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)) : List<&2, Bool>} =
        sig_quant_some_eq_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))
      Equal.trans(Bool,
        sig_le(sig_quant(QSome{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
        sig_le(sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
        True{},
        Equal.trans(Bool,
          sig_le(sig_quant(QSome{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          sig_le(sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          sig_le(sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                 sig_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
          Equal.cong(List<&2, Bool>, Bool,
            s => sig_le(s, sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
            sig_quant(QSome{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
            sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)), hleft),
          Equal.cong(List<&2, Bool>, Bool,
            s => sig_le(sig_or(eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)), s),
            sig_quant(QSome{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)),
            sig_or(eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr)), hright)),
        hmono)
    case MQuant{QOne{}, body}:
      +heq: {relax_liveness(body) == body : MiniCore} = relax_liveness_eq_of_liveness_free(body, hm)
      Equal.trans(Bool,
        sig_le(sig_quant(QOne{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_quant(QOne{}, eval_sig(relax_liveness(body), ElemA{}, tr), eval_sig(relax_liveness(body), ElemB{}, tr))),
        sig_le(sig_quant(QOne{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
               sig_quant(QOne{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr))),
        True{},
        Equal.cong(MiniCore, Bool,
          m => sig_le(sig_quant(QOne{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr)),
                      sig_quant(QOne{}, eval_sig(m, ElemA{}, tr), eval_sig(m, ElemB{}, tr))),
          relax_liveness(body), body, heq),
        sig_le_refl(sig_quant(QOne{}, eval_sig(body, ElemA{}, tr), eval_sig(body, ElemB{}, tr))))

def sig_le_head(+s1: List<&2, Bool>, +s2: List<&2, Bool>,
    +hle: {sig_le(s1, s2) == True{} : Bool},
    +h1: {sig_head(s1) == True{} : Bool}) ->
    {sig_head(s2) == True{} : Bool}:
  match s1 s2:
    case Nil{} _: Logic.false_eq_true_absurd(h1, {sig_head(s2) == True{} : Bool})
    case _ <> _ Nil{}: Logic.false_eq_true_absurd(hle, {False{} == True{} : Bool})
    case a1 <> t1 a2 <> t2:
      Logic.imp_sound(a1, a2, Logic.and_left(Logic.imp_bool(a1, a2), sig_le(t1, t2), hle), h1)

# Positive-monotone soundness of syntactic liveness relaxation (`CoreFragments.relaxLiveness_sound_monotone`).
# [proof->req~behavioral-k-induction~1]
def relax_liveness_sound_monotone(+f: MiniCore, +x: Elem2, +tr: List<&2, TwoElemState>,
    +hm: {is_positive_monotone(f) == True{} : Bool},
    +heval: {eval_mini(f, x, tr) == True{} : Bool}) ->
    {eval_mini(relax_liveness(f), x, tr) == True{} : Bool}:
  sig_le_head(eval_sig(f, x, tr), eval_sig(relax_liveness(f), x, tr),
    relax_liveness_sig_sound(f, x, tr, hm), heval)

# Concrete formula `one x : {a, b} | F p(x)` and trace where only `a` is live.
# [impl->req~behavioral-k-induction~1]
def one_eventually_formula() -> MiniCore:
  MQuant{QOne{}, MEventually{MAtomLive{}}}

def one_live_trace() -> List<&2, TwoElemState>:
  [TwoElemState{True{}, False{}}]

# Unsoundness witness for blanket syntactic relaxation (`F -> True`) under `one`:
# `one x : {a, b} | F p(x)` holds on `one_live_trace()`, whereas `relax_liveness`
# turns it into `one x : {a, b} | True`, which evaluates to False (dropping a valid behavior).
# [proof->req~behavioral-k-induction~1]
def one_eventually_syntactic_relax_unsound() ->
    {Bool.and(
      eval_mini(one_eventually_formula(), ElemA{}, one_live_trace()),
      Bool.and(
        Bool.not(eval_mini(relax_liveness(one_eventually_formula()), ElemA{}, one_live_trace())),
        Bool.not(is_positive_monotone(one_eventually_formula())))) == True{} : Bool}:
  {==}
