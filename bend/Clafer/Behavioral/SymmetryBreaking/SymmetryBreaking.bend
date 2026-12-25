import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Clafer/Behavioral/SymmetryBreaking: clean Data-first Bend 2 companion for
# static per-parent atom partitioning (Mechanism 1) and temporal first-appearance
# sibling-slot symmetry breaking (Mechanism 2) (#444).

# ---------------------------------------------------------------------------
# 1. Mechanism 1: Disjoint per-parent slice offsets & bounds
# ---------------------------------------------------------------------------

# [impl->req~behavioral-identities~1]
def sum_nats(+xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(x, sum_nats(rest))

def slice_offset(+lens: List<&2, Nat>, +idx: Nat) -> Nat:
  match lens:
    case Nil{}: 0n
    case len <> rest:
      match idx:
        case 0n: 0n
        case 1n+ip: Nat.add(len, slice_offset(rest, ip))

def slice_len(+lens: List<&2, Nat>, +idx: Nat) -> Nat:
  match lens:
    case Nil{}: 0n
    case len <> rest:
      match idx:
        case 0n: len
        case 1n+ip: slice_len(rest, ip)

def slice_end(+lens: List<&2, Nat>, +idx: Nat) -> Nat:
  Nat.add(slice_offset(lens, idx), slice_len(lens, idx))

def le_add_left(+a: Nat, +b: Nat, +c: Nat, h: NatLib.Le(b, c)) ->
    NatLib.Le(Nat.add(a, b), Nat.add(a, c)):
  match a:
    case 0n: h
    case 1n+ap: le_add_left(ap, b, c, h)

def le_add_right_zero(+a: Nat, +b: Nat) -> NatLib.Le(a, Nat.add(a, b)):
  match a:
    case 0n: {==}
    case 1n+ap: le_add_right_zero(ap, b)

def add_assoc_nat(+a: Nat, +b: Nat, +c: Nat) ->
    {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(ap, b), c), Nat.add(ap, Nat.add(b, c)),
        add_assoc_nat(ap, b, c))

# Every slice `[offset, offset + len)` ends at or before `sum_nats(lens)`.
# [proof->req~behavioral-identities~1]
def slice_end_le_sum(+lens: List<&2, Nat>, +idx: Nat) ->
    NatLib.Le(slice_end(lens, idx), sum_nats(lens)):
  match lens idx:
    case Nil{} _: {==}
    case len <> rest 0n: le_add_right_zero(len, sum_nats(rest))
    case len <> rest 1n+ip:
      %Equal.sym(Nat,
        Nat.add(Nat.add(len, slice_offset(rest, ip)), slice_len(rest, ip)),
        Nat.add(len, Nat.add(slice_offset(rest, ip), slice_len(rest, ip))),
        add_assoc_nat(len, slice_offset(rest, ip), slice_len(rest, ip))) :
        NatLib.Le(_, Nat.add(len, sum_nats(rest)))
      le_add_left(len, slice_end(rest, ip), sum_nats(rest), slice_end_le_sum(rest, ip))

# Adjacent slices are pairwise disjoint: `slice_end(lens, idx) <= slice_offset(lens, 1 + idx)`.
# [proof->req~behavioral-identities~1]
def slice_disjoint_next(+lens: List<&2, Nat>, +idx: Nat) ->
    NatLib.Le(slice_end(lens, idx), slice_offset(lens, 1n+idx)):
  match lens idx:
    case Nil{} _: {==}
    case len <> rest 0n:
      le_add_right_zero(len, slice_offset(rest, 0n))
    case len <> rest 1n+ip:
      %Equal.sym(Nat,
        Nat.add(Nat.add(len, slice_offset(rest, ip)), slice_len(rest, ip)),
        Nat.add(len, Nat.add(slice_offset(rest, ip), slice_len(rest, ip))),
        add_assoc_nat(len, slice_offset(rest, ip), slice_len(rest, ip))) :
        NatLib.Le(_, Nat.add(len, slice_offset(rest, 1n+ip)))
      le_add_left(len, slice_end(rest, ip), slice_offset(rest, 1n+ip),
        slice_disjoint_next(rest, ip))

# If `sum_nats(lens) <= pool`, then every slice fits inside `pool`.
# [proof->req~behavioral-identities~1]
def slice_fits_pool(+lens: List<&2, Nat>, +idx: Nat, +pool: Nat,
    hfit: NatLib.Le(sum_nats(lens), pool)) ->
    NatLib.Le(slice_end(lens, idx), pool):
  NatLib.le_trans(slice_end(lens, idx), sum_nats(lens), pool,
    slice_end_le_sum(lens, idx), hfit)

# ---------------------------------------------------------------------------
# 2. Mechanism 2: Pure-future LTL `Releases` <-> `firstAppear` (1-parent & multi-parent)
# ---------------------------------------------------------------------------

# `WithTop Nat`: `Never{}` is `⊤` (never alive), `At{t}` is first live step `t`.
# [impl->req~behavioral-identities~1]
type FirstTime is Data:
  Never{}
  At{+t: Nat}

type PairBool is Data:
  PairBool{+prev: Bool, +curr: Bool}

def shift_ft(+ft: FirstTime) -> FirstTime:
  match ft:
    case Never{}: Never{}
    case At{t}: At{1n+t}

def is_at(+ft: FirstTime) -> Bool:
  match ft:
    case Never{}: False{}
    case At{_}: True{}

def ft_le(+a: FirstTime, +b: FirstTime) -> Bool:
  match a b:
    case _ Never{}: True{}
    case Never{} At{_}: False{}
    case At{m} At{n}: NatLib.is_le(m, n)

def ft_lt(+a: FirstTime, +b: FirstTime) -> Bool:
  match a b:
    case Never{} _: False{}
    case At{_} Never{}: True{}
    case At{m} At{n}: NatLib.is_lt(m, n)

def ft_eq(+a: FirstTime, +b: FirstTime) -> Bool:
  match a b:
    case Never{} Never{}: True{}
    case At{m} At{n}: NatLib.nat_eq(m, n)
    case _ _: False{}

def first_appear_prev(+tr: List<&2, PairBool>) -> FirstTime:
  match tr:
    case Nil{}: Never{}
    case PairBool{True{}, _} <> _: At{0n}
    case PairBool{False{}, _} <> rest: shift_ft(first_appear_prev(rest))

def first_appear_curr(+tr: List<&2, PairBool>) -> FirstTime:
  match tr:
    case Nil{}: Never{}
    case PairBool{_, True{}} <> _: At{0n}
    case PairBool{_, False{}} <> rest: shift_ft(first_appear_curr(rest))

# Single-parent weak LTL Releases: `prevAlive R (currAlive -> prevAlive)`.
# [impl->req~behavioral-identities~1]
def releases_1p(+tr: List<&2, PairBool>) -> Bool:
  match tr:
    case Nil{}: True{}
    case PairBool{p, c} <> rest:
      Bool.and(Logic.imp_bool(c, p), Bool.or(p, releases_1p(rest)))

# Multi-parent weak LTL Releases (PR #221 exact formula):
# `(prevAlive /\ (currAlive -> ok)) R (currAlive -> prevAlive /\ ok)`.
# [impl->req~behavioral-identities~1]
def releases_mp(+tr: List<&2, PairBool>, +ok: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case PairBool{p, c} <> rest:
      Bool.and(
        Logic.imp_bool(c, Bool.and(p, ok)),
        Bool.or(Bool.and(p, Logic.imp_bool(c, ok)), releases_mp(rest, ok)))

# Simplified equivalent multi-parent Releases: `prevAlive R (currAlive -> prevAlive /\ ok)`.
def releases_mp_simple(+tr: List<&2, PairBool>, +ok: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case PairBool{p, c} <> rest:
      Bool.and(
        Logic.imp_bool(c, Bool.and(p, ok)),
        Bool.or(p, releases_mp_simple(rest, ok)))

# Too-strong unconditional LHS variant: `(prevAlive /\ ok) R (currAlive -> prevAlive /\ ok)`.
def releases_mp_uncond(+tr: List<&2, PairBool>, +ok: Bool) -> Bool:
  match tr:
    case Nil{}: True{}
    case PairBool{p, c} <> rest:
      Bool.and(
        Logic.imp_bool(c, Bool.and(p, ok)),
        Bool.or(Bool.and(p, ok), releases_mp_uncond(rest, ok)))

# Independent lexicographic `(firstAppear, ok)` specification.
# [impl->req~behavioral-identities~1]
def lex_first_appear(+tr: List<&2, PairBool>, +ok: Bool) -> Bool:
  Bool.or(
    ft_lt(first_appear_prev(tr), first_appear_curr(tr)),
    Bool.and(
      ft_eq(first_appear_prev(tr), first_appear_curr(tr)),
      Logic.imp_bool(is_at(first_appear_curr(tr)), ok)))

def ft_le_zero_shift(+b: FirstTime) -> {ft_le(At{0n}, shift_ft(b)) == True{} : Bool}:
  match b:
    case Never{}: {==}
    case At{_}: {==}

def ft_le_shift_zero(+a: FirstTime) -> {ft_le(shift_ft(a), At{0n}) == False{} : Bool}:
  match a:
    case Never{}: {==}
    case At{_}: {==}

def ft_le_shift_shift(+a: FirstTime, +b: FirstTime) ->
    {ft_le(shift_ft(a), shift_ft(b)) == ft_le(a, b) : Bool}:
  match a b:
    case Never{} Never{}: {==}
    case Never{} At{_}: {==}
    case At{_} Never{}: {==}
    case At{_} At{_}: {==}

def ft_lt_zero_shift(+b: FirstTime) -> {ft_lt(At{0n}, shift_ft(b)) == True{} : Bool}:
  match b:
    case Never{}: {==}
    case At{_}: {==}

def ft_lt_shift_zero(+a: FirstTime) -> {ft_lt(shift_ft(a), At{0n}) == False{} : Bool}:
  match a:
    case Never{}: {==}
    case At{_}: {==}

def ft_eq_shift_zero(+a: FirstTime) -> {ft_eq(shift_ft(a), At{0n}) == False{} : Bool}:
  match a:
    case Never{}: {==}
    case At{_}: {==}

def ft_lt_shift_shift(+a: FirstTime, +b: FirstTime) ->
    {ft_lt(shift_ft(a), shift_ft(b)) == ft_lt(a, b) : Bool}:
  match a b:
    case Never{} Never{}: {==}
    case Never{} At{_}: {==}
    case At{_} Never{}: {==}
    case At{_} At{_}: {==}

def ft_eq_shift_shift(+a: FirstTime, +b: FirstTime) ->
    {ft_eq(shift_ft(a), shift_ft(b)) == ft_eq(a, b) : Bool}:
  match a b:
    case Never{} Never{}: {==}
    case Never{} At{_}: {==}
    case At{_} Never{}: {==}
    case At{_} At{_}: {==}

def is_at_shift(+a: FirstTime) -> {is_at(shift_ft(a)) == is_at(a) : Bool}:
  match a:
    case Never{}: {==}
    case At{_}: {==}

def bool_and_self_or(+ok: Bool, +b: Bool) ->
    {Bool.and(ok, Bool.or(ok, b)) == ok : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def lex_shift_eq(+a: FirstTime, +b: FirstTime, +ok: Bool) ->
    {Bool.or(ft_lt(shift_ft(a), shift_ft(b)),
       Bool.and(ft_eq(shift_ft(a), shift_ft(b)), Logic.imp_bool(is_at(shift_ft(b)), ok))) ==
     Bool.or(ft_lt(a, b), Bool.and(ft_eq(a, b), Logic.imp_bool(is_at(b), ok))) : Bool}:
  %Equal.sym(Bool, ft_lt(shift_ft(a), shift_ft(b)), ft_lt(a, b), ft_lt_shift_shift(a, b)) :
    {Bool.or(_, Bool.and(ft_eq(shift_ft(a), shift_ft(b)), Logic.imp_bool(is_at(shift_ft(b)), ok))) ==
     Bool.or(ft_lt(a, b), Bool.and(ft_eq(a, b), Logic.imp_bool(is_at(b), ok))) : Bool}
  %Equal.sym(Bool, ft_eq(shift_ft(a), shift_ft(b)), ft_eq(a, b), ft_eq_shift_shift(a, b)) :
    {Bool.or(ft_lt(a, b), Bool.and(_, Logic.imp_bool(is_at(shift_ft(b)), ok))) ==
     Bool.or(ft_lt(a, b), Bool.and(ft_eq(a, b), Logic.imp_bool(is_at(b), ok))) : Bool}
  %Equal.sym(Bool, is_at(shift_ft(b)), is_at(b), is_at_shift(b)) :
    {Bool.or(ft_lt(a, b), Bool.and(ft_eq(a, b), Logic.imp_bool(_, ok))) ==
     Bool.or(ft_lt(a, b), Bool.and(ft_eq(a, b), Logic.imp_bool(is_at(b), ok))) : Bool}
  {==}

# Exact 1-parent Releases <-> firstAppear equivalence over all finite traces.
# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
def releases_1p_eq_ft_le(+tr: List<&2, PairBool>) ->
    {releases_1p(tr) == ft_le(first_appear_prev(tr), first_appear_curr(tr)) : Bool}:
  match tr:
    case Nil{}: {==}
    case PairBool{True{}, True{}} <> _: {==}
    case PairBool{True{}, False{}} <> rest:
      Equal.sym(Bool, ft_le(At{0n}, shift_ft(first_appear_curr(rest))), True{},
        ft_le_zero_shift(first_appear_curr(rest)))
    case PairBool{False{}, True{}} <> rest:
      Equal.sym(Bool, ft_le(shift_ft(first_appear_prev(rest)), At{0n}), False{},
        ft_le_shift_zero(first_appear_prev(rest)))
    case PairBool{False{}, False{}} <> rest:
      Equal.trans(Bool,
        releases_1p(rest),
        ft_le(first_appear_prev(rest), first_appear_curr(rest)),
        ft_le(shift_ft(first_appear_prev(rest)), shift_ft(first_appear_curr(rest))),
        releases_1p_eq_ft_le(rest),
        Equal.sym(Bool,
          ft_le(shift_ft(first_appear_prev(rest)), shift_ft(first_appear_curr(rest))),
          ft_le(first_appear_prev(rest), first_appear_curr(rest)),
          ft_le_shift_shift(first_appear_prev(rest), first_appear_curr(rest))))

# Exact multi-parent Releases <-> LexFirstAppear equivalence over all finite traces.
# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
def releases_mp_eq_lex(+tr: List<&2, PairBool>, +ok: Bool) ->
    {releases_mp(tr, ok) == lex_first_appear(tr, ok) : Bool}:
  match tr:
    case Nil{}: {==}
    case PairBool{True{}, True{}} <> rest:
      bool_and_self_or(ok, releases_mp(rest, ok))
    case PairBool{True{}, False{}} <> rest:
      %Equal.sym(Bool, ft_lt(At{0n}, shift_ft(first_appear_curr(rest))), True{},
        ft_lt_zero_shift(first_appear_curr(rest))) :
        {True{} == Bool.or(_, Bool.and(ft_eq(At{0n}, shift_ft(first_appear_curr(rest))),
          Logic.imp_bool(is_at(shift_ft(first_appear_curr(rest))), ok))) : Bool}
      {==}
    case PairBool{False{}, True{}} <> rest:
      %Equal.sym(Bool, ft_lt(shift_ft(first_appear_prev(rest)), At{0n}), False{},
        ft_lt_shift_zero(first_appear_prev(rest))) :
        {False{} == Bool.or(_, Bool.and(ft_eq(shift_ft(first_appear_prev(rest)), At{0n}), ok)) : Bool}
      %Equal.sym(Bool, ft_eq(shift_ft(first_appear_prev(rest)), At{0n}), False{},
        ft_eq_shift_zero(first_appear_prev(rest))) :
        {False{} == Bool.or(False{}, Bool.and(_, ok)) : Bool}
      {==}
    case PairBool{False{}, False{}} <> rest:
      Equal.trans(Bool,
        releases_mp(rest, ok),
        lex_first_appear(rest, ok),
        lex_first_appear(PairBool{False{}, False{}} <> rest, ok),
        releases_mp_eq_lex(rest, ok),
        Equal.sym(Bool,
          lex_first_appear(PairBool{False{}, False{}} <> rest, ok),
          lex_first_appear(rest, ok),
          lex_shift_eq(first_appear_prev(rest), first_appear_curr(rest), ok)))

def bool_eq_and_true(+ok: Bool) -> {ok == Bool.and(ok, True{}) : Bool}:
  match ok:
    case False{}: {==}
    case True{}: {==}

# Equivalence between PR #221 `releases_mp` and the simplified `releases_mp_simple`.
# [proof->req~behavioral-identities~1]
def releases_mp_eq_simple(+tr: List<&2, PairBool>, +ok: Bool) ->
    {releases_mp(tr, ok) == releases_mp_simple(tr, ok) : Bool}:
  match tr:
    case Nil{}: {==}
    case PairBool{True{}, True{}} <> rest:
      Equal.trans(Bool,
        Bool.and(ok, Bool.or(ok, releases_mp(rest, ok))),
        ok,
        Bool.and(ok, True{}),
        bool_and_self_or(ok, releases_mp(rest, ok)),
        bool_eq_and_true(ok))
    case PairBool{True{}, False{}} <> _: {==}
    case PairBool{False{}, True{}} <> _: {==}
    case PairBool{False{}, False{}} <> rest:
      releases_mp_eq_simple(rest, ok)

# ---------------------------------------------------------------------------
# 3. Canonical 3-sibling sorting network preserving equivariant observations
# ---------------------------------------------------------------------------

# [impl->req~behavioral-identities~1]
type ParId is Data:
  Par0{}
  Par1{}

def par_eq(+a: ParId, +b: ParId) -> Bool:
  match a b:
    case Par0{} Par0{}: True{}
    case Par1{} Par1{}: True{}
    case _ _: False{}

def par_lt(+a: ParId, +b: ParId) -> Bool:
  match a b:
    case Par0{} Par1{}: True{}
    case _ _: False{}

def par_le(+a: ParId, +b: ParId) -> Bool:
  match a b:
    case Par1{} Par0{}: False{}
    case _ _: True{}

type Step3 is Data:
  Step3{+a0: Bool, +a1: Bool, +a2: Bool}

type TriplePar is Data:
  TriplePar{+p0: ParId, +p1: ParId, +p2: ParId}

type Trace3 is Data:
  Trace3{+pars: TriplePar, +steps: List<&2, Step3>}

def swap01_step(+st: Step3) -> Step3:
  match st:
    case Step3{a0, a1, a2}: Step3{a1, a0, a2}

def swap12_step(+st: Step3) -> Step3:
  match st:
    case Step3{a0, a1, a2}: Step3{a0, a2, a1}

def swap01_pars(+ps: TriplePar) -> TriplePar:
  match ps:
    case TriplePar{p0, p1, p2}: TriplePar{p1, p0, p2}

def swap12_pars(+ps: TriplePar) -> TriplePar:
  match ps:
    case TriplePar{p0, p1, p2}: TriplePar{p0, p2, p1}

def map_swap01(+xs: List<&2, Step3>) -> List<&2, Step3>:
  match xs:
    case Nil{}: Nil{}
    case st <> rest: swap01_step(st) <> map_swap01(rest)

def map_swap12(+xs: List<&2, Step3>) -> List<&2, Step3>:
  match xs:
    case Nil{}: Nil{}
    case st <> rest: swap12_step(st) <> map_swap12(rest)

def swap01_trace(+tr: Trace3) -> Trace3:
  match tr:
    case Trace3{ps, steps}: Trace3{swap01_pars(ps), map_swap01(steps)}

def swap12_trace(+tr: Trace3) -> Trace3:
  match tr:
    case Trace3{ps, steps}: Trace3{swap12_pars(ps), map_swap12(steps)}

# Equivariant observations: step live count (`#Child`) and per-parent presence (`some q.Child`).
def step_live_count(+st: Step3) -> Nat:
  match st:
    case Step3{a0, a1, a2}:
      Nat.add(Logic.bool_to_nat(a0), Nat.add(Logic.bool_to_nat(a1), Logic.bool_to_nat(a2)))

def parent_has_live(+ps: TriplePar, +st: Step3, +q: ParId) -> Bool:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      Bool.or(
        Bool.and(a0, par_eq(p0, q)),
        Bool.or(Bool.and(a1, par_eq(p1, q)), Bool.and(a2, par_eq(p2, q))))

def trace_counts_eq(+xs: List<&2, Step3>, +ys: List<&2, Step3>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> rx y <> ry:
      Bool.and(NatLib.nat_eq(step_live_count(x), step_live_count(y)), trace_counts_eq(rx, ry))
    case _ _: False{}

def trace_parent_live_eq(+p1: TriplePar, +xs: List<&2, Step3>,
    +p2: TriplePar, +ys: List<&2, Step3>, +q: ParId) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> rx y <> ry:
      Bool.and(
        Logic.bool_eq(parent_has_live(p1, x, q), parent_has_live(p2, y, q)),
        trace_parent_live_eq(p1, rx, p2, ry, q))
    case _ _: False{}

# Projections of adjacent pairs from `List<&2, Step3>`.
def proj01(+xs: List<&2, Step3>) -> List<&2, PairBool>:
  match xs:
    case Nil{}: Nil{}
    case Step3{a0, a1, _} <> rest: PairBool{a0, a1} <> proj01(rest)

def proj12(+xs: List<&2, Step3>) -> List<&2, PairBool>:
  match xs:
    case Nil{}: Nil{}
    case Step3{_, a1, a2} <> rest: PairBool{a1, a2} <> proj12(rest)

def fa0(+xs: List<&2, Step3>) -> FirstTime:
  match xs:
    case Nil{}: Never{}
    case Step3{True{}, _, _} <> _: At{0n}
    case Step3{False{}, _, _} <> rest: shift_ft(fa0(rest))

def fa1(+xs: List<&2, Step3>) -> FirstTime:
  match xs:
    case Nil{}: Never{}
    case Step3{_, True{}, _} <> _: At{0n}
    case Step3{_, False{}, _} <> rest: shift_ft(fa1(rest))

def fa2(+xs: List<&2, Step3>) -> FirstTime:
  match xs:
    case Nil{}: Never{}
    case Step3{_, _, True{}} <> _: At{0n}
    case Step3{_, _, False{}} <> rest: shift_ft(fa2(rest))

# Lexicographic `(firstAppear, par)` key comparison.
def key_le(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId) -> Bool:
  Bool.or(ft_lt(f1, f2), Bool.and(ft_eq(f1, f2), par_le(p1, p2)))

def cswap01_branch(+keep: Bool, +tr: Trace3) -> Trace3:
  match keep:
    case True{}: tr
    case False{}: swap01_trace(tr)

def cswap12_branch(+keep: Bool, +tr: Trace3) -> Trace3:
  match keep:
    case True{}: tr
    case False{}: swap12_trace(tr)

def cswap01_trace(+tr: Trace3) -> Trace3:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap01_branch(key_le(fa0(steps), p0, fa1(steps), p1),
        Trace3{TriplePar{p0, p1, p2}, steps})

def cswap12_trace(+tr: Trace3) -> Trace3:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap12_branch(key_le(fa1(steps), p1, fa2(steps), p2),
        Trace3{TriplePar{p0, p1, p2}, steps})

# 3-element sorting network: `cswap01 -> cswap12 -> cswap01`.
# [impl->req~behavioral-identities~1]
def sort3_trace(+tr: Trace3) -> Trace3:
  cswap01_trace(cswap12_trace(cswap01_trace(tr)))

# `card.high <= 1` on a pair of siblings: never simultaneously live under the same parent.
def card1_pair(+pa: ParId, +pb: ParId, +tr: List<&2, PairBool>) -> Bool:
  match tr:
    case Nil{}: True{}
    case PairBool{a, b} <> rest:
      Bool.and(Bool.not(Bool.and(a, Bool.and(b, par_eq(pa, pb)))), card1_pair(pa, pb, rest))

def card1_step(+ps: TriplePar, +st: Step3) -> Bool:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      Bool.and(
        Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
        Bool.and(
          Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
          Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2))))))

def card1_steps(+ps: TriplePar, +xs: List<&2, Step3>) -> Bool:
  match xs:
    case Nil{}: True{}
    case st <> rest: Bool.and(card1_step(ps, st), card1_steps(ps, rest))

def card1_trace3(+tr: Trace3) -> Bool:
  match tr:
    case Trace3{ps, steps}: card1_steps(ps, steps)

# Multi-parent adjacent `releases_mp` predicate on a 3-sibling trace.
# [impl->req~behavioral-identities~1]
def multi_parent_ordered3(+tr: Trace3) -> Bool:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      Bool.and(
        releases_mp(proj01(steps), par_lt(p0, p1)),
        releases_mp(proj12(steps), par_lt(p1, p2)))

# Equivariant count & parent-presence invariance under adjacent swaps.
# [proof->req~behavioral-identities~1]
def swap01_preserves_count(+st: Step3) ->
    {step_live_count(swap01_step(st)) == step_live_count(st) : Nat}:
  match st:
    case Step3{False{}, False{}, _}: {==}
    case Step3{False{}, True{}, _}: {==}
    case Step3{True{}, False{}, _}: {==}
    case Step3{True{}, True{}, _}: {==}

def swap12_preserves_count(+st: Step3) ->
    {step_live_count(swap12_step(st)) == step_live_count(st) : Nat}:
  match st:
    case Step3{False{}, False{}, False{}}: {==}
    case Step3{False{}, False{}, True{}}: {==}
    case Step3{False{}, True{}, False{}}: {==}
    case Step3{False{}, True{}, True{}}: {==}
    case Step3{True{}, False{}, False{}}: {==}
    case Step3{True{}, False{}, True{}}: {==}
    case Step3{True{}, True{}, False{}}: {==}
    case Step3{True{}, True{}, True{}}: {==}

def bool_or_assoc_swap(+x: Bool, +y: Bool, +z: Bool) ->
    {Bool.or(y, Bool.or(x, z)) == Bool.or(x, Bool.or(y, z)) : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_or_comm(+x: Bool, +y: Bool) -> {Bool.or(x, y) == Bool.or(y, x) : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~behavioral-identities~1]
def swap01_preserves_parent_live(+ps: TriplePar, +st: Step3, +q: ParId) ->
    {parent_has_live(swap01_pars(ps), swap01_step(st), q) == parent_has_live(ps, st, q) : Bool}:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      bool_or_assoc_swap(
        Bool.and(a0, par_eq(p0, q)),
        Bool.and(a1, par_eq(p1, q)),
        Bool.and(a2, par_eq(p2, q)))

def swap12_preserves_parent_live(+ps: TriplePar, +st: Step3, +q: ParId) ->
    {parent_has_live(swap12_pars(ps), swap12_step(st), q) == parent_has_live(ps, st, q) : Bool}:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      Equal.cong(Bool, Bool,
        w => Bool.or(Bool.and(a0, par_eq(p0, q)), w),
        Bool.or(Bool.and(a2, par_eq(p2, q)), Bool.and(a1, par_eq(p1, q))),
        Bool.or(Bool.and(a1, par_eq(p1, q)), Bool.and(a2, par_eq(p2, q))),
        bool_or_comm(Bool.and(a2, par_eq(p2, q)), Bool.and(a1, par_eq(p1, q))))

def trace_counts_eq_refl(+xs: List<&2, Step3>) -> {trace_counts_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        NatLib.nat_eq(step_live_count(st), step_live_count(st)),
        trace_counts_eq(rest, rest),
        NatLib.nat_eq_refl(step_live_count(st)),
        trace_counts_eq_refl(rest))

def trace_counts_eq_trans(+xs: List<&2, Step3>, +ys: List<&2, Step3>, +zs: List<&2, Step3>,
    +hxy: {trace_counts_eq(xs, ys) == True{} : Bool},
    +hyz: {trace_counts_eq(ys, zs) == True{} : Bool}) ->
    {trace_counts_eq(xs, zs) == True{} : Bool}:
  match xs ys zs:
    case Nil{} Nil{} Nil{}: {==}
    case x <> rx y <> ry z <> rz:
      Logic.and_join(
        NatLib.nat_eq(step_live_count(x), step_live_count(z)),
        trace_counts_eq(rx, rz),
        NatLib.nat_eq_complete(step_live_count(x), step_live_count(z),
          Equal.trans(Nat, step_live_count(x), step_live_count(y), step_live_count(z),
            NatLib.nat_eq_sound(step_live_count(x), step_live_count(y),
              Logic.and_left(NatLib.nat_eq(step_live_count(x), step_live_count(y)),
                trace_counts_eq(rx, ry), hxy)),
            NatLib.nat_eq_sound(step_live_count(y), step_live_count(z),
              Logic.and_left(NatLib.nat_eq(step_live_count(y), step_live_count(z)),
                trace_counts_eq(ry, rz), hyz)))),
        trace_counts_eq_trans(rx, ry, rz,
          Logic.and_right(NatLib.nat_eq(step_live_count(x), step_live_count(y)),
            trace_counts_eq(rx, ry), hxy),
          Logic.and_right(NatLib.nat_eq(step_live_count(y), step_live_count(z)),
            trace_counts_eq(ry, rz), hyz)))
    case Nil{} Nil{} _ <> _: Logic.false_eq_true_absurd(hyz, {trace_counts_eq(Nil{}, zs) == True{} : Bool})
    case Nil{} _ <> _ _: Logic.false_eq_true_absurd(hxy, {trace_counts_eq(Nil{}, zs) == True{} : Bool})
    case _ <> _ Nil{} _: Logic.false_eq_true_absurd(hxy, {trace_counts_eq(xs, zs) == True{} : Bool})
    case _ <> _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hyz, {trace_counts_eq(xs, Nil{}) == True{} : Bool})

def map_swap01_counts_eq(+xs: List<&2, Step3>) ->
    {trace_counts_eq(map_swap01(xs), xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        NatLib.nat_eq(step_live_count(swap01_step(st)), step_live_count(st)),
        trace_counts_eq(map_swap01(rest), rest),
        NatLib.nat_eq_complete(step_live_count(swap01_step(st)), step_live_count(st),
          swap01_preserves_count(st)),
        map_swap01_counts_eq(rest))

def map_swap12_counts_eq(+xs: List<&2, Step3>) ->
    {trace_counts_eq(map_swap12(xs), xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        NatLib.nat_eq(step_live_count(swap12_step(st)), step_live_count(st)),
        trace_counts_eq(map_swap12(rest), rest),
        NatLib.nat_eq_complete(step_live_count(swap12_step(st)), step_live_count(st),
          swap12_preserves_count(st)),
        map_swap12_counts_eq(rest))

def trace3_steps(+tr: Trace3) -> List<&2, Step3>:
  match tr:
    case Trace3{_, steps}: steps

def trace3_pars(+tr: Trace3) -> TriplePar:
  match tr:
    case Trace3{ps, _}: ps

def cswap01_branch_counts_eq(+b: Bool, +tr: Trace3) ->
    {trace_counts_eq(trace3_steps(cswap01_branch(b, tr)), trace3_steps(tr)) == True{} : Bool}:
  match b tr:
    case True{} Trace3{_, steps}: trace_counts_eq_refl(steps)
    case False{} Trace3{_, steps}: map_swap01_counts_eq(steps)

def cswap01_counts_eq(+tr: Trace3) ->
    {trace_counts_eq(trace3_steps(cswap01_trace(tr)), trace3_steps(tr)) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap01_branch_counts_eq(key_le(fa0(steps), p0, fa1(steps), p1),
        Trace3{TriplePar{p0, p1, p2}, steps})

def cswap12_branch_counts_eq(+b: Bool, +tr: Trace3) ->
    {trace_counts_eq(trace3_steps(cswap12_branch(b, tr)), trace3_steps(tr)) == True{} : Bool}:
  match b tr:
    case True{} Trace3{_, steps}: trace_counts_eq_refl(steps)
    case False{} Trace3{_, steps}: map_swap12_counts_eq(steps)

def cswap12_counts_eq(+tr: Trace3) ->
    {trace_counts_eq(trace3_steps(cswap12_trace(tr)), trace3_steps(tr)) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap12_branch_counts_eq(key_le(fa1(steps), p1, fa2(steps), p2),
        Trace3{TriplePar{p0, p1, p2}, steps})

# Canonical 3-sibling sorting preserves step live counts on EVERY trace!
# [proof->req~behavioral-identities~1]
def sort3_preserves_counts(+tr: Trace3) ->
    {trace_counts_eq(trace3_steps(sort3_trace(tr)), trace3_steps(tr)) == True{} : Bool}:
  trace_counts_eq_trans(
    trace3_steps(sort3_trace(tr)),
    trace3_steps(cswap12_trace(cswap01_trace(tr))),
    trace3_steps(tr),
    cswap01_counts_eq(cswap12_trace(cswap01_trace(tr))),
    trace_counts_eq_trans(
      trace3_steps(cswap12_trace(cswap01_trace(tr))),
      trace3_steps(cswap01_trace(tr)),
      trace3_steps(tr),
      cswap12_counts_eq(cswap01_trace(tr)),
      cswap01_counts_eq(tr)))

# Per-parent presence invariance under `sort3_trace`.
def trace_parent_live_eq_refl(+ps: TriplePar, +xs: List<&2, Step3>, +q: ParId) ->
    {trace_parent_live_eq(ps, xs, ps, xs, q) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        Logic.bool_eq(parent_has_live(ps, st, q), parent_has_live(ps, st, q)),
        trace_parent_live_eq(ps, rest, ps, rest, q),
        Logic.bool_eq_refl(parent_has_live(ps, st, q)),
        trace_parent_live_eq_refl(ps, rest, q))

def trace_parent_live_eq_trans(+p1: TriplePar, +xs: List<&2, Step3>,
    +p2: TriplePar, +ys: List<&2, Step3>,
    +p3: TriplePar, +zs: List<&2, Step3>, +q: ParId,
    +hxy: {trace_parent_live_eq(p1, xs, p2, ys, q) == True{} : Bool},
    +hyz: {trace_parent_live_eq(p2, ys, p3, zs, q) == True{} : Bool}) ->
    {trace_parent_live_eq(p1, xs, p3, zs, q) == True{} : Bool}:
  match xs ys zs:
    case Nil{} Nil{} Nil{}: {==}
    case x <> rx y <> ry z <> rz:
      Logic.and_join(
        Logic.bool_eq(parent_has_live(p1, x, q), parent_has_live(p3, z, q)),
        trace_parent_live_eq(p1, rx, p3, rz, q),
        Logic.bool_eq_complete(parent_has_live(p1, x, q), parent_has_live(p3, z, q),
          Equal.trans(Bool, parent_has_live(p1, x, q), parent_has_live(p2, y, q), parent_has_live(p3, z, q),
            Logic.bool_eq_sound(parent_has_live(p1, x, q), parent_has_live(p2, y, q),
              Logic.and_left(Logic.bool_eq(parent_has_live(p1, x, q), parent_has_live(p2, y, q)),
                trace_parent_live_eq(p1, rx, p2, ry, q), hxy)),
            Logic.bool_eq_sound(parent_has_live(p2, y, q), parent_has_live(p3, z, q),
              Logic.and_left(Logic.bool_eq(parent_has_live(p2, y, q), parent_has_live(p3, z, q)),
                trace_parent_live_eq(p2, ry, p3, rz, q), hyz)))),
        trace_parent_live_eq_trans(p1, rx, p2, ry, p3, rz, q,
          Logic.and_right(Logic.bool_eq(parent_has_live(p1, x, q), parent_has_live(p2, y, q)),
            trace_parent_live_eq(p1, rx, p2, ry, q), hxy),
          Logic.and_right(Logic.bool_eq(parent_has_live(p2, y, q), parent_has_live(p3, z, q)),
            trace_parent_live_eq(p2, ry, p3, rz, q), hyz)))
    case Nil{} Nil{} _ <> _: Logic.false_eq_true_absurd(hyz, {trace_parent_live_eq(p1, Nil{}, p3, zs, q) == True{} : Bool})
    case Nil{} _ <> _ _: Logic.false_eq_true_absurd(hxy, {trace_parent_live_eq(p1, Nil{}, p3, zs, q) == True{} : Bool})
    case _ <> _ Nil{} _: Logic.false_eq_true_absurd(hxy, {trace_parent_live_eq(p1, xs, p3, zs, q) == True{} : Bool})
    case _ <> _ _ <> _ Nil{}: Logic.false_eq_true_absurd(hyz, {trace_parent_live_eq(p1, xs, p3, Nil{}, q) == True{} : Bool})

def map_swap01_parent_live_eq(+ps: TriplePar, +xs: List<&2, Step3>, +q: ParId) ->
    {trace_parent_live_eq(swap01_pars(ps), map_swap01(xs), ps, xs, q) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        Logic.bool_eq(parent_has_live(swap01_pars(ps), swap01_step(st), q), parent_has_live(ps, st, q)),
        trace_parent_live_eq(swap01_pars(ps), map_swap01(rest), ps, rest, q),
        Logic.bool_eq_complete(parent_has_live(swap01_pars(ps), swap01_step(st), q), parent_has_live(ps, st, q),
          swap01_preserves_parent_live(ps, st, q)),
        map_swap01_parent_live_eq(ps, rest, q))

def map_swap12_parent_live_eq(+ps: TriplePar, +xs: List<&2, Step3>, +q: ParId) ->
    {trace_parent_live_eq(swap12_pars(ps), map_swap12(xs), ps, xs, q) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      Logic.and_join(
        Logic.bool_eq(parent_has_live(swap12_pars(ps), swap12_step(st), q), parent_has_live(ps, st, q)),
        trace_parent_live_eq(swap12_pars(ps), map_swap12(rest), ps, rest, q),
        Logic.bool_eq_complete(parent_has_live(swap12_pars(ps), swap12_step(st), q), parent_has_live(ps, st, q),
          swap12_preserves_parent_live(ps, st, q)),
        map_swap12_parent_live_eq(ps, rest, q))

def cswap01_branch_parent_live_eq(+b: Bool, +tr: Trace3, +q: ParId) ->
    {trace_parent_live_eq(trace3_pars(cswap01_branch(b, tr)), trace3_steps(cswap01_branch(b, tr)),
      trace3_pars(tr), trace3_steps(tr), q) == True{} : Bool}:
  match b tr:
    case True{} Trace3{ps, steps}: trace_parent_live_eq_refl(ps, steps, q)
    case False{} Trace3{ps, steps}: map_swap01_parent_live_eq(ps, steps, q)

def cswap12_branch_parent_live_eq(+b: Bool, +tr: Trace3, +q: ParId) ->
    {trace_parent_live_eq(trace3_pars(cswap12_branch(b, tr)), trace3_steps(cswap12_branch(b, tr)),
      trace3_pars(tr), trace3_steps(tr), q) == True{} : Bool}:
  match b tr:
    case True{} Trace3{ps, steps}: trace_parent_live_eq_refl(ps, steps, q)
    case False{} Trace3{ps, steps}: map_swap12_parent_live_eq(ps, steps, q)

def cswap01_parent_live_eq(+tr: Trace3, +q: ParId) ->
    {trace_parent_live_eq(trace3_pars(cswap01_trace(tr)), trace3_steps(cswap01_trace(tr)),
      trace3_pars(tr), trace3_steps(tr), q) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap01_branch_parent_live_eq(key_le(fa0(steps), p0, fa1(steps), p1),
        Trace3{TriplePar{p0, p1, p2}, steps}, q)

def cswap12_parent_live_eq(+tr: Trace3, +q: ParId) ->
    {trace_parent_live_eq(trace3_pars(cswap12_trace(tr)), trace3_steps(cswap12_trace(tr)),
      trace3_pars(tr), trace3_steps(tr), q) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap12_branch_parent_live_eq(key_le(fa1(steps), p1, fa2(steps), p2),
        Trace3{TriplePar{p0, p1, p2}, steps}, q)

# Canonical 3-sibling sorting preserves per-parent child presence on EVERY trace!
# [proof->req~behavioral-identities~1]
def sort3_preserves_parent_live(+tr: Trace3, +q: ParId) ->
    {trace_parent_live_eq(trace3_pars(sort3_trace(tr)), trace3_steps(sort3_trace(tr)),
      trace3_pars(tr), trace3_steps(tr), q) == True{} : Bool}:
  trace_parent_live_eq_trans(
    trace3_pars(sort3_trace(tr)), trace3_steps(sort3_trace(tr)),
    trace3_pars(cswap12_trace(cswap01_trace(tr))), trace3_steps(cswap12_trace(cswap01_trace(tr))),
    trace3_pars(tr), trace3_steps(tr), q,
    cswap01_parent_live_eq(cswap12_trace(cswap01_trace(tr)), q),
    trace_parent_live_eq_trans(
      trace3_pars(cswap12_trace(cswap01_trace(tr))), trace3_steps(cswap12_trace(cswap01_trace(tr))),
      trace3_pars(cswap01_trace(tr)), trace3_steps(cswap01_trace(tr)),
      trace3_pars(tr), trace3_steps(tr), q,
      cswap12_parent_live_eq(cswap01_trace(tr), q),
      cswap01_parent_live_eq(tr, q)))

# Core pair theorem: under `card.high <= 1` (`card1_pair`), `key_le` implies `lex_first_appear`
# with STRICT parent order `par_lt`!
def par_le_and_ne_implies_lt(+pa: ParId, +pb: ParId,
    hle: {par_le(pa, pb) == True{} : Bool},
    hne: {Bool.not(par_eq(pa, pb)) == True{} : Bool}) ->
    {par_lt(pa, pb) == True{} : Bool}:
  match pa pb:
    case Par0{} Par0{}: Logic.false_eq_true_absurd(hne, {False{} == True{} : Bool})
    case Par0{} Par1{}: {==}
    case Par1{} Par0{}: Logic.false_eq_true_absurd(hle, {False{} == True{} : Bool})
    case Par1{} Par1{}: Logic.false_eq_true_absurd(hne, {False{} == True{} : Bool})

def key_le_shift_zero(+a: FirstTime, +pa: ParId, +pb: ParId) ->
    {key_le(shift_ft(a), pa, At{0n}, pb) == False{} : Bool}:
  %Equal.sym(Bool, ft_lt(shift_ft(a), At{0n}), False{}, ft_lt_shift_zero(a)) :
    {Bool.or(_, Bool.and(ft_eq(shift_ft(a), At{0n}), par_le(pa, pb))) == False{} : Bool}
  %Equal.sym(Bool, ft_eq(shift_ft(a), At{0n}), False{}, ft_eq_shift_zero(a)) :
    {Bool.or(False{}, Bool.and(_, par_le(pa, pb))) == False{} : Bool}
  {==}

def key_le_shift_shift(+a: FirstTime, +pa: ParId, +b: FirstTime, +pb: ParId) ->
    {key_le(shift_ft(a), pa, shift_ft(b), pb) == key_le(a, pa, b, pb) : Bool}:
  %Equal.sym(Bool, ft_lt(shift_ft(a), shift_ft(b)), ft_lt(a, b), ft_lt_shift_shift(a, b)) :
    {Bool.or(_, Bool.and(ft_eq(shift_ft(a), shift_ft(b)), par_le(pa, pb))) == key_le(a, pa, b, pb) : Bool}
  %Equal.sym(Bool, ft_eq(shift_ft(a), shift_ft(b)), ft_eq(a, b), ft_eq_shift_shift(a, b)) :
    {Bool.or(ft_lt(a, b), Bool.and(_, par_le(pa, pb))) == key_le(a, pa, b, pb) : Bool}
  {==}

# [proof->req~behavioral-identities~1]
def card1_pair_key_le_implies_lex(+pa: ParId, +pb: ParId, +tr: List<&2, PairBool>,
    hc1: {card1_pair(pa, pb, tr) == True{} : Bool},
    hkey: {key_le(first_appear_prev(tr), pa, first_appear_curr(tr), pb) == True{} : Bool}) ->
    {lex_first_appear(tr, par_lt(pa, pb)) == True{} : Bool}:
  match tr:
    case Nil{}: {==}
    case PairBool{True{}, True{}} <> rest:
      par_le_and_ne_implies_lt(pa, pb, hkey,
        Logic.and_left(Bool.not(par_eq(pa, pb)), card1_pair(pa, pb, rest), hc1))
    case PairBool{True{}, False{}} <> rest:
      %Equal.sym(Bool, ft_lt(At{0n}, shift_ft(first_appear_curr(rest))), True{},
        ft_lt_zero_shift(first_appear_curr(rest))) :
        {Bool.or(_, Bool.and(ft_eq(At{0n}, shift_ft(first_appear_curr(rest))),
          Logic.imp_bool(is_at(shift_ft(first_appear_curr(rest))), par_lt(pa, pb)))) == True{} : Bool}
      {==}
    case PairBool{False{}, True{}} <> rest:
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{},
          key_le(shift_ft(first_appear_prev(rest)), pa, At{0n}, pb), True{},
          Equal.sym(Bool, key_le(shift_ft(first_appear_prev(rest)), pa, At{0n}, pb), False{},
            key_le_shift_zero(first_appear_prev(rest), pa, pb)),
          hkey),
        {lex_first_appear(PairBool{False{}, True{}} <> rest, par_lt(pa, pb)) == True{} : Bool})
    case PairBool{False{}, False{}} <> rest:
      Equal.trans(Bool,
        lex_first_appear(PairBool{False{}, False{}} <> rest, par_lt(pa, pb)),
        lex_first_appear(rest, par_lt(pa, pb)),
        True{},
        lex_shift_eq(first_appear_prev(rest), first_appear_curr(rest), par_lt(pa, pb)),
        card1_pair_key_le_implies_lex(pa, pb, rest,
          hc1,
          Equal.trans(Bool,
            key_le(first_appear_prev(rest), pa, first_appear_curr(rest), pb),
            key_le(shift_ft(first_appear_prev(rest)), pa, shift_ft(first_appear_curr(rest)), pb),
            True{},
            Equal.sym(Bool,
              key_le(shift_ft(first_appear_prev(rest)), pa, shift_ft(first_appear_curr(rest)), pb),
              key_le(first_appear_prev(rest), pa, first_appear_curr(rest), pb),
              key_le_shift_shift(first_appear_prev(rest), pa, first_appear_curr(rest), pb)),
            hkey)))

# Combine with `releases_mp_eq_lex`: `card1_pair` + `key_le` -> `releases_mp(..., par_lt)`.
# [proof->req~behavioral-identities~1]
def card1_pair_key_le_implies_releases(+pa: ParId, +pb: ParId, +tr: List<&2, PairBool>,
    hc1: {card1_pair(pa, pb, tr) == True{} : Bool},
    hkey: {key_le(first_appear_prev(tr), pa, first_appear_curr(tr), pb) == True{} : Bool}) ->
    {releases_mp(tr, par_lt(pa, pb)) == True{} : Bool}:
  Equal.trans(Bool,
    releases_mp(tr, par_lt(pa, pb)),
    lex_first_appear(tr, par_lt(pa, pb)),
    True{},
    releases_mp_eq_lex(tr, par_lt(pa, pb)),
    card1_pair_key_le_implies_lex(pa, pb, tr, hc1, hkey))

# Full 3-sibling canonicalization theorem: `sort3_trace` preserves `card1_trace3` AND
# produces a trace satisfying `multi_parent_ordered3` (`releases_mp` on both `(0, 1)`
# and `(1, 2)`) for EVERY trace satisfying `card.high <= 1`!
def fa0_swap01(+xs: List<&2, Step3>) -> {fa0(map_swap01(xs)) == fa1(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, True{}, _} <> _: {==}
    case Step3{_, False{}, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa0(map_swap01(rest)), fa1(rest), fa0_swap01(rest))

def fa1_swap01(+xs: List<&2, Step3>) -> {fa1(map_swap01(xs)) == fa0(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{True{}, _, _} <> _: {==}
    case Step3{False{}, _, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa1(map_swap01(rest)), fa0(rest), fa1_swap01(rest))

def fa2_swap01(+xs: List<&2, Step3>) -> {fa2(map_swap01(xs)) == fa2(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, _, True{}} <> _: {==}
    case Step3{_, _, False{}} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa2(map_swap01(rest)), fa2(rest), fa2_swap01(rest))

def fa0_swap12(+xs: List<&2, Step3>) -> {fa0(map_swap12(xs)) == fa0(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{True{}, _, _} <> _: {==}
    case Step3{False{}, _, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa0(map_swap12(rest)), fa0(rest), fa0_swap12(rest))

def fa1_swap12(+xs: List<&2, Step3>) -> {fa1(map_swap12(xs)) == fa2(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, _, True{}} <> _: {==}
    case Step3{_, _, False{}} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa1(map_swap12(rest)), fa2(rest), fa1_swap12(rest))

def fa2_swap12(+xs: List<&2, Step3>) -> {fa2(map_swap12(xs)) == fa1(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, True{}, _} <> _: {==}
    case Step3{_, False{}, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x), fa2(map_swap12(rest)), fa1(rest), fa2_swap12(rest))

def fa_prev_proj01(+xs: List<&2, Step3>) -> {first_appear_prev(proj01(xs)) == fa0(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{True{}, _, _} <> _: {==}
    case Step3{False{}, _, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x),
        first_appear_prev(proj01(rest)), fa0(rest), fa_prev_proj01(rest))

def fa_curr_proj01(+xs: List<&2, Step3>) -> {first_appear_curr(proj01(xs)) == fa1(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, True{}, _} <> _: {==}
    case Step3{_, False{}, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x),
        first_appear_curr(proj01(rest)), fa1(rest), fa_curr_proj01(rest))

def fa_prev_proj12(+xs: List<&2, Step3>) -> {first_appear_prev(proj12(xs)) == fa1(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, True{}, _} <> _: {==}
    case Step3{_, False{}, _} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x),
        first_appear_prev(proj12(rest)), fa1(rest), fa_prev_proj12(rest))

def fa_curr_proj12(+xs: List<&2, Step3>) -> {first_appear_curr(proj12(xs)) == fa2(xs) : FirstTime}:
  match xs:
    case Nil{}: {==}
    case Step3{_, _, True{}} <> _: {==}
    case Step3{_, _, False{}} <> rest:
      Equal.cong(FirstTime, FirstTime, x => shift_ft(x),
        first_appear_curr(proj12(rest)), fa2(rest), fa_curr_proj12(rest))

def par_eq_comm(+a: ParId, +b: ParId) -> {par_eq(a, b) == par_eq(b, a) : Bool}:
  match a b:
    case Par0{} Par0{}: {==}
    case Par0{} Par1{}: {==}
    case Par1{} Par0{}: {==}
    case Par1{} Par1{}: {==}

def bool_and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_and_triple_swap23(+x: Bool, +y: Bool, +z: Bool) ->
    {Bool.and(x, Bool.and(z, y)) == Bool.and(x, Bool.and(y, z)) : Bool}:
  Equal.cong(Bool, Bool, w => Bool.and(x, w), Bool.and(z, y), Bool.and(y, z), bool_and_comm(z, y))

def bool_and_triple_swap13(+x: Bool, +y: Bool, +z: Bool) ->
    {Bool.and(z, Bool.and(y, x)) == Bool.and(x, Bool.and(y, z)) : Bool}:
  match x y z:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def bool_not_and_swap(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.not(Bool.and(b, Bool.and(a, c))) == Bool.not(Bool.and(a, Bool.and(b, c))) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def conflict_sym(+a: Bool, +b: Bool, +pa: ParId, +pb: ParId) ->
    {Bool.not(Bool.and(b, Bool.and(a, par_eq(pb, pa)))) ==
     Bool.not(Bool.and(a, Bool.and(b, par_eq(pa, pb)))) : Bool}:
  %Equal.sym(Bool, par_eq(pb, pa), par_eq(pa, pb), par_eq_comm(pb, pa)) :
    {Bool.not(Bool.and(b, Bool.and(a, _))) == Bool.not(Bool.and(a, Bool.and(b, par_eq(pa, pb)))) : Bool}
  bool_not_and_swap(a, b, par_eq(pa, pb))

def card1_step_swap01(+ps: TriplePar, +st: Step3) ->
    {card1_step(swap01_pars(ps), swap01_step(st)) == card1_step(ps, st) : Bool}:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      %Equal.sym(Bool,
        Bool.not(Bool.and(a1, Bool.and(a0, par_eq(p1, p0)))),
        Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
        conflict_sym(a0, a1, p0, p1)) :
        {Bool.and(_, Bool.and(
          Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2)))),
          Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))))) ==
         card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}) : Bool}
      bool_and_triple_swap23(
        Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
        Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
        Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2)))))

def card1_step_swap12(+ps: TriplePar, +st: Step3) ->
    {card1_step(swap12_pars(ps), swap12_step(st)) == card1_step(ps, st) : Bool}:
  match ps st:
    case TriplePar{p0, p1, p2} Step3{a0, a1, a2}:
      %Equal.sym(Bool,
        Bool.not(Bool.and(a2, Bool.and(a1, par_eq(p2, p1)))),
        Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
        conflict_sym(a1, a2, p1, p2)) :
        {Bool.and(
          Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2)))),
          Bool.and(_, Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))))) ==
         card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}) : Bool}
      bool_and_triple_swap13(
        Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
        Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
        Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2)))))

def card1_steps_swap01(+ps: TriplePar, +xs: List<&2, Step3>) ->
    {card1_steps(swap01_pars(ps), map_swap01(xs)) == card1_steps(ps, xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      %Equal.sym(Bool, card1_step(swap01_pars(ps), swap01_step(st)), card1_step(ps, st),
        card1_step_swap01(ps, st)) :
        {Bool.and(_, card1_steps(swap01_pars(ps), map_swap01(rest))) ==
         Bool.and(card1_step(ps, st), card1_steps(ps, rest)) : Bool}
      Equal.cong(Bool, Bool, w => Bool.and(card1_step(ps, st), w),
        card1_steps(swap01_pars(ps), map_swap01(rest)), card1_steps(ps, rest),
        card1_steps_swap01(ps, rest))

def card1_steps_swap12(+ps: TriplePar, +xs: List<&2, Step3>) ->
    {card1_steps(swap12_pars(ps), map_swap12(xs)) == card1_steps(ps, xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case st <> rest:
      %Equal.sym(Bool, card1_step(swap12_pars(ps), swap12_step(st)), card1_step(ps, st),
        card1_step_swap12(ps, st)) :
        {Bool.and(_, card1_steps(swap12_pars(ps), map_swap12(rest))) ==
         Bool.and(card1_step(ps, st), card1_steps(ps, rest)) : Bool}
      Equal.cong(Bool, Bool, w => Bool.and(card1_step(ps, st), w),
        card1_steps(swap12_pars(ps), map_swap12(rest)), card1_steps(ps, rest),
        card1_steps_swap12(ps, rest))

def card1_cswap01_branch(+b: Bool, +tr: Trace3) ->
    {card1_trace3(cswap01_branch(b, tr)) == card1_trace3(tr) : Bool}:
  match b tr:
    case True{} _: {==}
    case False{} Trace3{ps, steps}: card1_steps_swap01(ps, steps)

def card1_cswap12_branch(+b: Bool, +tr: Trace3) ->
    {card1_trace3(cswap12_branch(b, tr)) == card1_trace3(tr) : Bool}:
  match b tr:
    case True{} _: {==}
    case False{} Trace3{ps, steps}: card1_steps_swap12(ps, steps)

def card1_cswap01(+tr: Trace3) -> {card1_trace3(cswap01_trace(tr)) == card1_trace3(tr) : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      card1_cswap01_branch(key_le(fa0(steps), p0, fa1(steps), p1),
        Trace3{TriplePar{p0, p1, p2}, steps})

def card1_cswap12(+tr: Trace3) -> {card1_trace3(cswap12_trace(tr)) == card1_trace3(tr) : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      card1_cswap12_branch(key_le(fa1(steps), p1, fa2(steps), p2),
        Trace3{TriplePar{p0, p1, p2}, steps})

# [proof->req~behavioral-identities~1]
def sort3_preserves_card1(+tr: Trace3) ->
    {card1_trace3(sort3_trace(tr)) == card1_trace3(tr) : Bool}:
  Equal.trans(Bool,
    card1_trace3(sort3_trace(tr)),
    card1_trace3(cswap12_trace(cswap01_trace(tr))),
    card1_trace3(tr),
    card1_cswap01(cswap12_trace(cswap01_trace(tr))),
    Equal.trans(Bool,
      card1_trace3(cswap12_trace(cswap01_trace(tr))),
      card1_trace3(cswap01_trace(tr)),
      card1_trace3(tr),
      card1_cswap12(cswap01_trace(tr)),
      card1_cswap01(tr)))

def card1_steps_to_proj01(+p0: ParId, +p1: ParId, +p2: ParId, +xs: List<&2, Step3>,
    +h: {card1_steps(TriplePar{p0, p1, p2}, xs) == True{} : Bool}) ->
    {card1_pair(p0, p1, proj01(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Step3{a0, a1, a2} <> rest:
      Logic.and_join(
        Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
        card1_pair(p0, p1, proj01(rest)),
        Logic.and_left(
          Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
          Bool.and(
            Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
            Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2))))),
          Logic.and_left(
            card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}),
            card1_steps(TriplePar{p0, p1, p2}, rest), h)),
        card1_steps_to_proj01(p0, p1, p2, rest,
          Logic.and_right(
            card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}),
            card1_steps(TriplePar{p0, p1, p2}, rest), h)))

def card1_steps_to_proj12(+p0: ParId, +p1: ParId, +p2: ParId, +xs: List<&2, Step3>,
    +h: {card1_steps(TriplePar{p0, p1, p2}, xs) == True{} : Bool}) ->
    {card1_pair(p1, p2, proj12(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Step3{a0, a1, a2} <> rest:
      Logic.and_join(
        Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
        card1_pair(p1, p2, proj12(rest)),
        Logic.and_left(
          Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
          Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2)))),
          Logic.and_right(
            Bool.not(Bool.and(a0, Bool.and(a1, par_eq(p0, p1)))),
            Bool.and(
              Bool.not(Bool.and(a1, Bool.and(a2, par_eq(p1, p2)))),
              Bool.not(Bool.and(a0, Bool.and(a2, par_eq(p0, p2))))),
            Logic.and_left(
              card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}),
              card1_steps(TriplePar{p0, p1, p2}, rest), h))),
        card1_steps_to_proj12(p0, p1, p2, rest,
          Logic.and_right(
            card1_step(TriplePar{p0, p1, p2}, Step3{a0, a1, a2}),
            card1_steps(TriplePar{p0, p1, p2}, rest), h)))

# Total preorder laws for `key_le` on `(FirstTime, ParId)`.
def nat_lt_or_eq_or_gt(+a: Nat, +b: Nat) ->
    Logic.OrData(NatLib.Lt(a, b), Logic.OrData({NatLib.nat_eq(a, b) == True{} : Bool}, NatLib.Lt(b, a))):
  match a b:
    case 0n 0n: Inr{Inl{{==}}}
    case 0n 1n+_: Inl{{==}}
    case 1n+_ 0n: Inr{Inr{{==}}}
    case 1n+ap 1n+bp: nat_lt_or_eq_or_gt(ap, bp)

def ft_trichotomy(+a: FirstTime, +b: FirstTime) ->
    Logic.OrData({ft_lt(a, b) == True{} : Bool},
      Logic.OrData({ft_eq(a, b) == True{} : Bool}, {ft_lt(b, a) == True{} : Bool})):
  match a b:
    case Never{} Never{}: Inr{Inl{{==}}}
    case Never{} At{_}: Inr{Inr{{==}}}
    case At{_} Never{}: Inl{{==}}
    case At{m} At{n}: nat_lt_or_eq_or_gt(m, n)

def ft_eq_sym(+a: FirstTime, +b: FirstTime, h: {ft_eq(a, b) == True{} : Bool}) ->
    {ft_eq(b, a) == True{} : Bool}:
  match a b:
    case Never{} Never{}: {==}
    case Never{} At{_}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case At{_} Never{}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case At{m} At{n}:
      NatLib.nat_eq_complete(n, m, Equal.sym(Nat, m, n, NatLib.nat_eq_sound(m, n, h)))

def ft_eq_sound(+a: FirstTime, +b: FirstTime, h: {ft_eq(a, b) == True{} : Bool}) ->
    {a == b : FirstTime}:
  match a b:
    case Never{} Never{}: {==}
    case Never{} At{n}: Logic.false_eq_true_absurd(h, {Never{} == At{n} : FirstTime})
    case At{m} Never{}: Logic.false_eq_true_absurd(h, {At{m} == Never{} : FirstTime})
    case At{m} At{n}: Equal.cong(Nat, FirstTime, x => At{x}, m, n, NatLib.nat_eq_sound(m, n, h))

def le_succ_nat(+n: Nat) -> NatLib.Le(n, 1n+n):
  match n:
    case 0n: {==}
    case 1n+np: le_succ_nat(np)

def ft_lt_trans(+a: FirstTime, +b: FirstTime, +c: FirstTime,
    hab: {ft_lt(a, b) == True{} : Bool}, hbc: {ft_lt(b, c) == True{} : Bool}) ->
    {ft_lt(a, c) == True{} : Bool}:
  match a b c:
    case Never{} _ _: Logic.false_eq_true_absurd(hab, {ft_lt(Never{}, c) == True{} : Bool})
    case At{_} Never{} _: Logic.false_eq_true_absurd(hbc, {ft_lt(a, c) == True{} : Bool})
    case At{_} At{_} Never{}: {==}
    case At{m} At{n} At{k}:
      NatLib.le_trans(1n+m, n, k, hab,
        NatLib.le_trans(n, 1n+n, k, le_succ_nat(n), hbc))

def par_le_total(+a: ParId, +b: ParId) ->
    Logic.OrData({par_le(a, b) == True{} : Bool}, {par_le(b, a) == True{} : Bool}):
  match a b:
    case Par0{} Par0{}: Inl{{==}}
    case Par0{} Par1{}: Inl{{==}}
    case Par1{} Par0{}: Inr{{==}}
    case Par1{} Par1{}: Inl{{==}}

def par_le_trans(+a: ParId, +b: ParId, +c: ParId,
    hab: {par_le(a, b) == True{} : Bool}, hbc: {par_le(b, c) == True{} : Bool}) ->
    {par_le(a, c) == True{} : Bool}:
  match a b c:
    case Par0{} _ _: {==}
    case Par1{} Par0{} _: Logic.false_eq_true_absurd(hab, {par_le(Par1{}, c) == True{} : Bool})
    case Par1{} Par1{} Par0{}: Logic.false_eq_true_absurd(hbc, {False{} == True{} : Bool})
    case Par1{} Par1{} Par1{}: {==}

def key_le_of_false_par(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    hf: {key_le(f1, p1, f2, p2) == False{} : Bool},
    heq: {ft_eq(f1, f2) == True{} : Bool},
    ptot: Logic.OrData({par_le(p1, p2) == True{} : Bool}, {par_le(p2, p1) == True{} : Bool})) ->
    {key_le(f2, p2, f1, p1) == True{} : Bool}:
  match ptot:
    case Inl{hp12}:
      Logic.bool_absurd(
        Equal.trans(Bool, True{}, key_le(f1, p1, f2, p2), False{},
          Equal.sym(Bool, key_le(f1, p1, f2, p2), True{},
            Logic.or_right_true(ft_lt(f1, f2), Bool.and(ft_eq(f1, f2), par_le(p1, p2)),
              Logic.and_join(ft_eq(f1, f2), par_le(p1, p2), heq, hp12))),
          hf),
        {key_le(f2, p2, f1, p1) == True{} : Bool})
    case Inr{hp21}:
      Logic.or_right_true(ft_lt(f2, f1), Bool.and(ft_eq(f2, f1), par_le(p2, p1)),
        Logic.and_join(ft_eq(f2, f1), par_le(p2, p1), ft_eq_sym(f1, f2, heq), hp21))

def key_le_of_false_tri(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    hf: {key_le(f1, p1, f2, p2) == False{} : Bool},
    tri: Logic.OrData({ft_lt(f1, f2) == True{} : Bool},
      Logic.OrData({ft_eq(f1, f2) == True{} : Bool}, {ft_lt(f2, f1) == True{} : Bool}))) ->
    {key_le(f2, p2, f1, p1) == True{} : Bool}:
  match tri:
    case Inl{hlt}:
      Logic.bool_absurd(
        Equal.trans(Bool, True{}, key_le(f1, p1, f2, p2), False{},
          Equal.sym(Bool, key_le(f1, p1, f2, p2), True{},
            Logic.or_left_true(ft_lt(f1, f2), Bool.and(ft_eq(f1, f2), par_le(p1, p2)), hlt)),
          hf),
        {key_le(f2, p2, f1, p1) == True{} : Bool})
    case Inr{rest}:
      match rest:
        case Inl{heq}: key_le_of_false_par(f1, p1, f2, p2, hf, heq, par_le_total(p1, p2))
        case Inr{hgt}:
          Logic.or_left_true(ft_lt(f2, f1), Bool.and(ft_eq(f2, f1), par_le(p2, p1)), hgt)

def key_le_of_false(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    hf: {key_le(f1, p1, f2, p2) == False{} : Bool}) ->
    {key_le(f2, p2, f1, p1) == True{} : Bool}:
  key_le_of_false_tri(f1, p1, f2, p2, hf, ft_trichotomy(f1, f2))

def key_le_trans_eq_left_split(+f2: FirstTime, +p1: ParId, +p2: ParId, +f3: FirstTime, +p3: ParId,
    hp12: {par_le(p1, p2) == True{} : Bool},
    sp23: Logic.OrData({ft_lt(f2, f3) == True{} : Bool}, {Bool.and(ft_eq(f2, f3), par_le(p2, p3)) == True{} : Bool})) ->
    {key_le(f2, p1, f3, p3) == True{} : Bool}:
  match sp23:
    case Inl{hlt23}:
      Logic.or_left_true(ft_lt(f2, f3), Bool.and(ft_eq(f2, f3), par_le(p1, p3)), hlt23)
    case Inr{+heq23}:
      Logic.or_right_true(ft_lt(f2, f3), Bool.and(ft_eq(f2, f3), par_le(p1, p3)),
        Logic.and_join(ft_eq(f2, f3), par_le(p1, p3),
          Logic.and_left(ft_eq(f2, f3), par_le(p2, p3), heq23),
          par_le_trans(p1, p2, p3, hp12,
            Logic.and_right(ft_eq(f2, f3), par_le(p2, p3), heq23))))

def key_le_trans_lt_left_split(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    +f3: FirstTime, +p3: ParId,
    hlt12: {ft_lt(f1, f2) == True{} : Bool},
    sp23: Logic.OrData({ft_lt(f2, f3) == True{} : Bool}, {Bool.and(ft_eq(f2, f3), par_le(p2, p3)) == True{} : Bool})) ->
    {key_le(f1, p1, f3, p3) == True{} : Bool}:
  match sp23:
    case Inl{hlt23}:
      Logic.or_left_true(ft_lt(f1, f3), Bool.and(ft_eq(f1, f3), par_le(p1, p3)),
        ft_lt_trans(f1, f2, f3, hlt12, hlt23))
    case Inr{heq23}:
      %ft_eq_sound(f2, f3, Logic.and_left(ft_eq(f2, f3), par_le(p2, p3), heq23)) :
        {key_le(f1, p1, _, p3) == True{} : Bool}
      Logic.or_left_true(ft_lt(f1, f2), Bool.and(ft_eq(f1, f2), par_le(p1, p3)), hlt12)

def key_le_trans_eq_split(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    +f3: FirstTime, +p3: ParId,
    +heq12: {Bool.and(ft_eq(f1, f2), par_le(p1, p2)) == True{} : Bool},
    h23: {key_le(f2, p2, f3, p3) == True{} : Bool}) ->
    {key_le(f1, p1, f3, p3) == True{} : Bool}:
  %Equal.sym(FirstTime, f1, f2, ft_eq_sound(f1, f2, Logic.and_left(ft_eq(f1, f2), par_le(p1, p2), heq12))) :
    {key_le(_, p1, f3, p3) == True{} : Bool}
  key_le_trans_eq_left_split(f2, p1, p2, f3, p3,
    Logic.and_right(ft_eq(f1, f2), par_le(p1, p2), heq12),
    Logic.or_split(ft_lt(f2, f3), Bool.and(ft_eq(f2, f3), par_le(p2, p3)), h23))

def key_le_trans_split(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    +f3: FirstTime, +p3: ParId,
    sp12: Logic.OrData({ft_lt(f1, f2) == True{} : Bool}, {Bool.and(ft_eq(f1, f2), par_le(p1, p2)) == True{} : Bool}),
    h23: {key_le(f2, p2, f3, p3) == True{} : Bool}) ->
    {key_le(f1, p1, f3, p3) == True{} : Bool}:
  match sp12:
    case Inl{hlt12}:
      key_le_trans_lt_left_split(f1, p1, f2, p2, f3, p3, hlt12,
        Logic.or_split(ft_lt(f2, f3), Bool.and(ft_eq(f2, f3), par_le(p2, p3)), h23))
    case Inr{heq12}:
      key_le_trans_eq_split(f1, p1, f2, p2, f3, p3, heq12, h23)

def key_le_trans(+f1: FirstTime, +p1: ParId, +f2: FirstTime, +p2: ParId,
    +f3: FirstTime, +p3: ParId,
    h12: {key_le(f1, p1, f2, p2) == True{} : Bool},
    h23: {key_le(f2, p2, f3, p3) == True{} : Bool}) ->
    {key_le(f1, p1, f3, p3) == True{} : Bool}:
  key_le_trans_split(f1, p1, f2, p2, f3, p3,
    Logic.or_split(ft_lt(f1, f2), Bool.and(ft_eq(f1, f2), par_le(p1, p2)), h12), h23)

# Abstract 3-element sorting-network verification (`cswap01 -> cswap12 -> cswap01`).
def trace3_key01(+tr: Trace3) -> Bool:
  match tr:
    case Trace3{TriplePar{p0, p1, _}, steps}: key_le(fa0(steps), p0, fa1(steps), p1)

def trace3_key12(+tr: Trace3) -> Bool:
  match tr:
    case Trace3{TriplePar{_, p1, p2}, steps}: key_le(fa1(steps), p1, fa2(steps), p2)

def trace3_key02(+tr: Trace3) -> Bool:
  match tr:
    case Trace3{TriplePar{p0, _, p2}, steps}: key_le(fa0(steps), p0, fa2(steps), p2)

def cswap01_ordered01_branch(+b: Bool, +p0: ParId, +p1: ParId, +p2: ParId, +steps: List<&2, Step3>,
    hb: {key_le(fa0(steps), p0, fa1(steps), p1) == b : Bool}) ->
    {trace3_key01(cswap01_branch(b, Trace3{TriplePar{p0, p1, p2}, steps})) == True{} : Bool}:
  match b:
    case True{}: hb
    case False{}:
      %Equal.sym(FirstTime, fa0(map_swap01(steps)), fa1(steps), fa0_swap01(steps)) :
        {key_le(_, p1, fa1(map_swap01(steps)), p0) == True{} : Bool}
      %Equal.sym(FirstTime, fa1(map_swap01(steps)), fa0(steps), fa1_swap01(steps)) :
        {key_le(fa1(steps), p1, _, p0) == True{} : Bool}
      key_le_of_false(fa0(steps), p0, fa1(steps), p1, hb)

def cswap01_ordered01(+tr: Trace3) -> {trace3_key01(cswap01_trace(tr)) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap01_ordered01_branch(key_le(fa0(steps), p0, fa1(steps), p1), p0, p1, p2, steps, {==})

def swap12_key02(+p0: ParId, +p1: ParId, +steps: List<&2, Step3>,
    h01: {key_le(fa0(steps), p0, fa1(steps), p1) == True{} : Bool}) ->
    {key_le(fa0(map_swap12(steps)), p0, fa2(map_swap12(steps)), p1) == True{} : Bool}:
  %Equal.sym(FirstTime, fa0(map_swap12(steps)), fa0(steps), fa0_swap12(steps)) :
    {key_le(_, p0, fa2(map_swap12(steps)), p1) == True{} : Bool}
  %Equal.sym(FirstTime, fa2(map_swap12(steps)), fa1(steps), fa2_swap12(steps)) :
    {key_le(fa0(steps), p0, _, p1) == True{} : Bool}
  h01

def swap12_key12(+p1: ParId, +p2: ParId, +steps: List<&2, Step3>,
    hf: {key_le(fa1(steps), p1, fa2(steps), p2) == False{} : Bool}) ->
    {key_le(fa1(map_swap12(steps)), p2, fa2(map_swap12(steps)), p1) == True{} : Bool}:
  %Equal.sym(FirstTime, fa1(map_swap12(steps)), fa2(steps), fa1_swap12(steps)) :
    {key_le(_, p2, fa2(map_swap12(steps)), p1) == True{} : Bool}
  %Equal.sym(FirstTime, fa2(map_swap12(steps)), fa1(steps), fa2_swap12(steps)) :
    {key_le(fa2(steps), p2, _, p1) == True{} : Bool}
  key_le_of_false(fa1(steps), p1, fa2(steps), p2, hf)

# After `cswap12` on a trace whose `(0, 1)` is already ordered, BOTH `(0, 2)` and `(1, 2)` hold!
def cswap12_both_le_max_branch(+b: Bool, +p0: ParId, +p1: ParId, +p2: ParId, +steps: List<&2, Step3>,
    h01: {key_le(fa0(steps), p0, fa1(steps), p1) == True{} : Bool},
    +hb: {key_le(fa1(steps), p1, fa2(steps), p2) == b : Bool}) ->
    Logic.And(
      {trace3_key02(cswap12_branch(b, Trace3{TriplePar{p0, p1, p2}, steps})) == True{} : Bool},
      {trace3_key12(cswap12_branch(b, Trace3{TriplePar{p0, p1, p2}, steps})) == True{} : Bool}):
  match b:
    case True{}:
      (key_le_trans(fa0(steps), p0, fa1(steps), p1, fa2(steps), p2, h01, hb), hb)
    case False{}:
      (swap12_key02(p0, p1, steps, h01), swap12_key12(p1, p2, steps, hb))

def cswap12_both_le_max(+tr: Trace3, h01: {trace3_key01(tr) == True{} : Bool}) ->
    Logic.And({trace3_key02(cswap12_trace(tr)) == True{} : Bool},
              {trace3_key12(cswap12_trace(tr)) == True{} : Bool}):
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap12_both_le_max_branch(key_le(fa1(steps), p1, fa2(steps), p2), p0, p1, p2, steps, h01, {==})

# Final `cswap01` preserves `(1, 2)` when BOTH `(0, 2)` and `(1, 2)` hold before the swap!
def cswap01_preserves_12_branch(+b: Bool, +p0: ParId, +p1: ParId, +p2: ParId, +steps: List<&2, Step3>,
    h02: {key_le(fa0(steps), p0, fa2(steps), p2) == True{} : Bool},
    h12: {key_le(fa1(steps), p1, fa2(steps), p2) == True{} : Bool}) ->
    {trace3_key12(cswap01_branch(b, Trace3{TriplePar{p0, p1, p2}, steps})) == True{} : Bool}:
  match b:
    case True{}: h12
    case False{}:
      %Equal.sym(FirstTime, fa1(map_swap01(steps)), fa0(steps), fa1_swap01(steps)) :
        {key_le(_, p0, fa2(map_swap01(steps)), p2) == True{} : Bool}
      %Equal.sym(FirstTime, fa2(map_swap01(steps)), fa2(steps), fa2_swap01(steps)) :
        {key_le(fa0(steps), p0, _, p2) == True{} : Bool}
      h02

def cswap01_preserves_12(+tr: Trace3,
    h02: {trace3_key02(tr) == True{} : Bool},
    h12: {trace3_key12(tr) == True{} : Bool}) ->
    {trace3_key12(cswap01_trace(tr)) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      cswap01_preserves_12_branch(key_le(fa0(steps), p0, fa1(steps), p1), p0, p1, p2, steps, h02, h12)

def sort3_ordered12_aux(+tr2: Trace3,
    both: Logic.And({trace3_key02(tr2) == True{} : Bool}, {trace3_key12(tr2) == True{} : Bool})) ->
    {trace3_key12(cswap01_trace(tr2)) == True{} : Bool}:
  match both:
    case (h02, h12): cswap01_preserves_12(tr2, h02, h12)

def key_le_proj01(+p0: ParId, +p1: ParId, +steps: List<&2, Step3>,
    h01: {key_le(fa0(steps), p0, fa1(steps), p1) == True{} : Bool}) ->
    {key_le(first_appear_prev(proj01(steps)), p0, first_appear_curr(proj01(steps)), p1) == True{} : Bool}:
  %Equal.sym(FirstTime, first_appear_prev(proj01(steps)), fa0(steps), fa_prev_proj01(steps)) :
    {key_le(_, p0, first_appear_curr(proj01(steps)), p1) == True{} : Bool}
  %Equal.sym(FirstTime, first_appear_curr(proj01(steps)), fa1(steps), fa_curr_proj01(steps)) :
    {key_le(fa0(steps), p0, _, p1) == True{} : Bool}
  h01

def key_le_proj12(+p1: ParId, +p2: ParId, +steps: List<&2, Step3>,
    h12: {key_le(fa1(steps), p1, fa2(steps), p2) == True{} : Bool}) ->
    {key_le(first_appear_prev(proj12(steps)), p1, first_appear_curr(proj12(steps)), p2) == True{} : Bool}:
  %Equal.sym(FirstTime, first_appear_prev(proj12(steps)), fa1(steps), fa_prev_proj12(steps)) :
    {key_le(_, p1, first_appear_curr(proj12(steps)), p2) == True{} : Bool}
  %Equal.sym(FirstTime, first_appear_curr(proj12(steps)), fa2(steps), fa_curr_proj12(steps)) :
    {key_le(fa1(steps), p1, _, p2) == True{} : Bool}
  h12

def trace3_ordered_of_keys(+tr: Trace3,
    +hc1: {card1_trace3(tr) == True{} : Bool},
    h01: {trace3_key01(tr) == True{} : Bool},
    h12: {trace3_key12(tr) == True{} : Bool}) ->
    {multi_parent_ordered3(tr) == True{} : Bool}:
  match tr:
    case Trace3{TriplePar{p0, p1, p2}, steps}:
      Logic.and_join(
        releases_mp(proj01(steps), par_lt(p0, p1)),
        releases_mp(proj12(steps), par_lt(p1, p2)),
        card1_pair_key_le_implies_releases(p0, p1, proj01(steps),
          card1_steps_to_proj01(p0, p1, p2, steps, hc1),
          key_le_proj01(p0, p1, steps, h01)),
        card1_pair_key_le_implies_releases(p1, p2, proj12(steps),
          card1_steps_to_proj12(p0, p1, p2, steps, hc1),
          key_le_proj12(p1, p2, steps, h12)))

# Universal canonical representative theorem over ALL 3-sibling finite traces:
# for ANY `tr : Trace3` satisfying `card.high <= 1` (`card1_trace3(tr) == True{}`),
# `sort3_trace(tr)` satisfies `multi_parent_ordered3` (`releases_mp` on both adjacent pairs)!
# [proof->req~behavioral-identities~1]
# [proof->req~behavioral-k-induction~1]
def sort3_satisfies_releases(+tr: Trace3,
    hc1: {card1_trace3(tr) == True{} : Bool}) ->
    {multi_parent_ordered3(sort3_trace(tr)) == True{} : Bool}:
  trace3_ordered_of_keys(
    sort3_trace(tr),
    Equal.trans(Bool, card1_trace3(sort3_trace(tr)), card1_trace3(tr), True{},
      sort3_preserves_card1(tr), hc1),
    cswap01_ordered01(cswap12_trace(cswap01_trace(tr))),
    sort3_ordered12_aux(
      cswap12_trace(cswap01_trace(tr)),
      cswap12_both_le_max(cswap01_trace(tr), cswap01_ordered01(tr))))

# ---------------------------------------------------------------------------
# 4. Soundness boundaries (non-equivariant, cyclic mutual refs, card.high = 2)
# ---------------------------------------------------------------------------

# Non-equivariant constraint: at t = 0, slot 1 (`curr`) is alive while slot 0 (`prev`) is absent.
# [impl->req~behavioral-identities~1]
def slot1_only_at_0(+tr: List<&2, PairBool>) -> Bool:
  match tr:
    case Nil{}: False{}
    case PairBool{p, c} <> _: Bool.and(c, Bool.not(p))

# Boundary 1 universal law: NO trace satisfying `releases_1p` can satisfy `slot1_only_at_0`.
# [proof->req~behavioral-identities~1]
def releases_1p_blocks_slot1_only_at_0(+tr: List<&2, PairBool>,
    hrel: {releases_1p(tr) == True{} : Bool}) ->
    {slot1_only_at_0(tr) == False{} : Bool}:
  match tr:
    case Nil{}: {==}
    case PairBool{False{}, False{}} <> _: {==}
    case PairBool{False{}, True{}} <> _:
      Logic.false_eq_true_absurd(hrel, {True{} == False{} : Bool})
    case PairBool{True{}, False{}} <> _: {==}
    case PairBool{True{}, True{}} <> _: {==}

# Boundary 2: 2x2 symmetric mutual-reference model (`r : A -> B`, `s : B -> A`,
# represented by `(r0, r1)` and `(s0, s1)` in `Bool`, where `False = 0`, `True = 1`).
def apply2(+f0: Bool, +f1: Bool, +x: Bool) -> Bool:
  match x:
    case False{}: f0
    case True{}: f1

def is_bij2(+f0: Bool, +f1: Bool) -> Bool:
  Bool.not(Logic.bool_eq(f0, f1))

def no_fixed_point2(+r0: Bool, +r1: Bool, +s0: Bool, +s1: Bool) -> Bool:
  Bool.and(
    Bool.not(Logic.bool_eq(apply2(s0, s1, r0), False{})),
    Bool.not(Logic.bool_eq(apply2(s0, s1, r1), True{})))

def break_id2(+f0: Bool, +f1: Bool) -> Bool:
  Bool.and(Logic.bool_eq(f0, False{}), Logic.bool_eq(f1, True{}))

def cyc_model_sat(+r0: Bool, +r1: Bool, +s0: Bool, +s1: Bool) -> Bool:
  Bool.and(is_bij2(r0, r1), Bool.and(is_bij2(s0, s1), no_fixed_point2(r0, r1, s0, s1)))

# Boundary 2 universal law: breaking BOTH `r : A -> B` and `s : B -> A` simultaneously
# is unsatisfiable across all 16 function pairs `(r0, r1, s0, s1)`.
# [proof->req~behavioral-identities~1]
def cyclic_double_break_unsat(+r0: Bool, +r1: Bool, +s0: Bool, +s1: Bool) ->
    {Bool.and(cyc_model_sat(r0, r1, s0, s1),
      Bool.and(break_id2(r0, r1), break_id2(s0, s1))) == False{} : Bool}:
  match r0 r1 s0 s1:
    case False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}
