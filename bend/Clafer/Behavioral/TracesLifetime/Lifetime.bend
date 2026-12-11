import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib

# Parent-bounded future temporal operators over finite-lasso signals
# (Clafer/Behavioral/Lifetime.lean; behavioral paper §5 Definition 4 and §6.1,
# amended by erratum T2).
#
# All signals are pure Data vectors (`Sig(last) = FinLib.Vec(Bool, 1n+last)`).
# Future operators use structural recursion over bounded fuel (`fuel = last`
# covers `1n+last` consecutive states, guaranteed to visit every reachable
# lasso slot from `slot_at(last, loop, t)`).

# ---------------------------------------------------------------------------
# Boolean algebra helpers (pure Data, reused by Lifetime and Past proofs)
# ---------------------------------------------------------------------------

def bool_not_not(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_or_false_r(+b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_or_true_r(+b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_and_true_r(+b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_and_false_r(+b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_or_comm(+a: Bool, +b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_or_assoc(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bool_not_or(+a: Bool, +b: Bool) ->
    {Bool.not(Bool.or(a, b)) == Bool.and(Bool.not(a), Bool.not(b)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bool_not_and(+a: Bool, +b: Bool) ->
    {Bool.not(Bool.and(a, b)) == Bool.or(Bool.not(a), Bool.not(b)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def imp_eq_or_not(+a: Bool, +b: Bool) ->
    {Logic.imp_bool(a, b) == Bool.or(Bool.not(a), b) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def imp_eq_not_and_not(+a: Bool, +b: Bool) ->
    {Logic.imp_bool(a, b) == Bool.not(Bool.and(a, Bool.not(b))) : Bool}:
  match a:
    case False{}: {==}
    case True{}: Equal.sym(Bool, Bool.not(Bool.not(b)), b, bool_not_not(b))

def imp_eq_or_not_and(+p: Bool, +x: Bool) ->
    {Logic.imp_bool(p, x) == Bool.or(Bool.not(p), Bool.and(p, x)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def bool_and_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.and(a1, b1), Bool.and(a2, b1), Bool.and(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.and(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Bool.and(a2, y), b1, b2, eb))

def bool_or_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Bool.or(a1, b1) == Bool.or(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.or(a1, b1), Bool.or(a2, b1), Bool.or(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.or(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Bool.or(a2, y), b1, b2, eb))

def bool_imp_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Logic.imp_bool(a1, b1) == Logic.imp_bool(a2, b2) : Bool}:
  Equal.trans(Bool, Logic.imp_bool(a1, b1), Logic.imp_bool(a2, b1), Logic.imp_bool(a2, b2),
    Equal.cong(Bool, Bool, x => Logic.imp_bool(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Logic.imp_bool(a2, y), b1, b2, eb))

# ---------------------------------------------------------------------------
# Finite-lasso clock positions and Data-first signals
# ---------------------------------------------------------------------------

# [impl->req~behavioral-traces~1]
# [impl->req~behavioral-formula-denotation~1]
def Sig(last: Nat) -> Data:
  FinLib.Vec(Bool, 1n+last)

def inc_zero(+p: Nat) -> Maybe<&2, FinLib.At(1n+p)>:
  match p:
    case 0n: None{}
    case 1n+q: Some{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def lift_inc_at(-p: Nat, m: Maybe<&2, FinLib.At(p)>) -> Maybe<&2, FinLib.At(1n+p)>:
  match m:
    case None{}: None{}
    case Some{k}: Some{FinLib.NextIndex{k}}

def inc_at(+n: Nat, +i: FinLib.At(n)) -> Maybe<&2, FinLib.At(n)>:
  match n:
    case 0n: Empty.absurd(Maybe<&2, FinLib.At(0n)>, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: inc_zero(p)
        case FinLib.NextIndex{j}: lift_inc_at(p, inc_at(p, j))

def slot_step_of(-last: Nat, loop: FinLib.At(1n+last),
    m: Maybe<&2, FinLib.At(1n+last)>) -> FinLib.At(1n+last):
  match m:
    case None{}: loop
    case Some{j}: j

# [impl->req~behavioral-traces~1]
def slot_step(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(1n+last)) ->
    FinLib.At(1n+last):
  slot_step_of(last, loop, inc_at(1n+last, i))

# [impl->req~behavioral-traces~1]
def slot_at(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) -> FinLib.At(1n+last):
  match t:
    case 0n: FinLib.ZeroIndex{}
    case 1n+p: slot_step(last, loop, slot_at(last, loop, p))

# Predecessor-bearing lasso clock matching Clafer/Behavioral/Lasso.lean::Lasso.Clock.
# [impl->req~behavioral-traces~1]
def Clock(last: Nat) -> Data:
  Logic.And(FinLib.At(1n+last), Maybe<&2, FinLib.At(1n+last)>)

def clock_slot(-last: Nat, c: Clock(last)) -> FinLib.At(1n+last):
  match c:
    case (pos, _): pos

def clock_prev(-last: Nat, c: Clock(last)) -> Maybe<&2, FinLib.At(1n+last)>:
  match c:
    case (_, prev): prev

def clock_step(+last: Nat, +loop: FinLib.At(1n+last), +c: Clock(last)) -> Clock(last):
  match c:
    case (pos, _): (slot_step(last, loop, pos), Some{pos})

def clock_at(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) -> Clock(last):
  match t:
    case 0n: (FinLib.ZeroIndex{}, None{})
    case 1n+p: clock_step(last, loop, clock_at(last, loop, p))

def clock_step_slot(+last: Nat, +loop: FinLib.At(1n+last), +c: Clock(last)) ->
    {clock_slot(last, clock_step(last, loop, c)) ==
     slot_step(last, loop, clock_slot(last, c)) : FinLib.At(1n+last)}:
  match c:
    case (pos, _): {==}

# [proof->req~behavioral-traces~1]
def clock_at_slot(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) ->
    {clock_slot(last, clock_at(last, loop, t)) == slot_at(last, loop, t) : FinLib.At(1n+last)}:
  match t:
    case 0n: {==}
    case 1n+p:
      Equal.trans(FinLib.At(1n+last),
        clock_slot(last, clock_step(last, loop, clock_at(last, loop, p))),
        slot_step(last, loop, clock_slot(last, clock_at(last, loop, p))),
        slot_step(last, loop, slot_at(last, loop, p)),
        clock_step_slot(last, loop, clock_at(last, loop, p)),
        Equal.cong(FinLib.At(1n+last), FinLib.At(1n+last),
          x => slot_step(last, loop, x),
          clock_slot(last, clock_at(last, loop, p)),
          slot_at(last, loop, p),
          clock_at_slot(last, loop, p)))

# [impl->req~behavioral-formula-denotation~1]
def sig_at(+last: Nat, +loop: FinLib.At(1n+last), +s: Sig(last), +t: Nat) -> Bool:
  FinLib.get(Bool, 1n+last, s, slot_at(last, loop, t))

# ---------------------------------------------------------------------------
# Pointwise vector combinators on Sig(last) and evaluation laws
# ---------------------------------------------------------------------------

def vec_const(+n: Nat, +b: Bool) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{b, vec_const(p, b)}

def vec_not(+n: Nat, +a: FinLib.Vec(Bool, n)) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a:
        case FinLib.Cell{hd, tl}: FinLib.Cell{Bool.not(hd), vec_not(p, tl)}

def vec_and(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.and(ha, hb), vec_and(p, ta, tb)}

def vec_or(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Bool.or(ha, hb), vec_or(p, ta, tb)}

def vec_imp(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) ->
    FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{Logic.imp_bool(ha, hb), vec_imp(p, ta, tb)}

def get_vec_const(+n: Nat, +b: Bool, +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_const(n, b), i) == b : Bool}:
  match n:
    case 0n:
      Empty.absurd({FinLib.get(Bool, 0n, vec_const(0n, b), i) == b : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_const(p, b, j)

def get_vec_not(+n: Nat, +a: FinLib.Vec(Bool, n), +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_not(n, a), i) == Bool.not(FinLib.get(Bool, n, a, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_not(0n, a), i) == Bool.not(FinLib.get(Bool, 0n, a, i)) : Bool},
        i)
    case 1n+p:
      match a:
        case FinLib.Cell{hd, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_not(p, tl, j)

def get_vec_and(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_and(n, a, b), i) ==
     Bool.and(FinLib.get(Bool, n, a, i), FinLib.get(Bool, n, b, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_and(0n, a, b), i) ==
         Bool.and(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool},
        i)
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_and(p, ta, tb, j)

def get_vec_or(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_or(n, a, b), i) ==
     Bool.or(FinLib.get(Bool, n, a, i), FinLib.get(Bool, n, b, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_or(0n, a, b), i) ==
         Bool.or(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool},
        i)
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_or(p, ta, tb, j)

def get_vec_imp(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n),
    +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_imp(n, a, b), i) ==
     Logic.imp_bool(FinLib.get(Bool, n, a, i), FinLib.get(Bool, n, b, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_imp(0n, a, b), i) ==
         Logic.imp_bool(FinLib.get(Bool, 0n, a, i), FinLib.get(Bool, 0n, b, i)) : Bool},
        i)
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_imp(p, ta, tb, j)

# [impl->req~behavioral-formula-denotation~1]
def sig_const(+last: Nat, +b: Bool) -> Sig(last):
  vec_const(1n+last, b)

def sig_not(+last: Nat, +a: Sig(last)) -> Sig(last):
  vec_not(1n+last, a)

def sig_and(+last: Nat, +a: Sig(last), +b: Sig(last)) -> Sig(last):
  vec_and(1n+last, a, b)

def sig_or(+last: Nat, +a: Sig(last), +b: Sig(last)) -> Sig(last):
  vec_or(1n+last, a, b)

def sig_imp(+last: Nat, +a: Sig(last), +b: Sig(last)) -> Sig(last):
  vec_imp(1n+last, a, b)

# [proof->req~behavioral-formula-denotation~1]
def sig_at_const(+last: Nat, +loop: FinLib.At(1n+last), +b: Bool, +t: Nat) ->
    {sig_at(last, loop, sig_const(last, b), t) == b : Bool}:
  get_vec_const(1n+last, b, slot_at(last, loop, t))

def sig_at_not(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, sig_not(last, a), t) == Bool.not(sig_at(last, loop, a, t)) : Bool}:
  get_vec_not(1n+last, a, slot_at(last, loop, t))

def sig_at_and(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, sig_and(last, a, b), t) ==
     Bool.and(sig_at(last, loop, a, t), sig_at(last, loop, b, t)) : Bool}:
  get_vec_and(1n+last, a, b, slot_at(last, loop, t))

def sig_at_or(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, sig_or(last, a, b), t) ==
     Bool.or(sig_at(last, loop, a, t), sig_at(last, loop, b, t)) : Bool}:
  get_vec_or(1n+last, a, b, slot_at(last, loop, t))

def sig_at_imp(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, sig_imp(last, a, b), t) ==
     Logic.imp_bool(sig_at(last, loop, a, t), sig_at(last, loop, b, t)) : Bool}:
  get_vec_imp(1n+last, a, b, slot_at(last, loop, t))

# ---------------------------------------------------------------------------
# Ordinary future temporal operators (Clafer/Behavioral/Lifetime.lean::Temporal)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-formula-denotation~1]
def next_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) -> Bool:
  sig_at(last, loop, a, 1n+t)

def eventually_within(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: sig_at(last, loop, a, t)
    case 1n+f: Bool.or(sig_at(last, loop, a, t), eventually_within(last, loop, a, f, 1n+t))

def always_within(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: sig_at(last, loop, a, t)
    case 1n+f: Bool.and(sig_at(last, loop, a, t), always_within(last, loop, a, f, 1n+t))

def until_within(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: sig_at(last, loop, b, t)
    case 1n+f:
      Bool.or(sig_at(last, loop, b, t),
        Bool.and(sig_at(last, loop, a, t), until_within(last, loop, a, b, f, 1n+t)))

def weak_until_within(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: Bool.or(sig_at(last, loop, b, t), sig_at(last, loop, a, t))
    case 1n+f:
      Bool.or(sig_at(last, loop, b, t),
        Bool.and(sig_at(last, loop, a, t), weak_until_within(last, loop, a, b, f, 1n+t)))

def eventually_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) -> Bool:
  eventually_within(last, loop, a, last, t)

def always_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) -> Bool:
  always_within(last, loop, a, last, t)

def until_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last), +t: Nat) -> Bool:
  until_within(last, loop, a, b, last, t)

def weak_until_at(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last), +t: Nat) -> Bool:
  weak_until_within(last, loop, a, b, last, t)

# ---------------------------------------------------------------------------
# Parent-bounded lifetime future operators (Clafer/Behavioral/Lifetime.lean::Lifetime)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-formula-denotation~1]
# Inclusive uninterrupted parent presence on [t, t + d].
def through_within(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last),
    +d: Nat, +t: Nat) -> Bool:
  match d:
    case 0n: sig_at(last, loop, P, t)
    case 1n+dp: Bool.and(sig_at(last, loop, P, t), through_within(last, loop, P, dp, 1n+t))

def life_next(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last), +t: Nat) -> Bool:
  Logic.imp_bool(sig_at(last, loop, P, 1n+t), sig_at(last, loop, a, 1n+t))

def life_eventually_within(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t))
    case 1n+f:
      Bool.or(Bool.not(sig_at(last, loop, P, t)),
        Bool.or(sig_at(last, loop, a, t),
          life_eventually_within(last, loop, P, a, f, 1n+t)))

def life_always_within(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last),
    +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: Logic.imp_bool(sig_at(last, loop, P, t), sig_at(last, loop, a, t))
    case 1n+f:
      Logic.imp_bool(sig_at(last, loop, P, t),
        Bool.and(sig_at(last, loop, a, t),
          life_always_within(last, loop, P, a, f, 1n+t)))

def life_until_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n: Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t))
    case 1n+f:
      Bool.or(Bool.not(sig_at(last, loop, P, t)),
        Bool.or(sig_at(last, loop, b, t),
          Bool.and(sig_at(last, loop, a, t),
            life_until_within(last, loop, P, a, b, f, 1n+t))))

def life_weak_until_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) -> Bool:
  match fuel:
    case 0n:
      Logic.imp_bool(sig_at(last, loop, P, t),
        Bool.or(sig_at(last, loop, b, t), sig_at(last, loop, a, t)))
    case 1n+f:
      Logic.imp_bool(sig_at(last, loop, P, t),
        Bool.or(sig_at(last, loop, b, t),
          Bool.and(sig_at(last, loop, a, t),
            life_weak_until_within(last, loop, P, a, b, f, 1n+t))))

def life_eventually(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last), +t: Nat) -> Bool:
  life_eventually_within(last, loop, P, a, last, t)

def life_always(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last), +t: Nat) -> Bool:
  life_always_within(last, loop, P, a, last, t)

def life_until(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) -> Bool:
  life_until_within(last, loop, P, a, b, last, t)

def life_weak_until(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) -> Bool:
  life_weak_until_within(last, loop, P, a, b, last, t)

# Bounded prefix check matching the RHS of Lifetime.always_before_end:
# `a` holds throughout the uninterrupted parent interval strictly before `t + d`.
def life_always_before(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +t: Nat) -> Bool:
  match d:
    case 0n: True{}
    case 1n+dp:
      Logic.imp_bool(sig_at(last, loop, P, t),
        Bool.and(sig_at(last, loop, a, t),
          life_always_before(last, loop, P, a, dp, 1n+t)))

# Unconditional check that `a` holds for all `k < d` starting at `t`.
def all_before(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +d: Nat, +t: Nat) -> Bool:
  match d:
    case 0n: True{}
    case 1n+dp: Bool.and(sig_at(last, loop, a, t), all_before(last, loop, a, dp, 1n+t))

# Contrast operator (does NOT stop at a parent gap; used by Candidate.bend mutation gate).
def global_imp_always_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat) -> Bool:
  always_within(last, loop, sig_imp(last, P, a), fuel, t)

def global_imp_always(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) -> Bool:
  global_imp_always_within(last, loop, P, a, last, t)

# ---------------------------------------------------------------------------
# Tabulated future signal evaluators (returning Sig(last) for V2-07 reuse)
# ---------------------------------------------------------------------------

def next_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp: FinLib.Cell{next_at(last, loop, a, t), next_sig_from(last, loop, a, mp, 1n+t)}

def eventually_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{eventually_at(last, loop, a, t), eventually_sig_from(last, loop, a, mp, 1n+t)}

def always_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp: FinLib.Cell{always_at(last, loop, a, t), always_sig_from(last, loop, a, mp, 1n+t)}

def until_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{until_at(last, loop, a, b, t), until_sig_from(last, loop, a, b, mp, 1n+t)}

def weak_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{weak_until_at(last, loop, a, b, t),
        weak_until_sig_from(last, loop, a, b, mp, 1n+t)}

def life_next_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{life_next(last, loop, P, a, t), life_next_sig_from(last, loop, P, a, mp, 1n+t)}

def life_eventually_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{life_eventually(last, loop, P, a, t),
        life_eventually_sig_from(last, loop, P, a, mp, 1n+t)}

def life_always_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last),
    +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{life_always(last, loop, P, a, t),
        life_always_sig_from(last, loop, P, a, mp, 1n+t)}

def life_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{life_until(last, loop, P, a, b, t),
        life_until_sig_from(last, loop, P, a, b, mp, 1n+t)}

def life_weak_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      FinLib.Cell{life_weak_until(last, loop, P, a, b, t),
        life_weak_until_sig_from(last, loop, P, a, b, mp, 1n+t)}

# [impl->req~behavioral-formula-denotation~1]
def next_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last)) -> Sig(last):
  next_sig_from(last, loop, a, 1n+last, 0n)

def eventually_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last)) -> Sig(last):
  eventually_sig_from(last, loop, a, 1n+last, 0n)

def always_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last)) -> Sig(last):
  always_sig_from(last, loop, a, 1n+last, 0n)

def until_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last)) -> Sig(last):
  until_sig_from(last, loop, a, b, 1n+last, 0n)

def weak_until_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +b: Sig(last)) -> Sig(last):
  weak_until_sig_from(last, loop, a, b, 1n+last, 0n)

def life_next_sig(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last)) -> Sig(last):
  life_next_sig_from(last, loop, P, a, 1n+last, 0n)

def life_eventually_sig(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last)) -> Sig(last):
  life_eventually_sig_from(last, loop, P, a, 1n+last, 0n)

def life_always_sig(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last)) -> Sig(last):
  life_always_sig_from(last, loop, P, a, 1n+last, 0n)

def life_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last)) -> Sig(last):
  life_until_sig_from(last, loop, P, a, b, 1n+last, 0n)

def life_weak_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last)) -> Sig(last):
  life_weak_until_sig_from(last, loop, P, a, b, 1n+last, 0n)

# ---------------------------------------------------------------------------
# Lowering theorems (matching Clafer/Behavioral/Lifetime.lean)
# ---------------------------------------------------------------------------

def sig_at_or_not(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +x: Sig(last), +t: Nat) ->
    {sig_at(last, loop, sig_or(last, sig_not(last, P), x), t) ==
     Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, x, t)) : Bool}:
  Equal.trans(Bool,
    sig_at(last, loop, sig_or(last, sig_not(last, P), x), t),
    Bool.or(sig_at(last, loop, sig_not(last, P), t), sig_at(last, loop, x, t)),
    Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, x, t)),
    sig_at_or(last, loop, sig_not(last, P), x, t),
    Equal.cong(Bool, Bool, u => Bool.or(u, sig_at(last, loop, x, t)),
      sig_at(last, loop, sig_not(last, P), t),
      Bool.not(sig_at(last, loop, P, t)),
      sig_at_not(last, loop, P, t)))

# [proof->req~behavioral-formula-denotation~1]
def next_lower(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {life_next(last, loop, P, a, t) ==
     next_at(last, loop, sig_or(last, sig_not(last, P), a), t) : Bool}:
  Equal.trans(Bool,
    Logic.imp_bool(sig_at(last, loop, P, 1n+t), sig_at(last, loop, a, 1n+t)),
    Bool.or(Bool.not(sig_at(last, loop, P, 1n+t)), sig_at(last, loop, a, 1n+t)),
    sig_at(last, loop, sig_or(last, sig_not(last, P), a), 1n+t),
    imp_eq_or_not(sig_at(last, loop, P, 1n+t), sig_at(last, loop, a, 1n+t)),
    Equal.sym(Bool,
      sig_at(last, loop, sig_or(last, sig_not(last, P), a), 1n+t),
      Bool.or(Bool.not(sig_at(last, loop, P, 1n+t)), sig_at(last, loop, a, 1n+t)),
      sig_at_or_not(last, loop, P, a, 1n+t)))

# [proof->req~behavioral-formula-denotation~1]
def eventually_lower_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_eventually_within(last, loop, P, a, fuel, t) ==
     eventually_within(last, loop, sig_or(last, sig_not(last, P), a), fuel, t) : Bool}:
  match fuel:
    case 0n:
      Equal.sym(Bool,
        sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
        Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
        sig_at_or_not(last, loop, P, a, t))
    case 1n+f:
      Equal.trans(Bool,
        Bool.or(Bool.not(sig_at(last, loop, P, t)),
          Bool.or(sig_at(last, loop, a, t), life_eventually_within(last, loop, P, a, f, 1n+t))),
        Bool.or(Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
          life_eventually_within(last, loop, P, a, f, 1n+t)),
        Bool.or(sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
          eventually_within(last, loop, sig_or(last, sig_not(last, P), a), f, 1n+t)),
        bool_or_assoc(Bool.not(sig_at(last, loop, P, t)),
          sig_at(last, loop, a, t),
          life_eventually_within(last, loop, P, a, f, 1n+t)),
        bool_or_congr(
          Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
          sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
          life_eventually_within(last, loop, P, a, f, 1n+t),
          eventually_within(last, loop, sig_or(last, sig_not(last, P), a), f, 1n+t),
          Equal.sym(Bool,
            sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
            Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
            sig_at_or_not(last, loop, P, a, t)),
          eventually_lower_within(last, loop, P, a, f, 1n+t)))

# [proof->req~behavioral-formula-denotation~1]
def eventually_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {life_eventually(last, loop, P, a, t) ==
     eventually_at(last, loop, sig_or(last, sig_not(last, P), a), t) : Bool}:
  eventually_lower_within(last, loop, P, a, last, t)

def eventually_until_step(+p: Bool, +a: Bool, +r: Bool) ->
    {Bool.or(Bool.not(p), Bool.or(a, r)) ==
     Bool.or(Bool.or(Bool.not(p), a), Bool.and(p, r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# Alternative lowering to strong until: F_P(a) == P U (!P || a).
def eventually_lower_until_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_eventually_within(last, loop, P, a, fuel, t) ==
     until_within(last, loop, P, sig_or(last, sig_not(last, P), a), fuel, t) : Bool}:
  match fuel:
    case 0n:
      Equal.sym(Bool,
        sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
        Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
        sig_at_or_not(last, loop, P, a, t))
    case 1n+f:
      Equal.trans(Bool,
        Bool.or(Bool.not(sig_at(last, loop, P, t)),
          Bool.or(sig_at(last, loop, a, t), life_eventually_within(last, loop, P, a, f, 1n+t))),
        Bool.or(Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
          Bool.and(sig_at(last, loop, P, t), life_eventually_within(last, loop, P, a, f, 1n+t))),
        Bool.or(sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
          Bool.and(sig_at(last, loop, P, t),
            until_within(last, loop, P, sig_or(last, sig_not(last, P), a), f, 1n+t))),
        eventually_until_step(sig_at(last, loop, P, t), sig_at(last, loop, a, t),
          life_eventually_within(last, loop, P, a, f, 1n+t)),
        bool_or_congr(
          Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
          sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
          Bool.and(sig_at(last, loop, P, t), life_eventually_within(last, loop, P, a, f, 1n+t)),
          Bool.and(sig_at(last, loop, P, t),
            until_within(last, loop, P, sig_or(last, sig_not(last, P), a), f, 1n+t)),
          Equal.sym(Bool,
            sig_at(last, loop, sig_or(last, sig_not(last, P), a), t),
            Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, a, t)),
            sig_at_or_not(last, loop, P, a, t)),
          Equal.cong(Bool, Bool, u => Bool.and(sig_at(last, loop, P, t), u),
            life_eventually_within(last, loop, P, a, f, 1n+t),
            until_within(last, loop, P, sig_or(last, sig_not(last, P), a), f, 1n+t),
            eventually_lower_until_within(last, loop, P, a, f, 1n+t))))

def eventually_lower_until(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {life_eventually(last, loop, P, a, t) ==
     until_at(last, loop, P, sig_or(last, sig_not(last, P), a), t) : Bool}:
  eventually_lower_until_within(last, loop, P, a, last, t)

def always_lower_step(+p: Bool, +a: Bool, +r: Bool) ->
    {Logic.imp_bool(p, Bool.and(a, r)) ==
     Bool.or(Bool.not(p), Bool.and(Bool.and(p, a), r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-formula-denotation~1]
def always_lower_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_always_within(last, loop, P, a, fuel, t) ==
     weak_until_within(last, loop, sig_and(last, P, a), sig_not(last, P), fuel, t) : Bool}:
  match fuel:
    case 0n:
      Equal.trans(Bool,
        Logic.imp_bool(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
        Bool.or(Bool.not(sig_at(last, loop, P, t)),
          Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t))),
        Bool.or(sig_at(last, loop, sig_not(last, P), t),
          sig_at(last, loop, sig_and(last, P, a), t)),
        imp_eq_or_not_and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
        bool_or_congr(
          Bool.not(sig_at(last, loop, P, t)),
          sig_at(last, loop, sig_not(last, P), t),
          Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
          sig_at(last, loop, sig_and(last, P, a), t),
          Equal.sym(Bool, sig_at(last, loop, sig_not(last, P), t),
            Bool.not(sig_at(last, loop, P, t)), sig_at_not(last, loop, P, t)),
          Equal.sym(Bool, sig_at(last, loop, sig_and(last, P, a), t),
            Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            sig_at_and(last, loop, P, a, t))))
    case 1n+f:
      Equal.trans(Bool,
        Logic.imp_bool(sig_at(last, loop, P, t),
          Bool.and(sig_at(last, loop, a, t), life_always_within(last, loop, P, a, f, 1n+t))),
        Bool.or(Bool.not(sig_at(last, loop, P, t)),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_always_within(last, loop, P, a, f, 1n+t))),
        Bool.or(sig_at(last, loop, sig_not(last, P), t),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            weak_until_within(last, loop, sig_and(last, P, a), sig_not(last, P), f, 1n+t))),
        always_lower_step(sig_at(last, loop, P, t), sig_at(last, loop, a, t),
          life_always_within(last, loop, P, a, f, 1n+t)),
        bool_or_congr(
          Bool.not(sig_at(last, loop, P, t)),
          sig_at(last, loop, sig_not(last, P), t),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_always_within(last, loop, P, a, f, 1n+t)),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            weak_until_within(last, loop, sig_and(last, P, a), sig_not(last, P), f, 1n+t)),
          Equal.sym(Bool, sig_at(last, loop, sig_not(last, P), t),
            Bool.not(sig_at(last, loop, P, t)), sig_at_not(last, loop, P, t)),
          bool_and_congr(
            Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            sig_at(last, loop, sig_and(last, P, a), t),
            life_always_within(last, loop, P, a, f, 1n+t),
            weak_until_within(last, loop, sig_and(last, P, a), sig_not(last, P), f, 1n+t),
            Equal.sym(Bool, sig_at(last, loop, sig_and(last, P, a), t),
              Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
              sig_at_and(last, loop, P, a, t)),
            always_lower_within(last, loop, P, a, f, 1n+t))))

# [proof->req~behavioral-formula-denotation~1]
def always_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {life_always(last, loop, P, a, t) ==
     weak_until_at(last, loop, sig_and(last, P, a), sig_not(last, P), t) : Bool}:
  always_lower_within(last, loop, P, a, last, t)

def until_lower_step(+p: Bool, +a: Bool, +b: Bool, +r: Bool) ->
    {Bool.or(Bool.not(p), Bool.or(b, Bool.and(a, r))) ==
     Bool.or(Bool.or(Bool.not(p), b), Bool.and(Bool.and(p, a), r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-formula-denotation~1]
def until_lower_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_until_within(last, loop, P, a, b, fuel, t) ==
     until_within(last, loop, sig_and(last, P, a),
       sig_or(last, sig_not(last, P), b), fuel, t) : Bool}:
  match fuel:
    case 0n:
      Equal.sym(Bool,
        sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
        Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
        sig_at_or_not(last, loop, P, b, t))
    case 1n+f:
      Equal.trans(Bool,
        Bool.or(Bool.not(sig_at(last, loop, P, t)),
          Bool.or(sig_at(last, loop, b, t),
            Bool.and(sig_at(last, loop, a, t), life_until_within(last, loop, P, a, b, f, 1n+t)))),
        Bool.or(Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_until_within(last, loop, P, a, b, f, 1n+t))),
        Bool.or(sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t))),
        until_lower_step(sig_at(last, loop, P, t), sig_at(last, loop, a, t),
          sig_at(last, loop, b, t), life_until_within(last, loop, P, a, b, f, 1n+t)),
        bool_or_congr(
          Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_until_within(last, loop, P, a, b, f, 1n+t)),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t)),
          Equal.sym(Bool,
            sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
            Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
            sig_at_or_not(last, loop, P, b, t)),
          bool_and_congr(
            Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            sig_at(last, loop, sig_and(last, P, a), t),
            life_until_within(last, loop, P, a, b, f, 1n+t),
            until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t),
            Equal.sym(Bool, sig_at(last, loop, sig_and(last, P, a), t),
              Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
              sig_at_and(last, loop, P, a, t)),
            until_lower_within(last, loop, P, a, b, f, 1n+t))))

# [proof->req~behavioral-formula-denotation~1]
def until_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {life_until(last, loop, P, a, b, t) ==
     until_at(last, loop, sig_and(last, P, a),
       sig_or(last, sig_not(last, P), b), t) : Bool}:
  until_lower_within(last, loop, P, a, b, last, t)

def weak_until_base_step(+p: Bool, +a: Bool, +b: Bool) ->
    {Logic.imp_bool(p, Bool.or(b, a)) ==
     Bool.or(Bool.or(Bool.not(p), b), Bool.and(p, a)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def weak_until_rec_step(+p: Bool, +a: Bool, +b: Bool, +r: Bool) ->
    {Logic.imp_bool(p, Bool.or(b, Bool.and(a, r))) ==
     Bool.or(Bool.or(Bool.not(p), b), Bool.and(Bool.and(p, a), r)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-formula-denotation~1]
def weak_until_lower_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_weak_until_within(last, loop, P, a, b, fuel, t) ==
     weak_until_within(last, loop, sig_and(last, P, a),
       sig_or(last, sig_not(last, P), b), fuel, t) : Bool}:
  match fuel:
    case 0n:
      Equal.trans(Bool,
        Logic.imp_bool(sig_at(last, loop, P, t),
          Bool.or(sig_at(last, loop, b, t), sig_at(last, loop, a, t))),
        Bool.or(Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t))),
        Bool.or(sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          sig_at(last, loop, sig_and(last, P, a), t)),
        weak_until_base_step(sig_at(last, loop, P, t),
          sig_at(last, loop, a, t), sig_at(last, loop, b, t)),
        bool_or_congr(
          Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
          sig_at(last, loop, sig_and(last, P, a), t),
          Equal.sym(Bool,
            sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
            Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
            sig_at_or_not(last, loop, P, b, t)),
          Equal.sym(Bool, sig_at(last, loop, sig_and(last, P, a), t),
            Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            sig_at_and(last, loop, P, a, t))))
    case 1n+f:
      Equal.trans(Bool,
        Logic.imp_bool(sig_at(last, loop, P, t),
          Bool.or(sig_at(last, loop, b, t),
            Bool.and(sig_at(last, loop, a, t),
              life_weak_until_within(last, loop, P, a, b, f, 1n+t)))),
        Bool.or(Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_weak_until_within(last, loop, P, a, b, f, 1n+t))),
        Bool.or(sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            weak_until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t))),
        weak_until_rec_step(sig_at(last, loop, P, t), sig_at(last, loop, a, t),
          sig_at(last, loop, b, t), life_weak_until_within(last, loop, P, a, b, f, 1n+t)),
        bool_or_congr(
          Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
          sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
          Bool.and(Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            life_weak_until_within(last, loop, P, a, b, f, 1n+t)),
          Bool.and(sig_at(last, loop, sig_and(last, P, a), t),
            weak_until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t)),
          Equal.sym(Bool,
            sig_at(last, loop, sig_or(last, sig_not(last, P), b), t),
            Bool.or(Bool.not(sig_at(last, loop, P, t)), sig_at(last, loop, b, t)),
            sig_at_or_not(last, loop, P, b, t)),
          bool_and_congr(
            Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
            sig_at(last, loop, sig_and(last, P, a), t),
            life_weak_until_within(last, loop, P, a, b, f, 1n+t),
            weak_until_within(last, loop, sig_and(last, P, a),
              sig_or(last, sig_not(last, P), b), f, 1n+t),
            Equal.sym(Bool, sig_at(last, loop, sig_and(last, P, a), t),
              Bool.and(sig_at(last, loop, P, t), sig_at(last, loop, a, t)),
              sig_at_and(last, loop, P, a, t)),
            weak_until_lower_within(last, loop, P, a, b, f, 1n+t))))

def weak_until_lower(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {life_weak_until(last, loop, P, a, b, t) ==
     weak_until_at(last, loop, sig_and(last, P, a),
       sig_or(last, sig_not(last, P), b), t) : Bool}:
  weak_until_lower_within(last, loop, P, a, b, last, t)

def weak_until_or_base(+p: Bool, +a: Bool, +b: Bool) ->
    {Logic.imp_bool(p, Bool.or(b, a)) ==
     Bool.or(Logic.imp_bool(p, a), Bool.or(Bool.not(p), b)) : Bool}:
  match p a b:
    case False{} _ _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def weak_until_or_step(+p: Bool, +a: Bool, +b: Bool, +g: Bool, +u: Bool) ->
    {Logic.imp_bool(p, Bool.or(b, Bool.and(a, Bool.or(g, u)))) ==
     Bool.or(Logic.imp_bool(p, Bool.and(a, g)),
       Bool.or(Bool.not(p), Bool.or(b, Bool.and(a, u)))) : Bool}:
  match p a b g:
    case False{} _ _ _: {==}
    case True{} False{} False{} _: {==}
    case True{} False{} True{} _: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def life_weak_until_eq_or_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_weak_until_within(last, loop, P, a, b, fuel, t) ==
     Bool.or(life_always_within(last, loop, P, a, fuel, t),
       life_until_within(last, loop, P, a, b, fuel, t)) : Bool}:
  match fuel:
    case 0n:
      weak_until_or_base(sig_at(last, loop, P, t),
        sig_at(last, loop, a, t), sig_at(last, loop, b, t))
    case 1n+f:
      Equal.trans(Bool,
        Logic.imp_bool(sig_at(last, loop, P, t),
          Bool.or(sig_at(last, loop, b, t),
            Bool.and(sig_at(last, loop, a, t),
              life_weak_until_within(last, loop, P, a, b, f, 1n+t)))),
        Logic.imp_bool(sig_at(last, loop, P, t),
          Bool.or(sig_at(last, loop, b, t),
            Bool.and(sig_at(last, loop, a, t),
              Bool.or(life_always_within(last, loop, P, a, f, 1n+t),
                life_until_within(last, loop, P, a, b, f, 1n+t))))),
        Bool.or(
          Logic.imp_bool(sig_at(last, loop, P, t),
            Bool.and(sig_at(last, loop, a, t), life_always_within(last, loop, P, a, f, 1n+t))),
          Bool.or(Bool.not(sig_at(last, loop, P, t)),
            Bool.or(sig_at(last, loop, b, t),
              Bool.and(sig_at(last, loop, a, t),
                life_until_within(last, loop, P, a, b, f, 1n+t))))),
        Equal.cong(Bool, Bool,
          w => Logic.imp_bool(sig_at(last, loop, P, t),
                 Bool.or(sig_at(last, loop, b, t), Bool.and(sig_at(last, loop, a, t), w))),
          life_weak_until_within(last, loop, P, a, b, f, 1n+t),
          Bool.or(life_always_within(last, loop, P, a, f, 1n+t),
            life_until_within(last, loop, P, a, b, f, 1n+t)),
          life_weak_until_eq_or_within(last, loop, P, a, b, f, 1n+t)),
        weak_until_or_step(sig_at(last, loop, P, t), sig_at(last, loop, a, t),
          sig_at(last, loop, b, t),
          life_always_within(last, loop, P, a, f, 1n+t),
          life_until_within(last, loop, P, a, b, f, 1n+t)))

def life_weak_until_eq_or(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {life_weak_until(last, loop, P, a, b, t) ==
     Bool.or(life_always(last, loop, P, a, t), life_until(last, loop, P, a, b, t)) : Bool}:
  life_weak_until_eq_or_within(last, loop, P, a, b, last, t)

# ---------------------------------------------------------------------------
# Parent-gap cancellation and before-end laws
# ---------------------------------------------------------------------------

def sig_at_add_zero(+last: Nat, +loop: FinLib.At(1n+last), +s: Sig(last), +t: Nat) ->
    {sig_at(last, loop, s, Nat.add(t, 0n)) == sig_at(last, loop, s, t) : Bool}:
  Equal.cong(Nat, Bool, k => sig_at(last, loop, s, k),
    Nat.add(t, 0n), t, NatLib.add_zero_r(t))

def sig_at_add_succ(+last: Nat, +loop: FinLib.At(1n+last), +s: Sig(last), +t: Nat, +d: Nat) ->
    {sig_at(last, loop, s, Nat.add(t, 1n+d)) == sig_at(last, loop, s, Nat.add(1n+t, d)) : Bool}:
  Equal.cong(Nat, Bool, k => sig_at(last, loop, s, k),
    Nat.add(t, 1n+d), Nat.add(1n+t, d), NatLib.add_succ_r(t, d))

def through_at_false(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last),
    +j: Nat, +t: Nat, hp: {sig_at(last, loop, P, t) == False{} : Bool}) ->
    {through_within(last, loop, P, j, t) == False{} : Bool}:
  match j:
    case 0n: hp
    case 1n+jp:
      %Equal.sym(Bool, sig_at(last, loop, P, t), False{}, hp) :
        {Bool.and(_, through_within(last, loop, P, jp, 1n+t)) == False{} : Bool}
      {==}

# [proof->req~behavioral-formula-denotation~1]
def not_through_after_end(+last: Nat, +loop: FinLib.At(1n+last), +P: Sig(last),
    +d: Nat, +j: Nat, +t: Nat,
    hdj: NatLib.Le(d, j),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}) ->
    {through_within(last, loop, P, j, t) == False{} : Bool}:
  match d:
    case 0n:
      through_at_false(last, loop, P, j, t,
        Equal.trans(Bool, sig_at(last, loop, P, t), sig_at(last, loop, P, Nat.add(t, 0n)), False{},
          Equal.sym(Bool, sig_at(last, loop, P, Nat.add(t, 0n)), sig_at(last, loop, P, t),
            sig_at_add_zero(last, loop, P, t)),
          hgap))
    case 1n+dp:
      match j:
        case 0n:
          Logic.false_eq_true_absurd(hdj, {through_within(last, loop, P, 0n, t) == False{} : Bool})
        case 1n+jp:
          Equal.trans(Bool,
            Bool.and(sig_at(last, loop, P, t), through_within(last, loop, P, jp, 1n+t)),
            Bool.and(sig_at(last, loop, P, t), False{}),
            False{},
            Equal.cong(Bool, Bool, x => Bool.and(sig_at(last, loop, P, t), x),
              through_within(last, loop, P, jp, 1n+t), False{},
              not_through_after_end(last, loop, P, dp, jp, 1n+t, hdj,
                Equal.trans(Bool,
                  sig_at(last, loop, P, Nat.add(1n+t, dp)),
                  sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                  False{},
                  Equal.sym(Bool,
                    sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                    sig_at(last, loop, P, Nat.add(1n+t, dp)),
                    sig_at_add_succ(last, loop, P, t, dp)),
                  hgap))),
            bool_and_false_r(sig_at(last, loop, P, t)))

def life_eventually_at_false(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat,
    hp: {sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_eventually_within(last, loop, P, a, fuel, t) == True{} : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, P, t), False{}, hp) :
        {Bool.or(Bool.not(_), sig_at(last, loop, a, t)) == True{} : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, P, t), False{}, hp) :
        {Bool.or(Bool.not(_),
           Bool.or(sig_at(last, loop, a, t),
             life_eventually_within(last, loop, P, a, f, 1n+t))) == True{} : Bool}
      {==}

# [proof->req~behavioral-formula-denotation~1]
def eventually_cancel_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +fuel: Nat, +t: Nat,
    hd: NatLib.Le(d, fuel),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}) ->
    {life_eventually_within(last, loop, P, a, fuel, t) == True{} : Bool}:
  match d:
    case 0n:
      life_eventually_at_false(last, loop, P, a, fuel, t,
        Equal.trans(Bool, sig_at(last, loop, P, t), sig_at(last, loop, P, Nat.add(t, 0n)), False{},
          Equal.sym(Bool, sig_at(last, loop, P, Nat.add(t, 0n)), sig_at(last, loop, P, t),
            sig_at_add_zero(last, loop, P, t)),
          hgap))
    case 1n+dp:
      match fuel:
        case 0n:
          Logic.false_eq_true_absurd(hd,
            {life_eventually_within(last, loop, P, a, 0n, t) == True{} : Bool})
        case 1n+f:
          Logic.or_right_true(Bool.not(sig_at(last, loop, P, t)),
            Bool.or(sig_at(last, loop, a, t), life_eventually_within(last, loop, P, a, f, 1n+t)),
            Logic.or_right_true(sig_at(last, loop, a, t),
              life_eventually_within(last, loop, P, a, f, 1n+t),
              eventually_cancel_within(last, loop, P, a, dp, f, 1n+t, hd,
                Equal.trans(Bool,
                  sig_at(last, loop, P, Nat.add(1n+t, dp)),
                  sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                  False{},
                  Equal.sym(Bool,
                    sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                    sig_at(last, loop, P, Nat.add(1n+t, dp)),
                    sig_at_add_succ(last, loop, P, t, dp)),
                  hgap))))

# [proof->req~behavioral-formula-denotation~1]
def eventually_cancel(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +t: Nat,
    hd: NatLib.Le(d, last),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}) ->
    {life_eventually(last, loop, P, a, t) == True{} : Bool}:
  eventually_cancel_within(last, loop, P, a, d, last, t, hd, hgap)

def life_always_at_false(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat,
    hp: {sig_at(last, loop, P, t) == False{} : Bool}) ->
    {life_always_within(last, loop, P, a, fuel, t) == True{} : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, P, t), False{}, hp) :
        {Logic.imp_bool(_, sig_at(last, loop, a, t)) == True{} : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, P, t), False{}, hp) :
        {Logic.imp_bool(_,
           Bool.and(sig_at(last, loop, a, t),
             life_always_within(last, loop, P, a, f, 1n+t))) == True{} : Bool}
      {==}

# [proof->req~behavioral-formula-denotation~1]
def always_before_end_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +fuel: Nat, +t: Nat,
    hd: NatLib.Le(d, fuel),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}) ->
    {life_always_within(last, loop, P, a, fuel, t) ==
     life_always_before(last, loop, P, a, d, t) : Bool}:
  match d:
    case 0n:
      life_always_at_false(last, loop, P, a, fuel, t,
        Equal.trans(Bool, sig_at(last, loop, P, t), sig_at(last, loop, P, Nat.add(t, 0n)), False{},
          Equal.sym(Bool, sig_at(last, loop, P, Nat.add(t, 0n)), sig_at(last, loop, P, t),
            sig_at_add_zero(last, loop, P, t)),
          hgap))
    case 1n+dp:
      match fuel:
        case 0n:
          Logic.false_eq_true_absurd(hd,
            {life_always_within(last, loop, P, a, 0n, t) ==
             life_always_before(last, loop, P, a, 1n+dp, t) : Bool})
        case 1n+f:
          Equal.cong(Bool, Bool,
            x => Logic.imp_bool(sig_at(last, loop, P, t),
                   Bool.and(sig_at(last, loop, a, t), x)),
            life_always_within(last, loop, P, a, f, 1n+t),
            life_always_before(last, loop, P, a, dp, 1n+t),
            always_before_end_within(last, loop, P, a, dp, f, 1n+t, hd,
              Equal.trans(Bool,
                sig_at(last, loop, P, Nat.add(1n+t, dp)),
                sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                False{},
                Equal.sym(Bool,
                  sig_at(last, loop, P, Nat.add(t, 1n+dp)),
                  sig_at(last, loop, P, Nat.add(1n+t, dp)),
                  sig_at_add_succ(last, loop, P, t, dp)),
                hgap)))

# [proof->req~behavioral-formula-denotation~1]
def always_before_end(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +t: Nat,
    hd: NatLib.Le(d, last),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool}) ->
    {life_always(last, loop, P, a, t) ==
     life_always_before(last, loop, P, a, d, t) : Bool}:
  always_before_end_within(last, loop, P, a, d, last, t, hd, hgap)

def life_always_before_of_all(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +t: Nat,
    +hall: {all_before(last, loop, a, d, t) == True{} : Bool}) ->
    {life_always_before(last, loop, P, a, d, t) == True{} : Bool}:
  match d:
    case 0n: {==}
    case 1n+dp:
      Logic.imp_complete(sig_at(last, loop, P, t),
        Bool.and(sig_at(last, loop, a, t), life_always_before(last, loop, P, a, dp, 1n+t)),
        _ => Logic.and_join(sig_at(last, loop, a, t),
               life_always_before(last, loop, P, a, dp, 1n+t),
               Logic.and_left(sig_at(last, loop, a, t),
                 all_before(last, loop, a, dp, 1n+t), hall),
               life_always_before_of_all(last, loop, P, a, dp, 1n+t,
                 Logic.and_right(sig_at(last, loop, a, t),
                   all_before(last, loop, a, dp, 1n+t), hall))))

# [proof->req~behavioral-formula-denotation~1]
def always_before_end_true(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +d: Nat, +t: Nat,
    hd: NatLib.Le(d, last),
    hgap: {sig_at(last, loop, P, Nat.add(t, d)) == False{} : Bool},
    +hall: {all_before(last, loop, a, d, t) == True{} : Bool}) ->
    {life_always(last, loop, P, a, t) == True{} : Bool}:
  Equal.trans(Bool,
    life_always(last, loop, P, a, t),
    life_always_before(last, loop, P, a, d, t),
    True{},
    always_before_end(last, loop, P, a, d, t, hd, hgap),
    life_always_before_of_all(last, loop, P, a, d, t, hall))

# ---------------------------------------------------------------------------
# Persistent-parent duality and permanent-parent reductions
# ---------------------------------------------------------------------------

def persistent_dual_step(+a: Bool, +g: Bool) ->
    {Bool.or(a, Bool.not(g)) == Bool.not(Bool.and(Bool.not(a), g)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# [proof->req~behavioral-signed-normalization~1]
def persistent_eventually_duality_within(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +fuel: Nat, +t: Nat,
    +hp: {always_within(last, loop, P, fuel, t) == True{} : Bool}) ->
    {life_eventually_within(last, loop, P, a, fuel, t) ==
     Bool.not(life_always_within(last, loop, P, sig_not(last, a), fuel, t)) : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, P, t), True{}, hp) :
        {Bool.or(Bool.not(_), sig_at(last, loop, a, t)) ==
         Bool.not(Logic.imp_bool(_, sig_at(last, loop, sig_not(last, a), t))) : Bool}
      Equal.trans(Bool,
        sig_at(last, loop, a, t),
        Bool.not(Bool.not(sig_at(last, loop, a, t))),
        Bool.not(sig_at(last, loop, sig_not(last, a), t)),
        Equal.sym(Bool, Bool.not(Bool.not(sig_at(last, loop, a, t))),
          sig_at(last, loop, a, t), bool_not_not(sig_at(last, loop, a, t))),
        Equal.cong(Bool, Bool, x => Bool.not(x),
          Bool.not(sig_at(last, loop, a, t)),
          sig_at(last, loop, sig_not(last, a), t),
          Equal.sym(Bool, sig_at(last, loop, sig_not(last, a), t),
            Bool.not(sig_at(last, loop, a, t)), sig_at_not(last, loop, a, t))))
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, P, t), True{},
        Logic.and_left(sig_at(last, loop, P, t), always_within(last, loop, P, f, 1n+t), hp)) :
        {Bool.or(Bool.not(_),
           Bool.or(sig_at(last, loop, a, t), life_eventually_within(last, loop, P, a, f, 1n+t))) ==
         Bool.not(Logic.imp_bool(_,
           Bool.and(sig_at(last, loop, sig_not(last, a), t),
             life_always_within(last, loop, P, sig_not(last, a), f, 1n+t)))) : Bool}
      Equal.trans(Bool,
        Bool.or(sig_at(last, loop, a, t), life_eventually_within(last, loop, P, a, f, 1n+t)),
        Bool.or(sig_at(last, loop, a, t),
          Bool.not(life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
        Bool.not(Bool.and(sig_at(last, loop, sig_not(last, a), t),
          life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
        Equal.cong(Bool, Bool, x => Bool.or(sig_at(last, loop, a, t), x),
          life_eventually_within(last, loop, P, a, f, 1n+t),
          Bool.not(life_always_within(last, loop, P, sig_not(last, a), f, 1n+t)),
          persistent_eventually_duality_within(last, loop, P, a, f, 1n+t,
            Logic.and_right(sig_at(last, loop, P, t), always_within(last, loop, P, f, 1n+t), hp))),
        Equal.trans(Bool,
          Bool.or(sig_at(last, loop, a, t),
            Bool.not(life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
          Bool.not(Bool.and(Bool.not(sig_at(last, loop, a, t)),
            life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
          Bool.not(Bool.and(sig_at(last, loop, sig_not(last, a), t),
            life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
          persistent_dual_step(sig_at(last, loop, a, t),
            life_always_within(last, loop, P, sig_not(last, a), f, 1n+t)),
          Equal.cong(Bool, Bool,
            u => Bool.not(Bool.and(u,
                   life_always_within(last, loop, P, sig_not(last, a), f, 1n+t))),
            Bool.not(sig_at(last, loop, a, t)),
            sig_at(last, loop, sig_not(last, a), t),
            Equal.sym(Bool, sig_at(last, loop, sig_not(last, a), t),
              Bool.not(sig_at(last, loop, a, t)), sig_at_not(last, loop, a, t)))))

# [proof->req~behavioral-signed-normalization~1]
def persistent_eventually_duality(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat,
    +hp: {always_at(last, loop, P, t) == True{} : Bool}) ->
    {life_eventually(last, loop, P, a, t) ==
     Bool.not(life_always(last, loop, P, sig_not(last, a), t)) : Bool}:
  persistent_eventually_duality_within(last, loop, P, a, last, t, hp)

# [proof->req~behavioral-signed-normalization~1]
def persistent_eventually_not_always_not(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat,
    +hp: {always_at(last, loop, P, t) == True{} : Bool},
    +hf: {life_eventually(last, loop, P, a, t) == True{} : Bool}) ->
    {life_always(last, loop, P, sig_not(last, a), t) == False{} : Bool}:
  Logic.not_true_to_false(life_always(last, loop, P, sig_not(last, a), t),
    Equal.trans(Bool,
      Bool.not(life_always(last, loop, P, sig_not(last, a), t)),
      life_eventually(last, loop, P, a, t),
      True{},
      Equal.sym(Bool,
        life_eventually(last, loop, P, a, t),
        Bool.not(life_always(last, loop, P, sig_not(last, a), t)),
        persistent_eventually_duality(last, loop, P, a, t, hp)),
      hf))

# Permanent-parent simplifications (Clafer/Behavioral/Lifetime.lean lines 138–149).
# [proof->req~behavioral-formula-denotation~1]
def life_next_true(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {life_next(last, loop, sig_const(last, True{}), a, t) == next_at(last, loop, a, t) : Bool}:
  %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), 1n+t), True{},
    sig_at_const(last, loop, True{}, 1n+t)) :
    {Logic.imp_bool(_, sig_at(last, loop, a, 1n+t)) == sig_at(last, loop, a, 1n+t) : Bool}
  {==}

def life_eventually_true_within(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_eventually_within(last, loop, sig_const(last, True{}), a, fuel, t) ==
     eventually_within(last, loop, a, fuel, t) : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Bool.or(Bool.not(_), sig_at(last, loop, a, t)) == sig_at(last, loop, a, t) : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Bool.or(Bool.not(_),
           Bool.or(sig_at(last, loop, a, t),
             life_eventually_within(last, loop, sig_const(last, True{}), a, f, 1n+t))) ==
         Bool.or(sig_at(last, loop, a, t), eventually_within(last, loop, a, f, 1n+t)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(sig_at(last, loop, a, t), x),
        life_eventually_within(last, loop, sig_const(last, True{}), a, f, 1n+t),
        eventually_within(last, loop, a, f, 1n+t),
        life_eventually_true_within(last, loop, a, f, 1n+t))

def life_eventually_true(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {life_eventually(last, loop, sig_const(last, True{}), a, t) ==
     eventually_at(last, loop, a, t) : Bool}:
  life_eventually_true_within(last, loop, a, last, t)

def life_always_true_within(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_always_within(last, loop, sig_const(last, True{}), a, fuel, t) ==
     always_within(last, loop, a, fuel, t) : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Logic.imp_bool(_, sig_at(last, loop, a, t)) == sig_at(last, loop, a, t) : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Logic.imp_bool(_,
           Bool.and(sig_at(last, loop, a, t),
             life_always_within(last, loop, sig_const(last, True{}), a, f, 1n+t))) ==
         Bool.and(sig_at(last, loop, a, t), always_within(last, loop, a, f, 1n+t)) : Bool}
      Equal.cong(Bool, Bool, x => Bool.and(sig_at(last, loop, a, t), x),
        life_always_within(last, loop, sig_const(last, True{}), a, f, 1n+t),
        always_within(last, loop, a, f, 1n+t),
        life_always_true_within(last, loop, a, f, 1n+t))

def life_always_true(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {life_always(last, loop, sig_const(last, True{}), a, t) ==
     always_at(last, loop, a, t) : Bool}:
  life_always_true_within(last, loop, a, last, t)

def life_until_true_within(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_until_within(last, loop, sig_const(last, True{}), a, b, fuel, t) ==
     until_within(last, loop, a, b, fuel, t) : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Bool.or(Bool.not(_), sig_at(last, loop, b, t)) == sig_at(last, loop, b, t) : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Bool.or(Bool.not(_),
           Bool.or(sig_at(last, loop, b, t),
             Bool.and(sig_at(last, loop, a, t),
               life_until_within(last, loop, sig_const(last, True{}), a, b, f, 1n+t)))) ==
         Bool.or(sig_at(last, loop, b, t),
           Bool.and(sig_at(last, loop, a, t), until_within(last, loop, a, b, f, 1n+t))) : Bool}
      Equal.cong(Bool, Bool,
        x => Bool.or(sig_at(last, loop, b, t), Bool.and(sig_at(last, loop, a, t), x)),
        life_until_within(last, loop, sig_const(last, True{}), a, b, f, 1n+t),
        until_within(last, loop, a, b, f, 1n+t),
        life_until_true_within(last, loop, a, b, f, 1n+t))

def life_until_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {life_until(last, loop, sig_const(last, True{}), a, b, t) ==
     until_at(last, loop, a, b, t) : Bool}:
  life_until_true_within(last, loop, a, b, last, t)

def life_weak_until_true_within(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +fuel: Nat, +t: Nat) ->
    {life_weak_until_within(last, loop, sig_const(last, True{}), a, b, fuel, t) ==
     weak_until_within(last, loop, a, b, fuel, t) : Bool}:
  match fuel:
    case 0n:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Logic.imp_bool(_, Bool.or(sig_at(last, loop, b, t), sig_at(last, loop, a, t))) ==
         Bool.or(sig_at(last, loop, b, t), sig_at(last, loop, a, t)) : Bool}
      {==}
    case 1n+f:
      %Equal.sym(Bool, sig_at(last, loop, sig_const(last, True{}), t), True{},
        sig_at_const(last, loop, True{}, t)) :
        {Logic.imp_bool(_,
           Bool.or(sig_at(last, loop, b, t),
             Bool.and(sig_at(last, loop, a, t),
               life_weak_until_within(last, loop, sig_const(last, True{}), a, b, f, 1n+t)))) ==
         Bool.or(sig_at(last, loop, b, t),
           Bool.and(sig_at(last, loop, a, t),
             weak_until_within(last, loop, a, b, f, 1n+t))) : Bool}
      Equal.cong(Bool, Bool,
        x => Bool.or(sig_at(last, loop, b, t), Bool.and(sig_at(last, loop, a, t), x)),
        life_weak_until_within(last, loop, sig_const(last, True{}), a, b, f, 1n+t),
        weak_until_within(last, loop, a, b, f, 1n+t),
        life_weak_until_true_within(last, loop, a, b, f, 1n+t))

def life_weak_until_true(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {life_weak_until(last, loop, sig_const(last, True{}), a, b, t) ==
     weak_until_at(last, loop, a, b, t) : Bool}:
  life_weak_until_true_within(last, loop, a, b, last, t)

# ---------------------------------------------------------------------------
# Lasso prefix identity (`slot_at_fin_to_nat`) and tabulated `*_sig` soundness
# ---------------------------------------------------------------------------

def cast_at_succ(+n: Nat, +i: FinLib.At(n)) -> FinLib.At(1n+n):
  match n:
    case 0n: Empty.absurd(FinLib.At(1n), i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: FinLib.ZeroIndex{}
        case FinLib.NextIndex{j}: FinLib.NextIndex{cast_at_succ(p, j)}

def fin_to_nat_cast(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.fin_to_nat(1n+n, cast_at_succ(n, i)) == FinLib.fin_to_nat(n, i) : Nat}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.fin_to_nat(1n, cast_at_succ(0n, i)) == FinLib.fin_to_nat(0n, i) : Nat}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.cong(Nat, Nat, x => 1n+x,
            FinLib.fin_to_nat(1n+p, cast_at_succ(p, j)),
            FinLib.fin_to_nat(p, j),
            fin_to_nat_cast(p, j))

def inc_at_cast(+n: Nat, +i: FinLib.At(n)) ->
    {inc_at(1n+n, cast_at_succ(n, i)) == Some{FinLib.NextIndex{i}} :
     Maybe<&2, FinLib.At(1n+n)>}:
  match n:
    case 0n:
      Empty.absurd(
        {inc_at(1n, cast_at_succ(0n, i)) == Some{FinLib.NextIndex{i}} :
         Maybe<&2, FinLib.At(1n)>}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.cong(Maybe<&2, FinLib.At(1n+p)>, Maybe<&2, FinLib.At(1n+(1n+p))>,
            m => lift_inc_at(1n+p, m),
            inc_at(1n+p, cast_at_succ(p, j)),
            Some{FinLib.NextIndex{j}},
            inc_at_cast(p, j))

def slot_step_cast(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(last)) ->
    {slot_step(last, loop, cast_at_succ(last, i)) == FinLib.NextIndex{i} : FinLib.At(1n+last)}:
  Equal.cong(Maybe<&2, FinLib.At(1n+last)>, FinLib.At(1n+last),
    m => slot_step_of(last, loop, m),
    inc_at(1n+last, cast_at_succ(last, i)),
    Some{FinLib.NextIndex{i}},
    inc_at_cast(last, i))

def slot_at_of_fin_to_nat(+t: Nat, +last: Nat, +loop: FinLib.At(1n+last),
    +i: FinLib.At(1n+last), h: {FinLib.fin_to_nat(1n+last, i) == t : Nat}) ->
    {slot_at(last, loop, t) == i : FinLib.At(1n+last)}:
  match t:
    case 0n:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          NatLib.nat_zero_succ_absurd(FinLib.fin_to_nat(last, j),
            Equal.sym(Nat, 1n+FinLib.fin_to_nat(last, j), 0n, h),
            {FinLib.ZeroIndex{} == FinLib.NextIndex{j} : FinLib.At(1n+last)})
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}:
          NatLib.nat_zero_succ_absurd(p, h,
            {slot_at(last, loop, 1n+p) == FinLib.ZeroIndex{} : FinLib.At(1n+last)})
        case FinLib.NextIndex{j}:
          Equal.trans(FinLib.At(1n+last),
            slot_step(last, loop, slot_at(last, loop, p)),
            slot_step(last, loop, cast_at_succ(last, j)),
            FinLib.NextIndex{j},
            Equal.cong(FinLib.At(1n+last), FinLib.At(1n+last),
              x => slot_step(last, loop, x),
              slot_at(last, loop, p),
              cast_at_succ(last, j),
              slot_at_of_fin_to_nat(p, last, loop, cast_at_succ(last, j),
                Equal.trans(Nat,
                  FinLib.fin_to_nat(1n+last, cast_at_succ(last, j)),
                  FinLib.fin_to_nat(last, j),
                  p,
                  fin_to_nat_cast(last, j),
                  NatLib.nat_succ_inj(FinLib.fin_to_nat(last, j), p, h)))),
            slot_step_cast(last, loop, j))

# Matches Clafer/Behavioral/Lasso.lean::Lasso.clock_first on Fin positions.
# [proof->req~behavioral-traces~1]
def slot_at_fin_to_nat(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(1n+last)) ->
    {slot_at(last, loop, FinLib.fin_to_nat(1n+last, i)) == i : FinLib.At(1n+last)}:
  slot_at_of_fin_to_nat(FinLib.fin_to_nat(1n+last, i), last, loop, i, {==})

def slot_at_succ_congr(+last: Nat, +loop: FinLib.At(1n+last), +t1: Nat, +t2: Nat,
    h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {slot_at(last, loop, 1n+t1) == slot_at(last, loop, 1n+t2) : FinLib.At(1n+last)}:
  Equal.cong(FinLib.At(1n+last), FinLib.At(1n+last), x => slot_step(last, loop, x),
    slot_at(last, loop, t1), slot_at(last, loop, t2), h)

def sig_at_slot_congr(+last: Nat, +loop: FinLib.At(1n+last), +s: Sig(last),
    +t1: Nat, +t2: Nat,
    h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {sig_at(last, loop, s, t1) == sig_at(last, loop, s, t2) : Bool}:
  Equal.cong(FinLib.At(1n+last), Bool, x => FinLib.get(Bool, 1n+last, s, x),
    slot_at(last, loop, t1), slot_at(last, loop, t2), h)

def next_at_slot_congr(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +t1: Nat, +t2: Nat,
    h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {next_at(last, loop, a, t1) == next_at(last, loop, a, t2) : Bool}:
  sig_at_slot_congr(last, loop, a, 1n+t1, 1n+t2, slot_at_succ_congr(last, loop, t1, t2, h))

def eventually_within_slot_congr(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +fuel: Nat, +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {eventually_within(last, loop, a, fuel, t1) ==
     eventually_within(last, loop, a, fuel, t2) : Bool}:
  match fuel:
    case 0n: sig_at_slot_congr(last, loop, a, t1, t2, h)
    case 1n+f:
      bool_or_congr(
        sig_at(last, loop, a, t1), sig_at(last, loop, a, t2),
        eventually_within(last, loop, a, f, 1n+t1),
        eventually_within(last, loop, a, f, 1n+t2),
        sig_at_slot_congr(last, loop, a, t1, t2, h),
        eventually_within_slot_congr(last, loop, a, f, 1n+t1, 1n+t2,
          slot_at_succ_congr(last, loop, t1, t2, h)))

def always_within_slot_congr(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +fuel: Nat, +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {always_within(last, loop, a, fuel, t1) ==
     always_within(last, loop, a, fuel, t2) : Bool}:
  match fuel:
    case 0n: sig_at_slot_congr(last, loop, a, t1, t2, h)
    case 1n+f:
      bool_and_congr(
        sig_at(last, loop, a, t1), sig_at(last, loop, a, t2),
        always_within(last, loop, a, f, 1n+t1),
        always_within(last, loop, a, f, 1n+t2),
        sig_at_slot_congr(last, loop, a, t1, t2, h),
        always_within_slot_congr(last, loop, a, f, 1n+t1, 1n+t2,
          slot_at_succ_congr(last, loop, t1, t2, h)))

def until_within_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +fuel: Nat, +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {until_within(last, loop, a, b, fuel, t1) ==
     until_within(last, loop, a, b, fuel, t2) : Bool}:
  match fuel:
    case 0n: sig_at_slot_congr(last, loop, b, t1, t2, h)
    case 1n+f:
      bool_or_congr(
        sig_at(last, loop, b, t1), sig_at(last, loop, b, t2),
        Bool.and(sig_at(last, loop, a, t1), until_within(last, loop, a, b, f, 1n+t1)),
        Bool.and(sig_at(last, loop, a, t2), until_within(last, loop, a, b, f, 1n+t2)),
        sig_at_slot_congr(last, loop, b, t1, t2, h),
        bool_and_congr(
          sig_at(last, loop, a, t1), sig_at(last, loop, a, t2),
          until_within(last, loop, a, b, f, 1n+t1),
          until_within(last, loop, a, b, f, 1n+t2),
          sig_at_slot_congr(last, loop, a, t1, t2, h),
          until_within_slot_congr(last, loop, a, b, f, 1n+t1, 1n+t2,
            slot_at_succ_congr(last, loop, t1, t2, h))))

def weak_until_within_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +fuel: Nat, +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {weak_until_within(last, loop, a, b, fuel, t1) ==
     weak_until_within(last, loop, a, b, fuel, t2) : Bool}:
  match fuel:
    case 0n:
      bool_or_congr(
        sig_at(last, loop, b, t1), sig_at(last, loop, b, t2),
        sig_at(last, loop, a, t1), sig_at(last, loop, a, t2),
        sig_at_slot_congr(last, loop, b, t1, t2, h),
        sig_at_slot_congr(last, loop, a, t1, t2, h))
    case 1n+f:
      bool_or_congr(
        sig_at(last, loop, b, t1), sig_at(last, loop, b, t2),
        Bool.and(sig_at(last, loop, a, t1), weak_until_within(last, loop, a, b, f, 1n+t1)),
        Bool.and(sig_at(last, loop, a, t2), weak_until_within(last, loop, a, b, f, 1n+t2)),
        sig_at_slot_congr(last, loop, b, t1, t2, h),
        bool_and_congr(
          sig_at(last, loop, a, t1), sig_at(last, loop, a, t2),
          weak_until_within(last, loop, a, b, f, 1n+t1),
          weak_until_within(last, loop, a, b, f, 1n+t2),
          sig_at_slot_congr(last, loop, a, t1, t2, h),
          weak_until_within_slot_congr(last, loop, a, b, f, 1n+t1, 1n+t2,
            slot_at_succ_congr(last, loop, t1, t2, h))))

def life_next_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {life_next(last, loop, P, a, t1) == life_next(last, loop, P, a, t2) : Bool}:
  bool_imp_congr(
    sig_at(last, loop, P, 1n+t1), sig_at(last, loop, P, 1n+t2),
    sig_at(last, loop, a, 1n+t1), sig_at(last, loop, a, 1n+t2),
    sig_at_slot_congr(last, loop, P, 1n+t1, 1n+t2, slot_at_succ_congr(last, loop, t1, t2, h)),
    sig_at_slot_congr(last, loop, a, 1n+t1, 1n+t2, slot_at_succ_congr(last, loop, t1, t2, h)))

def life_eventually_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {life_eventually(last, loop, P, a, t1) == life_eventually(last, loop, P, a, t2) : Bool}:
  Equal.trans(Bool,
    life_eventually(last, loop, P, a, t1),
    eventually_at(last, loop, sig_or(last, sig_not(last, P), a), t1),
    life_eventually(last, loop, P, a, t2),
    eventually_lower(last, loop, P, a, t1),
    Equal.trans(Bool,
      eventually_at(last, loop, sig_or(last, sig_not(last, P), a), t1),
      eventually_at(last, loop, sig_or(last, sig_not(last, P), a), t2),
      life_eventually(last, loop, P, a, t2),
      eventually_within_slot_congr(last, loop, sig_or(last, sig_not(last, P), a), last, t1, t2, h),
      Equal.sym(Bool,
        life_eventually(last, loop, P, a, t2),
        eventually_at(last, loop, sig_or(last, sig_not(last, P), a), t2),
        eventually_lower(last, loop, P, a, t2))))

def life_always_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {life_always(last, loop, P, a, t1) == life_always(last, loop, P, a, t2) : Bool}:
  Equal.trans(Bool,
    life_always(last, loop, P, a, t1),
    weak_until_at(last, loop, sig_and(last, P, a), sig_not(last, P), t1),
    life_always(last, loop, P, a, t2),
    always_lower(last, loop, P, a, t1),
    Equal.trans(Bool,
      weak_until_at(last, loop, sig_and(last, P, a), sig_not(last, P), t1),
      weak_until_at(last, loop, sig_and(last, P, a), sig_not(last, P), t2),
      life_always(last, loop, P, a, t2),
      weak_until_within_slot_congr(last, loop, sig_and(last, P, a), sig_not(last, P), last, t1, t2, h),
      Equal.sym(Bool,
        life_always(last, loop, P, a, t2),
        weak_until_at(last, loop, sig_and(last, P, a), sig_not(last, P), t2),
        always_lower(last, loop, P, a, t2))))

def life_until_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {life_until(last, loop, P, a, b, t1) == life_until(last, loop, P, a, b, t2) : Bool}:
  Equal.trans(Bool,
    life_until(last, loop, P, a, b, t1),
    until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t1),
    life_until(last, loop, P, a, b, t2),
    until_lower(last, loop, P, a, b, t1),
    Equal.trans(Bool,
      until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t1),
      until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t2),
      life_until(last, loop, P, a, b, t2),
      until_within_slot_congr(last, loop, sig_and(last, P, a),
        sig_or(last, sig_not(last, P), b), last, t1, t2, h),
      Equal.sym(Bool,
        life_until(last, loop, P, a, b, t2),
        until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t2),
        until_lower(last, loop, P, a, b, t2))))

def life_weak_until_slot_congr(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t1: Nat, +t2: Nat,
    +h: {slot_at(last, loop, t1) == slot_at(last, loop, t2) : FinLib.At(1n+last)}) ->
    {life_weak_until(last, loop, P, a, b, t1) ==
     life_weak_until(last, loop, P, a, b, t2) : Bool}:
  Equal.trans(Bool,
    life_weak_until(last, loop, P, a, b, t1),
    weak_until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t1),
    life_weak_until(last, loop, P, a, b, t2),
    weak_until_lower(last, loop, P, a, b, t1),
    Equal.trans(Bool,
      weak_until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t1),
      weak_until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t2),
      life_weak_until(last, loop, P, a, b, t2),
      weak_until_within_slot_congr(last, loop, sig_and(last, P, a),
        sig_or(last, sig_not(last, P), b), last, t1, t2, h),
      Equal.sym(Bool,
        life_weak_until(last, loop, P, a, b, t2),
        weak_until_at(last, loop, sig_and(last, P, a), sig_or(last, sig_not(last, P), b), t2),
        weak_until_lower(last, loop, P, a, b, t2))))

def get_next_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, next_sig_from(last, loop, a, m, t), i) ==
     next_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, next_sig_from(last, loop, a, 0n, t), i) ==
         next_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => next_at(last, loop, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, next_sig_from(last, loop, a, mp, 1n+t), j),
            next_at(last, loop, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            next_at(last, loop, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_next_sig_from(last, loop, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => next_at(last, loop, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_eventually_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, eventually_sig_from(last, loop, a, m, t), i) ==
     eventually_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, eventually_sig_from(last, loop, a, 0n, t), i) ==
         eventually_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => eventually_at(last, loop, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, eventually_sig_from(last, loop, a, mp, 1n+t), j),
            eventually_at(last, loop, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            eventually_at(last, loop, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_eventually_sig_from(last, loop, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => eventually_at(last, loop, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_always_sig_from(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last),
    +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, always_sig_from(last, loop, a, m, t), i) ==
     always_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, always_sig_from(last, loop, a, 0n, t), i) ==
         always_at(last, loop, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => always_at(last, loop, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, always_sig_from(last, loop, a, mp, 1n+t), j),
            always_at(last, loop, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            always_at(last, loop, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_always_sig_from(last, loop, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => always_at(last, loop, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, until_sig_from(last, loop, a, b, m, t), i) ==
     until_at(last, loop, a, b, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, until_sig_from(last, loop, a, b, 0n, t), i) ==
         until_at(last, loop, a, b, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => until_at(last, loop, a, b, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, until_sig_from(last, loop, a, b, mp, 1n+t), j),
            until_at(last, loop, a, b, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            until_at(last, loop, a, b, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_until_sig_from(last, loop, a, b, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => until_at(last, loop, a, b, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_weak_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, weak_until_sig_from(last, loop, a, b, m, t), i) ==
     weak_until_at(last, loop, a, b, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, weak_until_sig_from(last, loop, a, b, 0n, t), i) ==
         weak_until_at(last, loop, a, b, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => weak_until_at(last, loop, a, b, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, weak_until_sig_from(last, loop, a, b, mp, 1n+t), j),
            weak_until_at(last, loop, a, b, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            weak_until_at(last, loop, a, b, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_weak_until_sig_from(last, loop, a, b, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => weak_until_at(last, loop, a, b, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_life_next_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, life_next_sig_from(last, loop, P, a, m, t), i) ==
     life_next(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, life_next_sig_from(last, loop, P, a, 0n, t), i) ==
         life_next(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => life_next(last, loop, P, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, life_next_sig_from(last, loop, P, a, mp, 1n+t), j),
            life_next(last, loop, P, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            life_next(last, loop, P, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_life_next_sig_from(last, loop, P, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => life_next(last, loop, P, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_life_eventually_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, life_eventually_sig_from(last, loop, P, a, m, t), i) ==
     life_eventually(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, life_eventually_sig_from(last, loop, P, a, 0n, t), i) ==
         life_eventually(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => life_eventually(last, loop, P, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, life_eventually_sig_from(last, loop, P, a, mp, 1n+t), j),
            life_eventually(last, loop, P, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            life_eventually(last, loop, P, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_life_eventually_sig_from(last, loop, P, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => life_eventually(last, loop, P, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_life_always_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, life_always_sig_from(last, loop, P, a, m, t), i) ==
     life_always(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, life_always_sig_from(last, loop, P, a, 0n, t), i) ==
         life_always(last, loop, P, a, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => life_always(last, loop, P, a, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, life_always_sig_from(last, loop, P, a, mp, 1n+t), j),
            life_always(last, loop, P, a, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            life_always(last, loop, P, a, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_life_always_sig_from(last, loop, P, a, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => life_always(last, loop, P, a, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_life_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, life_until_sig_from(last, loop, P, a, b, m, t), i) ==
     life_until(last, loop, P, a, b, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, life_until_sig_from(last, loop, P, a, b, 0n, t), i) ==
         life_until(last, loop, P, a, b, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => life_until(last, loop, P, a, b, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, life_until_sig_from(last, loop, P, a, b, mp, 1n+t), j),
            life_until(last, loop, P, a, b, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            life_until(last, loop, P, a, b, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_life_until_sig_from(last, loop, P, a, b, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => life_until(last, loop, P, a, b, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

def get_life_weak_until_sig_from(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +m: Nat, +t: Nat, +i: FinLib.At(m)) ->
    {FinLib.get(Bool, m, life_weak_until_sig_from(last, loop, P, a, b, m, t), i) ==
     life_weak_until(last, loop, P, a, b, Nat.add(t, FinLib.fin_to_nat(m, i))) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, life_weak_until_sig_from(last, loop, P, a, b, 0n, t), i) ==
         life_weak_until(last, loop, P, a, b, Nat.add(t, FinLib.fin_to_nat(0n, i))) : Bool}, i)
    case 1n+mp:
      match i:
        case FinLib.ZeroIndex{}:
          Equal.cong(Nat, Bool, k => life_weak_until(last, loop, P, a, b, k), t, Nat.add(t, 0n),
            Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)))
        case FinLib.NextIndex{j}:
          Equal.trans(Bool,
            FinLib.get(Bool, mp, life_weak_until_sig_from(last, loop, P, a, b, mp, 1n+t), j),
            life_weak_until(last, loop, P, a, b, Nat.add(1n+t, FinLib.fin_to_nat(mp, j))),
            life_weak_until(last, loop, P, a, b, Nat.add(t, 1n+FinLib.fin_to_nat(mp, j))),
            get_life_weak_until_sig_from(last, loop, P, a, b, mp, 1n+t, j),
            Equal.cong(Nat, Bool, k => life_weak_until(last, loop, P, a, b, k),
              Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
              Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
              Equal.sym(Nat,
                Nat.add(t, 1n+FinLib.fin_to_nat(mp, j)),
                Nat.add(1n+t, FinLib.fin_to_nat(mp, j)),
                NatLib.add_succ_r(t, FinLib.fin_to_nat(mp, j)))))

# Exact agreement of tabulated future signals at every absolute time t : Nat.
# [proof->req~behavioral-formula-denotation~1]
def sig_at_next_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, next_sig(last, loop, a), t) == next_at(last, loop, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, next_sig(last, loop, a), slot_at(last, loop, t)),
    next_at(last, loop, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    next_at(last, loop, a, t),
    get_next_sig_from(last, loop, a, 1n+last, 0n, slot_at(last, loop, t)),
    next_at_slot_congr(last, loop, a,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_eventually_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, eventually_sig(last, loop, a), t) ==
     eventually_at(last, loop, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, eventually_sig(last, loop, a), slot_at(last, loop, t)),
    eventually_at(last, loop, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    eventually_at(last, loop, a, t),
    get_eventually_sig_from(last, loop, a, 1n+last, 0n, slot_at(last, loop, t)),
    eventually_within_slot_congr(last, loop, a, last,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_always_sig(+last: Nat, +loop: FinLib.At(1n+last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, always_sig(last, loop, a), t) == always_at(last, loop, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, always_sig(last, loop, a), slot_at(last, loop, t)),
    always_at(last, loop, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    always_at(last, loop, a, t),
    get_always_sig_from(last, loop, a, 1n+last, 0n, slot_at(last, loop, t)),
    always_within_slot_congr(last, loop, a, last,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, until_sig(last, loop, a, b), t) ==
     until_at(last, loop, a, b, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, until_sig(last, loop, a, b), slot_at(last, loop, t)),
    until_at(last, loop, a, b, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    until_at(last, loop, a, b, t),
    get_until_sig_from(last, loop, a, b, 1n+last, 0n, slot_at(last, loop, t)),
    until_within_slot_congr(last, loop, a, b, last,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_weak_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, weak_until_sig(last, loop, a, b), t) ==
     weak_until_at(last, loop, a, b, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, weak_until_sig(last, loop, a, b), slot_at(last, loop, t)),
    weak_until_at(last, loop, a, b, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    weak_until_at(last, loop, a, b, t),
    get_weak_until_sig_from(last, loop, a, b, 1n+last, 0n, slot_at(last, loop, t)),
    weak_until_within_slot_congr(last, loop, a, b, last,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_life_next_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, life_next_sig(last, loop, P, a), t) ==
     life_next(last, loop, P, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, life_next_sig(last, loop, P, a), slot_at(last, loop, t)),
    life_next(last, loop, P, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    life_next(last, loop, P, a, t),
    get_life_next_sig_from(last, loop, P, a, 1n+last, 0n, slot_at(last, loop, t)),
    life_next_slot_congr(last, loop, P, a,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_life_eventually_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, life_eventually_sig(last, loop, P, a), t) ==
     life_eventually(last, loop, P, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, life_eventually_sig(last, loop, P, a), slot_at(last, loop, t)),
    life_eventually(last, loop, P, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    life_eventually(last, loop, P, a, t),
    get_life_eventually_sig_from(last, loop, P, a, 1n+last, 0n, slot_at(last, loop, t)),
    life_eventually_slot_congr(last, loop, P, a,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_life_always_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +t: Nat) ->
    {sig_at(last, loop, life_always_sig(last, loop, P, a), t) ==
     life_always(last, loop, P, a, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, life_always_sig(last, loop, P, a), slot_at(last, loop, t)),
    life_always(last, loop, P, a, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    life_always(last, loop, P, a, t),
    get_life_always_sig_from(last, loop, P, a, 1n+last, 0n, slot_at(last, loop, t)),
    life_always_slot_congr(last, loop, P, a,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_life_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, life_until_sig(last, loop, P, a, b), t) ==
     life_until(last, loop, P, a, b, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, life_until_sig(last, loop, P, a, b), slot_at(last, loop, t)),
    life_until(last, loop, P, a, b, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    life_until(last, loop, P, a, b, t),
    get_life_until_sig_from(last, loop, P, a, b, 1n+last, 0n, slot_at(last, loop, t)),
    life_until_slot_congr(last, loop, P, a, b,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))

def sig_at_life_weak_until_sig(+last: Nat, +loop: FinLib.At(1n+last),
    +P: Sig(last), +a: Sig(last), +b: Sig(last), +t: Nat) ->
    {sig_at(last, loop, life_weak_until_sig(last, loop, P, a, b), t) ==
     life_weak_until(last, loop, P, a, b, t) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, 1n+last, life_weak_until_sig(last, loop, P, a, b), slot_at(last, loop, t)),
    life_weak_until(last, loop, P, a, b, FinLib.fin_to_nat(1n+last, slot_at(last, loop, t))),
    life_weak_until(last, loop, P, a, b, t),
    get_life_weak_until_sig_from(last, loop, P, a, b, 1n+last, 0n, slot_at(last, loop, t)),
    life_weak_until_slot_congr(last, loop, P, a, b,
      FinLib.fin_to_nat(1n+last, slot_at(last, loop, t)), t,
      slot_at_fin_to_nat(last, loop, slot_at(last, loop, t))))
