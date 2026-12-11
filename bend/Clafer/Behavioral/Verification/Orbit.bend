import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Groups.bend as Groups

# Finite-state deterministic orbits, constructive finite-orbit pigeonhole
# representative, and cycle-detecting reachable-orbit search for unbounded Until.
# Canonical Lean references: Clafer/Behavioral/{Orbit,FiniteOrbit}.lean.

# ---------------------------------------------------------------------------
# Elementary Bool / Nat / Vec / count_true lemmas (100% Data-first)
# ---------------------------------------------------------------------------

def vec_true(+n: Nat) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{True{}, vec_true(p)}

def vec_not(+n: Nat, +xs: FinLib.Vec(Bool, n)) -> FinLib.Vec(Bool, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{Bool.not(hd), vec_not(p, tl)}

def vec_zero_nat(+n: Nat) -> FinLib.Vec(Nat, n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{0n, vec_zero_nat(p)}

def get_vec_true(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_true(n), i) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, vec_true(0n), i) == True{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_true(p, j)

def get_vec_not(+n: Nat, +xs: FinLib.Vec(Bool, n), +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, vec_not(n, xs), i) == Bool.not(FinLib.get(Bool, n, xs, i)) : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, vec_not(0n, xs), i) == Bool.not(FinLib.get(Bool, 0n, xs, i)) : Bool},
        i)
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_vec_not(p, tl, j)

def get_vec_false(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, Groups.vec_false(n), i) == False{} : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, Groups.vec_false(0n), i) == False{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_false(p, j)

def get_set_eq(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n), +i: FinLib.At(n), +v: A) ->
    {FinLib.get(A, n, FinLib.set(A, n, xs, i, v), i) == v : A}:
  match n:
    case 0n:
      Empty.absurd({FinLib.get(A, 0n, FinLib.set(A, 0n, xs, i, v), i) == v : A}, i)
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_set_eq(A, p, tl, j, v)

def get_set_neq(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n),
    +i: FinLib.At(n), +j: FinLib.At(n), +v: A,
    +hneq: {FinLib.fin_eq(n, i, j) == False{} : Bool}) ->
    {FinLib.get(A, n, FinLib.set(A, n, xs, i, v), j) == FinLib.get(A, n, xs, j) : A}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(A, 0n, FinLib.set(A, 0n, xs, i, v), j) == FinLib.get(A, 0n, xs, j) : A}, i)
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          match i j:
            case FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
              Logic.bool_absurd(hneq, {v == hd : A})
            case FinLib.ZeroIndex{} FinLib.NextIndex{_}: {==}
            case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip} FinLib.NextIndex{jp}:
              get_set_neq(A, p, tl, ip, jp, v, hneq)

def count_true_le_len(+n: Nat, +xs: FinLib.Vec(Bool, n)) ->
    NatLib.Le(FinLib.count_true(n, xs), n):
  match n:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{False{}, tl}:
          Span.le_step_r(FinLib.count_true(p, tl), p, count_true_le_len(p, tl))
        case FinLib.Cell{True{}, tl}:
          count_true_le_len(p, tl)

def count_true_lt_of_false(+n: Nat, +xs: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    +hf: {FinLib.get(Bool, n, xs, i) == False{} : Bool}) ->
    NatLib.Lt(FinLib.count_true(n, xs), n):
  match n:
    case 0n: Empty.absurd(NatLib.Lt(FinLib.count_true(0n, xs), 0n), i)
    case 1n+p:
      match xs:
        case FinLib.Cell{False{}, tl}:
          match i:
            case FinLib.ZeroIndex{}: count_true_le_len(p, tl)
            case FinLib.NextIndex{j}:
              Span.le_step_r(1n+FinLib.count_true(p, tl), p, count_true_lt_of_false(p, tl, j, hf))
        case FinLib.Cell{True{}, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.bool_absurd(hf, NatLib.Lt(1n+FinLib.count_true(p, tl), 1n+p))
            case FinLib.NextIndex{j}:
              count_true_lt_of_false(p, tl, j, hf)

def count_true_set_true(+n: Nat, +xs: FinLib.Vec(Bool, n), +i: FinLib.At(n),
    +hf: {FinLib.get(Bool, n, xs, i) == False{} : Bool}) ->
    {FinLib.count_true(n, FinLib.set(Bool, n, xs, i, True{})) ==
     1n+FinLib.count_true(n, xs) : Nat}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.count_true(0n, FinLib.set(Bool, 0n, xs, i, True{})) ==
         1n+FinLib.count_true(0n, xs) : Nat}, i)
    case 1n+p:
      match xs:
        case FinLib.Cell{False{}, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: count_true_set_true(p, tl, j, hf)
        case FinLib.Cell{True{}, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.bool_absurd(hf,
                {1n+FinLib.count_true(p, tl) == 1n+(1n+FinLib.count_true(p, tl)) : Nat})
            case FinLib.NextIndex{j}:
              Equal.cong(Nat, Nat, k => 1n+k,
                FinLib.count_true(p, FinLib.set(Bool, p, tl, j, True{})),
                1n+FinLib.count_true(p, tl),
                count_true_set_true(p, tl, j, hf))

def lt_irrefl(+a: Nat, h: NatLib.Lt(a, a), -R: Type) -> R:
  match a:
    case 0n: Logic.false_eq_true_absurd(h, R)
    case 1n+p: lt_irrefl(p, h, R)

def lt_to_le(+a: Nat, +b: Nat, h: NatLib.Lt(a, b)) -> NatLib.Le(a, b):
  NatLib.le_trans(a, 1n+a, b, Span.le_step_r(a, a, NatLib.le_refl(a)), h)

def le_add_right(+a: Nat, +b: Nat) -> NatLib.Le(a, Nat.add(a, b)):
  match a:
    case 0n: {==}
    case 1n+ap: le_add_right(ap, b)

def le_add_left(+a: Nat, +b: Nat) -> NatLib.Le(b, Nat.add(a, b)):
  match a:
    case 0n: NatLib.le_refl(b)
    case 1n+ap: Span.le_step_r(b, Nat.add(ap, b), le_add_left(ap, b))

def add_sub_of_le(+t: Nat, +N: Nat, hle: NatLib.Le(t, N)) ->
    {Nat.add(t, Nat.sub(N, t)) == N : Nat}:
  match t N:
    case 0n _: NatLib.sub_zero_r(N)
    case 1n+tp 0n:
      Logic.false_eq_true_absurd(hle, {Nat.add(1n+tp, Nat.sub(0n, 1n+tp)) == 0n : Nat})
    case 1n+tp 1n+Np:
      Equal.cong(Nat, Nat, k => 1n+k,
        Nat.add(tp, Nat.sub(Np, tp)), Np, add_sub_of_le(tp, Np, hle))

def lt_add_right(+i: Nat, +t: Nat, +d: Nat, hlt: NatLib.Lt(i, t)) ->
    NatLib.Lt(Nat.add(i, d), Nat.add(t, d)):
  match i t:
    case 0n 0n: Logic.false_eq_true_absurd(hlt, NatLib.Lt(d, d))
    case 0n 1n+tp: le_add_left(tp, d)
    case 1n+ip 0n: Logic.false_eq_true_absurd(hlt, NatLib.Lt(Nat.add(1n+ip, d), d))
    case 1n+ip 1n+tp: lt_add_right(ip, tp, d, hlt)

# ---------------------------------------------------------------------------
# OrbitTable, iter_step, UntilWit, and Law 7 (orbit_until_step)
# ---------------------------------------------------------------------------

# Finite deterministic transition table with two state predicates a, b.
# [impl->req~behavioral-finite-checker~1]
type OrbitTable<-N: Nat> is Data:
  OrbitTable{
    +step: FinLib.Vec(FinLib.At(N), N),
    +a: FinLib.Vec(Bool, N),
    +b: FinLib.Vec(Bool, N)
  }

def tbl_step(-N: Nat, tbl: OrbitTable<N>) -> FinLib.Vec(FinLib.At(N), N):
  match tbl:
    case OrbitTable{st, _, _}: st

def tbl_a(-N: Nat, tbl: OrbitTable<N>) -> FinLib.Vec(Bool, N):
  match tbl:
    case OrbitTable{_, a, _}: a

def tbl_b(-N: Nat, tbl: OrbitTable<N>) -> FinLib.Vec(Bool, N):
  match tbl:
    case OrbitTable{_, _, b}: b

# Deterministic k-step orbit iteration from state s.
# [impl->req~behavioral-finite-checker~1]
def iter_step(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +k: Nat, +s: FinLib.At(N)) -> FinLib.At(N):
  match k:
    case 0n: s
    case 1n+kp: iter_step(N, step, kp, FinLib.get(FinLib.At(N), N, step, s))

def iter_step_succ_r(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +k: Nat, +s: FinLib.At(N)) ->
    {iter_step(N, step, 1n+k, s) ==
     FinLib.get(FinLib.At(N), N, step, iter_step(N, step, k, s)) : FinLib.At(N)}:
  match k:
    case 0n: {==}
    case 1n+kp: iter_step_succ_r(N, step, kp, FinLib.get(FinLib.At(N), N, step, s))

def iter_step_add(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +a: Nat, +b: Nat, +s: FinLib.At(N)) ->
    {iter_step(N, step, Nat.add(a, b), s) ==
     iter_step(N, step, b, iter_step(N, step, a, s)) : FinLib.At(N)}:
  match a:
    case 0n: {==}
    case 1n+ap: iter_step_add(N, step, ap, b, FinLib.get(FinLib.At(N), N, step, s))

# Constructive, fuel-free inductive witness for unbounded strong Until along an orbit.
# [impl->req~behavioral-past-verification~1]
type UntilWit<-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N)> is Data:
  UBase{+hb: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool}}
  UStep{
    +ha: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
    +rest: UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>
  }

def wit_len(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    w: UntilWit<N, tbl, s>) -> Nat:
  match w:
    case UBase{_}: 0n
    case UStep{_, rest}:
      1n+wit_len(N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s), rest)

def until_wit_b_true_go(+k: Nat, +N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    w: UntilWit<N, tbl, s>,
    +hk: {wit_len(N, tbl, s, w) == k : Nat}) ->
    {FinLib.get(Bool, N, tbl_b(N, tbl), iter_step(N, tbl_step(N, tbl), k, s)) == True{} : Bool}:
  match k w:
    case 0n UBase{hb}: hb
    case 0n UStep{_, rest}:
      NatLib.nat_zero_succ_absurd(
        wit_len(N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s), rest),
        Equal.sym(Nat,
          1n+wit_len(N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s), rest), 0n, hk),
        {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool})
    case 1n+kp UBase{_}:
      NatLib.nat_zero_succ_absurd(kp, hk,
        {FinLib.get(Bool, N, tbl_b(N, tbl),
           iter_step(N, tbl_step(N, tbl), 1n+kp, s)) == True{} : Bool})
    case 1n+kp UStep{_, rest}:
      +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
      until_wit_b_true_go(kp, N, tbl, s1, rest,
        NatLib.nat_succ_inj(wit_len(N, tbl, s1, rest), kp, hk))

# [proof->req~behavioral-past-verification~1]
def until_wit_b_true(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +w: UntilWit<N, tbl, s>) ->
    {FinLib.get(Bool, N, tbl_b(N, tbl),
       iter_step(N, tbl_step(N, tbl), wit_len(N, tbl, s, w), s)) == True{} : Bool}:
  until_wit_b_true_go(wit_len(N, tbl, s, w), N, tbl, s, w, {==})

def until_wit_base(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    hb: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool}) -> UntilWit<N, tbl, s>:
  UBase{hb}

def until_wit_step(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    ha: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
    rest: UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>) ->
    UntilWit<N, tbl, s>:
  UStep{ha, rest}

def until_wit_unfold(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    w: UntilWit<N, tbl, s>) ->
    Logic.OrData(
      {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool},
      Logic.And(
        {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
        UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>)):
  match w:
    case UBase{hb}: Inl{hb}
    case UStep{ha, rest}: Inr{(ha, rest)}

def until_wit_fold(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    u: Logic.OrData(
      {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool},
      Logic.And(
        {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
        UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>))) ->
    UntilWit<N, tbl, s>:
  match u:
    case Inl{hb}: UBase{hb}
    case Inr{(ha, rest)}: UStep{ha, rest}

def until_wit_fold_unfold(-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N),
    w: UntilWit<N, tbl, s>) ->
    {until_wit_fold(N, tbl, s, until_wit_unfold(N, tbl, s, w)) == w : UntilWit<N, tbl, s>}:
  match w:
    case UBase{_}: {==}
    case UStep{_, _}: {==}

# Law 7: one-step unfolding and exact retraction of UntilWit
# (Clafer/Behavioral/FiniteOrbit.lean::until_step).
# [proof->req~behavioral-past-verification~1]
def orbit_until_step(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +w: UntilWit<N, tbl, s>) ->
    Logic.And(
      Logic.OrData(
        {FinLib.get(Bool, N, tbl_b(N, tbl), s) == True{} : Bool},
        Logic.And(
          {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
          UntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>)),
      {until_wit_fold(N, tbl, s, until_wit_unfold(N, tbl, s, w)) == w : UntilWit<N, tbl, s>}):
  (until_wit_unfold(N, tbl, s, w), until_wit_fold_unfold(N, tbl, s, w))

# ---------------------------------------------------------------------------
# Closed invariant subsets and Law 8 (orbit_no_goal_of_closed)
# ---------------------------------------------------------------------------

def closed_under_step_go(+N: Nat, +seen_full: FinLib.Vec(Bool, N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          Bool.and(
            Logic.imp_bool(hs, FinLib.get(Bool, N, seen_full, nxt)),
            closed_under_step_go(N, seen_full, p, tstep, tseen))

# True iff every u in seen has step[u] in seen.
# [impl->req~behavioral-past-verification~1]
def closed_under_step(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N)) -> Bool:
  closed_under_step_go(N, seen, N, step, seen)

# True iff every u in seen has b[u] == False{}.
# [impl->req~behavioral-past-verification~1]
def all_b_false_on(+N: Nat, +b: FinLib.Vec(Bool, N),
    +seen: FinLib.Vec(Bool, N)) -> Bool:
  match N:
    case 0n: True{}
    case 1n+p:
      match b seen:
        case FinLib.Cell{hb, tb} FinLib.Cell{hs, ts}:
          Bool.and(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts))

def closed_under_step_go_at(+N: Nat, +seen_full: FinLib.Vec(Bool, N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m),
    +u: FinLib.At(m),
    +hcl: {closed_under_step_go(N, seen_full, m, step_sub, seen_sub) == True{} : Bool},
    +hu: {FinLib.get(Bool, m, seen_sub, u) == True{} : Bool}) ->
    {FinLib.get(Bool, N, seen_full, FinLib.get(FinLib.At(N), m, step_sub, u)) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, N, seen_full, FinLib.get(FinLib.At(N), 0n, step_sub, u)) == True{} : Bool},
        u)
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          match u:
            case FinLib.ZeroIndex{}:
              Logic.imp_sound(hs, FinLib.get(Bool, N, seen_full, nxt),
                Logic.and_left(
                  Logic.imp_bool(hs, FinLib.get(Bool, N, seen_full, nxt)),
                  closed_under_step_go(N, seen_full, p, tstep, tseen), hcl),
                hu)
            case FinLib.NextIndex{j}:
              closed_under_step_go_at(N, seen_full, p, tstep, tseen, j,
                Logic.and_right(
                  Logic.imp_bool(hs, FinLib.get(Bool, N, seen_full, nxt)),
                  closed_under_step_go(N, seen_full, p, tstep, tseen), hcl),
                hu)

def closed_under_step_at(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N), +u: FinLib.At(N),
    +hcl: {closed_under_step(N, step, seen) == True{} : Bool},
    +hu: {FinLib.get(Bool, N, seen, u) == True{} : Bool}) ->
    {FinLib.get(Bool, N, seen, FinLib.get(FinLib.At(N), N, step, u)) == True{} : Bool}:
  closed_under_step_go_at(N, seen, N, step, seen, u, hcl, hu)

def all_b_false_at(+N: Nat, +b: FinLib.Vec(Bool, N),
    +seen: FinLib.Vec(Bool, N), +u: FinLib.At(N),
    +hno: {all_b_false_on(N, b, seen) == True{} : Bool},
    +hu: {FinLib.get(Bool, N, seen, u) == True{} : Bool}) ->
    {FinLib.get(Bool, N, b, u) == False{} : Bool}:
  match N:
    case 0n: Empty.absurd({FinLib.get(Bool, 0n, b, u) == False{} : Bool}, u)
    case 1n+p:
      match b seen:
        case FinLib.Cell{hb, tb} FinLib.Cell{hs, ts}:
          match u:
            case FinLib.ZeroIndex{}:
              Logic.not_true_to_false(hb,
                Logic.imp_sound(hs, Bool.not(hb),
                  Logic.and_left(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts), hno),
                  hu))
            case FinLib.NextIndex{j}:
              all_b_false_at(p, tb, ts, j,
                Logic.and_right(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts), hno),
                hu)

def all_b_false_vec_false(+N: Nat, +b: FinLib.Vec(Bool, N)) ->
    {all_b_false_on(N, b, Groups.vec_false(N)) == True{} : Bool}:
  match N:
    case 0n: {==}
    case 1n+p:
      match b:
        case FinLib.Cell{_, tb}: all_b_false_vec_false(p, tb)

def all_b_false_set(+N: Nat, +b: FinLib.Vec(Bool, N),
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hno: {all_b_false_on(N, b, seen) == True{} : Bool},
    +hbs: {FinLib.get(Bool, N, b, s) == False{} : Bool}) ->
    {all_b_false_on(N, b, FinLib.set(Bool, N, seen, s, True{})) == True{} : Bool}:
  match N:
    case 0n:
      Empty.absurd(
        {all_b_false_on(0n, b, FinLib.set(Bool, 0n, seen, s, True{})) == True{} : Bool}, s)
    case 1n+p:
      match b seen:
        case FinLib.Cell{hb, tb} FinLib.Cell{hs, ts}:
          match s:
            case FinLib.ZeroIndex{}:
              Logic.and_join(Bool.not(hb), all_b_false_on(p, tb, ts),
                Equal.cong(Bool, Bool, Bool.not, hb, False{}, hbs),
                Logic.and_right(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts), hno))
            case FinLib.NextIndex{j}:
              Logic.and_join(
                Logic.imp_bool(hs, Bool.not(hb)),
                all_b_false_on(p, tb, FinLib.set(Bool, p, ts, j, True{})),
                Logic.and_left(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts), hno),
                all_b_false_set(p, tb, ts, j,
                  Logic.and_right(Logic.imp_bool(hs, Bool.not(hb)), all_b_false_on(p, tb, ts), hno),
                  hbs))

def iter_in_closed(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N), +k: Nat, +s: FinLib.At(N),
    +hcl: {closed_under_step(N, step, seen) == True{} : Bool},
    +hs: {FinLib.get(Bool, N, seen, s) == True{} : Bool}) ->
    {FinLib.get(Bool, N, seen, iter_step(N, step, k, s)) == True{} : Bool}:
  match k:
    case 0n: hs
    case 1n+kp:
      iter_in_closed(N, step, seen, kp, FinLib.get(FinLib.At(N), N, step, s),
        hcl, closed_under_step_at(N, step, seen, s, hcl, hs))

# Law 8: a closed b-free set containing s guarantees b is False{} at every future step.
# [proof->req~behavioral-past-verification~1]
def orbit_no_goal_of_closed(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +b: FinLib.Vec(Bool, N), +seen: FinLib.Vec(Bool, N), +k: Nat, +s: FinLib.At(N),
    +hs: {FinLib.get(Bool, N, seen, s) == True{} : Bool},
    +hcl: {closed_under_step(N, step, seen) == True{} : Bool},
    +hno: {all_b_false_on(N, b, seen) == True{} : Bool}) ->
    {FinLib.get(Bool, N, b, iter_step(N, step, k, s)) == False{} : Bool}:
  all_b_false_at(N, b, seen, iter_step(N, step, k, s), hno,
    iter_in_closed(N, step, seen, k, s, hcl, hs))

# ---------------------------------------------------------------------------
# Search-frontier closure invariant (FiniteOrbit.lean::scan_agrees `closed`)
# ---------------------------------------------------------------------------

def closed_or_cur_go(+N: Nat, +seen_full: FinLib.Vec(Bool, N), +cur: FinLib.At(N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          Bool.and(
            Logic.imp_bool(hs,
              Bool.or(FinLib.get(Bool, N, seen_full, nxt), FinLib.fin_eq(N, nxt, cur))),
            closed_or_cur_go(N, seen_full, cur, p, tstep, tseen))

# True iff every u in seen has step[u] in seen OR step[u] == cur.
# [impl->req~behavioral-past-verification~1]
def closed_or_cur(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N), +cur: FinLib.At(N)) -> Bool:
  closed_or_cur_go(N, seen, cur, N, step, seen)

def closed_or_cur_vec_false_go(+N: Nat, +seen_full: FinLib.Vec(Bool, N), +cur: FinLib.At(N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m)) ->
    {closed_or_cur_go(N, seen_full, cur, m, step_sub, Groups.vec_false(m)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match step_sub:
        case FinLib.Cell{_, tstep}:
          closed_or_cur_vec_false_go(N, seen_full, cur, p, tstep)

def closed_or_cur_vec_false(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N), +cur: FinLib.At(N)) ->
    {closed_or_cur(N, step, Groups.vec_false(N), cur) == True{} : Bool}:
  closed_or_cur_vec_false_go(N, Groups.vec_false(N), cur, N, step)

def or_seen_eq_to_seen(+N: Nat, +seen: FinLib.Vec(Bool, N),
    +cur: FinLib.At(N), +nxt: FinLib.At(N),
    +hcur: {FinLib.get(Bool, N, seen, cur) == True{} : Bool},
    +h: {Bool.or(FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, cur)) == True{} : Bool}) ->
    {FinLib.get(Bool, N, seen, nxt) == True{} : Bool}:
  Span.or_split_use(
    FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, cur),
    {FinLib.get(Bool, N, seen, nxt) == True{} : Bool}, h,
    hs => hs,
    heq =>
      +en: {nxt == cur : FinLib.At(N)} = FinLib.fin_eq_sound(N, nxt, cur, heq)
      %Equal.sym(FinLib.At(N), nxt, cur, en) : {FinLib.get(Bool, N, seen, _) == True{} : Bool}
      hcur)

def imp_or_seen_eq(+N: Nat, +seen: FinLib.Vec(Bool, N),
    +cur: FinLib.At(N), +nxt: FinLib.At(N), +hs: Bool,
    +hcur: {FinLib.get(Bool, N, seen, cur) == True{} : Bool},
    +h: {Logic.imp_bool(hs, Bool.or(FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, cur))) == True{} : Bool}) ->
    {Logic.imp_bool(hs, FinLib.get(Bool, N, seen, nxt)) == True{} : Bool}:
  match hs:
    case False{}: {==}
    case True{}: or_seen_eq_to_seen(N, seen, cur, nxt, hcur, h)

def closed_or_cur_to_closed_go(+N: Nat, +seen_full: FinLib.Vec(Bool, N), +cur: FinLib.At(N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m),
    +hcur: {FinLib.get(Bool, N, seen_full, cur) == True{} : Bool},
    +hcl: {closed_or_cur_go(N, seen_full, cur, m, step_sub, seen_sub) == True{} : Bool}) ->
    {closed_under_step_go(N, seen_full, m, step_sub, seen_sub) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          +bhd: Bool = Logic.imp_bool(hs,
            Bool.or(FinLib.get(Bool, N, seen_full, nxt), FinLib.fin_eq(N, nxt, cur)))
          Logic.and_join(
            Logic.imp_bool(hs, FinLib.get(Bool, N, seen_full, nxt)),
            closed_under_step_go(N, seen_full, p, tstep, tseen),
            imp_or_seen_eq(N, seen_full, cur, nxt, hs, hcur,
              Logic.and_left(bhd, closed_or_cur_go(N, seen_full, cur, p, tstep, tseen), hcl)),
            closed_or_cur_to_closed_go(N, seen_full, cur, p, tstep, tseen, hcur,
              Logic.and_right(bhd, closed_or_cur_go(N, seen_full, cur, p, tstep, tseen), hcl)))

def closed_or_cur_to_closed(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N), +cur: FinLib.At(N),
    +hcur: {FinLib.get(Bool, N, seen, cur) == True{} : Bool},
    +hcl: {closed_or_cur(N, step, seen, cur) == True{} : Bool}) ->
    {closed_under_step(N, step, seen) == True{} : Bool}:
  closed_or_cur_to_closed_go(N, seen, cur, N, step, seen, hcur, hcl)

def get_set_true_of_or_step(+N: Nat, +seen: FinLib.Vec(Bool, N),
    +s: FinLib.At(N), +nxt: FinLib.At(N), +eqb: Bool,
    +heqb: {FinLib.fin_eq(N, s, nxt) == eqb : Bool},
    +h: {Bool.or(FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, s)) == True{} : Bool}) ->
    {FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), nxt) == True{} : Bool}:
  match eqb:
    case True{}:
      +es: {s == nxt : FinLib.At(N)} = FinLib.fin_eq_sound(N, s, nxt, heqb)
      %es : {FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), _) == True{} : Bool}
      get_set_eq(Bool, N, seen, s, True{})
    case False{}:
      +hnxt: {FinLib.get(Bool, N, seen, nxt) == True{} : Bool} =
        Span.or_split_use(
          FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, s),
          {FinLib.get(Bool, N, seen, nxt) == True{} : Bool}, h,
          hv => hv,
          heq =>
            Logic.bool_absurd(
              Equal.trans(Bool, True{}, FinLib.fin_eq(N, s, nxt), False{},
                Equal.sym(Bool, FinLib.fin_eq(N, s, nxt), True{},
                  Equal.trans(Bool, FinLib.fin_eq(N, s, nxt), FinLib.fin_eq(N, nxt, s), True{},
                    Span.fin_eq_symm(N, s, nxt), heq)),
                heqb),
              {FinLib.get(Bool, N, seen, nxt) == True{} : Bool}))
      Equal.trans(Bool,
        FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), nxt),
        FinLib.get(Bool, N, seen, nxt), True{},
        get_set_neq(Bool, N, seen, s, nxt, True{}, heqb), hnxt)

def imp_weaken_full(+N: Nat, +seen: FinLib.Vec(Bool, N),
    +s: FinLib.At(N), +cur1: FinLib.At(N), +nxt: FinLib.At(N), +hs: Bool,
    +h: {Logic.imp_bool(hs, Bool.or(FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, s))) == True{} : Bool}) ->
    {Logic.imp_bool(hs, Bool.or(FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), nxt),
       FinLib.fin_eq(N, nxt, cur1))) == True{} : Bool}:
  match hs:
    case False{}: {==}
    case True{}:
      Logic.or_left_true(
        FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), nxt),
        FinLib.fin_eq(N, nxt, cur1),
        get_set_true_of_or_step(N, seen, s, nxt, FinLib.fin_eq(N, s, nxt), {==}, h))

def closed_or_cur_weaken_full(+N: Nat, +seen: FinLib.Vec(Bool, N),
    +s: FinLib.At(N), +cur1: FinLib.At(N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m),
    +hcl: {closed_or_cur_go(N, seen, s, m, step_sub, seen_sub) == True{} : Bool}) ->
    {closed_or_cur_go(N, FinLib.set(Bool, N, seen, s, True{}), cur1, m, step_sub, seen_sub) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          +bhd: Bool = Logic.imp_bool(hs,
            Bool.or(FinLib.get(Bool, N, seen, nxt), FinLib.fin_eq(N, nxt, s)))
          Logic.and_join(
            Logic.imp_bool(hs,
              Bool.or(FinLib.get(Bool, N, FinLib.set(Bool, N, seen, s, True{}), nxt),
                FinLib.fin_eq(N, nxt, cur1))),
            closed_or_cur_go(N, FinLib.set(Bool, N, seen, s, True{}), cur1, p, tstep, tseen),
            imp_weaken_full(N, seen, s, cur1, nxt, hs,
              Logic.and_left(bhd, closed_or_cur_go(N, seen, s, p, tstep, tseen), hcl)),
            closed_or_cur_weaken_full(N, seen, s, cur1, p, tstep, tseen,
              Logic.and_right(bhd, closed_or_cur_go(N, seen, s, p, tstep, tseen), hcl)))

def closed_or_cur_set_sub(+N: Nat, +seen1: FinLib.Vec(Bool, N), +cur1: FinLib.At(N),
    +m: Nat, +step_sub: FinLib.Vec(FinLib.At(N), m), +seen_sub: FinLib.Vec(Bool, m),
    +i: FinLib.At(m),
    +hstep: {FinLib.get(FinLib.At(N), m, step_sub, i) == cur1 : FinLib.At(N)},
    +hcl: {closed_or_cur_go(N, seen1, cur1, m, step_sub, seen_sub) == True{} : Bool}) ->
    {closed_or_cur_go(N, seen1, cur1, m, step_sub,
       FinLib.set(Bool, m, seen_sub, i, True{})) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {closed_or_cur_go(N, seen1, cur1, 0n, step_sub,
           FinLib.set(Bool, 0n, seen_sub, i, True{})) == True{} : Bool}, i)
    case 1n+p:
      match step_sub seen_sub:
        case FinLib.Cell{nxt, tstep} FinLib.Cell{hs, tseen}:
          match i:
            case FinLib.ZeroIndex{}:
              +bhd: Bool = Logic.imp_bool(hs,
                Bool.or(FinLib.get(Bool, N, seen1, nxt), FinLib.fin_eq(N, nxt, cur1)))
              Logic.and_join(
                Bool.or(FinLib.get(Bool, N, seen1, nxt), FinLib.fin_eq(N, nxt, cur1)),
                closed_or_cur_go(N, seen1, cur1, p, tstep, tseen),
                Logic.or_right_true(FinLib.get(Bool, N, seen1, nxt), FinLib.fin_eq(N, nxt, cur1),
                  FinLib.fin_eq_complete(N, nxt, cur1, hstep)),
                Logic.and_right(bhd, closed_or_cur_go(N, seen1, cur1, p, tstep, tseen), hcl))
            case FinLib.NextIndex{j}:
              +bhd: Bool = Logic.imp_bool(hs,
                Bool.or(FinLib.get(Bool, N, seen1, nxt), FinLib.fin_eq(N, nxt, cur1)))
              Logic.and_join(bhd,
                closed_or_cur_go(N, seen1, cur1, p, tstep, FinLib.set(Bool, p, tseen, j, True{})),
                Logic.and_left(bhd, closed_or_cur_go(N, seen1, cur1, p, tstep, tseen), hcl),
                closed_or_cur_set_sub(N, seen1, cur1, p, tstep, tseen, j, hstep,
                  Logic.and_right(bhd, closed_or_cur_go(N, seen1, cur1, p, tstep, tseen), hcl)))

def closed_or_cur_step(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hcl: {closed_or_cur(N, step, seen, s) == True{} : Bool}) ->
    {closed_or_cur(N, step, FinLib.set(Bool, N, seen, s, True{}),
       FinLib.get(FinLib.At(N), N, step, s)) == True{} : Bool}:
  +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, s, True{})
  +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, step, s)
  closed_or_cur_set_sub(N, seen1, s1, N, step, seen, s, {==},
    closed_or_cur_weaken_full(N, seen, s, s1, N, step, seen, hcl))

# ---------------------------------------------------------------------------
# Cycle-detecting reachable-orbit search & Law 9 (orbit_scan_agrees)
# ---------------------------------------------------------------------------

def scan_reachable_go(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +bs: Bool, +as: Bool, +vis: Bool) -> Bool:
  match fuel:
    case 0n: bs
    case 1n+f:
      match bs as vis:
        case True{} _ _: True{}
        case False{} False{} _: False{}
        case False{} True{} True{}: False{}
        case False{} True{} False{}:
          +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, s, True{})
          +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
          scan_reachable_go(N, tbl, f, seen1, s1,
            FinLib.get(Bool, N, tbl_b(N, tbl), s1),
            FinLib.get(Bool, N, tbl_a(N, tbl), s1),
            FinLib.get(Bool, N, seen1, s1))

# Cycle-detecting reachable-orbit search (Clafer/Behavioral/FiniteOrbit.lean::scanReachable).
# Stops immediately upon finding b[s], failing a[s], or revisiting a state in seen.
# [impl->req~behavioral-past-verification~1]
def scan_reachable(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N)) -> Bool:
  scan_reachable_go(N, tbl, fuel, seen, s,
    FinLib.get(Bool, N, tbl_b(N, tbl), s),
    FinLib.get(Bool, N, tbl_a(N, tbl), s),
    FinLib.get(Bool, N, seen, s))

# [impl->req~behavioral-past-verification~1]
def until_tbl(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N)) -> Bool:
  scan_reachable(N, tbl, N, Groups.vec_false(N), s)

# [impl->req~behavioral-finite-checker~1]
def eventually_tbl(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +b: FinLib.Vec(Bool, N), +s: FinLib.At(N)) -> Bool:
  until_tbl(N, OrbitTable{step, vec_true(N), b}, s)

# [impl->req~behavioral-finite-checker~1]
def always_tbl(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +a: FinLib.Vec(Bool, N), +s: FinLib.At(N)) -> Bool:
  Bool.not(eventually_tbl(N, step, vec_not(N, a), s))

# Constructive Data-first refutation witness for UntilWit.
# [impl->req~behavioral-past-verification~1]
type NoUntilWit<-N: Nat, -tbl: OrbitTable<N>, -s: FinLib.At(N)> is Data:
  NoUntilFail{
    +hb: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == False{} : Bool},
    +ha: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == False{} : Bool}
  }
  NoUntilCycle{
    +inv: FinLib.Vec(Bool, N),
    +hs: {FinLib.get(Bool, N, inv, s) == True{} : Bool},
    +hcl: {closed_under_step(N, tbl_step(N, tbl), inv) == True{} : Bool},
    +hno: {all_b_false_on(N, tbl_b(N, tbl), inv) == True{} : Bool}
  }
  NoUntilStep{
    +hb: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == False{} : Bool},
    +rest: NoUntilWit<N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>
  }

def bool_true_false_empty(+b: Bool,
    ht: {b == True{} : Bool}, hf: {b == False{} : Bool}) -> Empty:
  Logic.true_eq_false_empty(
    Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, ht), hf))

def no_until_wit_absurd_go(+k: Nat, +N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +r: NoUntilWit<N, tbl, s>, +w: UntilWit<N, tbl, s>,
    +hk: {wit_len(N, tbl, s, w) == k : Nat}) -> Empty:
  match k r w:
    case _ NoUntilFail{hb, _} UBase{hbt}:
      bool_true_false_empty(FinLib.get(Bool, N, tbl_b(N, tbl), s), hbt, hb)
    case _ NoUntilFail{_, ha} UStep{hat, _}:
      bool_true_false_empty(FinLib.get(Bool, N, tbl_a(N, tbl), s), hat, ha)
    case _ NoUntilCycle{inv, hs, hcl, hno} _:
      +kw: Nat = wit_len(N, tbl, s, w)
      bool_true_false_empty(
        FinLib.get(Bool, N, tbl_b(N, tbl), iter_step(N, tbl_step(N, tbl), kw, s)),
        until_wit_b_true(N, tbl, s, w),
        orbit_no_goal_of_closed(N, tbl_step(N, tbl), tbl_b(N, tbl), inv, kw, s, hs, hcl, hno))
    case _ NoUntilStep{hb, _} UBase{hbt}:
      bool_true_false_empty(FinLib.get(Bool, N, tbl_b(N, tbl), s), hbt, hb)
    case 0n NoUntilStep{_, _} UStep{_, rest}:
      NatLib.nat_zero_succ_empty(
        wit_len(N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s), rest),
        Equal.sym(Nat,
          1n+wit_len(N, tbl, FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s), rest), 0n, hk))
    case 1n+kp NoUntilStep{_, rrest} UStep{_, wrest}:
      +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
      no_until_wit_absurd_go(kp, N, tbl, s1, rrest, wrest,
        NatLib.nat_succ_inj(wit_len(N, tbl, s1, wrest), kp, hk))

# [proof->req~behavioral-past-verification~1]
def no_until_wit_absurd(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +r: NoUntilWit<N, tbl, s>, +w: UntilWit<N, tbl, s>) -> Empty:
  no_until_wit_absurd_go(wit_len(N, tbl, s, w), N, tbl, s, r, w, {==})

# Data-first decision certificate tying scan_reachable directly to UntilWit / NoUntilWit.
# [impl->req~behavioral-past-verification~1]
type ScanVerdict<-N: Nat, -tbl: OrbitTable<N>, -fuel: Nat,
    -seen: FinLib.Vec(Bool, N), -s: FinLib.At(N)> is Data:
  ScanTrue{
    +heq: {scan_reachable(N, tbl, fuel, seen, s) == True{} : Bool},
    +wit: UntilWit<N, tbl, s>
  }
  ScanFalse{
    +heq: {scan_reachable(N, tbl, fuel, seen, s) == False{} : Bool},
    +refute: NoUntilWit<N, tbl, s>
  }

def scan_sound_go(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +bs: Bool, +as: Bool, +vis: Bool,
    +hbs: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == bs : Bool},
    +has: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == as : Bool},
    +hvis: {FinLib.get(Bool, N, seen, s) == vis : Bool},
    +h: {scan_reachable_go(N, tbl, fuel, seen, s, bs, as, vis) == True{} : Bool}) ->
    UntilWit<N, tbl, s>:
  match fuel:
    case 0n:
      UBase{Equal.trans(Bool, FinLib.get(Bool, N, tbl_b(N, tbl), s), bs, True{}, hbs, h)}
    case 1n+f:
      match bs as vis:
        case True{} _ _: UBase{hbs}
        case False{} False{} _: Logic.false_eq_true_absurd(h, UntilWit<N, tbl, s>)
        case False{} True{} True{}: Logic.false_eq_true_absurd(h, UntilWit<N, tbl, s>)
        case False{} True{} False{}:
          +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, s, True{})
          +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
          UStep{has,
            scan_sound_go(N, tbl, f, seen1, s1,
              FinLib.get(Bool, N, tbl_b(N, tbl), s1),
              FinLib.get(Bool, N, tbl_a(N, tbl), s1),
              FinLib.get(Bool, N, seen1, s1), {==}, {==}, {==}, h)}

# Unconditional soundness of scan_reachable (requires no frontier invariants).
# [proof->req~behavioral-past-verification~1]
def scan_reachable_sound(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +h: {scan_reachable(N, tbl, fuel, seen, s) == True{} : Bool}) ->
    UntilWit<N, tbl, s>:
  scan_sound_go(N, tbl, fuel, seen, s,
    FinLib.get(Bool, N, tbl_b(N, tbl), s),
    FinLib.get(Bool, N, tbl_a(N, tbl), s),
    FinLib.get(Bool, N, seen, s), {==}, {==}, {==}, h)

def scan_step_eq(+N: Nat, +tbl: OrbitTable<N>, +f: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hbs: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == False{} : Bool},
    +has: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
    +hvis: {FinLib.get(Bool, N, seen, s) == False{} : Bool}) ->
    {scan_reachable(N, tbl, 1n+f, seen, s) ==
     scan_reachable(N, tbl, f, FinLib.set(Bool, N, seen, s, True{}),
       FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)) : Bool}:
  +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, s, True{})
  +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
  %Equal.sym(Bool, FinLib.get(Bool, N, tbl_b(N, tbl), s), False{}, hbs) :
    {scan_reachable_go(N, tbl, 1n+f, seen, s, _,
       FinLib.get(Bool, N, tbl_a(N, tbl), s), FinLib.get(Bool, N, seen, s)) ==
     scan_reachable(N, tbl, f, seen1, s1) : Bool}
  %Equal.sym(Bool, FinLib.get(Bool, N, tbl_a(N, tbl), s), True{}, has) :
    {scan_reachable_go(N, tbl, 1n+f, seen, s, False{}, _,
       FinLib.get(Bool, N, seen, s)) ==
     scan_reachable(N, tbl, f, seen1, s1) : Bool}
  %Equal.sym(Bool, FinLib.get(Bool, N, seen, s), False{}, hvis) :
    {scan_reachable_go(N, tbl, 1n+f, seen, s, False{}, True{}, _) ==
     scan_reachable(N, tbl, f, seen1, s1) : Bool}
  {==}

def lift_scan_verdict(+N: Nat, +tbl: OrbitTable<N>, +f: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hbs: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == False{} : Bool},
    +has: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == True{} : Bool},
    +hvis: {FinLib.get(Bool, N, seen, s) == False{} : Bool},
    v: ScanVerdict<N, tbl, f, FinLib.set(Bool, N, seen, s, True{}),
         FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)>) ->
    ScanVerdict<N, tbl, 1n+f, seen, s>:
  match v:
    case ScanTrue{heq1, wit1}:
      ScanTrue{
        Equal.trans(Bool, scan_reachable(N, tbl, 1n+f, seen, s),
          scan_reachable(N, tbl, f, FinLib.set(Bool, N, seen, s, True{}),
            FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)), True{},
          scan_step_eq(N, tbl, f, seen, s, hbs, has, hvis), heq1),
        UStep{has, wit1}}
    case ScanFalse{heq1, ref1}:
      ScanFalse{
        Equal.trans(Bool, scan_reachable(N, tbl, 1n+f, seen, s),
          scan_reachable(N, tbl, f, FinLib.set(Bool, N, seen, s, True{}),
            FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)), False{},
          scan_step_eq(N, tbl, f, seen, s, hbs, has, hvis), heq1),
        NoUntilStep{hbs, ref1}}

def budget_step(+N: Nat, +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N), +f: Nat,
    +hvis: {FinLib.get(Bool, N, seen, s) == False{} : Bool},
    +hbud: NatLib.Le(N, Nat.add(FinLib.count_true(N, seen), 1n+f))) ->
    NatLib.Le(N, Nat.add(FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})), f)):
  +e1: {Nat.add(FinLib.count_true(N, seen), 1n+f) ==
        1n+Nat.add(FinLib.count_true(N, seen), f) : Nat} =
    NatLib.add_succ_r(FinLib.count_true(N, seen), f)
  +e2: {Nat.add(FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})), f) ==
        1n+Nat.add(FinLib.count_true(N, seen), f) : Nat} =
    Equal.cong(Nat, Nat, k => Nat.add(k, f),
      FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})),
      1n+FinLib.count_true(N, seen),
      count_true_set_true(N, seen, s, hvis))
  +eq: {Nat.add(FinLib.count_true(N, seen), 1n+f) ==
        Nat.add(FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})), f) : Nat} =
    Equal.trans(Nat,
      Nat.add(FinLib.count_true(N, seen), 1n+f),
      1n+Nat.add(FinLib.count_true(N, seen), f),
      Nat.add(FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})), f),
      e1,
      Equal.sym(Nat,
        Nat.add(FinLib.count_true(N, FinLib.set(Bool, N, seen, s, True{})), f),
        1n+Nat.add(FinLib.count_true(N, seen), f), e2))
  %eq : NatLib.Le(N, _)
  hbud

def scan_agrees_go(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +bs: Bool, +as: Bool, +vis: Bool,
    +hbs: {FinLib.get(Bool, N, tbl_b(N, tbl), s) == bs : Bool},
    +has: {FinLib.get(Bool, N, tbl_a(N, tbl), s) == as : Bool},
    +hvis: {FinLib.get(Bool, N, seen, s) == vis : Bool},
    +hcl: {closed_or_cur(N, tbl_step(N, tbl), seen, s) == True{} : Bool},
    +hno: {all_b_false_on(N, tbl_b(N, tbl), seen) == True{} : Bool},
    +hbud: NatLib.Le(N, Nat.add(FinLib.count_true(N, seen), fuel))) ->
    ScanVerdict<N, tbl, fuel, seen, s>:
  match fuel:
    case 0n:
      match bs vis:
        case True{} _:
          ScanTrue{hbs, UBase{hbs}}
        case False{} True{}:
          ScanFalse{hbs,
            NoUntilCycle{seen, hvis,
              closed_or_cur_to_closed(N, tbl_step(N, tbl), seen, s, hvis, hcl), hno}}
        case False{} False{}:
          +hlt: NatLib.Lt(FinLib.count_true(N, seen), N) =
            count_true_lt_of_false(N, seen, s, hvis)
          +hle: NatLib.Le(N, FinLib.count_true(N, seen)) =
            %NatLib.add_zero_r(FinLib.count_true(N, seen)) : NatLib.Le(N, _)
            hbud
          lt_irrefl(FinLib.count_true(N, seen),
            NatLib.le_trans(1n+FinLib.count_true(N, seen), N, FinLib.count_true(N, seen), hlt, hle),
            ScanVerdict<N, tbl, 0n, seen, s>)
    case 1n+f:
      match bs as vis:
        case True{} _ _:
          +heq: {scan_reachable(N, tbl, 1n+f, seen, s) == True{} : Bool} =
            %Equal.sym(Bool, FinLib.get(Bool, N, tbl_b(N, tbl), s), True{}, hbs) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, _,
                 FinLib.get(Bool, N, tbl_a(N, tbl), s), FinLib.get(Bool, N, seen, s)) == True{} : Bool}
            {==}
          ScanTrue{heq, UBase{hbs}}
        case False{} False{} _:
          +heq: {scan_reachable(N, tbl, 1n+f, seen, s) == False{} : Bool} =
            %Equal.sym(Bool, FinLib.get(Bool, N, tbl_b(N, tbl), s), False{}, hbs) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, _,
                 FinLib.get(Bool, N, tbl_a(N, tbl), s), FinLib.get(Bool, N, seen, s)) == False{} : Bool}
            %Equal.sym(Bool, FinLib.get(Bool, N, tbl_a(N, tbl), s), False{}, has) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, False{}, _,
                 FinLib.get(Bool, N, seen, s)) == False{} : Bool}
            {==}
          ScanFalse{heq, NoUntilFail{hbs, has}}
        case False{} True{} True{}:
          +heq: {scan_reachable(N, tbl, 1n+f, seen, s) == False{} : Bool} =
            %Equal.sym(Bool, FinLib.get(Bool, N, tbl_b(N, tbl), s), False{}, hbs) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, _,
                 FinLib.get(Bool, N, tbl_a(N, tbl), s), FinLib.get(Bool, N, seen, s)) == False{} : Bool}
            %Equal.sym(Bool, FinLib.get(Bool, N, tbl_a(N, tbl), s), True{}, has) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, False{}, _,
                 FinLib.get(Bool, N, seen, s)) == False{} : Bool}
            %Equal.sym(Bool, FinLib.get(Bool, N, seen, s), True{}, hvis) :
              {scan_reachable_go(N, tbl, 1n+f, seen, s, False{}, True{}, _) == False{} : Bool}
            {==}
          ScanFalse{heq,
            NoUntilCycle{seen, hvis,
              closed_or_cur_to_closed(N, tbl_step(N, tbl), seen, s, hvis, hcl), hno}}
        case False{} True{} False{}:
          +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, s, True{})
          +s1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, tbl_step(N, tbl), s)
          lift_scan_verdict(N, tbl, f, seen, s, hbs, has, hvis,
            scan_agrees_go(N, tbl, f, seen1, s1,
              FinLib.get(Bool, N, tbl_b(N, tbl), s1),
              FinLib.get(Bool, N, tbl_a(N, tbl), s1),
              FinLib.get(Bool, N, seen1, s1), {==}, {==}, {==},
              closed_or_cur_step(N, tbl_step(N, tbl), seen, s, hcl),
              all_b_false_set(N, tbl_b(N, tbl), seen, s, hno, hbs),
              budget_step(N, seen, s, f, hvis, hbud)))

# Law 9: constructive agreement of cycle-detecting reachable-orbit search
# with unbounded UntilWit (soundness + completeness via elementary pigeonhole).
# [proof->req~behavioral-past-verification~1]
def orbit_scan_agrees(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hcl: {closed_or_cur(N, tbl_step(N, tbl), seen, s) == True{} : Bool},
    +hno: {all_b_false_on(N, tbl_b(N, tbl), seen) == True{} : Bool},
    +hbud: NatLib.Le(N, Nat.add(FinLib.count_true(N, seen), fuel))) ->
    ScanVerdict<N, tbl, fuel, seen, s>:
  scan_agrees_go(N, tbl, fuel, seen, s,
    FinLib.get(Bool, N, tbl_b(N, tbl), s),
    FinLib.get(Bool, N, tbl_a(N, tbl), s),
    FinLib.get(Bool, N, seen, s), {==}, {==}, {==}, hcl, hno, hbud)

def scan_complete_use(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +w: UntilWit<N, tbl, s>, v: ScanVerdict<N, tbl, fuel, seen, s>) ->
    {scan_reachable(N, tbl, fuel, seen, s) == True{} : Bool}:
  match v:
    case ScanTrue{heq, _}: heq
    case ScanFalse{_, ref}:
      Empty.absurd({scan_reachable(N, tbl, fuel, seen, s) == True{} : Bool},
        no_until_wit_absurd(N, tbl, s, ref, w))

# [proof->req~behavioral-past-verification~1]
def scan_reachable_complete(+N: Nat, +tbl: OrbitTable<N>, +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +hcl: {closed_or_cur(N, tbl_step(N, tbl), seen, s) == True{} : Bool},
    +hno: {all_b_false_on(N, tbl_b(N, tbl), seen) == True{} : Bool},
    +hbud: NatLib.Le(N, Nat.add(FinLib.count_true(N, seen), fuel)),
    +w: UntilWit<N, tbl, s>) ->
    {scan_reachable(N, tbl, fuel, seen, s) == True{} : Bool}:
  scan_complete_use(N, tbl, fuel, seen, s, w,
    orbit_scan_agrees(N, tbl, fuel, seen, s, hcl, hno, hbud))

def until_tbl_budget(+N: Nat) ->
    NatLib.Le(N, Nat.add(FinLib.count_true(N, Groups.vec_false(N)), N)):
  %Equal.sym(Nat, FinLib.count_true(N, Groups.vec_false(N)), 0n, Groups.count_true_vec_false(N)) :
    NatLib.Le(N, Nat.add(_, N))
  NatLib.le_refl(N)

# [proof->req~behavioral-past-verification~1]
def until_tbl_agrees(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N)) ->
    ScanVerdict<N, tbl, N, Groups.vec_false(N), s>:
  orbit_scan_agrees(N, tbl, N, Groups.vec_false(N), s,
    closed_or_cur_vec_false(N, tbl_step(N, tbl), s),
    all_b_false_vec_false(N, tbl_b(N, tbl)),
    until_tbl_budget(N))

# [proof->req~behavioral-past-verification~1]
def until_tbl_sound(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +h: {until_tbl(N, tbl, s) == True{} : Bool}) -> UntilWit<N, tbl, s>:
  scan_reachable_sound(N, tbl, N, Groups.vec_false(N), s, h)

# [proof->req~behavioral-past-verification~1]
def until_tbl_complete(+N: Nat, +tbl: OrbitTable<N>, +s: FinLib.At(N),
    +w: UntilWit<N, tbl, s>) -> {until_tbl(N, tbl, s) == True{} : Bool}:
  scan_complete_use(N, tbl, N, Groups.vec_false(N), s, w, until_tbl_agrees(N, tbl, s))

def eventually_wit_of_k(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +b: FinLib.Vec(Bool, N), +k: Nat, +s: FinLib.At(N),
    +hb: {FinLib.get(Bool, N, b, iter_step(N, step, k, s)) == True{} : Bool}) ->
    UntilWit<N, OrbitTable{step, vec_true(N), b}, s>:
  match k:
    case 0n: UBase{hb}
    case 1n+kp:
      UStep{get_vec_true(N, s),
        eventually_wit_of_k(N, step, b, kp, FinLib.get(FinLib.At(N), N, step, s), hb)}

def always_tbl_at_step(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +a: FinLib.Vec(Bool, N), +s: FinLib.At(N), +k: Nat,
    +hev_f: {eventually_tbl(N, step, vec_not(N, a), s) == False{} : Bool},
    +av: Bool, +hav: {FinLib.get(Bool, N, a, iter_step(N, step, k, s)) == av : Bool}) ->
    {FinLib.get(Bool, N, a, iter_step(N, step, k, s)) == True{} : Bool}:
  match av:
    case True{}: hav
    case False{}:
      +hnot: {FinLib.get(Bool, N, vec_not(N, a), iter_step(N, step, k, s)) == True{} : Bool} =
        Equal.trans(Bool,
          FinLib.get(Bool, N, vec_not(N, a), iter_step(N, step, k, s)),
          Bool.not(FinLib.get(Bool, N, a, iter_step(N, step, k, s))), True{},
          get_vec_not(N, a, iter_step(N, step, k, s)),
          Equal.cong(Bool, Bool, Bool.not,
            FinLib.get(Bool, N, a, iter_step(N, step, k, s)), False{}, hav))
      +hev_t: {eventually_tbl(N, step, vec_not(N, a), s) == True{} : Bool} =
        until_tbl_complete(N, OrbitTable{step, vec_true(N), vec_not(N, a)}, s,
          eventually_wit_of_k(N, step, vec_not(N, a), k, s, hnot))
      Empty.absurd({FinLib.get(Bool, N, a, iter_step(N, step, k, s)) == True{} : Bool},
        bool_true_false_empty(eventually_tbl(N, step, vec_not(N, a), s), hev_t, hev_f))

# [proof->req~behavioral-finite-checker~1]
def always_tbl_at(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +a: FinLib.Vec(Bool, N), +s: FinLib.At(N),
    +halw: {always_tbl(N, step, a, s) == True{} : Bool}, +k: Nat) ->
    {FinLib.get(Bool, N, a, iter_step(N, step, k, s)) == True{} : Bool}:
  always_tbl_at_step(N, step, a, s, k,
    Logic.not_true_to_false(eventually_tbl(N, step, vec_not(N, a), s), halw),
    FinLib.get(Bool, N, a, iter_step(N, step, k, s)), {==})

# ---------------------------------------------------------------------------
# Constructive finite-orbit pigeonhole & Law 10 (orbit_representative)
# ---------------------------------------------------------------------------

def seen_times_ok_over(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +bound: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +m: Nat, +us: FinLib.Vec(FinLib.At(N), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match us:
        case FinLib.Cell{u, tu}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, N, seen, u),
              Bool.and(
                FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                NatLib.is_lt(FinLib.get(Nat, N, times, u), bound))),
            seen_times_ok_over(N, step, s, bound, seen, times, p, tu))

def seen_times_ok(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +bound: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N)) -> Bool:
  seen_times_ok_over(N, step, s, bound, seen, times, N, FinLib.indices(N))

def seen_times_ok_init_over(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +times: FinLib.Vec(Nat, N),
    +m: Nat, +us: FinLib.Vec(FinLib.At(N), m)) ->
    {seen_times_ok_over(N, step, s, 0n, Groups.vec_false(N), times, m, us) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match us:
        case FinLib.Cell{u, tu}:
          +bhd: Bool = Logic.imp_bool(FinLib.get(Bool, N, Groups.vec_false(N), u),
            Bool.and(
              FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
              NatLib.is_lt(FinLib.get(Nat, N, times, u), 0n)))
          +ehd: {bhd == True{} : Bool} =
            %Equal.sym(Bool, FinLib.get(Bool, N, Groups.vec_false(N), u), False{},
               get_vec_false(N, u)) :
              {Logic.imp_bool(_,
                 Bool.and(
                   FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                   NatLib.is_lt(FinLib.get(Nat, N, times, u), 0n))) == True{} : Bool}
            {==}
          Logic.and_join(bhd,
            seen_times_ok_over(N, step, s, 0n, Groups.vec_false(N), times, p, tu),
            ehd, seen_times_ok_init_over(N, step, s, times, p, tu))

type SeenEntry<-N: Nat, -step: FinLib.Vec(FinLib.At(N), N), -s: FinLib.At(N),
    -bound: Nat, -times: FinLib.Vec(Nat, N), -u: FinLib.At(N)> is Data:
  SeenEntry{
    +heq: {iter_step(N, step, FinLib.get(Nat, N, times, u), s) == u : FinLib.At(N)},
    +hlt: NatLib.Lt(FinLib.get(Nat, N, times, u), bound)
  }

def seen_entry_heq(-N: Nat, -step: FinLib.Vec(FinLib.At(N), N), -s: FinLib.At(N),
    -bound: Nat, -times: FinLib.Vec(Nat, N), -u: FinLib.At(N),
    e: SeenEntry<N, step, s, bound, times, u>) ->
    {iter_step(N, step, FinLib.get(Nat, N, times, u), s) == u : FinLib.At(N)}:
  match e:
    case SeenEntry{heq, _}: heq

def seen_entry_hlt(-N: Nat, -step: FinLib.Vec(FinLib.At(N), N), -s: FinLib.At(N),
    -bound: Nat, -times: FinLib.Vec(Nat, N), -u: FinLib.At(N),
    e: SeenEntry<N, step, s, bound, times, u>) ->
    NatLib.Lt(FinLib.get(Nat, N, times, u), bound):
  match e:
    case SeenEntry{_, hlt}: hlt

def seen_times_ok_at_over(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +bound: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +m: Nat, +us: FinLib.Vec(FinLib.At(N), m), +u: FinLib.At(N),
    +hmem: {Span.vec_mem_fin(N, m, u, us) == True{} : Bool},
    +hok: {seen_times_ok_over(N, step, s, bound, seen, times, m, us) == True{} : Bool},
    +hu: {FinLib.get(Bool, N, seen, u) == True{} : Bool}) ->
    SeenEntry<N, step, s, bound, times, u>:
  match m:
    case 0n: Logic.false_eq_true_absurd(hmem, SeenEntry<N, step, s, bound, times, u>)
    case 1n+p:
      match us:
        case FinLib.Cell{hd, tl}:
          +bhd: Bool = Logic.imp_bool(FinLib.get(Bool, N, seen, hd),
            Bool.and(
              FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd),
              NatLib.is_lt(FinLib.get(Nat, N, times, hd), bound)))
          Span.or_split_use(FinLib.fin_eq(N, u, hd), Span.vec_mem_fin(N, p, u, tl),
            SeenEntry<N, step, s, bound, times, u>, hmem,
            heq =>
              +eu: {u == hd : FinLib.At(N)} = FinLib.fin_eq_sound(N, u, hd, heq)
              +hhd_seen: {FinLib.get(Bool, N, seen, hd) == True{} : Bool} =
                %eu : {FinLib.get(Bool, N, seen, _) == True{} : Bool}
                hu
              +hpair: {Bool.and(
                         FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd),
                         NatLib.is_lt(FinLib.get(Nat, N, times, hd), bound)) == True{} : Bool} =
                Logic.imp_sound(FinLib.get(Bool, N, seen, hd),
                  Bool.and(
                    FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd),
                    NatLib.is_lt(FinLib.get(Nat, N, times, hd), bound)),
                  Logic.and_left(bhd, seen_times_ok_over(N, step, s, bound, seen, times, p, tl), hok),
                  hhd_seen)
              +entry_hd: SeenEntry<N, step, s, bound, times, hd> =
                SeenEntry{
                  FinLib.fin_eq_sound(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd,
                    Logic.and_left(
                      FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd),
                      NatLib.is_lt(FinLib.get(Nat, N, times, hd), bound), hpair)),
                  Logic.and_right(
                    FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, hd), s), hd),
                    NatLib.is_lt(FinLib.get(Nat, N, times, hd), bound), hpair)}
              %Equal.sym(FinLib.At(N), u, hd, eu) : SeenEntry<N, step, s, bound, times, _>
              entry_hd,
            hrest =>
              seen_times_ok_at_over(N, step, s, bound, seen, times, p, tl, u, hrest,
                Logic.and_right(bhd, seen_times_ok_over(N, step, s, bound, seen, times, p, tl), hok),
                hu))

def seen_times_step_cell(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +bound: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +x: FinLib.At(N), +u: FinLib.At(N), +eqb: Bool,
    +heqb: {FinLib.fin_eq(N, x, u) == eqb : Bool},
    +hcur: {iter_step(N, step, bound, s) == x : FinLib.At(N)},
    +hold: {Logic.imp_bool(FinLib.get(Bool, N, seen, u),
              Bool.and(
                FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                NatLib.is_lt(FinLib.get(Nat, N, times, u), bound))) == True{} : Bool}) ->
    {Logic.imp_bool(FinLib.get(Bool, N, FinLib.set(Bool, N, seen, x, True{}), u),
       Bool.and(
         FinLib.fin_eq(N,
           iter_step(N, step, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), u), s), u),
         NatLib.is_lt(FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), u), 1n+bound))) ==
     True{} : Bool}:
  match eqb:
    case True{}:
      +exu: {x == u : FinLib.At(N)} = FinLib.fin_eq_sound(N, x, u, heqb)
      %exu :
        {Logic.imp_bool(FinLib.get(Bool, N, FinLib.set(Bool, N, seen, x, True{}), _),
           Bool.and(
             FinLib.fin_eq(N,
               iter_step(N, step, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), _), s), _),
             NatLib.is_lt(FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), _), 1n+bound))) ==
         True{} : Bool}
      +etm: {FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), x) == bound : Nat} =
        get_set_eq(Nat, N, times, x, bound)
      %Equal.sym(Bool, FinLib.get(Bool, N, FinLib.set(Bool, N, seen, x, True{}), x), True{},
         get_set_eq(Bool, N, seen, x, True{})) :
        {Logic.imp_bool(_,
           Bool.and(
             FinLib.fin_eq(N,
               iter_step(N, step, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), x), s), x),
             NatLib.is_lt(FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), x), 1n+bound))) ==
         True{} : Bool}
      %Equal.sym(Nat, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), x), bound, etm) :
        {Bool.and(
           FinLib.fin_eq(N, iter_step(N, step, _, s), x),
           NatLib.is_lt(_, 1n+bound)) == True{} : Bool}
      Logic.and_join(
        FinLib.fin_eq(N, iter_step(N, step, bound, s), x),
        NatLib.is_lt(bound, 1n+bound),
        FinLib.fin_eq_complete(N, iter_step(N, step, bound, s), x, hcur),
        NatLib.le_refl(1n+bound))
    case False{}:
      %Equal.sym(Bool, FinLib.get(Bool, N, FinLib.set(Bool, N, seen, x, True{}), u),
         FinLib.get(Bool, N, seen, u), get_set_neq(Bool, N, seen, x, u, True{}, heqb)) :
        {Logic.imp_bool(_,
           Bool.and(
             FinLib.fin_eq(N,
               iter_step(N, step, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), u), s), u),
             NatLib.is_lt(FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), u), 1n+bound))) ==
         True{} : Bool}
      %Equal.sym(Nat, FinLib.get(Nat, N, FinLib.set(Nat, N, times, x, bound), u),
         FinLib.get(Nat, N, times, u), get_set_neq(Nat, N, times, x, u, bound, heqb)) :
        {Logic.imp_bool(FinLib.get(Bool, N, seen, u),
           Bool.and(
             FinLib.fin_eq(N, iter_step(N, step, _, s), u),
             NatLib.is_lt(_, 1n+bound))) == True{} : Bool}
      Logic.imp_complete(FinLib.get(Bool, N, seen, u),
        Bool.and(
          FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
          NatLib.is_lt(FinLib.get(Nat, N, times, u), 1n+bound)),
        hsu =>
          +hp: {Bool.and(
                  FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                  NatLib.is_lt(FinLib.get(Nat, N, times, u), bound)) == True{} : Bool} =
            Logic.imp_sound(FinLib.get(Bool, N, seen, u),
              Bool.and(
                FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                NatLib.is_lt(FinLib.get(Nat, N, times, u), bound)),
              hold, hsu)
          Logic.and_join(
            FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
            NatLib.is_lt(FinLib.get(Nat, N, times, u), 1n+bound),
            Logic.and_left(
              FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
              NatLib.is_lt(FinLib.get(Nat, N, times, u), bound), hp),
            Span.le_step_r(1n+FinLib.get(Nat, N, times, u), bound,
              Logic.and_right(
                FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
                NatLib.is_lt(FinLib.get(Nat, N, times, u), bound), hp))))

def seen_times_ok_step_over(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), +bound: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +x: FinLib.At(N), +hcur: {iter_step(N, step, bound, s) == x : FinLib.At(N)},
    +m: Nat, +us: FinLib.Vec(FinLib.At(N), m),
    +hok: {seen_times_ok_over(N, step, s, bound, seen, times, m, us) == True{} : Bool}) ->
    {seen_times_ok_over(N, step, s, 1n+bound,
       FinLib.set(Bool, N, seen, x, True{}),
       FinLib.set(Nat, N, times, x, bound), m, us) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match us:
        case FinLib.Cell{u, tu}:
          +bhd_old: Bool = Logic.imp_bool(FinLib.get(Bool, N, seen, u),
            Bool.and(
              FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times, u), s), u),
              NatLib.is_lt(FinLib.get(Nat, N, times, u), bound)))
          +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, x, True{})
          +times1: FinLib.Vec(Nat, N) = FinLib.set(Nat, N, times, x, bound)
          +bhd_new: Bool = Logic.imp_bool(FinLib.get(Bool, N, seen1, u),
            Bool.and(
              FinLib.fin_eq(N, iter_step(N, step, FinLib.get(Nat, N, times1, u), s), u),
              NatLib.is_lt(FinLib.get(Nat, N, times1, u), 1n+bound)))
          Logic.and_join(bhd_new,
            seen_times_ok_over(N, step, s, 1n+bound, seen1, times1, p, tu),
            seen_times_step_cell(N, step, s, bound, seen, times, x, u,
              FinLib.fin_eq(N, x, u), {==}, hcur,
              Logic.and_left(bhd_old, seen_times_ok_over(N, step, s, bound, seen, times, p, tu), hok)),
            seen_times_ok_step_over(N, step, s, bound, seen, times, x, hcur, p, tu,
              Logic.and_right(bhd_old, seen_times_ok_over(N, step, s, bound, seen, times, p, tu), hok)))

type RepeatWit<-N: Nat, -step: FinLib.Vec(FinLib.At(N), N), -s: FinLib.At(N)> is Data:
  RepeatWit{
    +i: Nat,
    +t: Nat,
    +hlt: NatLib.Lt(i, t),
    +hle: NatLib.Le(t, N),
    +heq: {iter_step(N, step, i, s) == iter_step(N, step, t, s) : FinLib.At(N)}
  }

def repeat_from_seen(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N), +s: FinLib.At(N),
    +cur_step: Nat, +cur_state: FinLib.At(N), +fuel: Nat,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +hvis: {FinLib.get(Bool, N, seen, cur_state) == True{} : Bool},
    +hcur: {iter_step(N, step, cur_step, s) == cur_state : FinLib.At(N)},
    +hsum: {Nat.add(cur_step, fuel) == N : Nat},
    +hok: {seen_times_ok(N, step, s, cur_step, seen, times) == True{} : Bool}) ->
    RepeatWit<N, step, s>:
  +e: SeenEntry<N, step, s, cur_step, times, cur_state> =
    seen_times_ok_at_over(N, step, s, cur_step, seen, times,
      N, FinLib.indices(N), cur_state, Span.vec_mem_indices(N, cur_state), hok, hvis)
  +i: Nat = FinLib.get(Nat, N, times, cur_state)
  +hle: NatLib.Le(cur_step, N) =
    %hsum : NatLib.Le(cur_step, _)
    le_add_right(cur_step, fuel)
  +heq: {iter_step(N, step, i, s) == iter_step(N, step, cur_step, s) : FinLib.At(N)} =
    Equal.trans(FinLib.At(N),
      iter_step(N, step, i, s), cur_state, iter_step(N, step, cur_step, s),
      seen_entry_heq(N, step, s, cur_step, times, cur_state, e),
      Equal.sym(FinLib.At(N), iter_step(N, step, cur_step, s), cur_state, hcur))
  RepeatWit{i, cur_step, seen_entry_hlt(N, step, s, cur_step, times, cur_state, e), hle, heq}

def find_repeat_go(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N), +s: FinLib.At(N),
    +fuel: Nat, +cur_step: Nat, +cur_state: FinLib.At(N), +vis: Bool,
    +seen: FinLib.Vec(Bool, N), +times: FinLib.Vec(Nat, N),
    +hvis: {FinLib.get(Bool, N, seen, cur_state) == vis : Bool},
    +hcur: {iter_step(N, step, cur_step, s) == cur_state : FinLib.At(N)},
    +hsum: {Nat.add(cur_step, fuel) == N : Nat},
    +hcnt: {FinLib.count_true(N, seen) == cur_step : Nat},
    +hok: {seen_times_ok(N, step, s, cur_step, seen, times) == True{} : Bool}) ->
    RepeatWit<N, step, s>:
  match fuel vis:
    case _ True{}:
      repeat_from_seen(N, step, s, cur_step, cur_state, fuel, seen, times, hvis, hcur, hsum, hok)
    case 0n False{}:
      +hlt: NatLib.Lt(FinLib.count_true(N, seen), N) =
        count_true_lt_of_false(N, seen, cur_state, hvis)
      +eqN: {FinLib.count_true(N, seen) == N : Nat} =
        Equal.trans(Nat, FinLib.count_true(N, seen), cur_step, N, hcnt,
          Equal.trans(Nat, cur_step, Nat.add(cur_step, 0n), N,
            Equal.sym(Nat, Nat.add(cur_step, 0n), cur_step, NatLib.add_zero_r(cur_step)), hsum))
      +hself: NatLib.Lt(N, N) =
        %eqN : NatLib.Lt(_, N)
        hlt
      lt_irrefl(N, hself, RepeatWit<N, step, s>)
    case 1n+f False{}:
      +seen1: FinLib.Vec(Bool, N) = FinLib.set(Bool, N, seen, cur_state, True{})
      +times1: FinLib.Vec(Nat, N) = FinLib.set(Nat, N, times, cur_state, cur_step)
      +cur1: FinLib.At(N) = FinLib.get(FinLib.At(N), N, step, cur_state)
      +hcur1: {iter_step(N, step, 1n+cur_step, s) == cur1 : FinLib.At(N)} =
        Equal.trans(FinLib.At(N),
          iter_step(N, step, 1n+cur_step, s),
          FinLib.get(FinLib.At(N), N, step, iter_step(N, step, cur_step, s)), cur1,
          iter_step_succ_r(N, step, cur_step, s),
          Equal.cong(FinLib.At(N), FinLib.At(N), u => FinLib.get(FinLib.At(N), N, step, u),
            iter_step(N, step, cur_step, s), cur_state, hcur))
      +hsum1: {Nat.add(1n+cur_step, f) == N : Nat} =
        Equal.trans(Nat, 1n+Nat.add(cur_step, f), Nat.add(cur_step, 1n+f), N,
          Equal.sym(Nat, Nat.add(cur_step, 1n+f), 1n+Nat.add(cur_step, f),
            NatLib.add_succ_r(cur_step, f)), hsum)
      +hcnt1: {FinLib.count_true(N, seen1) == 1n+cur_step : Nat} =
        Equal.trans(Nat, FinLib.count_true(N, seen1), 1n+FinLib.count_true(N, seen), 1n+cur_step,
          count_true_set_true(N, seen, cur_state, hvis),
          Equal.cong(Nat, Nat, k => 1n+k, FinLib.count_true(N, seen), cur_step, hcnt))
      find_repeat_go(N, step, s, f, 1n+cur_step, cur1, FinLib.get(Bool, N, seen1, cur1),
        seen1, times1, {==}, hcur1, hsum1, hcnt1,
        seen_times_ok_step_over(N, step, s, cur_step, seen, times, cur_state, hcur,
          N, FinLib.indices(N), hok))

# Constructive representative witness for iter_step(N, step, m, s) within < N steps.
# [impl->req~behavioral-finite-checker~1]
type OrbitRep<-N: Nat, -step: FinLib.Vec(FinLib.At(N), N), -m: Nat, -s: FinLib.At(N)> is Data:
  OrbitRep{
    +k: Nat,
    +hlt: NatLib.Lt(k, N),
    +hle: NatLib.Le(k, m),
    +heq: {iter_step(N, step, k, s) == iter_step(N, step, m, s) : FinLib.At(N)}
  }

def orbit_rep_from_repeat(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +s: FinLib.At(N), rw: RepeatWit<N, step, s>) -> OrbitRep<N, step, N, s>:
  match rw:
    case RepeatWit{i, t, hlt, hle, heq}:
      +d: Nat = Nat.sub(N, t)
      +etd: {Nat.add(t, d) == N : Nat} = add_sub_of_le(t, N, hle)
      +k: Nat = Nat.add(i, d)
      +hk_lt: NatLib.Lt(k, N) =
        %etd : NatLib.Lt(k, _)
        lt_add_right(i, t, d, hlt)
      +hk_eq: {iter_step(N, step, k, s) == iter_step(N, step, N, s) : FinLib.At(N)} =
        Equal.trans(FinLib.At(N),
          iter_step(N, step, Nat.add(i, d), s),
          iter_step(N, step, d, iter_step(N, step, i, s)),
          iter_step(N, step, N, s),
          iter_step_add(N, step, i, d, s),
          Equal.trans(FinLib.At(N),
            iter_step(N, step, d, iter_step(N, step, i, s)),
            iter_step(N, step, d, iter_step(N, step, t, s)),
            iter_step(N, step, N, s),
            Equal.cong(FinLib.At(N), FinLib.At(N), u => iter_step(N, step, d, u),
              iter_step(N, step, i, s), iter_step(N, step, t, s), heq),
            Equal.trans(FinLib.At(N),
              iter_step(N, step, d, iter_step(N, step, t, s)),
              iter_step(N, step, Nat.add(t, d), s),
              iter_step(N, step, N, s),
              Equal.sym(FinLib.At(N),
                iter_step(N, step, Nat.add(t, d), s),
                iter_step(N, step, d, iter_step(N, step, t, s)),
                iter_step_add(N, step, t, d, s)),
              Equal.cong(Nat, FinLib.At(N), u => iter_step(N, step, u, s),
                Nat.add(t, d), N, etd))))
      OrbitRep{k, hk_lt, lt_to_le(k, N, hk_lt), hk_eq}

def orbit_rep_at_N(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N), +s: FinLib.At(N)) ->
    OrbitRep<N, step, N, s>:
  +ztimes: FinLib.Vec(Nat, N) = vec_zero_nat(N)
  orbit_rep_from_repeat(N, step, s,
    find_repeat_go(N, step, s, N, 0n, s,
      FinLib.get(Bool, N, Groups.vec_false(N), s),
      Groups.vec_false(N), ztimes, {==}, {==}, {==},
      Groups.count_true_vec_false(N),
      seen_times_ok_init_over(N, step, s, ztimes, N, FinLib.indices(N))))

def orbit_rep_from_N(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +m: Nat, +s: FinLib.At(N),
    +hleN: NatLib.Le(N, m),
    +heqN: {iter_step(N, step, N, s) == iter_step(N, step, m, s) : FinLib.At(N)},
    repN: OrbitRep<N, step, N, s>) -> OrbitRep<N, step, m, s>:
  match repN:
    case OrbitRep{k, hlt, hle, heq}:
      OrbitRep{k, hlt, NatLib.le_trans(k, N, m, hle, hleN),
        Equal.trans(FinLib.At(N),
          iter_step(N, step, k, s), iter_step(N, step, N, s), iter_step(N, step, m, s),
          heq, heqN)}

def orbit_rep_succ_cmp(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +mp: Nat, +s: FinLib.At(N), +k0: Nat,
    +hlt0: NatLib.Lt(k0, N), +hle0: NatLib.Le(k0, mp),
    +heq1: {iter_step(N, step, 1n+k0, s) == iter_step(N, step, 1n+mp, s) : FinLib.At(N)},
    cmp: Logic.OrData(NatLib.Le(N, 1n+k0), NatLib.Lt(1n+k0, N))) ->
    OrbitRep<N, step, 1n+mp, s>:
  match cmp:
    case Inr{hlt1}:
      OrbitRep{1n+k0, hlt1, hle0, heq1}
    case Inl{hge}:
      +eqN: {1n+k0 == N : Nat} = NatLib.le_antisym(1n+k0, N, hlt0, hge)
      +hleN: NatLib.Le(N, 1n+mp) =
        %eqN : NatLib.Le(_, 1n+mp)
        hle0
      +heqN: {iter_step(N, step, N, s) == iter_step(N, step, 1n+mp, s) : FinLib.At(N)} =
        %eqN : {iter_step(N, step, _, s) == iter_step(N, step, 1n+mp, s) : FinLib.At(N)}
        heq1
      orbit_rep_from_N(N, step, 1n+mp, s, hleN, heqN, orbit_rep_at_N(N, step, s))

def orbit_rep_succ(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +mp: Nat, +s: FinLib.At(N), prev: OrbitRep<N, step, mp, s>) ->
    OrbitRep<N, step, 1n+mp, s>:
  match prev:
    case OrbitRep{k0, hlt0, hle0, heq0}:
      +heq1: {iter_step(N, step, 1n+k0, s) == iter_step(N, step, 1n+mp, s) : FinLib.At(N)} =
        Equal.trans(FinLib.At(N),
          iter_step(N, step, 1n+k0, s),
          FinLib.get(FinLib.At(N), N, step, iter_step(N, step, k0, s)),
          iter_step(N, step, 1n+mp, s),
          iter_step_succ_r(N, step, k0, s),
          Equal.trans(FinLib.At(N),
            FinLib.get(FinLib.At(N), N, step, iter_step(N, step, k0, s)),
            FinLib.get(FinLib.At(N), N, step, iter_step(N, step, mp, s)),
            iter_step(N, step, 1n+mp, s),
            Equal.cong(FinLib.At(N), FinLib.At(N), u => FinLib.get(FinLib.At(N), N, step, u),
              iter_step(N, step, k0, s), iter_step(N, step, mp, s), heq0),
            Equal.sym(FinLib.At(N),
              iter_step(N, step, 1n+mp, s),
              FinLib.get(FinLib.At(N), N, step, iter_step(N, step, mp, s)),
              iter_step_succ_r(N, step, mp, s))))
      orbit_rep_succ_cmp(N, step, mp, s, k0, hlt0, hle0, heq1, NatLib.le_or_gt(N, 1n+k0))

# Law 10: every m-th iterate of a finite deterministic step table has an equal
# representative within the first N positions (Clafer/Behavioral/Orbit.lean::representative).
# [proof->req~behavioral-finite-checker~1]
def orbit_representative(+N: Nat, +step: FinLib.Vec(FinLib.At(N), N),
    +m: Nat, +s: FinLib.At(N)) -> OrbitRep<N, step, m, s>:
  match N m:
    case 0n _: Empty.absurd(OrbitRep<0n, step, m, s>, s)
    case 1n+_ 0n: OrbitRep{0n, {==}, {==}, {==}}
    case 1n+p 1n+mp:
      orbit_rep_succ(1n+p, step, mp, s, orbit_representative(1n+p, step, mp, s))
