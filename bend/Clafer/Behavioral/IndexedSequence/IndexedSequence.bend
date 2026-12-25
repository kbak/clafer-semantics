import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/List.bend as ListLib

# Clafer/Behavioral/IndexedSequence: Data-first Bend 2 companion for compile-time
# indexed finite sequences, balanced binary unions, inclusive `for_range` unrolling,
# disjoint-slot cardinality/sum additivity vs. aliasing discrepancy, and
# monomorphization hygiene/multiplicity boundaries (#443).

# ---------------------------------------------------------------------------
# 1. Nat arithmetic helpers
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+ap 0n: 1n+ap
    case 1n+ap 1n+bp: nat_sub(ap, bp)

def nat_half(+n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 0n
    case 1n+(1n+np): 1n+nat_half(np)

def add_assoc(+a: Nat, +b: Nat, +c: Nat) ->
    {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(ap, b), c), Nat.add(ap, Nat.add(b, c)),
        add_assoc(ap, b, c))

def add_four_swap(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
    {Nat.add(Nat.add(a, b), Nat.add(c, d)) ==
     Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat,
    Nat.add(Nat.add(a, b), Nat.add(c, d)),
    Nat.add(a, Nat.add(b, Nat.add(c, d))),
    Nat.add(Nat.add(a, c), Nat.add(b, d)),
    add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat,
      Nat.add(a, Nat.add(b, Nat.add(c, d))),
      Nat.add(a, Nat.add(c, Nat.add(b, d))),
      Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, x => Nat.add(a, x),
        Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
        Equal.trans(Nat,
          Nat.add(b, Nat.add(c, d)),
          Nat.add(Nat.add(b, c), d),
          Nat.add(c, Nat.add(b, d)),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), add_assoc(b, c, d)),
          Equal.trans(Nat,
            Nat.add(Nat.add(b, c), d),
            Nat.add(Nat.add(c, b), d),
            Nat.add(c, Nat.add(b, d)),
            Equal.cong(Nat, Nat, x => Nat.add(x, d), Nat.add(b, c), Nat.add(c, b), NatLib.add_comm(b, c)),
            add_assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))),
        add_assoc(a, c, Nat.add(b, d)))))

def nat_mul_zero_r(+a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap: nat_mul_zero_r(ap)

def le_add_r(+a: Nat, +b: Nat) -> NatLib.Le(a, Nat.add(a, b)):
  match a:
    case 0n: {==}
    case 1n+ap: le_add_r(ap, b)

def le_add_l(+a: Nat, +b: Nat) -> NatLib.Le(b, Nat.add(a, b)):
  %NatLib.add_comm(b, a) : NatLib.Le(b, _)
  le_add_r(b, a)

def lt_imp_ne(+a: Nat, +b: Nat, h: NatLib.Lt(a, b)) -> {NatLib.nat_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n: Logic.false_eq_true_absurd(h, {True{} == False{} : Bool})
    case 0n 1n+bp: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, {False{} == False{} : Bool})
    case 1n+ap 1n+bp: lt_imp_ne(ap, bp, h)

def le_and_ne_imp_lt(+a: Nat, +b: Nat,
    hle: NatLib.Le(a, b), hne: {NatLib.nat_eq(a, b) == False{} : Bool}) ->
    NatLib.Lt(a, b):
  match a b:
    case 0n 0n: Logic.bool_absurd(hne, NatLib.Lt(0n, 0n))
    case 0n 1n+bp: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(hle, NatLib.Lt(1n+ap, 0n))
    case 1n+ap 1n+bp: le_and_ne_imp_lt(ap, bp, hle, hne)

def lt_zero_absurd(+a: Nat, h: NatLib.Lt(a, 0n), -R: Type) -> R:
  Logic.false_eq_true_absurd(h, R)

def add_sub_cancel(+a: Nat, +b: Nat, h: NatLib.Le(a, b)) ->
    {Nat.add(a, nat_sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, {1n+Nat.add(ap, 0n) == 0n : Nat})
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(ap, nat_sub(bp, ap)), bp, add_sub_cancel(ap, bp, h))

def nat_eq_sym_false(+a: Nat, +b: Nat,
    h: {NatLib.nat_eq(b, a) == False{} : Bool}) ->
    {NatLib.nat_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: nat_eq_sym_false(ap, bp, h)

def le_succ_self(+n: Nat) -> NatLib.Le(n, 1n+n):
  match n:
    case 0n: {==}
    case 1n+np: le_succ_self(np)

def lt_self_absurd(+n: Nat, h: NatLib.Lt(n, n), -R: Type) -> R:
  match n:
    case 0n: Logic.false_eq_true_absurd(h, R)
    case 1n+np: lt_self_absurd(np, h, R)

# ---------------------------------------------------------------------------
# 2. 2D shapes and row-major flattening bijection
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
type Idx2 is Data:
  Idx2{+r: Nat, +c: Nat}

def idx2_eq(+a: Idx2, +b: Idx2) -> Bool:
  match a b:
    case Idx2{ra, ca} Idx2{rb, cb}: Bool.and(NatLib.nat_eq(ra, rb), NatLib.nat_eq(ca, cb))

def shape2_size(+h: Nat, +w: Nat) -> Nat:
  Nat.mul(h, w)

# [proof->req~behavioral-structural-compatibility~1]
def zero_dim_size_l(+w: Nat) -> {shape2_size(0n, w) == 0n : Nat}:
  {==}

def zero_dim_size_r(+h: Nat) -> {shape2_size(h, 0n) == 0n : Nat}:
  nat_mul_zero_r(h)

# [impl->req~behavioral-structural-compatibility~1]
def row_major(+w: Nat, +ix: Idx2) -> Nat:
  match ix:
    case Idx2{r, c}: Nat.add(Nat.mul(r, w), c)

def step_idx_branch(+wrap: Bool, +q: Nat, +rem: Nat) -> Idx2:
  match wrap:
    case True{}: Idx2{1n+q, 0n}
    case False{}: Idx2{q, 1n+rem}

def step_idx(+w: Nat, +ix: Idx2) -> Idx2:
  match ix:
    case Idx2{q, rem}: step_idx_branch(NatLib.nat_eq(1n+rem, w), q, rem)

def of_row_major_go(+k: Nat, +w: Nat, +acc: Idx2) -> Idx2:
  match k:
    case 0n: acc
    case 1n+kp: of_row_major_go(kp, w, step_idx(w, acc))

# [impl->req~behavioral-structural-compatibility~1]
def of_row_major(+w: Nat, +k: Nat) -> Idx2:
  of_row_major_go(k, w, Idx2{0n, 0n})

def of_row_major_go_add(+a: Nat, +b: Nat, +w: Nat, +acc: Idx2) ->
    {of_row_major_go(Nat.add(a, b), w, acc) ==
     of_row_major_go(b, w, of_row_major_go(a, w, acc)) : Idx2}:
  match a:
    case 0n: {==}
    case 1n+ap: of_row_major_go_add(ap, b, w, step_idx(w, acc))

def of_row_major_go_lt(+k: Nat, +w: Nat, +q: Nat, +rem: Nat,
    hlt: NatLib.Lt(Nat.add(rem, k), w)) ->
    {of_row_major_go(k, w, Idx2{q, rem}) == Idx2{q, Nat.add(rem, k)} : Idx2}:
  match k:
    case 0n:
      Equal.cong(Nat, Idx2, x => Idx2{q, x}, rem, Nat.add(rem, 0n),
        Equal.sym(Nat, Nat.add(rem, 0n), rem, NatLib.add_zero_r(rem)))
    case 1n+kp:
      # Need `1n+rem < w` so `step_idx` does not wrap.
      +hsucc: NatLib.Lt(Nat.add(1n+rem, kp), w) =
        %NatLib.add_succ_r(rem, kp) : NatLib.Lt(_, w)
        hlt
      +hstep_lt: NatLib.Lt(1n+rem, w) =
        NatLib.le_trans(1n+(1n+rem), 1n+Nat.add(1n+rem, kp), w,
          le_add_r(1n+rem, kp), hsucc)
      +hne: {NatLib.nat_eq(1n+rem, w) == False{} : Bool} = lt_imp_ne(1n+rem, w, hstep_lt)
      Equal.trans(Idx2,
        of_row_major_go(kp, w, step_idx_branch(NatLib.nat_eq(1n+rem, w), q, rem)),
        of_row_major_go(kp, w, Idx2{q, 1n+rem}),
        Idx2{q, Nat.add(rem, 1n+kp)},
        Equal.cong(Bool, Idx2, b => of_row_major_go(kp, w, step_idx_branch(b, q, rem)),
          NatLib.nat_eq(1n+rem, w), False{}, hne),
        Equal.trans(Idx2,
          of_row_major_go(kp, w, Idx2{q, 1n+rem}),
          Idx2{q, Nat.add(1n+rem, kp)},
          Idx2{q, Nat.add(rem, 1n+kp)},
          of_row_major_go_lt(kp, w, q, 1n+rem, hsucc),
          Equal.cong(Nat, Idx2, x => Idx2{q, x}, 1n+Nat.add(rem, kp), Nat.add(rem, 1n+kp),
            Equal.sym(Nat, Nat.add(rem, 1n+kp), 1n+Nat.add(rem, kp), NatLib.add_succ_r(rem, kp)))))

def of_row_major_go_wrap(+wp: Nat, +q: Nat) ->
    {of_row_major_go(1n+wp, 1n+wp, Idx2{q, 0n}) == Idx2{1n+q, 0n} : Idx2}:
  Equal.trans(Idx2,
    of_row_major_go(1n+wp, 1n+wp, Idx2{q, 0n}),
    of_row_major_go(Nat.add(wp, 1n), 1n+wp, Idx2{q, 0n}),
    Idx2{1n+q, 0n},
    Equal.cong(Nat, Idx2, n => of_row_major_go(n, 1n+wp, Idx2{q, 0n}),
      1n+wp, Nat.add(wp, 1n),
      Equal.sym(Nat, Nat.add(wp, 1n), 1n+wp, NatLib.add_comm(wp, 1n))),
    Equal.trans(Idx2,
      of_row_major_go(Nat.add(wp, 1n), 1n+wp, Idx2{q, 0n}),
      of_row_major_go(1n, 1n+wp, of_row_major_go(wp, 1n+wp, Idx2{q, 0n})),
      Idx2{1n+q, 0n},
      of_row_major_go_add(wp, 1n, 1n+wp, Idx2{q, 0n}),
      Equal.trans(Idx2,
        of_row_major_go(1n, 1n+wp, of_row_major_go(wp, 1n+wp, Idx2{q, 0n})),
        step_idx(1n+wp, Idx2{q, wp}),
        Idx2{1n+q, 0n},
        Equal.cong(Idx2, Idx2, ix => step_idx(1n+wp, ix),
          of_row_major_go(wp, 1n+wp, Idx2{q, 0n}), Idx2{q, wp},
          of_row_major_go_lt(wp, 1n+wp, q, 0n, NatLib.le_refl(wp))),
        Equal.cong(Bool, Idx2, b => step_idx_branch(b, q, wp),
          NatLib.nat_eq(1n+wp, 1n+wp), True{}, NatLib.nat_eq_refl(1n+wp)))))

def of_row_major_go_mul(+r: Nat, +wp: Nat, +q: Nat) ->
    {of_row_major_go(Nat.mul(r, 1n+wp), 1n+wp, Idx2{q, 0n}) == Idx2{Nat.add(q, r), 0n} : Idx2}:
  match r:
    case 0n:
      Equal.cong(Nat, Idx2, x => Idx2{x, 0n}, q, Nat.add(q, 0n),
        Equal.sym(Nat, Nat.add(q, 0n), q, NatLib.add_zero_r(q)))
    case 1n+rp:
      Equal.trans(Idx2,
        of_row_major_go(Nat.add(1n+wp, Nat.mul(rp, 1n+wp)), 1n+wp, Idx2{q, 0n}),
        of_row_major_go(Nat.mul(rp, 1n+wp), 1n+wp, of_row_major_go(1n+wp, 1n+wp, Idx2{q, 0n})),
        Idx2{Nat.add(q, 1n+rp), 0n},
        of_row_major_go_add(1n+wp, Nat.mul(rp, 1n+wp), 1n+wp, Idx2{q, 0n}),
        Equal.trans(Idx2,
          of_row_major_go(Nat.mul(rp, 1n+wp), 1n+wp, of_row_major_go(1n+wp, 1n+wp, Idx2{q, 0n})),
          of_row_major_go(Nat.mul(rp, 1n+wp), 1n+wp, Idx2{1n+q, 0n}),
          Idx2{Nat.add(q, 1n+rp), 0n},
          Equal.cong(Idx2, Idx2, ix => of_row_major_go(Nat.mul(rp, 1n+wp), 1n+wp, ix),
            of_row_major_go(1n+wp, 1n+wp, Idx2{q, 0n}), Idx2{1n+q, 0n},
            of_row_major_go_wrap(wp, q)),
          Equal.trans(Idx2,
            of_row_major_go(Nat.mul(rp, 1n+wp), 1n+wp, Idx2{1n+q, 0n}),
            Idx2{1n+Nat.add(q, rp), 0n},
            Idx2{Nat.add(q, 1n+rp), 0n},
            of_row_major_go_mul(rp, wp, 1n+q),
            Equal.cong(Nat, Idx2, x => Idx2{x, 0n}, 1n+Nat.add(q, rp), Nat.add(q, 1n+rp),
              Equal.sym(Nat, Nat.add(q, 1n+rp), 1n+Nat.add(q, rp), NatLib.add_succ_r(q, rp))))))

# Universal 2D row-major round-trip (coordinate -> linear -> coordinate).
# [proof->req~behavioral-structural-compatibility~1]
def row_major_roundtrip(+w: Nat, +r: Nat, +c: Nat, hlt: NatLib.Lt(c, w)) ->
    {of_row_major(w, row_major(w, Idx2{r, c})) == Idx2{r, c} : Idx2}:
  match w:
    case 0n: lt_zero_absurd(c, hlt, {of_row_major(0n, row_major(0n, Idx2{r, c})) == Idx2{r, c} : Idx2})
    case 1n+wp:
      Equal.trans(Idx2,
        of_row_major_go(Nat.add(Nat.mul(r, 1n+wp), c), 1n+wp, Idx2{0n, 0n}),
        of_row_major_go(c, 1n+wp, of_row_major_go(Nat.mul(r, 1n+wp), 1n+wp, Idx2{0n, 0n})),
        Idx2{r, c},
        of_row_major_go_add(Nat.mul(r, 1n+wp), c, 1n+wp, Idx2{0n, 0n}),
        Equal.trans(Idx2,
          of_row_major_go(c, 1n+wp, of_row_major_go(Nat.mul(r, 1n+wp), 1n+wp, Idx2{0n, 0n})),
          of_row_major_go(c, 1n+wp, Idx2{r, 0n}),
          Idx2{r, c},
          Equal.cong(Idx2, Idx2, ix => of_row_major_go(c, 1n+wp, ix),
            of_row_major_go(Nat.mul(r, 1n+wp), 1n+wp, Idx2{0n, 0n}), Idx2{r, 0n},
            of_row_major_go_mul(r, wp, 0n)),
          of_row_major_go_lt(c, 1n+wp, r, 0n, hlt)))

def idx2_c(+ix: Idx2) -> Nat:
  match ix:
    case Idx2{_, c}: c

def step_idx_lt_and_inc_go(+wp: Nat, +q: Nat, +rem: Nat,
    hlt: NatLib.Lt(rem, 1n+wp), +eqb: Bool, heqb: {NatLib.nat_eq(1n+rem, 1n+wp) == eqb : Bool}) ->
    Logic.And(
      NatLib.Lt(idx2_c(step_idx_branch(eqb, q, rem)), 1n+wp),
      {row_major(1n+wp, step_idx_branch(eqb, q, rem)) == 1n+row_major(1n+wp, Idx2{q, rem}) : Nat}):
  match eqb:
    case True{}:
      +heq: {1n+rem == 1n+wp : Nat} = NatLib.nat_eq_sound(1n+rem, 1n+wp, heqb)
      ({==},
       Equal.trans(Nat,
         Nat.add(Nat.add(1n+wp, Nat.mul(q, 1n+wp)), 0n),
         Nat.add(1n+wp, Nat.mul(q, 1n+wp)),
         1n+Nat.add(Nat.mul(q, 1n+wp), rem),
         NatLib.add_zero_r(Nat.add(1n+wp, Nat.mul(q, 1n+wp))),
         Equal.trans(Nat,
           Nat.add(1n+wp, Nat.mul(q, 1n+wp)),
           Nat.add(Nat.mul(q, 1n+wp), 1n+wp),
           1n+Nat.add(Nat.mul(q, 1n+wp), rem),
           NatLib.add_comm(1n+wp, Nat.mul(q, 1n+wp)),
           Equal.trans(Nat,
             Nat.add(Nat.mul(q, 1n+wp), 1n+wp),
             Nat.add(Nat.mul(q, 1n+wp), 1n+rem),
             1n+Nat.add(Nat.mul(q, 1n+wp), rem),
             Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(q, 1n+wp), x), 1n+wp, 1n+rem,
               Equal.sym(Nat, 1n+rem, 1n+wp, heq)),
             NatLib.add_succ_r(Nat.mul(q, 1n+wp), rem)))))
    case False{}:
      (le_and_ne_imp_lt(1n+rem, 1n+wp, hlt, heqb),
       NatLib.add_succ_r(Nat.mul(q, 1n+wp), rem))

def step_idx_lt_and_inc(+wp: Nat, +q: Nat, +rem: Nat, hlt: NatLib.Lt(rem, 1n+wp)) ->
    Logic.And(
      NatLib.Lt(idx2_c(step_idx(1n+wp, Idx2{q, rem})), 1n+wp),
      {row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem})) == 1n+row_major(1n+wp, Idx2{q, rem}) : Nat}):
  step_idx_lt_and_inc_go(wp, q, rem, hlt, NatLib.nat_eq(1n+rem, 1n+wp), {==})

def of_row_major_go_inv_step(+kp: Nat, +wp: Nat, +q: Nat, +rem: Nat,
    ih: NatLib.Lt(idx2_c(step_idx(1n+wp, Idx2{q, rem})), 1n+wp) ->
      {row_major(1n+wp, of_row_major_go(kp, 1n+wp, step_idx(1n+wp, Idx2{q, rem}))) ==
       Nat.add(kp, row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem}))) : Nat},
    pair: Logic.And(
      NatLib.Lt(idx2_c(step_idx(1n+wp, Idx2{q, rem})), 1n+wp),
      {row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem})) == 1n+row_major(1n+wp, Idx2{q, rem}) : Nat})) ->
    {row_major(1n+wp, of_row_major_go(kp, 1n+wp, step_idx(1n+wp, Idx2{q, rem}))) ==
     1n+Nat.add(kp, row_major(1n+wp, Idx2{q, rem})) : Nat}:
  match pair:
    case (hlt_next, hinc):
      Equal.trans(Nat,
        row_major(1n+wp, of_row_major_go(kp, 1n+wp, step_idx(1n+wp, Idx2{q, rem}))),
        Nat.add(kp, row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem}))),
        1n+Nat.add(kp, row_major(1n+wp, Idx2{q, rem})),
        ih(hlt_next),
        Equal.trans(Nat,
          Nat.add(kp, row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem}))),
          Nat.add(kp, 1n+row_major(1n+wp, Idx2{q, rem})),
          1n+Nat.add(kp, row_major(1n+wp, Idx2{q, rem})),
          Equal.cong(Nat, Nat, x => Nat.add(kp, x),
            row_major(1n+wp, step_idx(1n+wp, Idx2{q, rem})),
            1n+row_major(1n+wp, Idx2{q, rem}), hinc),
          NatLib.add_succ_r(kp, row_major(1n+wp, Idx2{q, rem}))))

def of_row_major_go_inv(+k: Nat, +wp: Nat, +acc: Idx2,
    hlt: NatLib.Lt(idx2_c(acc), 1n+wp)) ->
    {row_major(1n+wp, of_row_major_go(k, 1n+wp, acc)) ==
     Nat.add(k, row_major(1n+wp, acc)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match acc:
        case Idx2{q, rem}:
          of_row_major_go_inv_step(kp, wp, q, rem,
            hlt_next => of_row_major_go_inv(kp, wp, step_idx(1n+wp, Idx2{q, rem}), hlt_next),
            step_idx_lt_and_inc(wp, q, rem, hlt))

# Universal inverse 2D row-major round-trip (linear -> coordinate -> linear).
# [proof->req~behavioral-structural-compatibility~1]
def of_row_major_roundtrip(+wp: Nat, +k: Nat) ->
    {row_major(1n+wp, of_row_major(1n+wp, k)) == k : Nat}:
  Equal.trans(Nat,
    row_major(1n+wp, of_row_major_go(k, 1n+wp, Idx2{0n, 0n})),
    Nat.add(k, 0n),
    k,
    of_row_major_go_inv(k, wp, Idx2{0n, 0n}, {==}),
    NatLib.add_zero_r(k))

# ---------------------------------------------------------------------------
# 3. 6-atom finite sets (`Mask6`), `balanced_union`, and relational join
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
type Mask6 is Data:
  Mask6{+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool}

type Vals6 is Data:
  Vals6{+v0: Nat, +v1: Nat, +v2: Nat, +v3: Nat, +v4: Nat, +v5: Nat}

type Rel6 is Data:
  Rel6{+r0: Mask6, +r1: Mask6, +r2: Mask6, +r3: Mask6, +r4: Mask6, +r5: Mask6}

def mask_empty() -> Mask6:
  Mask6{False{}, False{}, False{}, False{}, False{}, False{}}

def mask_singleton(+i: Nat) -> Mask6:
  Mask6{
    NatLib.nat_eq(i, 0n),
    NatLib.nat_eq(i, 1n),
    NatLib.nat_eq(i, 2n),
    NatLib.nat_eq(i, 3n),
    NatLib.nat_eq(i, 4n),
    NatLib.nat_eq(i, 5n)}

def mask_eq(+a: Mask6, +b: Mask6) -> Bool:
  match a b:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      Bool.and(Logic.bool_eq(a0, b0),
        Bool.and(Logic.bool_eq(a1, b1),
          Bool.and(Logic.bool_eq(a2, b2),
            Bool.and(Logic.bool_eq(a3, b3),
              Bool.and(Logic.bool_eq(a4, b4), Logic.bool_eq(a5, b5))))))

def mask_union(+a: Mask6, +b: Mask6) -> Mask6:
  match a b:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      Mask6{
        Bool.or(a0, b0), Bool.or(a1, b1), Bool.or(a2, b2),
        Bool.or(a3, b3), Bool.or(a4, b4), Bool.or(a5, b5)}

def mask6_congr(+a0: Bool, +b0: Bool, +a1: Bool, +b1: Bool, +a2: Bool, +b2: Bool,
    +a3: Bool, +b3: Bool, +a4: Bool, +b4: Bool, +a5: Bool, +b5: Bool,
    e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}, e2: {a2 == b2 : Bool},
    e3: {a3 == b3 : Bool}, e4: {a4 == b4 : Bool}, e5: {a5 == b5 : Bool}) ->
    {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{b0, b1, b2, b3, b4, b5} : Mask6}:
  %e0 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{_, b1, b2, b3, b4, b5} : Mask6}
  %e1 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{a0, _, b2, b3, b4, b5} : Mask6}
  %e2 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{a0, a1, _, b3, b4, b5} : Mask6}
  %e3 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{a0, a1, a2, _, b4, b5} : Mask6}
  %e4 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{a0, a1, a2, a3, _, b5} : Mask6}
  %e5 : {Mask6{a0, a1, a2, a3, a4, a5} == Mask6{a0, a1, a2, a3, a4, _} : Mask6}
  {==}

def bool_or_false_r(+x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def bool_or_assoc(+x: Bool, +y: Bool, +z: Bool) ->
    {Bool.or(Bool.or(x, y), z) == Bool.or(x, Bool.or(y, z)) : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def bool_or_comm(+x: Bool, +y: Bool) -> {Bool.or(x, y) == Bool.or(y, x) : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_or_idem(+x: Bool) -> {Bool.or(x, x) == x : Bool}:
  match x:
    case False{}: {==}
    case True{}: {==}

def mask_union_empty_l(+a: Mask6) -> {mask_union(mask_empty(), a) == a : Mask6}:
  match a:
    case Mask6{_, _, _, _, _, _}: {==}

def mask_union_empty_r(+a: Mask6) -> {mask_union(a, mask_empty()) == a : Mask6}:
  match a:
    case Mask6{a0, a1, a2, a3, a4, a5}:
      mask6_congr(
        Bool.or(a0, False{}), a0, Bool.or(a1, False{}), a1, Bool.or(a2, False{}), a2,
        Bool.or(a3, False{}), a3, Bool.or(a4, False{}), a4, Bool.or(a5, False{}), a5,
        bool_or_false_r(a0), bool_or_false_r(a1), bool_or_false_r(a2),
        bool_or_false_r(a3), bool_or_false_r(a4), bool_or_false_r(a5))

def mask_union_assoc(+a: Mask6, +b: Mask6, +c: Mask6) ->
    {mask_union(mask_union(a, b), c) == mask_union(a, mask_union(b, c)) : Mask6}:
  match a b c:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5} Mask6{c0, c1, c2, c3, c4, c5}:
      mask6_congr(
        Bool.or(Bool.or(a0, b0), c0), Bool.or(a0, Bool.or(b0, c0)),
        Bool.or(Bool.or(a1, b1), c1), Bool.or(a1, Bool.or(b1, c1)),
        Bool.or(Bool.or(a2, b2), c2), Bool.or(a2, Bool.or(b2, c2)),
        Bool.or(Bool.or(a3, b3), c3), Bool.or(a3, Bool.or(b3, c3)),
        Bool.or(Bool.or(a4, b4), c4), Bool.or(a4, Bool.or(b4, c4)),
        Bool.or(Bool.or(a5, b5), c5), Bool.or(a5, Bool.or(b5, c5)),
        bool_or_assoc(a0, b0, c0), bool_or_assoc(a1, b1, c1), bool_or_assoc(a2, b2, c2),
        bool_or_assoc(a3, b3, c3), bool_or_assoc(a4, b4, c4), bool_or_assoc(a5, b5, c5))

def mask_union_comm(+a: Mask6, +b: Mask6) ->
    {mask_union(a, b) == mask_union(b, a) : Mask6}:
  match a b:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      mask6_congr(
        Bool.or(a0, b0), Bool.or(b0, a0), Bool.or(a1, b1), Bool.or(b1, a1),
        Bool.or(a2, b2), Bool.or(b2, a2), Bool.or(a3, b3), Bool.or(b3, a3),
        Bool.or(a4, b4), Bool.or(b4, a4), Bool.or(a5, b5), Bool.or(b5, a5),
        bool_or_comm(a0, b0), bool_or_comm(a1, b1), bool_or_comm(a2, b2),
        bool_or_comm(a3, b3), bool_or_comm(a4, b4), bool_or_comm(a5, b5))

def mask_union_idem(+a: Mask6) -> {mask_union(a, a) == a : Mask6}:
  match a:
    case Mask6{a0, a1, a2, a3, a4, a5}:
      mask6_congr(
        Bool.or(a0, a0), a0, Bool.or(a1, a1), a1, Bool.or(a2, a2), a2,
        Bool.or(a3, a3), a3, Bool.or(a4, a4), a4, Bool.or(a5, a5), a5,
        bool_or_idem(a0), bool_or_idem(a1), bool_or_idem(a2),
        bool_or_idem(a3), bool_or_idem(a4), bool_or_idem(a5))

def mask_union_congr(+a1: Mask6, +a2: Mask6, +b1: Mask6, +b2: Mask6,
    ha: {a1 == a2 : Mask6}, hb: {b1 == b2 : Mask6}) ->
    {mask_union(a1, b1) == mask_union(a2, b2) : Mask6}:
  %ha : {mask_union(a1, b1) == mask_union(_, b2) : Mask6}
  %hb : {mask_union(a1, b1) == mask_union(a1, _) : Mask6}
  {==}

def mask_union_four_swap(+a: Mask6, +b: Mask6, +c: Mask6, +d: Mask6) ->
    {mask_union(mask_union(a, b), mask_union(c, d)) ==
     mask_union(mask_union(a, c), mask_union(b, d)) : Mask6}:
  Equal.trans(Mask6,
    mask_union(mask_union(a, b), mask_union(c, d)),
    mask_union(a, mask_union(b, mask_union(c, d))),
    mask_union(mask_union(a, c), mask_union(b, d)),
    mask_union_assoc(a, b, mask_union(c, d)),
    Equal.trans(Mask6,
      mask_union(a, mask_union(b, mask_union(c, d))),
      mask_union(a, mask_union(c, mask_union(b, d))),
      mask_union(mask_union(a, c), mask_union(b, d)),
      Equal.cong(Mask6, Mask6, x => mask_union(a, x),
        mask_union(b, mask_union(c, d)), mask_union(c, mask_union(b, d)),
        Equal.trans(Mask6,
          mask_union(b, mask_union(c, d)),
          mask_union(mask_union(b, c), d),
          mask_union(c, mask_union(b, d)),
          Equal.sym(Mask6, mask_union(mask_union(b, c), d), mask_union(b, mask_union(c, d)),
            mask_union_assoc(b, c, d)),
          Equal.trans(Mask6,
            mask_union(mask_union(b, c), d),
            mask_union(mask_union(c, b), d),
            mask_union(c, mask_union(b, d)),
            Equal.cong(Mask6, Mask6, x => mask_union(x, d),
              mask_union(b, c), mask_union(c, b), mask_union_comm(b, c)),
            mask_union_assoc(c, b, d)))),
      Equal.sym(Mask6, mask_union(mask_union(a, c), mask_union(b, d)),
        mask_union(a, mask_union(c, mask_union(b, d))),
        mask_union_assoc(a, c, mask_union(b, d)))))

# Linear fold union and balanced binary union (`StaticExpansion.balancedUnion`).
# [impl->req~behavioral-structural-compatibility~1]
def fold_union(+xs: List<&2, Mask6>) -> Mask6:
  match xs:
    case Nil{}: mask_empty()
    case x <> rest: mask_union(x, fold_union(rest))

def list_take_mask(+n: Nat, +xs: List<&2, Mask6>) -> List<&2, Mask6>:
  match n xs:
    case 0n _: Nil{}
    case 1n+_ Nil{}: Nil{}
    case 1n+np x <> rest: x <> list_take_mask(np, rest)

def list_drop_mask(+n: Nat, +xs: List<&2, Mask6>) -> List<&2, Mask6>:
  match n xs:
    case 0n ys: ys
    case 1n+_ Nil{}: Nil{}
    case 1n+np _ <> rest: list_drop_mask(np, rest)

def take_append_drop_mask(+n: Nat, +xs: List<&2, Mask6>) ->
    {List.append(&2, Mask6, list_take_mask(n, xs), list_drop_mask(n, xs)) == xs : List<&2, Mask6>}:
  match n xs:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+np x <> rest:
      Equal.cong(List<&2, Mask6>, List<&2, Mask6>, ys => x <> ys,
        List.append(&2, Mask6, list_take_mask(np, rest), list_drop_mask(np, rest)),
        rest, take_append_drop_mask(np, rest))

def fold_union_append(+xs: List<&2, Mask6>, +ys: List<&2, Mask6>) ->
    {fold_union(List.append(&2, Mask6, xs, ys)) == mask_union(fold_union(xs), fold_union(ys)) : Mask6}:
  match xs:
    case Nil{}:
      Equal.sym(Mask6, mask_union(mask_empty(), fold_union(ys)), fold_union(ys),
        mask_union_empty_l(fold_union(ys)))
    case x <> rest:
      Equal.trans(Mask6,
        mask_union(x, fold_union(List.append(&2, Mask6, rest, ys))),
        mask_union(x, mask_union(fold_union(rest), fold_union(ys))),
        mask_union(mask_union(x, fold_union(rest)), fold_union(ys)),
        Equal.cong(Mask6, Mask6, m => mask_union(x, m),
          fold_union(List.append(&2, Mask6, rest, ys)),
          mask_union(fold_union(rest), fold_union(ys)),
          fold_union_append(rest, ys)),
        Equal.sym(Mask6,
          mask_union(mask_union(x, fold_union(rest)), fold_union(ys)),
          mask_union(x, mask_union(fold_union(rest), fold_union(ys))),
          mask_union_assoc(x, fold_union(rest), fold_union(ys))))

# [impl->req~behavioral-structural-compatibility~1]
def balanced_union_fuel(+fuel: Nat, +xs: List<&2, Mask6>) -> Mask6:
  match fuel:
    case 0n: fold_union(xs)
    case 1n+fp:
      match xs:
        case Nil{}: mask_empty()
        case x <> Nil{}: x
        case a <> b <> rest:
          +full: List<&2, Mask6> = a <> b <> rest
          +mid: Nat = nat_half(List.length(&2, Mask6, full))
          mask_union(
            balanced_union_fuel(fp, list_take_mask(mid, full)),
            balanced_union_fuel(fp, list_drop_mask(mid, full)))

def balanced_union(+xs: List<&2, Mask6>) -> Mask6:
  balanced_union_fuel(List.length(&2, Mask6, xs), xs)

def balanced_union_fuel_eq_fold(+fuel: Nat, +xs: List<&2, Mask6>) ->
    {balanced_union_fuel(fuel, xs) == fold_union(xs) : Mask6}:
  match fuel:
    case 0n: {==}
    case 1n+fp:
      match xs:
        case Nil{}: {==}
        case x <> Nil{}:
          Equal.sym(Mask6, mask_union(x, mask_empty()), x, mask_union_empty_r(x))
        case a <> b <> rest:
          +full: List<&2, Mask6> = a <> b <> rest
          +mid: Nat = nat_half(List.length(&2, Mask6, full))
          Equal.trans(Mask6,
            mask_union(
              balanced_union_fuel(fp, list_take_mask(mid, full)),
              balanced_union_fuel(fp, list_drop_mask(mid, full))),
            mask_union(
              fold_union(list_take_mask(mid, full)),
              fold_union(list_drop_mask(mid, full))),
            fold_union(full),
            mask_union_congr(
              balanced_union_fuel(fp, list_take_mask(mid, full)),
              fold_union(list_take_mask(mid, full)),
              balanced_union_fuel(fp, list_drop_mask(mid, full)),
              fold_union(list_drop_mask(mid, full)),
              balanced_union_fuel_eq_fold(fp, list_take_mask(mid, full)),
              balanced_union_fuel_eq_fold(fp, list_drop_mask(mid, full))),
            Equal.trans(Mask6,
              mask_union(fold_union(list_take_mask(mid, full)), fold_union(list_drop_mask(mid, full))),
              fold_union(List.append(&2, Mask6, list_take_mask(mid, full), list_drop_mask(mid, full))),
              fold_union(full),
              Equal.sym(Mask6,
                fold_union(List.append(&2, Mask6, list_take_mask(mid, full), list_drop_mask(mid, full))),
                mask_union(fold_union(list_take_mask(mid, full)), fold_union(list_drop_mask(mid, full))),
                fold_union_append(list_take_mask(mid, full), list_drop_mask(mid, full))),
              Equal.cong(List<&2, Mask6>, Mask6, ys => fold_union(ys),
                List.append(&2, Mask6, list_take_mask(mid, full), list_drop_mask(mid, full)),
                full, take_append_drop_mask(mid, full))))

# [proof->req~behavioral-structural-compatibility~1]
def balanced_union_nil() -> {balanced_union(Nil{}) == mask_empty() : Mask6}:
  {==}

def balanced_union_eq_fold_union(+xs: List<&2, Mask6>) ->
    {balanced_union(xs) == fold_union(xs) : Mask6}:
  balanced_union_fuel_eq_fold(List.length(&2, Mask6, xs), xs)

# Relational join distribution over `balanced_union`.
def rel_bit(+b: Bool, +img: Mask6) -> Mask6:
  match b:
    case False{}: mask_empty()
    case True{}: img

def rel_bit_or(+x: Bool, +y: Bool, +img: Mask6) ->
    {rel_bit(Bool.or(x, y), img) == mask_union(rel_bit(x, img), rel_bit(y, img)) : Mask6}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}:
      Equal.sym(Mask6, mask_union(mask_empty(), img), img, mask_union_empty_l(img))
    case True{} False{}:
      Equal.sym(Mask6, mask_union(img, mask_empty()), img, mask_union_empty_r(img))
    case True{} True{}:
      Equal.sym(Mask6, mask_union(img, img), img, mask_union_idem(img))

# [impl->req~behavioral-structural-compatibility~1]
def rel_image(+r: Rel6, +m: Mask6) -> Mask6:
  match r m:
    case Rel6{r0, r1, r2, r3, r4, r5} Mask6{b0, b1, b2, b3, b4, b5}:
      mask_union(
        mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2)),
        mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5)))

def map_rel(+r: Rel6, +xs: List<&2, Mask6>) -> List<&2, Mask6>:
  match xs:
    case Nil{}: Nil{}
    case x <> rest: rel_image(r, x) <> map_rel(r, rest)

def rel_image_empty(+r: Rel6) -> {rel_image(r, mask_empty()) == mask_empty() : Mask6}:
  match r:
    case Rel6{_, _, _, _, _, _}: {==}

def rel_image_union(+r: Rel6, +a: Mask6, +b: Mask6) ->
    {rel_image(r, mask_union(a, b)) == mask_union(rel_image(r, a), rel_image(r, b)) : Mask6}:
  match r a b:
    case Rel6{r0, r1, r2, r3, r4, r5} Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      +p0: {rel_bit(Bool.or(a0, b0), r0) == mask_union(rel_bit(a0, r0), rel_bit(b0, r0)) : Mask6} = rel_bit_or(a0, b0, r0)
      +p1: {rel_bit(Bool.or(a1, b1), r1) == mask_union(rel_bit(a1, r1), rel_bit(b1, r1)) : Mask6} = rel_bit_or(a1, b1, r1)
      +p2: {rel_bit(Bool.or(a2, b2), r2) == mask_union(rel_bit(a2, r2), rel_bit(b2, r2)) : Mask6} = rel_bit_or(a2, b2, r2)
      +p3: {rel_bit(Bool.or(a3, b3), r3) == mask_union(rel_bit(a3, r3), rel_bit(b3, r3)) : Mask6} = rel_bit_or(a3, b3, r3)
      +p4: {rel_bit(Bool.or(a4, b4), r4) == mask_union(rel_bit(a4, r4), rel_bit(b4, r4)) : Mask6} = rel_bit_or(a4, b4, r4)
      +p5: {rel_bit(Bool.or(a5, b5), r5) == mask_union(rel_bit(a5, r5), rel_bit(b5, r5)) : Mask6} = rel_bit_or(a5, b5, r5)
      +left01: {mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)) ==
                mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)),
                           mask_union(rel_bit(b0, r0), rel_bit(b1, r1))) : Mask6} =
        Equal.trans(Mask6,
          mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)),
          mask_union(mask_union(rel_bit(a0, r0), rel_bit(b0, r0)),
                     mask_union(rel_bit(a1, r1), rel_bit(b1, r1))),
          mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)),
                     mask_union(rel_bit(b0, r0), rel_bit(b1, r1))),
          mask_union_congr(
            rel_bit(Bool.or(a0, b0), r0), mask_union(rel_bit(a0, r0), rel_bit(b0, r0)),
            rel_bit(Bool.or(a1, b1), r1), mask_union(rel_bit(a1, r1), rel_bit(b1, r1)),
            p0, p1),
          mask_union_four_swap(rel_bit(a0, r0), rel_bit(b0, r0), rel_bit(a1, r1), rel_bit(b1, r1)))
      +left012: {mask_union(mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)),
                            rel_bit(Bool.or(a2, b2), r2)) ==
                 mask_union(mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)), rel_bit(a2, r2)),
                            mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2))) : Mask6} =
        Equal.trans(Mask6,
          mask_union(mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)),
                     rel_bit(Bool.or(a2, b2), r2)),
          mask_union(mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)),
                                mask_union(rel_bit(b0, r0), rel_bit(b1, r1))),
                     mask_union(rel_bit(a2, r2), rel_bit(b2, r2))),
          mask_union(mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)), rel_bit(a2, r2)),
                     mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2))),
          mask_union_congr(
            mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)),
            mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)),
                       mask_union(rel_bit(b0, r0), rel_bit(b1, r1))),
            rel_bit(Bool.or(a2, b2), r2), mask_union(rel_bit(a2, r2), rel_bit(b2, r2)),
            left01, p2),
          mask_union_four_swap(
            mask_union(rel_bit(a0, r0), rel_bit(a1, r1)),
            mask_union(rel_bit(b0, r0), rel_bit(b1, r1)),
            rel_bit(a2, r2), rel_bit(b2, r2)))
      +right34: {mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)) ==
                 mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)),
                            mask_union(rel_bit(b3, r3), rel_bit(b4, r4))) : Mask6} =
        Equal.trans(Mask6,
          mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)),
          mask_union(mask_union(rel_bit(a3, r3), rel_bit(b3, r3)),
                     mask_union(rel_bit(a4, r4), rel_bit(b4, r4))),
          mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)),
                     mask_union(rel_bit(b3, r3), rel_bit(b4, r4))),
          mask_union_congr(
            rel_bit(Bool.or(a3, b3), r3), mask_union(rel_bit(a3, r3), rel_bit(b3, r3)),
            rel_bit(Bool.or(a4, b4), r4), mask_union(rel_bit(a4, r4), rel_bit(b4, r4)),
            p3, p4),
          mask_union_four_swap(rel_bit(a3, r3), rel_bit(b3, r3), rel_bit(a4, r4), rel_bit(b4, r4)))
      +right345: {mask_union(mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)),
                             rel_bit(Bool.or(a5, b5), r5)) ==
                  mask_union(mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)), rel_bit(a5, r5)),
                             mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5))) : Mask6} =
        Equal.trans(Mask6,
          mask_union(mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)),
                     rel_bit(Bool.or(a5, b5), r5)),
          mask_union(mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)),
                                mask_union(rel_bit(b3, r3), rel_bit(b4, r4))),
                     mask_union(rel_bit(a5, r5), rel_bit(b5, r5))),
          mask_union(mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)), rel_bit(a5, r5)),
                     mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5))),
          mask_union_congr(
            mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)),
            mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)),
                       mask_union(rel_bit(b3, r3), rel_bit(b4, r4))),
            rel_bit(Bool.or(a5, b5), r5), mask_union(rel_bit(a5, r5), rel_bit(b5, r5)),
            right34, p5),
          mask_union_four_swap(
            mask_union(rel_bit(a3, r3), rel_bit(a4, r4)),
            mask_union(rel_bit(b3, r3), rel_bit(b4, r4)),
            rel_bit(a5, r5), rel_bit(b5, r5)))
      Equal.trans(Mask6,
        rel_image(Rel6{r0, r1, r2, r3, r4, r5},
          mask_union(Mask6{a0, a1, a2, a3, a4, a5}, Mask6{b0, b1, b2, b3, b4, b5})),
        mask_union(
          mask_union(mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)), rel_bit(a2, r2)),
                     mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2))),
          mask_union(mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)), rel_bit(a5, r5)),
                     mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5)))),
        mask_union(
          rel_image(Rel6{r0, r1, r2, r3, r4, r5}, Mask6{a0, a1, a2, a3, a4, a5}),
          rel_image(Rel6{r0, r1, r2, r3, r4, r5}, Mask6{b0, b1, b2, b3, b4, b5})),
        mask_union_congr(
          mask_union(mask_union(rel_bit(Bool.or(a0, b0), r0), rel_bit(Bool.or(a1, b1), r1)),
                     rel_bit(Bool.or(a2, b2), r2)),
          mask_union(mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)), rel_bit(a2, r2)),
                     mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2))),
          mask_union(mask_union(rel_bit(Bool.or(a3, b3), r3), rel_bit(Bool.or(a4, b4), r4)),
                     rel_bit(Bool.or(a5, b5), r5)),
          mask_union(mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)), rel_bit(a5, r5)),
                     mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5))),
          left012, right345),
        mask_union_four_swap(
          mask_union(mask_union(rel_bit(a0, r0), rel_bit(a1, r1)), rel_bit(a2, r2)),
          mask_union(mask_union(rel_bit(b0, r0), rel_bit(b1, r1)), rel_bit(b2, r2)),
          mask_union(mask_union(rel_bit(a3, r3), rel_bit(a4, r4)), rel_bit(a5, r5)),
          mask_union(mask_union(rel_bit(b3, r3), rel_bit(b4, r4)), rel_bit(b5, r5))))

def rel_image_fold_union(+r: Rel6, +xs: List<&2, Mask6>) ->
    {rel_image(r, fold_union(xs)) == fold_union(map_rel(r, xs)) : Mask6}:
  match xs:
    case Nil{}: rel_image_empty(r)
    case x <> rest:
      Equal.trans(Mask6,
        rel_image(r, mask_union(x, fold_union(rest))),
        mask_union(rel_image(r, x), rel_image(r, fold_union(rest))),
        mask_union(rel_image(r, x), fold_union(map_rel(r, rest))),
        rel_image_union(r, x, fold_union(rest)),
        Equal.cong(Mask6, Mask6, m => mask_union(rel_image(r, x), m),
          rel_image(r, fold_union(rest)), fold_union(map_rel(r, rest)),
          rel_image_fold_union(r, rest)))

# [proof->req~behavioral-structural-compatibility~1]
def rel_image_balanced_union(+r: Rel6, +xs: List<&2, Mask6>) ->
    {rel_image(r, balanced_union(xs)) == balanced_union(map_rel(r, xs)) : Mask6}:
  Equal.trans(Mask6,
    rel_image(r, balanced_union(xs)),
    rel_image(r, fold_union(xs)),
    balanced_union(map_rel(r, xs)),
    Equal.cong(Mask6, Mask6, m => rel_image(r, m),
      balanced_union(xs), fold_union(xs), balanced_union_eq_fold_union(xs)),
    Equal.trans(Mask6,
      rel_image(r, fold_union(xs)),
      fold_union(map_rel(r, xs)),
      balanced_union(map_rel(r, xs)),
      rel_image_fold_union(r, xs),
      Equal.sym(Mask6, balanced_union(map_rel(r, xs)), fold_union(map_rel(r, xs)),
        balanced_union_eq_fold_union(map_rel(r, xs)))))

# ---------------------------------------------------------------------------
# 4. Inclusive `for_range` and slice gathering
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
def for_range_go(+count: Nat, +cur: Nat) -> List<&2, Nat>:
  match count:
    case 0n: Nil{}
    case 1n+cp: cur <> for_range_go(cp, 1n+cur)

def for_range_branch(+ok: Bool, +lo: Nat, +hi: Nat) -> List<&2, Nat>:
  match ok:
    case False{}: Nil{}
    case True{}: for_range_go(1n+nat_sub(hi, lo), lo)

def for_range(+lo: Nat, +hi: Nat) -> List<&2, Nat>:
  for_range_branch(NatLib.is_le(lo, hi), lo, hi)

def nth_mask(+xs: List<&2, Mask6>, +i: Nat) -> Mask6:
  match xs i:
    case Nil{} _: mask_empty()
    case x <> _ 0n: x
    case _ <> rest 1n+ip: nth_mask(rest, ip)

def gather_masks(+slots: List<&2, Mask6>, +idxs: List<&2, Nat>) -> List<&2, Mask6>:
  match idxs:
    case Nil{}: Nil{}
    case i <> rest: nth_mask(slots, i) <> gather_masks(slots, rest)

def lt_imp_is_le_false(+a: Nat, +b: Nat, h: NatLib.Lt(b, a)) ->
    {NatLib.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n _: Logic.false_eq_true_absurd(h, {True{} == False{} : Bool})
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: lt_imp_is_le_false(ap, bp, h)

# [proof->req~behavioral-structural-compatibility~1]
def for_range_empty_of_gt(+lo: Nat, +hi: Nat, h: NatLib.Lt(hi, lo)) ->
    {for_range(lo, hi) == Nil{} : List<&2, Nat>}:
  Equal.cong(Bool, List<&2, Nat>, b => for_range_branch(b, lo, hi),
    NatLib.is_le(lo, hi), False{}, lt_imp_is_le_false(lo, hi, h))

def for_range_go_mem_sound_tail(+cp: Nat, +cur: Nat, +i: Nat,
    pair: Logic.And(NatLib.Le(1n+cur, i), NatLib.Lt(i, Nat.add(1n+cur, cp)))) ->
    Logic.And(NatLib.Le(cur, i), NatLib.Lt(i, Nat.add(cur, 1n+cp))):
  match pair:
    case (hlo, hlt):
      +hadd: {Nat.add(cur, 1n+cp) == 1n+Nat.add(cur, cp) : Nat} = NatLib.add_succ_r(cur, cp)
      (NatLib.le_trans(cur, 1n+cur, i, le_succ_self(cur), hlo),
       %Equal.sym(Nat, Nat.add(cur, 1n+cp), 1n+Nat.add(cur, cp), hadd) : NatLib.Lt(i, _)
       hlt)

def for_range_go_mem_sound_split(+cp: Nat, +cur: Nat, +i: Nat,
    ih: {ListLib.mem_nat(i, for_range_go(cp, 1n+cur)) == True{} : Bool} ->
      Logic.And(NatLib.Le(1n+cur, i), NatLib.Lt(i, Nat.add(1n+cur, cp))),
    branch: Logic.OrData(
      {NatLib.nat_eq(i, cur) == True{} : Bool},
      {ListLib.mem_nat(i, for_range_go(cp, 1n+cur)) == True{} : Bool})) ->
    Logic.And(NatLib.Le(cur, i), NatLib.Lt(i, Nat.add(cur, 1n+cp))):
  match branch:
    case Inl{heq}:
      +hic: {i == cur : Nat} = NatLib.nat_eq_sound(i, cur, heq)
      +hadd: {Nat.add(cur, 1n+cp) == 1n+Nat.add(cur, cp) : Nat} = NatLib.add_succ_r(cur, cp)
      %Equal.sym(Nat, i, cur, hic) : Logic.And(NatLib.Le(cur, _), NatLib.Lt(_, Nat.add(cur, 1n+cp)))
      %Equal.sym(Nat, Nat.add(cur, 1n+cp), 1n+Nat.add(cur, cp), hadd) :
        Logic.And(NatLib.Le(cur, cur), NatLib.Lt(cur, _))
      (NatLib.le_refl(cur), le_add_r(cur, cp))
    case Inr{hmem}:
      for_range_go_mem_sound_tail(cp, cur, i, ih(hmem))

def for_range_go_mem_sound(+count: Nat, +cur: Nat, +i: Nat,
    h: {ListLib.mem_nat(i, for_range_go(count, cur)) == True{} : Bool}) ->
    Logic.And(NatLib.Le(cur, i), NatLib.Lt(i, Nat.add(cur, count))):
  match count:
    case 0n: Logic.false_eq_true_absurd(h, Logic.And(NatLib.Le(cur, i), NatLib.Lt(i, Nat.add(cur, 0n))))
    case 1n+cp:
      for_range_go_mem_sound_split(cp, cur, i,
        hmem => for_range_go_mem_sound(cp, 1n+cur, i, hmem),
        Logic.or_split(NatLib.nat_eq(i, cur), ListLib.mem_nat(i, for_range_go(cp, 1n+cur)), h))

def for_range_mem_sound_finish(+lo: Nat, +hi: Nat, +i: Nat,
    hok: NatLib.Le(lo, hi),
    pair: Logic.And(NatLib.Le(lo, i), NatLib.Lt(i, Nat.add(lo, 1n+nat_sub(hi, lo))))) ->
    Logic.And(NatLib.Le(lo, i), NatLib.Le(i, hi)):
  match pair:
    case (hlo, hlt):
      +hsum: {Nat.add(lo, 1n+nat_sub(hi, lo)) == 1n+hi : Nat} =
        Equal.trans(Nat,
          Nat.add(lo, 1n+nat_sub(hi, lo)),
          1n+Nat.add(lo, nat_sub(hi, lo)),
          1n+hi,
          NatLib.add_succ_r(lo, nat_sub(hi, lo)),
          Equal.cong(Nat, Nat, x => 1n+x, Nat.add(lo, nat_sub(hi, lo)), hi,
            add_sub_cancel(lo, hi, hok)))
      +hle_hi: NatLib.Le(i, hi) =
        %hsum : NatLib.Lt(i, _)
        hlt
      (hlo, hle_hi)

def for_range_mem_sound_go(+lo: Nat, +hi: Nat, +i: Nat,
    +ok: Bool, hok: {NatLib.is_le(lo, hi) == ok : Bool},
    h: {ListLib.mem_nat(i, for_range_branch(ok, lo, hi)) == True{} : Bool}) ->
    Logic.And(NatLib.Le(lo, i), NatLib.Le(i, hi)):
  match ok:
    case False{}:
      Logic.false_eq_true_absurd(h, Logic.And(NatLib.Le(lo, i), NatLib.Le(i, hi)))
    case True{}:
      for_range_mem_sound_finish(lo, hi, i, hok,
        for_range_go_mem_sound(1n+nat_sub(hi, lo), lo, i, h))

# [proof->req~behavioral-structural-compatibility~1]
def for_range_mem_sound(+lo: Nat, +hi: Nat, +i: Nat,
    h: {ListLib.mem_nat(i, for_range(lo, hi)) == True{} : Bool}) ->
    Logic.And(NatLib.Le(lo, i), NatLib.Le(i, hi)):
  for_range_mem_sound_go(lo, hi, i, NatLib.is_le(lo, hi), {==}, h)

def or_true_of_false_imp(+eqb: Bool, +tail: Bool,
    f: {eqb == False{} : Bool} -> {tail == True{} : Bool}) ->
    {Bool.or(eqb, tail) == True{} : Bool}:
  match eqb:
    case True{}: {==}
    case False{}: f({==})

def for_range_go_mem_complete(+count: Nat, +cur: Nat, +i: Nat,
    hlo: NatLib.Le(cur, i), hlt: NatLib.Lt(i, Nat.add(cur, count))) ->
    {ListLib.mem_nat(i, for_range_go(count, cur)) == True{} : Bool}:
  match count:
    case 0n:
      +hlt0: NatLib.Lt(i, cur) =
        %NatLib.add_zero_r(cur) : NatLib.Lt(i, _)
        hlt
      lt_self_absurd(cur, NatLib.le_trans(1n+cur, 1n+i, cur, hlo, hlt0),
        {False{} == True{} : Bool})
    case 1n+cp:
      or_true_of_false_imp(NatLib.nat_eq(i, cur), ListLib.mem_nat(i, for_range_go(cp, 1n+cur)),
        heqb =>
          +hcur_lt: NatLib.Lt(cur, i) =
            le_and_ne_imp_lt(cur, i, hlo, nat_eq_sym_false(cur, i, heqb))
          +hlt_next: NatLib.Lt(i, Nat.add(1n+cur, cp)) =
            %NatLib.add_succ_r(cur, cp) : NatLib.Lt(i, _)
            hlt
          for_range_go_mem_complete(cp, 1n+cur, i, hcur_lt, hlt_next))

# [proof->req~behavioral-structural-compatibility~1]
def for_range_mem_complete(+lo: Nat, +hi: Nat, +i: Nat,
    +hlo: NatLib.Le(lo, i), +hhi: NatLib.Le(i, hi)) ->
    {ListLib.mem_nat(i, for_range(lo, hi)) == True{} : Bool}:
  +hle: NatLib.Le(lo, hi) = NatLib.le_trans(lo, i, hi, hlo, hhi)
  %Equal.sym(Bool, NatLib.is_le(lo, hi), True{}, hle) :
    {ListLib.mem_nat(i, for_range_branch(_, lo, hi)) == True{} : Bool}
  +hsum: {Nat.add(lo, 1n+nat_sub(hi, lo)) == 1n+hi : Nat} =
    Equal.trans(Nat,
      Nat.add(lo, 1n+nat_sub(hi, lo)),
      1n+Nat.add(lo, nat_sub(hi, lo)),
      1n+hi,
      NatLib.add_succ_r(lo, nat_sub(hi, lo)),
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(lo, nat_sub(hi, lo)), hi,
        add_sub_cancel(lo, hi, hle)))
  +hlt: NatLib.Lt(i, Nat.add(lo, 1n+nat_sub(hi, lo))) =
    %Equal.sym(Nat, Nat.add(lo, 1n+nat_sub(hi, lo)), 1n+hi, hsum) : NatLib.Lt(i, _)
    hhi
  for_range_go_mem_complete(1n+nat_sub(hi, lo), lo, i, hlo, hlt)

# [proof->req~behavioral-structural-compatibility~1]
def for_range_hi_in_range(+lo: Nat, +hi: Nat, +hle: NatLib.Le(lo, hi)) ->
    {ListLib.mem_nat(hi, for_range(lo, hi)) == True{} : Bool}:
  for_range_mem_complete(lo, hi, hi, hle, NatLib.le_refl(hi))

# ---------------------------------------------------------------------------
# 5. Disjoint-slot cardinality and sum additivity vs. aliasing discrepancy
# ---------------------------------------------------------------------------

# [impl->req~behavioral-integer-aggregates~1]
def bit_disjoint(+a: Bool, +b: Bool) -> Bool:
  Bool.not(Bool.and(a, b))

def mask_disjoint(+a: Mask6, +b: Mask6) -> Bool:
  match a b:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      Bool.and(bit_disjoint(a0, b0),
        Bool.and(bit_disjoint(a1, b1),
          Bool.and(bit_disjoint(a2, b2),
            Bool.and(bit_disjoint(a3, b3),
              Bool.and(bit_disjoint(a4, b4), bit_disjoint(a5, b5))))))

def bool_val(+b: Bool, +v: Nat) -> Nat:
  match b:
    case False{}: 0n
    case True{}: v

def mask_card(+m: Mask6) -> Nat:
  match m:
    case Mask6{b0, b1, b2, b3, b4, b5}:
      Nat.add(
        Nat.add(Nat.add(Logic.bool_to_nat(b0), Logic.bool_to_nat(b1)), Logic.bool_to_nat(b2)),
        Nat.add(Nat.add(Logic.bool_to_nat(b3), Logic.bool_to_nat(b4)), Logic.bool_to_nat(b5)))

def mask_sum(+m: Mask6, +vs: Vals6) -> Nat:
  match m vs:
    case Mask6{b0, b1, b2, b3, b4, b5} Vals6{v0, v1, v2, v3, v4, v5}:
      Nat.add(
        Nat.add(Nat.add(bool_val(b0, v0), bool_val(b1, v1)), bool_val(b2, v2)),
        Nat.add(Nat.add(bool_val(b3, v3), bool_val(b4, v4)), bool_val(b5, v5)))

def bit_card_or_disjoint(+a: Bool, +b: Bool, h: {bit_disjoint(a, b) == True{} : Bool}) ->
    {Logic.bool_to_nat(Bool.or(a, b)) == Nat.add(Logic.bool_to_nat(a), Logic.bool_to_nat(b)) : Nat}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Logic.false_eq_true_absurd(h, {1n == 2n : Nat})

def bit_val_or_disjoint(+a: Bool, +b: Bool, +v: Nat, h: {bit_disjoint(a, b) == True{} : Bool}) ->
    {bool_val(Bool.or(a, b), v) == Nat.add(bool_val(a, v), bool_val(b, v)) : Nat}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}:
      Equal.sym(Nat, Nat.add(v, 0n), v, NatLib.add_zero_r(v))
    case True{} True{}:
      Logic.false_eq_true_absurd(h, {v == Nat.add(v, v) : Nat})

def add_congr(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat,
    ha: {a1 == a2 : Nat}, hb: {b1 == b2 : Nat}) ->
    {Nat.add(a1, b1) == Nat.add(a2, b2) : Nat}:
  %ha : {Nat.add(a1, b1) == Nat.add(_, b2) : Nat}
  %hb : {Nat.add(a1, b1) == Nat.add(a1, _) : Nat}
  {==}

# [proof->req~behavioral-integer-aggregates~1]
def mask_card_union_disjoint(+a: Mask6, +b: Mask6,
    +h: {mask_disjoint(a, b) == True{} : Bool}) ->
    {mask_card(mask_union(a, b)) == Nat.add(mask_card(a), mask_card(b)) : Nat}:
  match a b:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5}:
      +r4: Bool = Bool.and(bit_disjoint(a4, b4), bit_disjoint(a5, b5))
      +r3: Bool = Bool.and(bit_disjoint(a3, b3), r4)
      +r2: Bool = Bool.and(bit_disjoint(a2, b2), r3)
      +r1: Bool = Bool.and(bit_disjoint(a1, b1), r2)
      +d0: {bit_disjoint(a0, b0) == True{} : Bool} = Logic.and_left(bit_disjoint(a0, b0), r1, h)
      +h1: {r1 == True{} : Bool} = Logic.and_right(bit_disjoint(a0, b0), r1, h)
      +d1: {bit_disjoint(a1, b1) == True{} : Bool} = Logic.and_left(bit_disjoint(a1, b1), r2, h1)
      +h2: {r2 == True{} : Bool} = Logic.and_right(bit_disjoint(a1, b1), r2, h1)
      +d2: {bit_disjoint(a2, b2) == True{} : Bool} = Logic.and_left(bit_disjoint(a2, b2), r3, h2)
      +h3: {r3 == True{} : Bool} = Logic.and_right(bit_disjoint(a2, b2), r3, h2)
      +d3: {bit_disjoint(a3, b3) == True{} : Bool} = Logic.and_left(bit_disjoint(a3, b3), r4, h3)
      +h4: {r4 == True{} : Bool} = Logic.and_right(bit_disjoint(a3, b3), r4, h3)
      +d4: {bit_disjoint(a4, b4) == True{} : Bool} = Logic.and_left(bit_disjoint(a4, b4), bit_disjoint(a5, b5), h4)
      +d5: {bit_disjoint(a5, b5) == True{} : Bool} = Logic.and_right(bit_disjoint(a4, b4), bit_disjoint(a5, b5), h4)
      +na0: Nat = Logic.bool_to_nat(a0)
      +na1: Nat = Logic.bool_to_nat(a1)
      +na2: Nat = Logic.bool_to_nat(a2)
      +na3: Nat = Logic.bool_to_nat(a3)
      +na4: Nat = Logic.bool_to_nat(a4)
      +na5: Nat = Logic.bool_to_nat(a5)
      +nb0: Nat = Logic.bool_to_nat(b0)
      +nb1: Nat = Logic.bool_to_nat(b1)
      +nb2: Nat = Logic.bool_to_nat(b2)
      +nb3: Nat = Logic.bool_to_nat(b3)
      +nb4: Nat = Logic.bool_to_nat(b4)
      +nb5: Nat = Logic.bool_to_nat(b5)
      +u0: Nat = Logic.bool_to_nat(Bool.or(a0, b0))
      +u1: Nat = Logic.bool_to_nat(Bool.or(a1, b1))
      +u2: Nat = Logic.bool_to_nat(Bool.or(a2, b2))
      +u3: Nat = Logic.bool_to_nat(Bool.or(a3, b3))
      +u4: Nat = Logic.bool_to_nat(Bool.or(a4, b4))
      +u5: Nat = Logic.bool_to_nat(Bool.or(a5, b5))
      +p0: {u0 == Nat.add(na0, nb0) : Nat} = bit_card_or_disjoint(a0, b0, d0)
      +p1: {u1 == Nat.add(na1, nb1) : Nat} = bit_card_or_disjoint(a1, b1, d1)
      +p2: {u2 == Nat.add(na2, nb2) : Nat} = bit_card_or_disjoint(a2, b2, d2)
      +p3: {u3 == Nat.add(na3, nb3) : Nat} = bit_card_or_disjoint(a3, b3, d3)
      +p4: {u4 == Nat.add(na4, nb4) : Nat} = bit_card_or_disjoint(a4, b4, d4)
      +p5: {u5 == Nat.add(na5, nb5) : Nat} = bit_card_or_disjoint(a5, b5, d5)
      +l01: {Nat.add(u0, u1) == Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)) : Nat} =
        Equal.trans(Nat,
          Nat.add(u0, u1),
          Nat.add(Nat.add(na0, nb0), Nat.add(na1, nb1)),
          Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)),
          add_congr(u0, Nat.add(na0, nb0), u1, Nat.add(na1, nb1), p0, p1),
          add_four_swap(na0, nb0, na1, nb1))
      +l012: {Nat.add(Nat.add(u0, u1), u2) ==
              Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)) : Nat} =
        Equal.trans(Nat,
          Nat.add(Nat.add(u0, u1), u2),
          Nat.add(Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)), Nat.add(na2, nb2)),
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          add_congr(Nat.add(u0, u1), Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)), u2, Nat.add(na2, nb2), l01, p2),
          add_four_swap(Nat.add(na0, na1), Nat.add(nb0, nb1), na2, nb2))
      +r34: {Nat.add(u3, u4) == Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)) : Nat} =
        Equal.trans(Nat,
          Nat.add(u3, u4),
          Nat.add(Nat.add(na3, nb3), Nat.add(na4, nb4)),
          Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)),
          add_congr(u3, Nat.add(na3, nb3), u4, Nat.add(na4, nb4), p3, p4),
          add_four_swap(na3, nb3, na4, nb4))
      +r345: {Nat.add(Nat.add(u3, u4), u5) ==
              Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)) : Nat} =
        Equal.trans(Nat,
          Nat.add(Nat.add(u3, u4), u5),
          Nat.add(Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)), Nat.add(na5, nb5)),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)),
          add_congr(Nat.add(u3, u4), Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)), u5, Nat.add(na5, nb5), r34, p5),
          add_four_swap(Nat.add(na3, na4), Nat.add(nb3, nb4), na5, nb5))
      Equal.trans(Nat,
        Nat.add(Nat.add(Nat.add(u0, u1), u2), Nat.add(Nat.add(u3, u4), u5)),
        Nat.add(
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5))),
        Nat.add(
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(na3, na4), na5)),
          Nat.add(Nat.add(Nat.add(nb0, nb1), nb2), Nat.add(Nat.add(nb3, nb4), nb5))),
        add_congr(
          Nat.add(Nat.add(u0, u1), u2),
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          Nat.add(Nat.add(u3, u4), u5),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)),
          l012, r345),
        add_four_swap(
          Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2),
          Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)))

# [proof->req~behavioral-integer-aggregates~1]
def mask_sum_union_disjoint(+a: Mask6, +b: Mask6, +vs: Vals6,
    +h: {mask_disjoint(a, b) == True{} : Bool}) ->
    {mask_sum(mask_union(a, b), vs) == Nat.add(mask_sum(a, vs), mask_sum(b, vs)) : Nat}:
  match a b vs:
    case Mask6{a0, a1, a2, a3, a4, a5} Mask6{b0, b1, b2, b3, b4, b5} Vals6{v0, v1, v2, v3, v4, v5}:
      +r4: Bool = Bool.and(bit_disjoint(a4, b4), bit_disjoint(a5, b5))
      +r3: Bool = Bool.and(bit_disjoint(a3, b3), r4)
      +r2: Bool = Bool.and(bit_disjoint(a2, b2), r3)
      +r1: Bool = Bool.and(bit_disjoint(a1, b1), r2)
      +d0: {bit_disjoint(a0, b0) == True{} : Bool} = Logic.and_left(bit_disjoint(a0, b0), r1, h)
      +h1: {r1 == True{} : Bool} = Logic.and_right(bit_disjoint(a0, b0), r1, h)
      +d1: {bit_disjoint(a1, b1) == True{} : Bool} = Logic.and_left(bit_disjoint(a1, b1), r2, h1)
      +h2: {r2 == True{} : Bool} = Logic.and_right(bit_disjoint(a1, b1), r2, h1)
      +d2: {bit_disjoint(a2, b2) == True{} : Bool} = Logic.and_left(bit_disjoint(a2, b2), r3, h2)
      +h3: {r3 == True{} : Bool} = Logic.and_right(bit_disjoint(a2, b2), r3, h2)
      +d3: {bit_disjoint(a3, b3) == True{} : Bool} = Logic.and_left(bit_disjoint(a3, b3), r4, h3)
      +h4: {r4 == True{} : Bool} = Logic.and_right(bit_disjoint(a3, b3), r4, h3)
      +d4: {bit_disjoint(a4, b4) == True{} : Bool} = Logic.and_left(bit_disjoint(a4, b4), bit_disjoint(a5, b5), h4)
      +d5: {bit_disjoint(a5, b5) == True{} : Bool} = Logic.and_right(bit_disjoint(a4, b4), bit_disjoint(a5, b5), h4)
      +na0: Nat = bool_val(a0, v0)
      +na1: Nat = bool_val(a1, v1)
      +na2: Nat = bool_val(a2, v2)
      +na3: Nat = bool_val(a3, v3)
      +na4: Nat = bool_val(a4, v4)
      +na5: Nat = bool_val(a5, v5)
      +nb0: Nat = bool_val(b0, v0)
      +nb1: Nat = bool_val(b1, v1)
      +nb2: Nat = bool_val(b2, v2)
      +nb3: Nat = bool_val(b3, v3)
      +nb4: Nat = bool_val(b4, v4)
      +nb5: Nat = bool_val(b5, v5)
      +u0: Nat = bool_val(Bool.or(a0, b0), v0)
      +u1: Nat = bool_val(Bool.or(a1, b1), v1)
      +u2: Nat = bool_val(Bool.or(a2, b2), v2)
      +u3: Nat = bool_val(Bool.or(a3, b3), v3)
      +u4: Nat = bool_val(Bool.or(a4, b4), v4)
      +u5: Nat = bool_val(Bool.or(a5, b5), v5)
      +p0: {u0 == Nat.add(na0, nb0) : Nat} = bit_val_or_disjoint(a0, b0, v0, d0)
      +p1: {u1 == Nat.add(na1, nb1) : Nat} = bit_val_or_disjoint(a1, b1, v1, d1)
      +p2: {u2 == Nat.add(na2, nb2) : Nat} = bit_val_or_disjoint(a2, b2, v2, d2)
      +p3: {u3 == Nat.add(na3, nb3) : Nat} = bit_val_or_disjoint(a3, b3, v3, d3)
      +p4: {u4 == Nat.add(na4, nb4) : Nat} = bit_val_or_disjoint(a4, b4, v4, d4)
      +p5: {u5 == Nat.add(na5, nb5) : Nat} = bit_val_or_disjoint(a5, b5, v5, d5)
      +l01: {Nat.add(u0, u1) == Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)) : Nat} =
        Equal.trans(Nat,
          Nat.add(u0, u1),
          Nat.add(Nat.add(na0, nb0), Nat.add(na1, nb1)),
          Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)),
          add_congr(u0, Nat.add(na0, nb0), u1, Nat.add(na1, nb1), p0, p1),
          add_four_swap(na0, nb0, na1, nb1))
      +l012: {Nat.add(Nat.add(u0, u1), u2) ==
              Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)) : Nat} =
        Equal.trans(Nat,
          Nat.add(Nat.add(u0, u1), u2),
          Nat.add(Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)), Nat.add(na2, nb2)),
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          add_congr(Nat.add(u0, u1), Nat.add(Nat.add(na0, na1), Nat.add(nb0, nb1)), u2, Nat.add(na2, nb2), l01, p2),
          add_four_swap(Nat.add(na0, na1), Nat.add(nb0, nb1), na2, nb2))
      +r34: {Nat.add(u3, u4) == Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)) : Nat} =
        Equal.trans(Nat,
          Nat.add(u3, u4),
          Nat.add(Nat.add(na3, nb3), Nat.add(na4, nb4)),
          Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)),
          add_congr(u3, Nat.add(na3, nb3), u4, Nat.add(na4, nb4), p3, p4),
          add_four_swap(na3, nb3, na4, nb4))
      +r345: {Nat.add(Nat.add(u3, u4), u5) ==
              Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)) : Nat} =
        Equal.trans(Nat,
          Nat.add(Nat.add(u3, u4), u5),
          Nat.add(Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)), Nat.add(na5, nb5)),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)),
          add_congr(Nat.add(u3, u4), Nat.add(Nat.add(na3, na4), Nat.add(nb3, nb4)), u5, Nat.add(na5, nb5), r34, p5),
          add_four_swap(Nat.add(na3, na4), Nat.add(nb3, nb4), na5, nb5))
      Equal.trans(Nat,
        Nat.add(Nat.add(Nat.add(u0, u1), u2), Nat.add(Nat.add(u3, u4), u5)),
        Nat.add(
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5))),
        Nat.add(
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(na3, na4), na5)),
          Nat.add(Nat.add(Nat.add(nb0, nb1), nb2), Nat.add(Nat.add(nb3, nb4), nb5))),
        add_congr(
          Nat.add(Nat.add(u0, u1), u2),
          Nat.add(Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2)),
          Nat.add(Nat.add(u3, u4), u5),
          Nat.add(Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)),
          l012, r345),
        add_four_swap(
          Nat.add(Nat.add(na0, na1), na2), Nat.add(Nat.add(nb0, nb1), nb2),
          Nat.add(Nat.add(na3, na4), na5), Nat.add(Nat.add(nb3, nb4), nb5)))

def bit_disjoint_or_r(+x: Bool, +y: Bool, +z: Bool,
    hy: {bit_disjoint(x, y) == True{} : Bool}, hz: {bit_disjoint(x, z) == True{} : Bool}) ->
    {bit_disjoint(x, Bool.or(y, z)) == True{} : Bool}:
  match x y z:
    case False{} _ _: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: hz
    case True{} True{} _: hy

def mask_disjoint_union_r(+x: Mask6, +y: Mask6, +z: Mask6,
    +hy: {mask_disjoint(x, y) == True{} : Bool},
    +hz: {mask_disjoint(x, z) == True{} : Bool}) ->
    {mask_disjoint(x, mask_union(y, z)) == True{} : Bool}:
  match x y z:
    case Mask6{x0, x1, x2, x3, x4, x5} Mask6{y0, y1, y2, y3, y4, y5} Mask6{z0, z1, z2, z3, z4, z5}:
      +ry4: Bool = Bool.and(bit_disjoint(x4, y4), bit_disjoint(x5, y5))
      +ry3: Bool = Bool.and(bit_disjoint(x3, y3), ry4)
      +ry2: Bool = Bool.and(bit_disjoint(x2, y2), ry3)
      +ry1: Bool = Bool.and(bit_disjoint(x1, y1), ry2)
      +hy1: {ry1 == True{} : Bool} = Logic.and_right(bit_disjoint(x0, y0), ry1, hy)
      +hy2: {ry2 == True{} : Bool} = Logic.and_right(bit_disjoint(x1, y1), ry2, hy1)
      +hy3: {ry3 == True{} : Bool} = Logic.and_right(bit_disjoint(x2, y2), ry3, hy2)
      +hy4: {ry4 == True{} : Bool} = Logic.and_right(bit_disjoint(x3, y3), ry4, hy3)
      +rz4: Bool = Bool.and(bit_disjoint(x4, z4), bit_disjoint(x5, z5))
      +rz3: Bool = Bool.and(bit_disjoint(x3, z3), rz4)
      +rz2: Bool = Bool.and(bit_disjoint(x2, z2), rz3)
      +rz1: Bool = Bool.and(bit_disjoint(x1, z1), rz2)
      +hz1: {rz1 == True{} : Bool} = Logic.and_right(bit_disjoint(x0, z0), rz1, hz)
      +hz2: {rz2 == True{} : Bool} = Logic.and_right(bit_disjoint(x1, z1), rz2, hz1)
      +hz3: {rz3 == True{} : Bool} = Logic.and_right(bit_disjoint(x2, z2), rz3, hz2)
      +hz4: {rz4 == True{} : Bool} = Logic.and_right(bit_disjoint(x3, z3), rz4, hz3)
      +u5: Bool = bit_disjoint(x5, Bool.or(y5, z5))
      +u4: Bool = bit_disjoint(x4, Bool.or(y4, z4))
      +u3: Bool = bit_disjoint(x3, Bool.or(y3, z3))
      +u2: Bool = bit_disjoint(x2, Bool.or(y2, z2))
      +u1: Bool = bit_disjoint(x1, Bool.or(y1, z1))
      +u0: Bool = bit_disjoint(x0, Bool.or(y0, z0))
      +ru4: Bool = Bool.and(u4, u5)
      +ru3: Bool = Bool.and(u3, ru4)
      +ru2: Bool = Bool.and(u2, ru3)
      +ru1: Bool = Bool.and(u1, ru2)
      Logic.and_join(u0, ru1,
        bit_disjoint_or_r(x0, y0, z0,
          Logic.and_left(bit_disjoint(x0, y0), ry1, hy),
          Logic.and_left(bit_disjoint(x0, z0), rz1, hz)),
        Logic.and_join(u1, ru2,
          bit_disjoint_or_r(x1, y1, z1,
            Logic.and_left(bit_disjoint(x1, y1), ry2, hy1),
            Logic.and_left(bit_disjoint(x1, z1), rz2, hz1)),
          Logic.and_join(u2, ru3,
            bit_disjoint_or_r(x2, y2, z2,
              Logic.and_left(bit_disjoint(x2, y2), ry3, hy2),
              Logic.and_left(bit_disjoint(x2, z2), rz3, hz2)),
            Logic.and_join(u3, ru4,
              bit_disjoint_or_r(x3, y3, z3,
                Logic.and_left(bit_disjoint(x3, y3), ry4, hy3),
                Logic.and_left(bit_disjoint(x3, z3), rz4, hz3)),
              Logic.and_join(u4, u5,
                bit_disjoint_or_r(x4, y4, z4,
                  Logic.and_left(bit_disjoint(x4, y4), bit_disjoint(x5, y5), hy4),
                  Logic.and_left(bit_disjoint(x4, z4), bit_disjoint(x5, z5), hz4)),
                bit_disjoint_or_r(x5, y5, z5,
                  Logic.and_right(bit_disjoint(x4, y4), bit_disjoint(x5, y5), hy4),
                  Logic.and_right(bit_disjoint(x4, z4), bit_disjoint(x5, z5), hz4)))))))

def bit_disjoint_false_r(+b: Bool) -> {bit_disjoint(b, False{}) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def mask_disjoint_empty_r(+x: Mask6) -> {mask_disjoint(x, mask_empty()) == True{} : Bool}:
  match x:
    case Mask6{x0, x1, x2, x3, x4, x5}:
      +d5: Bool = bit_disjoint(x5, False{})
      +d4: Bool = bit_disjoint(x4, False{})
      +d3: Bool = bit_disjoint(x3, False{})
      +d2: Bool = bit_disjoint(x2, False{})
      +d1: Bool = bit_disjoint(x1, False{})
      +d0: Bool = bit_disjoint(x0, False{})
      +r4: Bool = Bool.and(d4, d5)
      +r3: Bool = Bool.and(d3, r4)
      +r2: Bool = Bool.and(d2, r3)
      +r1: Bool = Bool.and(d1, r2)
      Logic.and_join(d0, r1, bit_disjoint_false_r(x0),
        Logic.and_join(d1, r2, bit_disjoint_false_r(x1),
          Logic.and_join(d2, r3, bit_disjoint_false_r(x2),
            Logic.and_join(d3, r4, bit_disjoint_false_r(x3),
              Logic.and_join(d4, d5, bit_disjoint_false_r(x4), bit_disjoint_false_r(x5))))))

# [impl->req~behavioral-integer-aggregates~1]
def disjoint_from_all(+m: Mask6, +xs: List<&2, Mask6>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest: Bool.and(mask_disjoint(m, x), disjoint_from_all(m, rest))

def pairwise_disjoint(+xs: List<&2, Mask6>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest: Bool.and(disjoint_from_all(x, rest), pairwise_disjoint(rest))

def sum_cards(+xs: List<&2, Mask6>) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(mask_card(x), sum_cards(rest))

def sum_slot_sums(+xs: List<&2, Mask6>, +vs: Vals6) -> Nat:
  match xs:
    case Nil{}: 0n
    case x <> rest: Nat.add(mask_sum(x, vs), sum_slot_sums(rest, vs))

def disjoint_from_fold(+m: Mask6, +xs: List<&2, Mask6>,
    +h: {disjoint_from_all(m, xs) == True{} : Bool}) ->
    {mask_disjoint(m, fold_union(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: mask_disjoint_empty_r(m)
    case x <> rest:
      mask_disjoint_union_r(m, x, fold_union(rest),
        Logic.and_left(mask_disjoint(m, x), disjoint_from_all(m, rest), h),
        disjoint_from_fold(m, rest, Logic.and_right(mask_disjoint(m, x), disjoint_from_all(m, rest), h)))

def fold_union_card_disjoint(+xs: List<&2, Mask6>,
    +h: {pairwise_disjoint(xs) == True{} : Bool}) ->
    {mask_card(fold_union(xs)) == sum_cards(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> rest:
      +hd: {mask_disjoint(x, fold_union(rest)) == True{} : Bool} =
        disjoint_from_fold(x, rest, Logic.and_left(disjoint_from_all(x, rest), pairwise_disjoint(rest), h))
      +hr: {pairwise_disjoint(rest) == True{} : Bool} =
        Logic.and_right(disjoint_from_all(x, rest), pairwise_disjoint(rest), h)
      Equal.trans(Nat,
        mask_card(mask_union(x, fold_union(rest))),
        Nat.add(mask_card(x), mask_card(fold_union(rest))),
        Nat.add(mask_card(x), sum_cards(rest)),
        mask_card_union_disjoint(x, fold_union(rest), hd),
        Equal.cong(Nat, Nat, n => Nat.add(mask_card(x), n),
          mask_card(fold_union(rest)), sum_cards(rest),
          fold_union_card_disjoint(rest, hr)))

def mask_sum_empty(+vs: Vals6) -> {mask_sum(mask_empty(), vs) == 0n : Nat}:
  match vs:
    case Vals6{_, _, _, _, _, _}: {==}

def fold_union_sum_disjoint(+xs: List<&2, Mask6>, +vs: Vals6,
    +h: {pairwise_disjoint(xs) == True{} : Bool}) ->
    {mask_sum(fold_union(xs), vs) == sum_slot_sums(xs, vs) : Nat}:
  match xs:
    case Nil{}: mask_sum_empty(vs)
    case x <> rest:
      +hd: {mask_disjoint(x, fold_union(rest)) == True{} : Bool} =
        disjoint_from_fold(x, rest, Logic.and_left(disjoint_from_all(x, rest), pairwise_disjoint(rest), h))
      +hr: {pairwise_disjoint(rest) == True{} : Bool} =
        Logic.and_right(disjoint_from_all(x, rest), pairwise_disjoint(rest), h)
      Equal.trans(Nat,
        mask_sum(mask_union(x, fold_union(rest)), vs),
        Nat.add(mask_sum(x, vs), mask_sum(fold_union(rest), vs)),
        Nat.add(mask_sum(x, vs), sum_slot_sums(rest, vs)),
        mask_sum_union_disjoint(x, fold_union(rest), vs, hd),
        Equal.cong(Nat, Nat, n => Nat.add(mask_sum(x, vs), n),
          mask_sum(fold_union(rest), vs), sum_slot_sums(rest, vs),
          fold_union_sum_disjoint(rest, vs, hr)))

# [proof->req~behavioral-integer-aggregates~1]
def balanced_union_card_disjoint(+xs: List<&2, Mask6>,
    +h: {pairwise_disjoint(xs) == True{} : Bool}) ->
    {mask_card(balanced_union(xs)) == sum_cards(xs) : Nat}:
  Equal.trans(Nat,
    mask_card(balanced_union(xs)),
    mask_card(fold_union(xs)),
    sum_cards(xs),
    Equal.cong(Mask6, Nat, m => mask_card(m),
      balanced_union(xs), fold_union(xs), balanced_union_eq_fold_union(xs)),
    fold_union_card_disjoint(xs, h))

# [proof->req~behavioral-integer-aggregates~1]
def balanced_union_sum_disjoint(+xs: List<&2, Mask6>, +vs: Vals6,
    +h: {pairwise_disjoint(xs) == True{} : Bool}) ->
    {mask_sum(balanced_union(xs), vs) == sum_slot_sums(xs, vs) : Nat}:
  Equal.trans(Nat,
    mask_sum(balanced_union(xs), vs),
    mask_sum(fold_union(xs), vs),
    sum_slot_sums(xs, vs),
    Equal.cong(Mask6, Nat, m => mask_sum(m, vs),
      balanced_union(xs), fold_union(xs), balanced_union_eq_fold_union(xs)),
    fold_union_sum_disjoint(xs, vs, h))

# ---------------------------------------------------------------------------
# 6. Zero-length array non-instantiation, bidirectional hygiene, and
#    empty-slice neutral folds
# ---------------------------------------------------------------------------

# [impl->req~behavioral-structural-compatibility~1]
def shape_size(+dims: List<&2, Nat>) -> Nat:
  match dims:
    case Nil{}: 1n
    case d <> ds: Nat.mul(d, shape_size(ds))

def shape_has_zero(+dims: List<&2, Nat>) -> Bool:
  match dims:
    case Nil{}: False{}
    case d <> ds: Bool.or(NatLib.nat_eq(d, 0n), shape_has_zero(ds))

def shape_has_zero_step(+d: Nat, +ds: List<&2, Nat>,
    ih: {shape_has_zero(ds) == True{} : Bool} -> {shape_size(ds) == 0n : Nat},
    branch: Logic.OrData({NatLib.nat_eq(d, 0n) == True{} : Bool},
                         {shape_has_zero(ds) == True{} : Bool})) ->
    {Nat.mul(d, shape_size(ds)) == 0n : Nat}:
  match branch:
    case Inl{hd0}:
      +hd: {d == 0n : Nat} = NatLib.nat_eq_sound(d, 0n, hd0)
      %Equal.sym(Nat, d, 0n, hd) : {Nat.mul(_, shape_size(ds)) == 0n : Nat}
      {==}
    case Inr{hds}:
      +hs: {shape_size(ds) == 0n : Nat} = ih(hds)
      %Equal.sym(Nat, shape_size(ds), 0n, hs) : {Nat.mul(d, _) == 0n : Nat}
      nat_mul_zero_r(d)

def shape_has_zero_imp_size_zero(+dims: List<&2, Nat>,
    h: {shape_has_zero(dims) == True{} : Bool}) ->
    {shape_size(dims) == 0n : Nat}:
  match dims:
    case Nil{}: Logic.false_eq_true_absurd(h, {1n == 0n : Nat})
    case d <> ds:
      shape_has_zero_step(d, ds,
        hds => shape_has_zero_imp_size_zero(ds, hds),
        Logic.or_split(NatLib.nat_eq(d, 0n), shape_has_zero(ds), h))

def mono_request_branch(+hit: Bool, +tbl: List<&2, Nat>, +key: Nat) -> List<&2, Nat>:
  match hit:
    case True{}: tbl
    case False{}: key <> tbl

def mono_request(+tbl: List<&2, Nat>, +key: Nat) -> List<&2, Nat>:
  mono_request_branch(ListLib.mem_nat(key, tbl), tbl, key)

def mono_request_if_nonempty_branch(+nonempty: Bool, +tbl: List<&2, Nat>, +key: Nat) -> List<&2, Nat>:
  match nonempty:
    case False{}: tbl
    case True{}: mono_request(tbl, key)

# [impl->req~behavioral-structural-compatibility~1]
def mono_request_if_nonempty(+dims: List<&2, Nat>, +tbl: List<&2, Nat>, +key: Nat) -> List<&2, Nat>:
  mono_request_if_nonempty_branch(NatLib.is_lt(0n, shape_size(dims)), tbl, key)

# [proof->req~behavioral-structural-compatibility~1]
def zero_dim_no_request(+dims: List<&2, Nat>, +tbl: List<&2, Nat>, +key: Nat,
    h0: {shape_has_zero(dims) == True{} : Bool}) ->
    {mono_request_if_nonempty(dims, tbl, key) == tbl : List<&2, Nat>}:
  +hs: {shape_size(dims) == 0n : Nat} = shape_has_zero_imp_size_zero(dims, h0)
  %Equal.sym(Nat, shape_size(dims), 0n, hs) :
    {mono_request_if_nonempty_branch(NatLib.is_lt(0n, _), tbl, key) == tbl : List<&2, Nat>}
  {==}

# [impl->req~behavioral-structural-compatibility~1]
def disjoint_from_names(+emitted: List<&2, Nat>, +scope: List<&2, Nat>) -> Bool:
  match emitted:
    case Nil{}: True{}
    case nm <> rest:
      Bool.and(Bool.not(ListLib.mem_nat(nm, scope)), disjoint_from_names(rest, scope))

def is_hygienic(+emitted: List<&2, Nat>, +own: List<&2, Nat>, +sup: List<&2, Nat>) -> Bool:
  Bool.and(
    ListLib.nodup_nat(emitted),
    Bool.and(disjoint_from_names(emitted, own), disjoint_from_names(emitted, sup)))

def is_bidirectional_hygienic(+emitted: List<&2, Nat>, +own: List<&2, Nat>,
    +sup: List<&2, Nat>, +sub: List<&2, Nat>) -> Bool:
  Bool.and(
    ListLib.nodup_nat(emitted),
    Bool.and(
      disjoint_from_names(emitted, own),
      Bool.and(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub))))

def resolve_extended_branch(+hit: Bool, +existing_decl: Nat, +emitted_decl: Nat) -> Nat:
  match hit:
    case True{}: emitted_decl
    case False{}: existing_decl

def resolve_extended(+emitted: List<&2, Nat>, +nm: Nat,
    +existing_decl: Nat, +emitted_decl: Nat) -> Nat:
  resolve_extended_branch(ListLib.mem_nat(nm, emitted), existing_decl, emitted_decl)

def disjoint_head_ne_go(+e: Nat, +nm: Nat, +scope: List<&2, Nat>,
    +he_not: {ListLib.mem_nat(e, scope) == False{} : Bool},
    +hnm_in: {ListLib.mem_nat(nm, scope) == True{} : Bool},
    +eqb: Bool, heqb: {NatLib.nat_eq(nm, e) == eqb : Bool}) ->
    {eqb == False{} : Bool}:
  match eqb:
    case False{}: {==}
    case True{}:
      +heq: {nm == e : Nat} = NatLib.nat_eq_sound(nm, e, heqb)
      +h_e_true: {ListLib.mem_nat(e, scope) == True{} : Bool} =
        %heq : {ListLib.mem_nat(_, scope) == True{} : Bool}
        hnm_in
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, ListLib.mem_nat(e, scope), True{},
          Equal.sym(Bool, ListLib.mem_nat(e, scope), False{}, he_not),
          h_e_true),
        {True{} == False{} : Bool})

def disjoint_from_names_not_mem(+emitted: List<&2, Nat>, +scope: List<&2, Nat>, +nm: Nat,
    +hdisj: {disjoint_from_names(emitted, scope) == True{} : Bool},
    +hin: {ListLib.mem_nat(nm, scope) == True{} : Bool}) ->
    {ListLib.mem_nat(nm, emitted) == False{} : Bool}:
  match emitted:
    case Nil{}: {==}
    case e <> rest:
      +hnot: {Bool.not(ListLib.mem_nat(e, scope)) == True{} : Bool} =
        Logic.and_left(Bool.not(ListLib.mem_nat(e, scope)), disjoint_from_names(rest, scope), hdisj)
      +hrest: {disjoint_from_names(rest, scope) == True{} : Bool} =
        Logic.and_right(Bool.not(ListLib.mem_nat(e, scope)), disjoint_from_names(rest, scope), hdisj)
      +he_false: {ListLib.mem_nat(e, scope) == False{} : Bool} =
        Logic.not_true_to_false(ListLib.mem_nat(e, scope), hnot)
      +hne: {NatLib.nat_eq(nm, e) == False{} : Bool} =
        disjoint_head_ne_go(e, nm, scope, he_false, hin, NatLib.nat_eq(nm, e), {==})
      %Equal.sym(Bool, NatLib.nat_eq(nm, e), False{}, hne) :
        {Bool.or(_, ListLib.mem_nat(nm, rest)) == False{} : Bool}
      disjoint_from_names_not_mem(rest, scope, nm, hrest, hin)

# [proof->req~behavioral-structural-compatibility~1]
def bidirectional_hygiene_preserves_sub(+emitted: List<&2, Nat>, +own: List<&2, Nat>,
    +sup: List<&2, Nat>, +sub: List<&2, Nat>, +nm: Nat,
    +existing_decl: Nat, +emitted_decl: Nat,
    +hhyg: {is_bidirectional_hygienic(emitted, own, sup, sub) == True{} : Bool},
    +hsub: {ListLib.mem_nat(nm, sub) == True{} : Bool}) ->
    {resolve_extended(emitted, nm, existing_decl, emitted_decl) == existing_decl : Nat}:
  +hscopes: {Bool.and(disjoint_from_names(emitted, own),
      Bool.and(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub))) == True{} : Bool} =
    Logic.and_right(ListLib.nodup_nat(emitted),
      Bool.and(disjoint_from_names(emitted, own),
        Bool.and(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub))), hhyg)
  +hsupsub: {Bool.and(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub)) == True{} : Bool} =
    Logic.and_right(disjoint_from_names(emitted, own),
      Bool.and(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub)), hscopes)
  +hdsub: {disjoint_from_names(emitted, sub) == True{} : Bool} =
    Logic.and_right(disjoint_from_names(emitted, sup), disjoint_from_names(emitted, sub), hsupsub)
  +hnotmem: {ListLib.mem_nat(nm, emitted) == False{} : Bool} =
    disjoint_from_names_not_mem(emitted, sub, nm, hdsub, hsub)
  %Equal.sym(Bool, ListLib.mem_nat(nm, emitted), False{}, hnotmem) :
    {resolve_extended_branch(_, existing_decl, emitted_decl) == existing_decl : Nat}
  {==}

# [impl->req~behavioral-integer-aggregates~1]
def bool_mul_val(+b: Bool, +v: Nat) -> Nat:
  match b:
    case False{}: 1n
    case True{}: v

def mask_prod(+m: Mask6, +vs: Vals6) -> Nat:
  match m vs:
    case Mask6{b0, b1, b2, b3, b4, b5} Vals6{v0, v1, v2, v3, v4, v5}:
      Nat.mul(
        Nat.mul(Nat.mul(bool_mul_val(b0, v0), bool_mul_val(b1, v1)), bool_mul_val(b2, v2)),
        Nat.mul(Nat.mul(bool_mul_val(b3, v3), bool_mul_val(b4, v4)), bool_mul_val(b5, v5)))

def mask_prod_empty(+vs: Vals6) -> {mask_prod(mask_empty(), vs) == 1n : Nat}:
  match vs:
    case Vals6{_, _, _, _, _, _}: {==}

# [proof->req~behavioral-integer-aggregates~1]
def empty_slice_gt_fold_neutral(+slots: List<&2, Mask6>, +lo: Nat, +hi: Nat, +vs: Vals6,
    h: NatLib.Lt(hi, lo)) ->
    Logic.And(
      {mask_sum(balanced_union(gather_masks(slots, for_range(lo, hi))), vs) == 0n : Nat},
      {mask_prod(balanced_union(gather_masks(slots, for_range(lo, hi))), vs) == 1n : Nat}):
  +hempty: {for_range(lo, hi) == Nil{} : List<&2, Nat>} = for_range_empty_of_gt(lo, hi, h)
  %Equal.sym(List<&2, Nat>, for_range(lo, hi), Nil{}, hempty) :
    Logic.And(
      {mask_sum(balanced_union(gather_masks(slots, _)), vs) == 0n : Nat},
      {mask_prod(balanced_union(gather_masks(slots, _)), vs) == 1n : Nat})
  (mask_sum_empty(vs), mask_prod_empty(vs))

def fold_union_gather_nil(+idxs: List<&2, Nat>) ->
    {fold_union(gather_masks(Nil{}, idxs)) == mask_empty() : Mask6}:
  match idxs:
    case Nil{}: {==}
    case _ <> rest:
      Equal.trans(Mask6,
        mask_union(mask_empty(), fold_union(gather_masks(Nil{}, rest))),
        fold_union(gather_masks(Nil{}, rest)),
        mask_empty(),
        mask_union_empty_l(fold_union(gather_masks(Nil{}, rest))),
        fold_union_gather_nil(rest))

def balanced_union_gather_nil(+idxs: List<&2, Nat>) ->
    {balanced_union(gather_masks(Nil{}, idxs)) == mask_empty() : Mask6}:
  Equal.trans(Mask6,
    balanced_union(gather_masks(Nil{}, idxs)),
    fold_union(gather_masks(Nil{}, idxs)),
    mask_empty(),
    balanced_union_eq_fold_union(gather_masks(Nil{}, idxs)),
    fold_union_gather_nil(idxs))

# [proof->req~behavioral-integer-aggregates~1]
def empty_slice_nil_fold_neutral(+lo: Nat, +hi: Nat, +vs: Vals6) ->
    Logic.And(
      {mask_sum(balanced_union(gather_masks(Nil{}, for_range(lo, hi))), vs) == 0n : Nat},
      {mask_prod(balanced_union(gather_masks(Nil{}, for_range(lo, hi))), vs) == 1n : Nat}):
  +hmask: {balanced_union(gather_masks(Nil{}, for_range(lo, hi))) == mask_empty() : Mask6} =
    balanced_union_gather_nil(for_range(lo, hi))
  %Equal.sym(Mask6, balanced_union(gather_masks(Nil{}, for_range(lo, hi))), mask_empty(), hmask) :
    Logic.And(
      {mask_sum(_, vs) == 0n : Nat},
      {mask_prod(_, vs) == 1n : Nat})
  (mask_sum_empty(vs), mask_prod_empty(vs))

# Scoped and canonical specialization argument keys.
# [impl->req~behavioral-structural-compatibility~1]
type IdxExpr is Data:
  ELit{+n: Nat}
  EAdd{+a: IdxExpr, +b: IdxExpr}

def eval_idx_expr(+e: IdxExpr) -> Nat:
  match e:
    case ELit{n}: n
    case EAdd{a, b}: Nat.add(eval_idx_expr(a), eval_idx_expr(b))

type CanonicalArgKey is Data:
  CInt{+n: Nat}
  CType{+scope_id: Nat, +local_id: Nat}
  CIndexed{+base_id: Nat, +idx: Nat}

def canonical_arg_eq(+a: CanonicalArgKey, +b: CanonicalArgKey) -> Bool:
  match a b:
    case CInt{x} CInt{y}: NatLib.nat_eq(x, y)
    case CInt{_} CType{_, _}: False{}
    case CInt{_} CIndexed{_, _}: False{}
    case CType{_, _} CInt{_}: False{}
    case CType{s1, l1} CType{s2, l2}: Bool.and(NatLib.nat_eq(s1, s2), NatLib.nat_eq(l1, l2))
    case CType{_, _} CIndexed{_, _}: False{}
    case CIndexed{_, _} CInt{_}: False{}
    case CIndexed{_, _} CType{_, _}: False{}
    case CIndexed{b1, i1} CIndexed{b2, i2}: Bool.and(NatLib.nat_eq(b1, b2), NatLib.nat_eq(i1, i2))
