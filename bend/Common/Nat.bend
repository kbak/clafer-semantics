import Base
import ./Logic.bend as Logic

# Decidable equality and ordering on Nat, plus Data-kinded Range and CountInRange.
# [impl->req~clafer-finite-checker~1]
def nat_eq(+a: Nat, +b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 0n 1n+bp: False{}
    case 1n+ap 0n: False{}
    case 1n+ap 1n+bp: nat_eq(ap, bp)

# [proof->req~clafer-finite-checker~1]
def nat_eq_refl(+a: Nat) -> {nat_eq(a, a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+p: nat_eq_refl(p)

# [proof->req~clafer-finite-checker~1]
def nat_eq_sound(+a: Nat, +b: Nat, h: {nat_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Logic.false_eq_true_absurd(h, {0n == 1n+bp : Nat})
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, {1n+ap == 0n : Nat})
    case 1n+ap 1n+bp: Equal.cong(Nat, Nat, x => 1n+x, ap, bp, nat_eq_sound(ap, bp, h))

# [proof->req~clafer-finite-checker~1]
def nat_eq_complete(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {nat_eq(a, b) == True{} : Bool}:
  %h : {nat_eq(a, _) == True{} : Bool}
  nat_eq_refl(a)

def NatIsZero(n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def nat_zero_succ_empty(-n: Nat, h: {0n == 1n+n : Nat}) -> Empty:
  %h : NatIsZero(_)
  Unit{}

def nat_zero_succ_absurd(-n: Nat, h: {0n == 1n+n : Nat}, -R: Type) -> R:
  Empty.absurd(R, nat_zero_succ_empty(n, h))

def nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def nat_succ_inj(-a: Nat, -b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, nat_pred, 1n+a, 1n+b, h)

# Ordering predicates and Data-kinded proof-irrelevant witnesses.
# [impl->req~clafer-finite-checker~1]
def is_le(+a: Nat, +b: Nat) -> Bool:
  match a b:
    case 0n _: True{}
    case 1n+ap 0n: False{}
    case 1n+ap 1n+bp: is_le(ap, bp)

# [impl->req~clafer-finite-checker~1]
def is_lt(+a: Nat, +b: Nat) -> Bool:
  is_le(1n+a, b)

# [impl->req~clafer-finite-checker~1]
def Le(+a: Nat, +b: Nat) -> Data:
  {is_le(a, b) == True{} : Bool}

# [impl->req~clafer-finite-checker~1]
def Lt(+a: Nat, +b: Nat) -> Data:
  {is_lt(a, b) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
def le_refl(+a: Nat) -> Le(a, a):
  match a:
    case 0n: {==}
    case 1n+p: le_refl(p)

# [proof->req~clafer-finite-checker~1]
def le_trans(+a: Nat, +b: Nat, +c: Nat, hab: Le(a, b), hbc: Le(b, c)) -> Le(a, c):
  match a b c:
    case 0n _ _: {==}
    case 1n+ap 0n _: Logic.false_eq_true_absurd(hab, Le(1n+ap, c))
    case 1n+ap 1n+bp 0n: Logic.false_eq_true_absurd(hbc, Le(1n+ap, 0n))
    case 1n+ap 1n+bp 1n+cp: le_trans(ap, bp, cp, hab, hbc)

# [proof->req~clafer-finite-checker~1]
def le_antisym(+a: Nat, +b: Nat, hab: Le(a, b), hba: Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+bp: Logic.false_eq_true_absurd(hba, {0n == 1n+bp : Nat})
    case 1n+ap 0n: Logic.false_eq_true_absurd(hab, {1n+ap == 0n : Nat})
    case 1n+ap 1n+bp: Equal.cong(Nat, Nat, x => 1n+x, ap, bp, le_antisym(ap, bp, hab, hba))

# [proof->req~clafer-finite-checker~1]
def le_sound(+a: Nat, +b: Nat, h: {is_le(a, b) == True{} : Bool}) -> Le(a, b):
  h

# [proof->req~clafer-finite-checker~1]
def le_complete(+a: Nat, +b: Nat, h: Le(a, b)) -> {is_le(a, b) == True{} : Bool}:
  h

# [proof->req~clafer-finite-checker~1]
def lt_sound(+a: Nat, +b: Nat, h: {is_lt(a, b) == True{} : Bool}) -> Lt(a, b):
  h

# [proof->req~clafer-finite-checker~1]
def lt_complete(+a: Nat, +b: Nat, h: Lt(a, b)) -> {is_lt(a, b) == True{} : Bool}:
  h

# [proof->req~clafer-finite-checker~1]
def le_or_gt(+a: Nat, +b: Nat) -> Logic.OrData(Le(a, b), Lt(b, a)):
  match a b:
    case 0n _: Inl{{==}}
    case 1n+ap 0n: Inr{{==}}
    case 1n+ap 1n+bp: le_or_gt(ap, bp)

# Basic Nat arithmetic identities.
# [proof->req~clafer-finite-checker~1]
def add_zero_r(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero_r(p))

# [proof->req~clafer-finite-checker~1]
def add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ_r(p, b))

# [proof->req~clafer-finite-checker~1]
def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero_r(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ_r(b, p)))

# [proof->req~clafer-finite-checker~1]
def sub_zero_r(+a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: {==}

# Multiplicity upper bounds and ranges.
# [impl->req~clafer-finite-checker~1]
type Upper is Data:
  Unbounded{}
  Finite{+hi: Nat}

# [impl->req~clafer-finite-checker~1]
type Range is Data:
  Range{+lo: Nat, +hi: Upper}

def range_lo(r: Range) -> Nat:
  match r:
    case Range{lo, _}: lo

def range_hi(r: Range) -> Upper:
  match r:
    case Range{_, hi}: hi

def unrestricted() -> Range:
  Range{0n, Unbounded{}}

def optional() -> Range:
  Range{0n, Finite{1n}}

def mandatory() -> Range:
  Range{1n, Finite{1n}}

def exact_range(+n: Nat) -> Range:
  Range{n, Finite{n}}

# [impl->req~clafer-finite-checker~1]
def upper_eq(+a: Upper, +b: Upper) -> Bool:
  match a b:
    case Unbounded{} Unbounded{}: True{}
    case Unbounded{} Finite{_}: False{}
    case Finite{_} Unbounded{}: False{}
    case Finite{m} Finite{n}: nat_eq(m, n)

# [proof->req~clafer-finite-checker~1]
def upper_eq_refl(+a: Upper) -> {upper_eq(a, a) == True{} : Bool}:
  match a:
    case Unbounded{}: {==}
    case Finite{m}: nat_eq_refl(m)

# [proof->req~clafer-finite-checker~1]
def upper_eq_sound(+a: Upper, +b: Upper, h: {upper_eq(a, b) == True{} : Bool}) ->
    {a == b : Upper}:
  match a b:
    case Unbounded{} Unbounded{}: {==}
    case Unbounded{} Finite{n}: Logic.false_eq_true_absurd(h, {Unbounded{} == Finite{n} : Upper})
    case Finite{m} Unbounded{}: Logic.false_eq_true_absurd(h, {Finite{m} == Unbounded{} : Upper})
    case Finite{m} Finite{n}:
      Equal.cong(Nat, Upper, x => Finite{x}, m, n, nat_eq_sound(m, n, h))

# [proof->req~clafer-finite-checker~1]
def upper_eq_complete(+a: Upper, +b: Upper, h: {a == b : Upper}) ->
    {upper_eq(a, b) == True{} : Bool}:
  %h : {upper_eq(a, _) == True{} : Bool}
  upper_eq_refl(a)

# [impl->req~clafer-finite-checker~1]
def range_eq(+a: Range, +b: Range) -> Bool:
  match a b:
    case Range{la, ha} Range{lb, hb}:
      Bool.and(nat_eq(la, lb), upper_eq(ha, hb))

# [proof->req~clafer-finite-checker~1]
def range_eq_refl(+a: Range) -> {range_eq(a, a) == True{} : Bool}:
  match a:
    case Range{la, ha}:
      Logic.and_join(nat_eq(la, la), upper_eq(ha, ha), nat_eq_refl(la), upper_eq_refl(ha))

def range_congr(+l1: Nat, +l2: Nat, +h1: Upper, +h2: Upper,
    el: {l1 == l2 : Nat}, eh: {h1 == h2 : Upper}) ->
    {Range{l1, h1} == Range{l2, h2} : Range}:
  Equal.trans(Range, Range{l1, h1}, Range{l2, h1}, Range{l2, h2},
    Equal.cong(Nat, Range, x => Range{x, h1}, l1, l2, el),
    Equal.cong(Upper, Range, y => Range{l2, y}, h1, h2, eh))

# [proof->req~clafer-finite-checker~1]
def range_eq_sound(+a: Range, +b: Range, +h: {range_eq(a, b) == True{} : Bool}) ->
    {a == b : Range}:
  match a b:
    case Range{la, ha} Range{lb, hb}:
      range_congr(la, lb, ha, hb,
        nat_eq_sound(la, lb, Logic.and_left(nat_eq(la, lb), upper_eq(ha, hb), h)),
        upper_eq_sound(ha, hb, Logic.and_right(nat_eq(la, lb), upper_eq(ha, hb), h)))

# [proof->req~clafer-finite-checker~1]
def range_eq_complete(+a: Range, +b: Range, h: {a == b : Range}) ->
    {range_eq(a, b) == True{} : Bool}:
  %h : {range_eq(a, _) == True{} : Bool}
  range_eq_refl(a)

# [impl->req~clafer-finite-checker~1]
def valid_range_bool(+r: Range) -> Bool:
  match r:
    case Range{lo, Unbounded{}}: True{}
    case Range{lo, Finite{hi}}: is_le(lo, hi)

def upper_bound_bool(+u: Upper, +k: Nat) -> Bool:
  match u:
    case Unbounded{}: True{}
    case Finite{hi}: is_le(k, hi)

# [impl->req~clafer-finite-checker~1]
def UpperBound(+u: Upper, +k: Nat) -> Data:
  match u:
    case Unbounded{}: Unit
    case Finite{hi}: Le(k, hi)

# [impl->req~clafer-finite-checker~1]
def in_range_bool(+r: Range, +k: Nat) -> Bool:
  match r:
    case Range{lo, hi}: Bool.and(is_le(lo, k), upper_bound_bool(hi, k))

# [impl->req~clafer-finite-checker~1]
type CountInRange<-r: Range, -k: Nat> is Data:
  CountInRange{+lower: Le(range_lo(r), k), +upper: UpperBound(range_hi(r), k)}

def upper_bound_sound(+u: Upper, +k: Nat, h: {upper_bound_bool(u, k) == True{} : Bool}) ->
    UpperBound(u, k):
  match u:
    case Unbounded{}: Unit{}
    case Finite{hi}: h

def upper_bound_complete(+u: Upper, +k: Nat, h: UpperBound(u, k)) ->
    {upper_bound_bool(u, k) == True{} : Bool}:
  match u:
    case Unbounded{}: {==}
    case Finite{hi}: h

# [proof->req~clafer-finite-checker~1]
def in_range_sound(+r: Range, +k: Nat, +h: {in_range_bool(r, k) == True{} : Bool}) ->
    CountInRange<r, k>:
  match r:
    case Range{lo, hi}:
      CountInRange{
        Logic.and_left(is_le(lo, k), upper_bound_bool(hi, k), h),
        upper_bound_sound(hi, k, Logic.and_right(is_le(lo, k), upper_bound_bool(hi, k), h))}

# [proof->req~clafer-finite-checker~1]
def in_range_complete(+r: Range, +k: Nat, cr: CountInRange<r, k>) ->
    {in_range_bool(r, k) == True{} : Bool}:
  match r cr:
    case Range{lo, hi} CountInRange{lower, upper}:
      Logic.and_join(is_le(lo, k), upper_bound_bool(hi, k),
        lower, upper_bound_complete(hi, k, upper))
