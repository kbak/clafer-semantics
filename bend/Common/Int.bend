import Base
import ./Logic.bend as Logic
import ./Nat.bend as NatLib

# Canonical signed integers matching Lean Int.ofNat / Int.negSucc 1-to-1:
# Nonnegative{n} represents +n (canonical zero is Nonnegative{0n}),
# Negative{k} represents -(k + 1).
# [impl->req~behavioral-integer-arithmetic~1]
type Integer is Data:
  Nonnegative{+n: Nat}
  Negative{+k: Nat}

def zero() -> Integer:
  Nonnegative{0n}

def one() -> Integer:
  Nonnegative{1n}

def of_nat(+n: Nat) -> Integer:
  Nonnegative{n}

def neg_succ(+k: Nat) -> Integer:
  Negative{k}

# Maps k to -k with canonical zero (0n -> Nonnegative{0n}, 1n+p -> Negative{p}).
def from_neg(+k: Nat) -> Integer:
  match k:
    case 0n: Nonnegative{0n}
    case 1n+p: Negative{p}

# Decidable integer equality and proofs.
# [impl->req~behavioral-integer-arithmetic~1]
def int_eq(+a: Integer, +b: Integer) -> Bool:
  match a b:
    case Nonnegative{m} Nonnegative{n}: NatLib.nat_eq(m, n)
    case Nonnegative{_} Negative{_}: False{}
    case Negative{_} Nonnegative{_}: False{}
    case Negative{m} Negative{n}: NatLib.nat_eq(m, n)

# [proof->req~behavioral-integer-arithmetic~1]
def int_eq_refl(+a: Integer) -> {int_eq(a, a) == True{} : Bool}:
  match a:
    case Nonnegative{m}: NatLib.nat_eq_refl(m)
    case Negative{m}: NatLib.nat_eq_refl(m)

# [proof->req~behavioral-integer-arithmetic~1]
def int_eq_sound(+a: Integer, +b: Integer, h: {int_eq(a, b) == True{} : Bool}) ->
    {a == b : Integer}:
  match a b:
    case Nonnegative{m} Nonnegative{n}:
      Equal.cong(Nat, Integer, x => Nonnegative{x}, m, n, NatLib.nat_eq_sound(m, n, h))
    case Nonnegative{m} Negative{n}:
      Logic.false_eq_true_absurd(h, {Nonnegative{m} == Negative{n} : Integer})
    case Negative{m} Nonnegative{n}:
      Logic.false_eq_true_absurd(h, {Negative{m} == Nonnegative{n} : Integer})
    case Negative{m} Negative{n}:
      Equal.cong(Nat, Integer, x => Negative{x}, m, n, NatLib.nat_eq_sound(m, n, h))

# [proof->req~behavioral-integer-arithmetic~1]
def int_eq_complete(+a: Integer, +b: Integer, h: {a == b : Integer}) ->
    {int_eq(a, b) == True{} : Bool}:
  %h : {int_eq(a, _) == True{} : Bool}
  int_eq_refl(a)

def maybe_int_eq(+a: Maybe<&2, Integer>, +b: Maybe<&2, Integer>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: int_eq(x, y)

# Integer order predicates and partial-order laws.
# [impl->req~behavioral-integer-arithmetic~1]
def int_le_bool(+a: Integer, +b: Integer) -> Bool:
  match a b:
    case Nonnegative{m} Nonnegative{n}: NatLib.is_le(m, n)
    case Negative{m} Negative{n}: NatLib.is_le(n, m)
    case Negative{_} Nonnegative{_}: True{}
    case Nonnegative{_} Negative{_}: False{}

# [impl->req~behavioral-integer-arithmetic~1]
def int_lt_bool(+a: Integer, +b: Integer) -> Bool:
  match a b:
    case Nonnegative{m} Nonnegative{n}: NatLib.is_lt(m, n)
    case Negative{m} Negative{n}: NatLib.is_lt(n, m)
    case Negative{_} Nonnegative{_}: True{}
    case Nonnegative{_} Negative{_}: False{}

# [proof->req~behavioral-integer-arithmetic~1]
def int_le_refl(+a: Integer) -> {int_le_bool(a, a) == True{} : Bool}:
  match a:
    case Nonnegative{m}: NatLib.le_refl(m)
    case Negative{m}: NatLib.le_refl(m)

# [proof->req~behavioral-integer-arithmetic~1]
def int_le_trans(+a: Integer, +b: Integer, +c: Integer,
    hab: {int_le_bool(a, b) == True{} : Bool},
    hbc: {int_le_bool(b, c) == True{} : Bool}) ->
    {int_le_bool(a, c) == True{} : Bool}:
  match a b c:
    case Nonnegative{m} Nonnegative{n} Nonnegative{k}: NatLib.le_trans(m, n, k, hab, hbc)
    case Nonnegative{_} Nonnegative{_} Negative{_}: hbc
    case Nonnegative{m} Negative{_} Nonnegative{k}:
      Logic.false_eq_true_absurd(hab, {NatLib.is_le(m, k) == True{} : Bool})
    case Nonnegative{_} Negative{_} Negative{_}: hab
    case Negative{_} Nonnegative{_} Nonnegative{_}: {==}
    case Negative{m} Nonnegative{_} Negative{k}:
      Logic.false_eq_true_absurd(hbc, {NatLib.is_le(k, m) == True{} : Bool})
    case Negative{_} Negative{_} Nonnegative{_}: {==}
    case Negative{m} Negative{n} Negative{k}: NatLib.le_trans(k, n, m, hbc, hab)

# [proof->req~behavioral-integer-arithmetic~1]
def int_le_antisym(+a: Integer, +b: Integer,
    hab: {int_le_bool(a, b) == True{} : Bool},
    hba: {int_le_bool(b, a) == True{} : Bool}) -> {a == b : Integer}:
  match a b:
    case Nonnegative{m} Nonnegative{n}:
      Equal.cong(Nat, Integer, x => Nonnegative{x}, m, n, NatLib.le_antisym(m, n, hab, hba))
    case Negative{m} Negative{n}:
      Equal.cong(Nat, Integer, x => Negative{x}, m, n, NatLib.le_antisym(m, n, hba, hab))
    case Negative{m} Nonnegative{n}:
      Logic.false_eq_true_absurd(hba, {Negative{m} == Nonnegative{n} : Integer})
    case Nonnegative{m} Negative{n}:
      Logic.false_eq_true_absurd(hab, {Nonnegative{m} == Negative{n} : Integer})

# Integer arithmetic: negation, magnitude, addition, subtraction, multiplication.
# [impl->req~behavioral-integer-arithmetic~1]
def int_neg(+a: Integer) -> Integer:
  match a:
    case Nonnegative{n}: from_neg(n)
    case Negative{k}: Nonnegative{1n+k}

# [impl->req~behavioral-integer-arithmetic~1]
def int_abs(+a: Integer) -> Nat:
  match a:
    case Nonnegative{n}: n
    case Negative{k}: 1n+k

def nat_sub_int(+a: Nat, +b: Nat) -> Integer:
  match a b:
    case 0n 0n: Nonnegative{0n}
    case 0n 1n+bp: Negative{bp}
    case 1n+ap 0n: Nonnegative{1n+ap}
    case 1n+ap 1n+bp: nat_sub_int(ap, bp)

# [impl->req~behavioral-integer-arithmetic~1]
def int_add(+a: Integer, +b: Integer) -> Integer:
  match a b:
    case Nonnegative{m} Nonnegative{n}: Nonnegative{Nat.add(m, n)}
    case Negative{m} Negative{n}: Negative{1n+Nat.add(m, n)}
    case Nonnegative{m} Negative{n}: nat_sub_int(m, 1n+n)
    case Negative{m} Nonnegative{n}: nat_sub_int(n, 1n+m)

# [impl->req~behavioral-integer-arithmetic~1]
def int_sub(+a: Integer, +b: Integer) -> Integer:
  int_add(a, int_neg(b))

# [impl->req~behavioral-integer-arithmetic~1]
def int_mul(+a: Integer, +b: Integer) -> Integer:
  match a b:
    case Nonnegative{m} Nonnegative{n}: Nonnegative{Nat.mul(m, n)}
    case Negative{m} Negative{n}: Nonnegative{Nat.mul(1n+m, 1n+n)}
    case Nonnegative{m} Negative{n}: from_neg(Nat.mul(m, 1n+n))
    case Negative{m} Nonnegative{n}: from_neg(Nat.mul(1n+m, n))

# Structurally terminating Nat division/modulo and partial truncated Int.tdiv / Int.tmod.
# [impl->req~behavioral-integer-arithmetic~1]
def nat_div(+a: Nat, +b: Nat) -> Nat:
  Nat.div(a, b)

# [impl->req~behavioral-integer-arithmetic~1]
def nat_mod(+a: Nat, +b: Nat) -> Nat:
  Nat.mod(a, b)

# Truncated-toward-zero integer quotient matching Lean Int.tdiv, returning None{} on zero divisor.
# [impl->req~behavioral-integer-arithmetic~1]
def int_tdiv(+a: Integer, +b: Integer) -> Maybe<&2, Integer>:
  match a b:
    case Nonnegative{_} Nonnegative{0n}: None{}
    case Nonnegative{m} Nonnegative{1n+bp}: Some{Nonnegative{nat_div(m, 1n+bp)}}
    case Nonnegative{m} Negative{bp}: Some{from_neg(nat_div(m, 1n+bp))}
    case Negative{_} Nonnegative{0n}: None{}
    case Negative{mp} Nonnegative{1n+bp}: Some{from_neg(nat_div(1n+mp, 1n+bp))}
    case Negative{mp} Negative{bp}: Some{Nonnegative{nat_div(1n+mp, 1n+bp)}}

# Truncated-toward-zero integer remainder matching Lean Int.tmod, returning None{} on zero divisor.
# [impl->req~behavioral-integer-arithmetic~1]
def int_tmod(+a: Integer, +b: Integer) -> Maybe<&2, Integer>:
  match a b:
    case Nonnegative{_} Nonnegative{0n}: None{}
    case Nonnegative{m} Nonnegative{1n+bp}: Some{Nonnegative{nat_mod(m, 1n+bp)}}
    case Nonnegative{m} Negative{bp}: Some{Nonnegative{nat_mod(m, 1n+bp)}}
    case Negative{_} Nonnegative{0n}: None{}
    case Negative{mp} Nonnegative{1n+bp}: Some{from_neg(nat_mod(1n+mp, 1n+bp))}
    case Negative{mp} Negative{bp}: Some{from_neg(nat_mod(1n+mp, 1n+bp))}

# [proof->req~behavioral-integer-arithmetic~1]
def int_tdiv_zero(+a: Integer) -> {int_tdiv(a, zero()) == None{} : Maybe<&2, Integer>}:
  match a:
    case Nonnegative{_}: {==}
    case Negative{_}: {==}

# [proof->req~behavioral-integer-arithmetic~1]
def int_tmod_zero(+a: Integer) -> {int_tmod(a, zero()) == None{} : Maybe<&2, Integer>}:
  match a:
    case Nonnegative{_}: {==}
    case Negative{_}: {==}
