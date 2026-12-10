import Base
import ../constraint_integer/Compare.bend as Compare
import ../constraint_typing/Expr.bend as Expr
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM Appendix 4 D.1–D.4 / Figure 28 and accepted Q7:
# unbounded signed integer arithmetic, equality, strict order, and Boolean
# connective helpers over canonical signed naturals (`Negative{n}` denotes -(n+1)).

# Boolean connective helpers.
def bnot(a: Bool) -> Bool:
  Bool.not(a)

def band(a: Bool, b: Bool) -> Bool:
  Bool.and(a, b)

def bor(a: Bool, b: Bool) -> Bool:
  Bool.or(a, b)

def bimpl(a: Bool, b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

def biff(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}: True{}
    case False{} True{}: False{}
    case True{} False{}: False{}
    case True{} True{}: True{}

def bnot_bnot(+a: Bool) -> {bnot(bnot(a)) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def bimpl_as_not_and(+a: Bool, +b: Bool) -> {bnot(band(a, bnot(b))) == bimpl(a, b) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def biff_as_and_impl(+a: Bool, +b: Bool) -> {band(bimpl(a, b), bimpl(b, a)) == biff(a, b) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def biff_true(+a: Bool) -> {biff(a, True{}) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def biff_refl(+a: Bool) -> {biff(a, a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def biff_sound(+a: Bool, +b: Bool, eq: {biff(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: Empty.absurd({False{} == True{} : Bool}, Logic.false_true(eq))
    case True{} False{}: Empty.absurd({True{} == False{} : Bool}, Logic.false_true(eq))
    case True{} True{}: {==}

def biff_complete(+a: Bool, -b: Bool, same: {a == b : Bool}) -> {biff(a, b) == True{} : Bool}:
  %same : {biff(a, _) == True{} : Bool}
  biff_refl(a)

def bor_left_true(-a: Bool, -b: Bool, ha: {a == True{} : Bool}) -> {bor(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {bor(_, b) == True{} : Bool}
  {==}

def bor_right_true(+a: Bool, -b: Bool, hb: {b == True{} : Bool}) -> {bor(a, b) == True{} : Bool}:
  match a:
    case False{}: hb
    case True{}: {==}

# Natural arithmetic & equality lemmas.
def nat_add_zero(+n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, nat_add_zero(p))

def nat_eq_refl(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat_eq_refl(p)

def nat_eq_sound(+m: Nat, +n: Nat, eq: {Nat.is_eq(m, n) == True{} : Bool}) -> {m == n : Nat}:
  match m:
    case 0n:
      match n:
        case 0n: {==}
        case 1n+q: Empty.absurd({0n == 1n+q : Nat}, Logic.false_true(eq))
    case 1n+p:
      match n:
        case 0n: Empty.absurd({1n+p == 0n : Nat}, Logic.false_true(eq))
        case 1n+q: Equal.cong(Nat, Nat, x => 1n+x, p, q, nat_eq_sound(p, q, eq))

def nat_eq_complete(+m: Nat, -n: Nat, same: {m == n : Nat}) -> {Nat.is_eq(m, n) == True{} : Bool}:
  %same : {Nat.is_eq(m, _) == True{} : Bool}
  nat_eq_refl(m)

# Unbounded signed integer arithmetic over Z.Integer (`Nonnegative{n} = +n`, `Negative{n} = -(n+1)`).
# [impl->req~clafer-constraint-denotation~1]
def neg(x: Z.Integer) -> Z.Integer:
  match x:
    case Z.Nonnegative{0n}: Z.Nonnegative{0n}
    case Z.Nonnegative{1n+p}: Z.Negative{p}
    case Z.Negative{p}: Z.Nonnegative{1n+p}

# Exact signed difference `m - n` of two naturals.
def sub_nat_int(m: Nat, n: Nat) -> Z.Integer:
  match m n:
    case 0n 0n: Z.Nonnegative{0n}
    case 0n 1n+q: Z.Negative{q}
    case 1n+p 0n: Z.Nonnegative{1n+p}
    case 1n+p 1n+q: sub_nat_int(p, q)

# [impl->req~clafer-constraint-denotation~1]
def add(a: Z.Integer, b: Z.Integer) -> Z.Integer:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: Z.Nonnegative{Nat.add(m, n)}
    case Z.Negative{m} Z.Negative{n}: Z.Negative{1n+Nat.add(m, n)}
    case Z.Nonnegative{m} Z.Negative{n}: sub_nat_int(m, 1n+n)
    case Z.Negative{m} Z.Nonnegative{n}: sub_nat_int(n, 1n+m)

# [impl->req~clafer-constraint-denotation~1]
def sub(a: Z.Integer, b: Z.Integer) -> Z.Integer:
  add(a, neg(b))

# [impl->req~clafer-constraint-denotation~1]
def apply_arith(op: Expr.Arithmetic, a: Z.Integer, b: Z.Integer) -> Z.Integer:
  match op:
    case Expr.AddOp{}: add(a, b)
    case Expr.SubtractOp{}: sub(a, b)

# Structural equality and strict order on Z.Integer.
# [impl->req~clafer-constraint-denotation~1]
def eq_bool(a: Z.Integer, b: Z.Integer) -> Bool:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: Nat.is_eq(m, n)
    case Z.Negative{m} Z.Negative{n}: Nat.is_eq(m, n)
    case Z.Negative{m} Z.Nonnegative{n}: False{}
    case Z.Nonnegative{m} Z.Negative{n}: False{}

# [impl->req~clafer-constraint-denotation~1]
def lt_bool(a: Z.Integer, b: Z.Integer) -> Bool:
  Compare.int_lt(a, b)

# [proof->req~clafer-constraint-semantic-laws~1]
def eq_bool_refl(+a: Z.Integer) -> {eq_bool(a, a) == True{} : Bool}:
  match a:
    case Z.Nonnegative{m}: nat_eq_refl(m)
    case Z.Negative{m}: nat_eq_refl(m)

# [proof->req~clafer-constraint-semantic-laws~1]
def eq_bool_sound(+a: Z.Integer, +b: Z.Integer, eq: {eq_bool(a, b) == True{} : Bool}) ->
    {a == b : Z.Integer}:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}:
      Equal.cong(Nat, Z.Integer, x => Z.Nonnegative{x}, m, n, nat_eq_sound(m, n, eq))
    case Z.Negative{m} Z.Negative{n}:
      Equal.cong(Nat, Z.Integer, x => Z.Negative{x}, m, n, nat_eq_sound(m, n, eq))
    case Z.Negative{m} Z.Nonnegative{n}:
      Empty.absurd({Z.Negative{m} == Z.Nonnegative{n} : Z.Integer}, Logic.false_true(eq))
    case Z.Nonnegative{m} Z.Negative{n}:
      Empty.absurd({Z.Nonnegative{m} == Z.Negative{n} : Z.Integer}, Logic.false_true(eq))

# [proof->req~clafer-constraint-semantic-laws~1]
def eq_bool_complete(+a: Z.Integer, -b: Z.Integer, same: {a == b : Z.Integer}) ->
    {eq_bool(a, b) == True{} : Bool}:
  %same : {eq_bool(a, _) == True{} : Bool}
  eq_bool_refl(a)

# [proof->req~clafer-constraint-semantic-laws~1]
def not_lt_eq_le(+a: Z.Integer, +b: Z.Integer) ->
    {Bool.not(lt_bool(a, b)) == Order.compare(b, a) : Bool}:
  Compare.not_lt_eq_le(a, b)

# Algebraic sanity laws for signed integer arithmetic.
# [proof->req~clafer-constraint-semantic-laws~1]
def neg_neg(+a: Z.Integer) -> {neg(neg(a)) == a : Z.Integer}:
  match a:
    case Z.Nonnegative{0n}: {==}
    case Z.Nonnegative{1n+p}: {==}
    case Z.Negative{p}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def add_zero_left(+a: Z.Integer) -> {add(Z.Nonnegative{0n}, a) == a : Z.Integer}:
  match a:
    case Z.Nonnegative{m}: {==}
    case Z.Negative{m}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def add_zero_right(+a: Z.Integer) -> {add(a, Z.Nonnegative{0n}) == a : Z.Integer}:
  match a:
    case Z.Nonnegative{m}: Equal.cong(Nat, Z.Integer, x => Z.Nonnegative{x}, Nat.add(m, 0n), m, nat_add_zero(m))
    case Z.Negative{m}: {==}

def sub_nat_int_self(+n: Nat) -> {sub_nat_int(n, n) == Z.Nonnegative{0n} : Z.Integer}:
  match n:
    case 0n: {==}
    case 1n+p: sub_nat_int_self(p)

# [proof->req~clafer-constraint-semantic-laws~1]
def sub_self(+a: Z.Integer) -> {sub(a, a) == Z.Nonnegative{0n} : Z.Integer}:
  match a:
    case Z.Nonnegative{0n}: {==}
    case Z.Nonnegative{1n+p}: sub_nat_int_self(p)
    case Z.Negative{p}: sub_nat_int_self(p)
