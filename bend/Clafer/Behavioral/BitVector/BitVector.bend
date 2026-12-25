import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib

# Clafer/Behavioral/BitVector: clean Data-first Bend 2 companion for fixed-width
# bitvectors (bv<w>, w >= 1) with D3 strict partiality (#442, chocosolver#196).
# Covers:
#   1. Fixed-width 4-bit bitvectors (`BV4`), exact conversions, and decidable equality.
#   2. D3 strict exact-singleton extraction (rejecting empty and multi-element lists),
#      explicitly contrasted with S11 integer empty-to-zero coercion.
#   3. Bit-parallel bitwise operations (`not`, `and`, `or`, `xor`) and algebraic laws.
#   4. Wrapping modular arithmetic (`add`, `sub`, `mul`, `neg`) and ring identities.
#   5. Total SMT-LIB2 shifts (`shl`, `lshr`, `ashr`) and modulo-4 rotates, plus the
#      non-power-of-2 negative-count rotate boundary on `BV6` (`63 % 6 = 3 != 5`).
#   6. D3 strict partial division/remainder at zero divisor (`udiv`, `urem`, `sdiv`,
#      `srem` -> `None{}`), contrasting with SMT-LIB2 total `bvudiv` (`all_ones()`)
#      and defined wrapping `sdiv INT_MIN (-1) = INT_MIN`.
#   7. Unsigned/signed comparisons, wrapping folds, and unsigned extrema.

# ---------------------------------------------------------------------------
# 1. Fixed-width 4-bit bitvector representation and conversions
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
type BV4 is Data:
  BV4{+b3: Bool, +b2: Bool, +b1: Bool, +b0: Bool}

def zero() -> BV4:
  BV4{False{}, False{}, False{}, False{}}

def one() -> BV4:
  BV4{False{}, False{}, False{}, True{}}

def all_ones() -> BV4:
  BV4{True{}, True{}, True{}, True{}}

def int_min() -> BV4:
  BV4{True{}, False{}, False{}, False{}}

def bv4_msb(x: BV4) -> Bool:
  match x:
    case BV4{b3, _, _, _}: b3

def is_zero(+x: BV4) -> Bool:
  match x:
    case BV4{False{}, False{}, False{}, False{}}: True{}
    case _: False{}

def bv4_eq(+a: BV4, +b: BV4) -> Bool:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      Bool.and(Logic.bool_eq(a3, b3),
        Bool.and(Logic.bool_eq(a2, b2),
          Bool.and(Logic.bool_eq(a1, b1), Logic.bool_eq(a0, b0))))

def maybe_bv4_eq(+a: Maybe<&2, BV4>, +b: Maybe<&2, BV4>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: bv4_eq(x, y)

def list_bv4_eq(+a: List<&2, BV4>, +b: List<&2, BV4>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> xs y <> ys: Bool.and(bv4_eq(x, y), list_bv4_eq(xs, ys))
    case _ _: False{}

def bv4_congr(+a3: Bool, +b3: Bool, +a2: Bool, +b2: Bool,
    +a1: Bool, +b1: Bool, +a0: Bool, +b0: Bool,
    e3: {a3 == b3 : Bool}, e2: {a2 == b2 : Bool},
    e1: {a1 == b1 : Bool}, e0: {a0 == b0 : Bool}) ->
    {BV4{a3, a2, a1, a0} == BV4{b3, b2, b1, b0} : BV4}:
  %e3 : {BV4{a3, a2, a1, a0} == BV4{_, b2, b1, b0} : BV4}
  %e2 : {BV4{a3, a2, a1, a0} == BV4{a3, _, b1, b0} : BV4}
  %e1 : {BV4{a3, a2, a1, a0} == BV4{a3, a2, _, b0} : BV4}
  %e0 : {BV4{a3, a2, a1, a0} == BV4{a3, a2, a1, _} : BV4}
  {==}

def bool_bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# [impl->req~behavioral-reference-atoms~1]
def to_nat(+x: BV4) -> Nat:
  match x:
    case BV4{b3, b2, b1, b0}:
      Nat.add(Nat.mul(8n, bool_bit(b3)),
        Nat.add(Nat.mul(4n, bool_bit(b2)),
          Nat.add(Nat.mul(2n, bool_bit(b1)), bool_bit(b0))))

def of_nat_mod16(+n: Nat) -> BV4:
  match n:
    case 0n: BV4{False{}, False{}, False{}, False{}}
    case 1n: BV4{False{}, False{}, False{}, True{}}
    case 2n: BV4{False{}, False{}, True{}, False{}}
    case 3n: BV4{False{}, False{}, True{}, True{}}
    case 4n: BV4{False{}, True{}, False{}, False{}}
    case 5n: BV4{False{}, True{}, False{}, True{}}
    case 6n: BV4{False{}, True{}, True{}, False{}}
    case 7n: BV4{False{}, True{}, True{}, True{}}
    case 8n: BV4{True{}, False{}, False{}, False{}}
    case 9n: BV4{True{}, False{}, False{}, True{}}
    case 10n: BV4{True{}, False{}, True{}, False{}}
    case 11n: BV4{True{}, False{}, True{}, True{}}
    case 12n: BV4{True{}, True{}, False{}, False{}}
    case 13n: BV4{True{}, True{}, False{}, True{}}
    case 14n: BV4{True{}, True{}, True{}, False{}}
    case 15n: BV4{True{}, True{}, True{}, True{}}
    case _: zero()

# [impl->req~behavioral-reference-atoms~1]
def of_nat(+n: Nat) -> BV4:
  of_nat_mod16(Nat.mod(n, 16n))

# [proof->req~behavioral-reference-atoms~1]
def of_nat_to_nat(+x: BV4) -> {of_nat(to_nat(x)) == x : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      match b3 b2 b1 b0:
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

def nat_sub(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: 0n
    case 1n+ap 0n: 1n+ap
    case 1n+ap 1n+bp: nat_sub(ap, bp)

def to_int_branch(+msb: Bool, +x: BV4) -> IntLib.Integer:
  match msb:
    case False{}: IntLib.of_nat(to_nat(x))
    case True{}: IntLib.int_sub(IntLib.of_nat(to_nat(x)), IntLib.of_nat(16n))

# [impl->req~behavioral-reference-atoms~1]
def to_int(+x: BV4) -> IntLib.Integer:
  to_int_branch(bv4_msb(x), x)

# [impl->req~behavioral-reference-atoms~1]
def bv4_neg(+x: BV4) -> BV4:
  of_nat(nat_sub(16n, to_nat(x)))

# [impl->req~behavioral-reference-atoms~1]
def of_int(+v: IntLib.Integer) -> BV4:
  match v:
    case IntLib.Nonnegative{n}: of_nat(n)
    case IntLib.Negative{k}: bv4_neg(of_nat(1n+k))

# [proof->req~behavioral-reference-atoms~1]
def of_int_to_int(+x: BV4) -> {of_int(to_int(x)) == x : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      match b3 b2 b1 b0:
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

# Exact chocosolver#196 literal-fit check for bv4: -8 <= v < 16.
# [impl->req~behavioral-reference-atoms~1]
def literal_fits_bv4(+v: IntLib.Integer) -> Bool:
  Bool.and(
    IntLib.int_le_bool(IntLib.neg_succ(7n), v),
    IntLib.int_lt_bool(v, IntLib.of_nat(16n)))

# ---------------------------------------------------------------------------
# 2. D3 strict scalar extraction vs. S11 integer empty-to-zero coercion
# ---------------------------------------------------------------------------

# Distinct-element list convention: `xs` represents a deduplicated finite set
# of observed `BV4` values (matching Lean's `Set U` cardinality). Under this
# convention, length 0 is `∅`, length 1 is a singleton `{x}`, and length ≥ 2
# contains at least two distinct elements and therefore fails strict extraction.
# [impl->req~behavioral-reference-atoms~1]
def bv4_extract(+xs: List<&2, BV4>) -> Maybe<&2, BV4>:
  match xs:
    case Nil{}: None{}
    case x <> Nil{}: Some{x}
    case _ <> _ <> _: None{}

# S11 behavioral integer-set coercion: empty sums to 0.
# [impl->req~behavioral-integer-coercion~1]
def int_coerce(+xs: List<&2, IntLib.Integer>) -> IntLib.Integer:
  match xs:
    case Nil{}: IntLib.zero()
    case x <> rest: IntLib.int_add(x, int_coerce(rest))

# [proof->req~behavioral-reference-atoms~1]
def extract_empty_none() -> {bv4_extract(Nil{}) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def extract_singleton(+x: BV4) -> {bv4_extract(x <> Nil{}) == Some{x} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def extract_pair_none(+x: BV4, +y: BV4, +rest: List<&2, BV4>) ->
    {bv4_extract(x <> y <> rest) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def extract_empty_contrasts_int_coerce() ->
    Logic.And(
      {bv4_extract(Nil{}) == None{} : Maybe<&2, BV4>},
      {int_coerce(Nil{}) == IntLib.zero() : IntLib.Integer}):
  ({==}, {==})

# ---------------------------------------------------------------------------
# 3. Bitwise operators and algebraic laws
# ---------------------------------------------------------------------------

def bool_xor(+a: Bool, +b: Bool) -> Bool:
  match a b:
    case False{} False{}: False{}
    case False{} True{}: True{}
    case True{} False{}: True{}
    case True{} True{}: False{}

def bool_not_not(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_or_comm(+a: Bool, +b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_xor_comm(+a: Bool, +b: Bool) -> {bool_xor(a, b) == bool_xor(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool_xor_self(+a: Bool) -> {bool_xor(a, a) == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# [impl->req~behavioral-reference-atoms~1]
def bv4_not(+x: BV4) -> BV4:
  match x:
    case BV4{b3, b2, b1, b0}:
      BV4{Bool.not(b3), Bool.not(b2), Bool.not(b1), Bool.not(b0)}

def bv4_and(+a: BV4, +b: BV4) -> BV4:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      BV4{Bool.and(a3, b3), Bool.and(a2, b2), Bool.and(a1, b1), Bool.and(a0, b0)}

def bv4_or(+a: BV4, +b: BV4) -> BV4:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      BV4{Bool.or(a3, b3), Bool.or(a2, b2), Bool.or(a1, b1), Bool.or(a0, b0)}

def bv4_xor(+a: BV4, +b: BV4) -> BV4:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      BV4{bool_xor(a3, b3), bool_xor(a2, b2), bool_xor(a1, b1), bool_xor(a0, b0)}

# [proof->req~behavioral-reference-atoms~1]
def bv4_not_not(+x: BV4) -> {bv4_not(bv4_not(x)) == x : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      bv4_congr(
        Bool.not(Bool.not(b3)), b3,
        Bool.not(Bool.not(b2)), b2,
        Bool.not(Bool.not(b1)), b1,
        Bool.not(Bool.not(b0)), b0,
        bool_not_not(b3), bool_not_not(b2), bool_not_not(b1), bool_not_not(b0))

# [proof->req~behavioral-reference-atoms~1]
def bv4_and_comm(+a: BV4, +b: BV4) -> {bv4_and(a, b) == bv4_and(b, a) : BV4}:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      bv4_congr(
        Bool.and(a3, b3), Bool.and(b3, a3),
        Bool.and(a2, b2), Bool.and(b2, a2),
        Bool.and(a1, b1), Bool.and(b1, a1),
        Bool.and(a0, b0), Bool.and(b0, a0),
        bool_and_comm(a3, b3), bool_and_comm(a2, b2),
        bool_and_comm(a1, b1), bool_and_comm(a0, b0))

# [proof->req~behavioral-reference-atoms~1]
def bv4_or_comm(+a: BV4, +b: BV4) -> {bv4_or(a, b) == bv4_or(b, a) : BV4}:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      bv4_congr(
        Bool.or(a3, b3), Bool.or(b3, a3),
        Bool.or(a2, b2), Bool.or(b2, a2),
        Bool.or(a1, b1), Bool.or(b1, a1),
        Bool.or(a0, b0), Bool.or(b0, a0),
        bool_or_comm(a3, b3), bool_or_comm(a2, b2),
        bool_or_comm(a1, b1), bool_or_comm(a0, b0))

# [proof->req~behavioral-reference-atoms~1]
def bv4_xor_comm(+a: BV4, +b: BV4) -> {bv4_xor(a, b) == bv4_xor(b, a) : BV4}:
  match a b:
    case BV4{a3, a2, a1, a0} BV4{b3, b2, b1, b0}:
      bv4_congr(
        bool_xor(a3, b3), bool_xor(b3, a3),
        bool_xor(a2, b2), bool_xor(b2, a2),
        bool_xor(a1, b1), bool_xor(b1, a1),
        bool_xor(a0, b0), bool_xor(b0, a0),
        bool_xor_comm(a3, b3), bool_xor_comm(a2, b2),
        bool_xor_comm(a1, b1), bool_xor_comm(a0, b0))

# [proof->req~behavioral-reference-atoms~1]
def bv4_xor_self(+x: BV4) -> {bv4_xor(x, x) == zero() : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      bv4_congr(
        bool_xor(b3, b3), False{},
        bool_xor(b2, b2), False{},
        bool_xor(b1, b1), False{},
        bool_xor(b0, b0), False{},
        bool_xor_self(b3), bool_xor_self(b2), bool_xor_self(b1), bool_xor_self(b0))

# ---------------------------------------------------------------------------
# 4. Wrapping modular arithmetic (`add`, `sub`, `mul`, `neg`) and laws
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def bv4_add(+a: BV4, +b: BV4) -> BV4:
  of_nat(Nat.add(to_nat(a), to_nat(b)))

def bv4_sub(+a: BV4, +b: BV4) -> BV4:
  bv4_add(a, bv4_neg(b))

def bv4_mul(+a: BV4, +b: BV4) -> BV4:
  of_nat(Nat.mul(to_nat(a), to_nat(b)))

def nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) ->
    {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(Nat.add(ap, b), c), Nat.add(ap, Nat.add(b, c)),
        nat_add_assoc(ap, b, c))

def nat_mul_zero_r(+a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap: nat_mul_zero_r(ap)

def nat_mul_succ_r(+a: Nat, +b: Nat) ->
    {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ap:
      Equal.cong(Nat, Nat, x => 1n+x,
        Nat.add(b, Nat.mul(ap, 1n+b)),
        Nat.add(ap, Nat.add(b, Nat.mul(ap, b))),
        Equal.trans(Nat,
          Nat.add(b, Nat.mul(ap, 1n+b)),
          Nat.add(b, Nat.add(ap, Nat.mul(ap, b))),
          Nat.add(ap, Nat.add(b, Nat.mul(ap, b))),
          Equal.cong(Nat, Nat, y => Nat.add(b, y),
            Nat.mul(ap, 1n+b), Nat.add(ap, Nat.mul(ap, b)),
            nat_mul_succ_r(ap, b)),
          Equal.trans(Nat,
            Nat.add(b, Nat.add(ap, Nat.mul(ap, b))),
            Nat.add(Nat.add(b, ap), Nat.mul(ap, b)),
            Nat.add(ap, Nat.add(b, Nat.mul(ap, b))),
            Equal.sym(Nat,
              Nat.add(Nat.add(b, ap), Nat.mul(ap, b)),
              Nat.add(b, Nat.add(ap, Nat.mul(ap, b))),
              nat_add_assoc(b, ap, Nat.mul(ap, b))),
            Equal.trans(Nat,
              Nat.add(Nat.add(b, ap), Nat.mul(ap, b)),
              Nat.add(Nat.add(ap, b), Nat.mul(ap, b)),
              Nat.add(ap, Nat.add(b, Nat.mul(ap, b))),
              Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(ap, b)),
                Nat.add(b, ap), Nat.add(ap, b), NatLib.add_comm(b, ap)),
              nat_add_assoc(ap, b, Nat.mul(ap, b))))))

def nat_mul_comm(+a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n: Equal.sym(Nat, Nat.mul(b, 0n), 0n, nat_mul_zero_r(b))
    case 1n+ap:
      Equal.trans(Nat,
        Nat.add(b, Nat.mul(ap, b)),
        Nat.add(b, Nat.mul(b, ap)),
        Nat.mul(b, 1n+ap),
        Equal.cong(Nat, Nat, y => Nat.add(b, y),
          Nat.mul(ap, b), Nat.mul(b, ap), nat_mul_comm(ap, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+ap), Nat.add(b, Nat.mul(b, ap)),
          nat_mul_succ_r(b, ap)))

# [proof->req~behavioral-reference-atoms~1]
def bv4_add_comm(+a: BV4, +b: BV4) -> {bv4_add(a, b) == bv4_add(b, a) : BV4}:
  Equal.cong(Nat, BV4, n => of_nat(n),
    Nat.add(to_nat(a), to_nat(b)),
    Nat.add(to_nat(b), to_nat(a)),
    NatLib.add_comm(to_nat(a), to_nat(b)))

# [proof->req~behavioral-reference-atoms~1]
def bv4_add_zero_r(+x: BV4) -> {bv4_add(x, zero()) == x : BV4}:
  Equal.trans(BV4,
    of_nat(Nat.add(to_nat(x), 0n)),
    of_nat(to_nat(x)),
    x,
    Equal.cong(Nat, BV4, n => of_nat(n),
      Nat.add(to_nat(x), 0n), to_nat(x), NatLib.add_zero_r(to_nat(x))),
    of_nat_to_nat(x))

# [proof->req~behavioral-reference-atoms~1]
def bv4_sub_self(+x: BV4) -> {bv4_sub(x, x) == zero() : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      match b3 b2 b1 b0:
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

# [proof->req~behavioral-reference-atoms~1]
def bv4_mul_comm(+a: BV4, +b: BV4) -> {bv4_mul(a, b) == bv4_mul(b, a) : BV4}:
  Equal.cong(Nat, BV4, n => of_nat(n),
    Nat.mul(to_nat(a), to_nat(b)),
    Nat.mul(to_nat(b), to_nat(a)),
    nat_mul_comm(to_nat(a), to_nat(b)))

# [proof->req~behavioral-reference-atoms~1]
def bv4_mul_one_r(+x: BV4) -> {bv4_mul(x, one()) == x : BV4}:
  match x:
    case BV4{b3, b2, b1, b0}:
      match b3 b2 b1 b0:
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

# ---------------------------------------------------------------------------
# 5. Total SMT-LIB2 shifts, modulo-4 rotates, and BV6 negative-count boundary
# ---------------------------------------------------------------------------

def bv4_shl_n(+n: Nat, +x: BV4) -> BV4:
  match n:
    case 0n: x
    case 1n:
      match x:
        case BV4{_, b2, b1, b0}: BV4{b2, b1, b0, False{}}
    case 2n:
      match x:
        case BV4{_, _, b1, b0}: BV4{b1, b0, False{}, False{}}
    case 3n:
      match x:
        case BV4{_, _, _, b0}: BV4{b0, False{}, False{}, False{}}
    case _: zero()

def bv4_lshr_n(+n: Nat, +x: BV4) -> BV4:
  match n:
    case 0n: x
    case 1n:
      match x:
        case BV4{b3, b2, b1, _}: BV4{False{}, b3, b2, b1}
    case 2n:
      match x:
        case BV4{b3, b2, _, _}: BV4{False{}, False{}, b3, b2}
    case 3n:
      match x:
        case BV4{b3, _, _, _}: BV4{False{}, False{}, False{}, b3}
    case _: zero()

def bv4_ashr_n(+n: Nat, +x: BV4) -> BV4:
  match n:
    case 0n: x
    case 1n:
      match x:
        case BV4{b3, b2, b1, _}: BV4{b3, b3, b2, b1}
    case 2n:
      match x:
        case BV4{b3, b2, _, _}: BV4{b3, b3, b3, b2}
    case 3n:
      match x:
        case BV4{b3, _, _, _}: BV4{b3, b3, b3, b3}
    case _:
      match x:
        case BV4{b3, _, _, _}: BV4{b3, b3, b3, b3}

# [impl->req~behavioral-reference-atoms~1]
def bv4_shl(+x: BV4, +n: Nat) -> BV4:
  bv4_shl_n(n, x)

def bv4_lshr(+x: BV4, +n: Nat) -> BV4:
  bv4_lshr_n(n, x)

def bv4_ashr(+x: BV4, +n: Nat) -> BV4:
  bv4_ashr_n(n, x)

# [proof->req~behavioral-reference-atoms~1]
def bv4_shl_ge4(+x: BV4, +k: Nat) -> {bv4_shl(x, Nat.add(4n, k)) == zero() : BV4}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_lshr_ge4(+x: BV4, +k: Nat) -> {bv4_lshr(x, Nat.add(4n, k)) == zero() : BV4}:
  {==}

def ashr_fill(+x: BV4) -> BV4:
  match x:
    case BV4{False{}, _, _, _}: zero()
    case BV4{True{}, _, _, _}: all_ones()

# [proof->req~behavioral-reference-atoms~1]
def bv4_ashr_ge4(+x: BV4, +k: Nat) ->
    {bv4_ashr(x, Nat.add(4n, k)) == ashr_fill(x) : BV4}:
  match x:
    case BV4{b3, _, _, _}:
      match b3:
        case False{}: {==}
        case True{}: {==}

type Mod4 is Data:
  R0{}
  R1{}
  R2{}
  R3{}

def of_nat_mod4(+r: Nat) -> Mod4:
  match r:
    case 0n: R0{}
    case 1n: R1{}
    case 2n: R2{}
    case _: R3{}

def to_mod4(+n: Nat) -> Mod4:
  of_nat_mod4(Nat.mod(n, 4n))

def bv4_rotl_mod(+r: Mod4, +x: BV4) -> BV4:
  match r x:
    case R0{} BV4{b3, b2, b1, b0}: BV4{b3, b2, b1, b0}
    case R1{} BV4{b3, b2, b1, b0}: BV4{b2, b1, b0, b3}
    case R2{} BV4{b3, b2, b1, b0}: BV4{b1, b0, b3, b2}
    case R3{} BV4{b3, b2, b1, b0}: BV4{b0, b3, b2, b1}

def bv4_rotr_mod(+r: Mod4, +x: BV4) -> BV4:
  match r x:
    case R0{} BV4{b3, b2, b1, b0}: BV4{b3, b2, b1, b0}
    case R1{} BV4{b3, b2, b1, b0}: BV4{b0, b3, b2, b1}
    case R2{} BV4{b3, b2, b1, b0}: BV4{b1, b0, b3, b2}
    case R3{} BV4{b3, b2, b1, b0}: BV4{b2, b1, b0, b3}

# [impl->req~behavioral-reference-atoms~1]
def bv4_rotl(+x: BV4, +n: Nat) -> BV4:
  bv4_rotl_mod(to_mod4(n), x)

def bv4_rotr(+x: BV4, +n: Nat) -> BV4:
  bv4_rotr_mod(to_mod4(n), x)

def bv4_rotr_rotl_mod(+r: Mod4, +x: BV4) -> {bv4_rotr_mod(r, bv4_rotl_mod(r, x)) == x : BV4}:
  match r x:
    case R0{} BV4{_, _, _, _}: {==}
    case R1{} BV4{_, _, _, _}: {==}
    case R2{} BV4{_, _, _, _}: {==}
    case R3{} BV4{_, _, _, _}: {==}

def bv4_rotl_rotr_mod(+r: Mod4, +x: BV4) -> {bv4_rotl_mod(r, bv4_rotr_mod(r, x)) == x : BV4}:
  match r x:
    case R0{} BV4{_, _, _, _}: {==}
    case R1{} BV4{_, _, _, _}: {==}
    case R2{} BV4{_, _, _, _}: {==}
    case R3{} BV4{_, _, _, _}: {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_rotr_rotl(+x: BV4, +n: Nat) -> {bv4_rotr(bv4_rotl(x, n), n) == x : BV4}:
  bv4_rotr_rotl_mod(to_mod4(n), x)

# [proof->req~behavioral-reference-atoms~1]
def bv4_rotl_rotr(+x: BV4, +n: Nat) -> {bv4_rotl(bv4_rotr(x, n), n) == x : BV4}:
  bv4_rotl_rotr_mod(to_mod4(n), x)

# 6-bit rotate boundary (`bv6`, non-power-of-2 width): `-1 mod 2^6 = 63`, `63 mod 6 = 3 != 5`.
# [impl->req~behavioral-reference-atoms~1]
type BV6 is Data:
  BV6{+b5: Bool, +b4: Bool, +b3: Bool, +b2: Bool, +b1: Bool, +b0: Bool}

def bv6_eq(+a: BV6, +b: BV6) -> Bool:
  match a b:
    case BV6{a5, a4, a3, a2, a1, a0} BV6{b5, b4, b3, b2, b1, b0}:
      Bool.and(Logic.bool_eq(a5, b5),
        Bool.and(Logic.bool_eq(a4, b4),
          Bool.and(Logic.bool_eq(a3, b3),
            Bool.and(Logic.bool_eq(a2, b2),
              Bool.and(Logic.bool_eq(a1, b1), Logic.bool_eq(a0, b0))))))

def bv6_rotl_mod(+r: Nat, +x: BV6) -> BV6:
  match r x:
    case 0n BV6{b5, b4, b3, b2, b1, b0}: BV6{b5, b4, b3, b2, b1, b0}
    case 1n BV6{b5, b4, b3, b2, b1, b0}: BV6{b4, b3, b2, b1, b0, b5}
    case 2n BV6{b5, b4, b3, b2, b1, b0}: BV6{b3, b2, b1, b0, b5, b4}
    case 3n BV6{b5, b4, b3, b2, b1, b0}: BV6{b2, b1, b0, b5, b4, b3}
    case 4n BV6{b5, b4, b3, b2, b1, b0}: BV6{b1, b0, b5, b4, b3, b2}
    case _ BV6{b5, b4, b3, b2, b1, b0}: BV6{b0, b5, b4, b3, b2, b1}

def bv6_rotr_mod(+r: Nat, +x: BV6) -> BV6:
  match r x:
    case 0n BV6{b5, b4, b3, b2, b1, b0}: BV6{b5, b4, b3, b2, b1, b0}
    case 1n BV6{b5, b4, b3, b2, b1, b0}: BV6{b0, b5, b4, b3, b2, b1}
    case 2n BV6{b5, b4, b3, b2, b1, b0}: BV6{b1, b0, b5, b4, b3, b2}
    case 3n BV6{b5, b4, b3, b2, b1, b0}: BV6{b2, b1, b0, b5, b4, b3}
    case 4n BV6{b5, b4, b3, b2, b1, b0}: BV6{b3, b2, b1, b0, b5, b4}
    case _ BV6{b5, b4, b3, b2, b1, b0}: BV6{b4, b3, b2, b1, b0, b5}

def bv6_rotl(+x: BV6, +n: Nat) -> BV6:
  bv6_rotl_mod(Nat.mod(n, 6n), x)

def bv6_rotr(+x: BV6, +n: Nat) -> BV6:
  bv6_rotr_mod(Nat.mod(n, 6n), x)

# ---------------------------------------------------------------------------
# 6. D3 strict partial division/remainder vs. SMT-LIB2 total bvudiv
# ---------------------------------------------------------------------------

def bv4_udiv_raw(+x: BV4, +y: BV4) -> BV4:
  of_nat(Nat.div(to_nat(x), to_nat(y)))

def bv4_urem_raw(+x: BV4, +y: BV4) -> BV4:
  of_nat(Nat.mod(to_nat(x), to_nat(y)))

def smt_udiv_branch(+is_z: Bool, +x: BV4, +y: BV4) -> BV4:
  match is_z:
    case True{}: all_ones()
    case False{}: bv4_udiv_raw(x, y)

# SMT-LIB2 total `bvudiv` returns `all_ones()` on divisor `0`.
# [impl->req~behavioral-reference-atoms~1]
def bv4_smt_udiv(+x: BV4, +y: BV4) -> BV4:
  smt_udiv_branch(is_zero(y), x, y)

def udiv_branch(+is_z: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match is_z:
    case True{}: None{}
    case False{}: Some{bv4_udiv_raw(x, y)}

# D3 strict partial `udiv` returns `None{}` on divisor `0`.
# [impl->req~behavioral-reference-atoms~1]
def bv4_udiv(+x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  udiv_branch(is_zero(y), x, y)

def urem_branch(+is_z: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match is_z:
    case True{}: None{}
    case False{}: Some{bv4_urem_raw(x, y)}

# D3 strict partial `urem` returns `None{}` on divisor `0`.
# [impl->req~behavioral-reference-atoms~1]
def bv4_urem(+x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  urem_branch(is_zero(y), x, y)

def sdiv_signs(+sx: Bool, +sy: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match sx sy:
    case False{} False{}: Some{bv4_udiv_raw(x, y)}
    case False{} True{}: Some{bv4_neg(bv4_udiv_raw(x, bv4_neg(y)))}
    case True{} False{}: Some{bv4_neg(bv4_udiv_raw(bv4_neg(x), y))}
    case True{} True{}: Some{bv4_udiv_raw(bv4_neg(x), bv4_neg(y))}

def sdiv_branch(+is_z: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match is_z:
    case True{}: None{}
    case False{}: sdiv_signs(bv4_msb(x), bv4_msb(y), x, y)

# D3 strict partial truncated-toward-zero `sdiv` (wrapping `INT_MIN / -1 = INT_MIN`).
# [impl->req~behavioral-reference-atoms~1]
def bv4_sdiv(+x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  sdiv_branch(is_zero(y), x, y)

def srem_signs(+sx: Bool, +sy: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match sx sy:
    case False{} False{}: Some{bv4_urem_raw(x, y)}
    case False{} True{}: Some{bv4_urem_raw(x, bv4_neg(y))}
    case True{} False{}: Some{bv4_neg(bv4_urem_raw(bv4_neg(x), y))}
    case True{} True{}: Some{bv4_neg(bv4_urem_raw(bv4_neg(x), bv4_neg(y)))}

def srem_branch(+is_z: Bool, +x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  match is_z:
    case True{}: None{}
    case False{}: srem_signs(bv4_msb(x), bv4_msb(y), x, y)

# D3 strict partial truncated-toward-zero `srem`.
# [impl->req~behavioral-reference-atoms~1]
def bv4_srem(+x: BV4, +y: BV4) -> Maybe<&2, BV4>:
  srem_branch(is_zero(y), x, y)

# [proof->req~behavioral-reference-atoms~1]
def bv4_udiv_zero_none(+x: BV4) -> {bv4_udiv(x, zero()) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_urem_zero_none(+x: BV4) -> {bv4_urem(x, zero()) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_sdiv_zero_none(+x: BV4) -> {bv4_sdiv(x, zero()) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_srem_zero_none(+x: BV4) -> {bv4_srem(x, zero()) == None{} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_sdiv_int_min_neg_one() ->
    {bv4_sdiv(int_min(), all_ones()) == Some{int_min()} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def bv4_srem_int_min_neg_one() ->
    {bv4_srem(int_min(), all_ones()) == Some{zero()} : Maybe<&2, BV4>}:
  {==}

# ---------------------------------------------------------------------------
# 7. Unsigned/signed comparisons, wrapping folds, and unsigned extrema
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def bv4_ult(+a: BV4, +b: BV4) -> Bool:
  NatLib.is_lt(to_nat(a), to_nat(b))

def bv4_ule(+a: BV4, +b: BV4) -> Bool:
  NatLib.is_le(to_nat(a), to_nat(b))

def bv4_slt(+a: BV4, +b: BV4) -> Bool:
  IntLib.int_lt_bool(to_int(a), to_int(b))

def bv4_sle(+a: BV4, +b: BV4) -> Bool:
  IntLib.int_le_bool(to_int(a), to_int(b))

def maybe_bv4_bind(+a: Maybe<&2, BV4>, f: BV4 -> Maybe<&2, BV4>) -> Maybe<&2, BV4>:
  match a:
    case None{}: None{}
    case Some{x}: f(x)

# Wrapping occurrence-indexed sum/product folds with strict missing propagation.
# [impl->req~behavioral-reference-atoms~1]
def bv4_fold_sum(+xs: List<&2, Maybe<&2, BV4>>) -> Maybe<&2, BV4>:
  match xs:
    case Nil{}: Some{zero()}
    case m <> rest:
      maybe_bv4_bind(m, x =>
        maybe_bv4_bind(bv4_fold_sum(rest), acc => Some{bv4_add(x, acc)}))

def bv4_fold_prod(+xs: List<&2, Maybe<&2, BV4>>) -> Maybe<&2, BV4>:
  match xs:
    case Nil{}: Some{one()}
    case m <> rest:
      maybe_bv4_bind(m, x =>
        maybe_bv4_bind(bv4_fold_prod(rest), acc => Some{bv4_mul(x, acc)}))

# Unsigned min/max selectors returning empty list on empty input (strict extract -> None).
def pick_if(+c: Bool, +a: BV4, +b: BV4) -> BV4:
  match c:
    case True{}: a
    case False{}: b

def pick_min(+a: BV4, +b: BV4) -> BV4:
  pick_if(bv4_ule(a, b), a, b)

def pick_max(+a: BV4, +b: BV4) -> BV4:
  pick_if(bv4_ule(b, a), a, b)

def fold_min(+xs: List<&2, BV4>, +acc: BV4) -> BV4:
  match xs:
    case Nil{}: acc
    case x <> rest: fold_min(rest, pick_min(acc, x))

def fold_max(+xs: List<&2, BV4>, +acc: BV4) -> BV4:
  match xs:
    case Nil{}: acc
    case x <> rest: fold_max(rest, pick_max(acc, x))

# [impl->req~behavioral-reference-atoms~1]
def bv4_extreme_min(+xs: List<&2, BV4>) -> List<&2, BV4>:
  match xs:
    case Nil{}: Nil{}
    case x <> rest: [fold_min(rest, x)]

def bv4_extreme_max(+xs: List<&2, BV4>) -> List<&2, BV4>:
  match xs:
    case Nil{}: Nil{}
    case x <> rest: [fold_max(rest, x)]

# [proof->req~behavioral-reference-atoms~1]
def fold_sum_empty() -> {bv4_fold_sum(Nil{}) == Some{zero()} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def fold_prod_empty() -> {bv4_fold_prod(Nil{}) == Some{one()} : Maybe<&2, BV4>}:
  {==}

# [proof->req~behavioral-reference-atoms~1]
def extreme_min_empty_extract_none() ->
    {bv4_extract(bv4_extreme_min(Nil{})) == None{} : Maybe<&2, BV4>}:
  {==}
