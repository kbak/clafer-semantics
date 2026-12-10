import Base
import ./Arith.bend as Arith
import ./Collection.bend as Collection
import ./Denotation.bend as Denotation
import ./Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Compare.bend as Compare
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/OrderNat.bend as OrderNat
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/navigation/FiniteOrder.bend as FiniteOrder
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.4 and Clafer/Constraints/DenotationLaws.lean (lines 99–148):
# syntactic-sugar denotation laws for `some`, `no`, `one`, `lone`, `implies`,
# `iff`, `ge`, and `iff_true`, including strict `None` propagation and `Holds`
# equivalences.

# ============================================================================
# 1. Pure arithmetic and Boolean helpers for syntactic sugar
# ============================================================================

def nat_lt_zero(+p: Nat) -> {Compare.nat_lt(p, 0n) == False{} : Bool}:
  match p:
    case 0n: {==}
    case 1n+q: {==}

# `n < 2` coincides with `n <= 1` on nonnegative integers (`Expr.lone_expr`).
# [proof->req~clafer-constraint-semantic-laws~1]
def lt_two_eq_le_one(+n: Nat) ->
    {Arith.lt_bool(Z.Nonnegative{n}, Z.Nonnegative{2n}) ==
     Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n}) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match p:
        case 0n: {==}
        case 1n+q: nat_lt_zero(q)

def lt_zero_nat_sound(+n: Nat,
    h: {Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n}) == True{} : Bool}) ->
    FiniteOrder.LE(1n, n):
  match n:
    case 0n: Logic.false_true(h)
    case 1n+p: Unit{}

def lt_zero_nat_complete(+n: Nat, le: FiniteOrder.LE(1n, n)) ->
    {Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n}) == True{} : Bool}:
  match n:
    case 0n: Index.absurd({False{} == True{} : Bool}, le)
    case 1n+p: {==}

def lt_zero_nat_false(+n: Nat,
    h: {Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n}) == False{} : Bool}) ->
    {n == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: Index.absurd({1n+p == 0n : Nat}, Denotation.bool_true_false(h))

def nat_succ_ne_zero(+p: Nat, eq: {1n+p == 0n : Nat}) -> Empty:
  Logic.false_true(Equal.cong(Nat, Bool, k => Nat.is_eq(k, 0n), 1n+p, 0n, eq))

def nat_zero_ne_one(eq: {0n == 1n : Nat}) -> Empty:
  Logic.false_true(Equal.cong(Nat, Bool, k => Nat.is_eq(k, 1n), 0n, 1n, eq))

def nat_ge_two_ne_one(+q: Nat, eq: {1n+(1n+q) == 1n : Nat}) -> Empty:
  Logic.false_true(Equal.cong(Nat, Bool, k => Nat.is_eq(k, 1n), 1n+(1n+q), 1n, eq))

def bimpl_true_right(+a: Bool) -> {Arith.bimpl(a, True{}) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bimpl_true_left(+a: Bool) -> {Arith.bimpl(True{}, a) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def band_true_left(+a: Bool) -> {Arith.band(True{}, a) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

# ============================================================================
# 2. `some` syntactic sugar (`0 < #a`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.some_expr(s, ctx, k, a),
      Some{Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n})}):
  Denotation.denote_less_some(U, s, r, m, ctx, env,
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Expr.cardinality_expr(s, ctx, k, a),
    Z.Nonnegative{0n}, Z.Nonnegative{n},
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{0n}),
    Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc))

# [proof->req~clafer-constraint-semantic-laws~1]
def some_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    nf: Collection.NotFinite(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a), None{}):
  Denotation.denotes_less_none_right(U, s, r, m, ctx, env,
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Expr.cardinality_expr(s, ctx, k, a),
    Collection.finite_card_infinite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), nf))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_of_pos(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    pos: FiniteOrder.LE(1n, n)) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)):
  Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
    Expr.some_expr(s, ctx, k, a),
    Some{Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n})},
    Some{True{}},
    Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b},
      Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n}), True{},
      lt_zero_nat_complete(n, pos)),
    denotes_some(U, s, r, m, ctx, env, k, a, n, hc))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_of_nonempty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    ne: &x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x)) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)):
  match n:
    case 0n:
      match ne:
        case (+x, px):
          Index.absurd(
            Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)),
            Collection.has_card_zero_to_empty(Denotation.CollCarrier(U, s, k),
              Denotation.eval_coll(U, s, m, ctx, env, k, a), hc, x, px))
    case 1n+p:
      denotes_some(U, s, r, m, ctx, env, k, a, 1n+p, hc)

def some_holds_unpack_zb(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +zb: Z.Integer,
    hzb: Collection.CardResult(Denotation.CollCarrier(U, s, k),
           Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}),
    hlt: {Arith.lt_bool(Z.Nonnegative{0n}, zb) == True{} : Bool}) ->
    &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                 Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p):
  match zb:
    case Z.Negative{j}:
      Index.absurd(
        &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                     Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p),
        hzb)
    case Z.Nonnegative{n}:
      match n:
        case 0n:
          Index.absurd(
            &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                         Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p),
            Logic.false_true(hlt))
        case 1n+p:
          (p, hzb)

def some_holds_unpack_ab(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer, +zb: Z.Integer,
    body: {Some{Z.Nonnegative{0n}} == Some{za} : Maybe<&2, Z.Integer>} &
          (Collection.CardResult(Denotation.CollCarrier(U, s, k),
             Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}) &
           {Arith.lt_bool(za, zb) == True{} : Bool})) ->
    &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                 Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p):
  match body:
    case (hza, (hzb, heq)):
      +eq0: {Z.Nonnegative{0n} == za : Z.Integer} =
        Denotation.maybe_some_inj(Z.Integer, Z.Nonnegative{0n}, za, hza)
      +hlt: {Arith.lt_bool(Z.Nonnegative{0n}, zb) == True{} : Bool} =
        Equal.trans(Bool, Arith.lt_bool(Z.Nonnegative{0n}, zb), Arith.lt_bool(za, zb), True{},
          Equal.cong(Z.Integer, Bool, x => Arith.lt_bool(x, zb), Z.Nonnegative{0n}, za, eq0),
          heq)
      some_holds_unpack_zb(U, s, m, ctx, env, k, a, zb, hzb, hlt)

def some_holds_unpack_a(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    rest: &zb: Z.Integer ->
            ({Some{Z.Nonnegative{0n}} == Some{za} : Maybe<&2, Z.Integer>} &
             (Collection.CardResult(Denotation.CollCarrier(U, s, k),
                Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}) &
              {Arith.lt_bool(za, zb) == True{} : Bool}))) ->
    &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                 Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p):
  match rest:
    case (+zb, body):
      some_holds_unpack_ab(U, s, m, ctx, env, k, a, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_to_card_pos(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a))) ->
    &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                 Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p):
  match h:
    case (+za, rest):
      some_holds_unpack_a(U, s, m, ctx, env, k, a, za, rest)

def some_card_pos_to_nonempty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    pos_card: &p: Nat -> Collection.HasCard(Denotation.CollCarrier(U, s, k),
                           Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n+p)) ->
    &x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x):
  match pos_card:
    case (+p, hp):
      Collection.has_card_pos_to_nonempty(Denotation.CollCarrier(U, s, k),
        Denotation.eval_coll(U, s, m, ctx, env, k, a), p, hp)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_to_nonempty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a))) ->
    &x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x):
  some_card_pos_to_nonempty(U, s, m, ctx, env, k, a,
    denotes_some_holds_to_card_pos(U, s, r, m, ctx, env, k, a, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_to_pos(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a))) ->
    FiniteOrder.LE(1n, n):
  Collection.has_card_nonempty_to_pos(Denotation.CollCarrier(U, s, k),
    Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc,
    denotes_some_holds_to_nonempty(U, s, r, m, ctx, env, k, a, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_iff_pos(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)),
      FiniteOrder.LE(1n, n)):
  match n:
    case 0n:
      (h => denotes_some_holds_to_pos(U, s, r, m, ctx, env, k, a, 0n, hc, h),
       bad => Index.absurd(Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)), bad))
    case 1n+p:
      (_ => Unit{},
       _ => denotes_some(U, s, r, m, ctx, env, k, a, 1n+p, hc))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_holds_iff_nonempty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a)),
      &x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x)):
  (h => denotes_some_holds_to_nonempty(U, s, r, m, ctx, env, k, a, h),
   ne => denotes_some_holds_of_nonempty(U, s, r, m, ctx, env, k, a, n, hc, ne))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_false_of_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    emp: @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a), Some{False{}}):
  denotes_some(U, s, r, m, ctx, env, k, a, 0n,
    Collection.has_card_zero_of_empty(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), emp))

def some_false_unpack_zb(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +zb: Z.Integer,
    hzb: Collection.CardResult(Denotation.CollCarrier(U, s, k),
           Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}),
    hlt: {Arith.lt_bool(Z.Nonnegative{0n}, zb) == False{} : Bool}) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match zb:
    case Z.Negative{j}:
      Index.absurd(
        @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty,
        hzb)
    case Z.Nonnegative{n}:
      Collection.has_card_empty_of_eq_zero(Denotation.CollCarrier(U, s, k),
        Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hzb, lt_zero_nat_false(n, hlt))

def some_false_unpack_ab(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer, +zb: Z.Integer,
    body: {Some{Z.Nonnegative{0n}} == Some{za} : Maybe<&2, Z.Integer>} &
          (Collection.CardResult(Denotation.CollCarrier(U, s, k),
             Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}) &
           {Arith.lt_bool(za, zb) == False{} : Bool})) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match body:
    case (hza, (hzb, heq)):
      +eq0: {Z.Nonnegative{0n} == za : Z.Integer} =
        Denotation.maybe_some_inj(Z.Integer, Z.Nonnegative{0n}, za, hza)
      +hlt: {Arith.lt_bool(Z.Nonnegative{0n}, zb) == False{} : Bool} =
        Equal.trans(Bool, Arith.lt_bool(Z.Nonnegative{0n}, zb), Arith.lt_bool(za, zb), False{},
          Equal.cong(Z.Integer, Bool, x => Arith.lt_bool(x, zb), Z.Nonnegative{0n}, za, eq0),
          heq)
      some_false_unpack_zb(U, s, m, ctx, env, k, a, zb, hzb, hlt)

def some_false_unpack_a(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    rest: &zb: Z.Integer ->
            ({Some{Z.Nonnegative{0n}} == Some{za} : Maybe<&2, Z.Integer>} &
             (Collection.CardResult(Denotation.CollCarrier(U, s, k),
                Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{zb}) &
              {Arith.lt_bool(za, zb) == False{} : Bool}))) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match rest:
    case (+zb, body):
      some_false_unpack_ab(U, s, m, ctx, env, k, a, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_some_false_to_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.some_expr(s, ctx, k, a), Some{False{}})) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match h:
    case (+za, rest):
      some_false_unpack_a(U, s, m, ctx, env, k, a, za, rest)

# ============================================================================
# 3. `no` syntactic sugar (`#a == 0`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.no_expr(s, ctx, k, a),
      Some{Arith.eq_bool(Z.Nonnegative{n}, Z.Nonnegative{0n})}):
  Denotation.denote_equal_int_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Z.Nonnegative{n}, Z.Nonnegative{0n},
    Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{0n}))

# [proof->req~clafer-constraint-semantic-laws~1]
def no_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    nf: Collection.NotFinite(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a), None{}):
  Denotation.denotes_equal_int_none_left(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Collection.finite_card_infinite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), nf))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_of_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    emp: @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a)):
  denotes_no(U, s, r, m, ctx, env, k, a, 0n,
    Collection.has_card_zero_of_empty(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), emp))

def no_holds_unpack_za(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    hza: Collection.CardResult(Denotation.CollCarrier(U, s, k),
           Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}),
    heq0: {Arith.eq_bool(za, Z.Nonnegative{0n}) == True{} : Bool}) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match za:
    case Z.Negative{j}:
      Index.absurd(
        @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty,
        hza)
    case Z.Nonnegative{n}:
      Collection.has_card_empty_of_eq_zero(Denotation.CollCarrier(U, s, k),
        Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hza,
        Arith.nat_eq_sound(n, 0n, heq0))

def no_holds_unpack_ab(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer, +zb: Z.Integer,
    body: Collection.CardResult(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
          ({Some{Z.Nonnegative{0n}} == Some{zb} : Maybe<&2, Z.Integer>} &
           {Arith.eq_bool(za, zb) == True{} : Bool})) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match body:
    case (hza, (hzb, heq)):
      +eq0: {Z.Nonnegative{0n} == zb : Z.Integer} =
        Denotation.maybe_some_inj(Z.Integer, Z.Nonnegative{0n}, zb, hzb)
      +heq0: {Arith.eq_bool(za, Z.Nonnegative{0n}) == True{} : Bool} =
        Equal.trans(Bool, Arith.eq_bool(za, Z.Nonnegative{0n}), Arith.eq_bool(za, zb), True{},
          Equal.cong(Z.Integer, Bool, y => Arith.eq_bool(za, y), Z.Nonnegative{0n}, zb, eq0),
          heq)
      no_holds_unpack_za(U, s, m, ctx, env, k, a, za, hza, heq0)

def no_holds_unpack_a(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    rest: &zb: Z.Integer ->
            (Collection.CardResult(Denotation.CollCarrier(U, s, k),
               Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
             ({Some{Z.Nonnegative{0n}} == Some{zb} : Maybe<&2, Z.Integer>} &
              {Arith.eq_bool(za, zb) == True{} : Bool}))) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match rest:
    case (+zb, body):
      no_holds_unpack_ab(U, s, m, ctx, env, k, a, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_to_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a))) ->
    @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty:
  match h:
    case (+za, rest):
      no_holds_unpack_a(U, s, m, ctx, env, k, a, za, rest)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_iff_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a)),
      @+x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x) -> Empty):
  (h => denotes_no_holds_to_empty(U, s, r, m, ctx, env, k, a, h),
   emp => denotes_no_holds_of_empty(U, s, r, m, ctx, env, k, a, emp))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_of_zero(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    eq0: {n == 0n : Nat}) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a)):
  denotes_no_holds_of_empty(U, s, r, m, ctx, env, k, a,
    Collection.has_card_empty_of_eq_zero(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc, eq0))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_to_zero(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a))) ->
    {n == 0n : Nat}:
  Collection.has_card_eq_zero_of_empty(Denotation.CollCarrier(U, s, k),
    Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc,
    denotes_no_holds_to_empty(U, s, r, m, ctx, env, k, a, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_holds_iff_zero(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a)),
      {n == 0n : Nat}):
  match n:
    case 0n:
      (_ => {==},
       _ => denotes_no(U, s, r, m, ctx, env, k, a, 0n, hc))
    case 1n+p:
      (h => denotes_no_holds_to_zero(U, s, r, m, ctx, env, k, a, 1n+p, hc, h),
       bad => Index.absurd(
                Denotation.Holds(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a)),
                nat_succ_ne_zero(p, bad)))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_no_false_of_nonempty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    ne: &x: Denotation.CollCarrier(U, s, k) -> Denotation.eval_coll(U, s, m, ctx, env, k, a, x)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a), Some{False{}}):
  match n:
    case 0n:
      match ne:
        case (+x, px):
          Index.absurd(
            Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.no_expr(s, ctx, k, a), Some{False{}}),
            Collection.has_card_zero_to_empty(Denotation.CollCarrier(U, s, k),
              Denotation.eval_coll(U, s, m, ctx, env, k, a), hc, x, px))
    case 1n+p:
      denotes_no(U, s, r, m, ctx, env, k, a, 1n+p, hc)

# ============================================================================
# 4. `one` syntactic sugar (`#a == 1`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.one_expr(s, ctx, k, a),
      Some{Arith.eq_bool(Z.Nonnegative{n}, Z.Nonnegative{1n})}):
  Denotation.denote_equal_int_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{1n}),
    Z.Nonnegative{n}, Z.Nonnegative{1n},
    Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{1n}))

# [proof->req~clafer-constraint-semantic-laws~1]
def one_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    nf: Collection.NotFinite(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a), None{}):
  Denotation.denotes_equal_int_none_left(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{1n}),
    Collection.finite_card_infinite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), nf))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_of_card_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h1: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n)) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)):
  denotes_one(U, s, r, m, ctx, env, k, a, 1n, h1)

def one_holds_unpack_za(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    hza: Collection.CardResult(Denotation.CollCarrier(U, s, k),
           Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}),
    heq1: {Arith.eq_bool(za, Z.Nonnegative{1n}) == True{} : Bool}) ->
    Collection.HasCard(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n):
  match za:
    case Z.Negative{j}:
      Index.absurd(
        Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n),
        hza)
    case Z.Nonnegative{n}:
      Collection.transport_has_card_nat(Denotation.CollCarrier(U, s, k),
        Denotation.eval_coll(U, s, m, ctx, env, k, a), n, 1n,
        Arith.nat_eq_sound(n, 1n, heq1), hza)

def one_holds_unpack_ab(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer, +zb: Z.Integer,
    body: Collection.CardResult(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
          ({Some{Z.Nonnegative{1n}} == Some{zb} : Maybe<&2, Z.Integer>} &
           {Arith.eq_bool(za, zb) == True{} : Bool})) ->
    Collection.HasCard(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n):
  match body:
    case (hza, (hzb, heq)):
      +eq1: {Z.Nonnegative{1n} == zb : Z.Integer} =
        Denotation.maybe_some_inj(Z.Integer, Z.Nonnegative{1n}, zb, hzb)
      +heq1: {Arith.eq_bool(za, Z.Nonnegative{1n}) == True{} : Bool} =
        Equal.trans(Bool, Arith.eq_bool(za, Z.Nonnegative{1n}), Arith.eq_bool(za, zb), True{},
          Equal.cong(Z.Integer, Bool, y => Arith.eq_bool(za, y), Z.Nonnegative{1n}, zb, eq1),
          heq)
      one_holds_unpack_za(U, s, m, ctx, env, k, a, za, hza, heq1)

def one_holds_unpack_a(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    rest: &zb: Z.Integer ->
            (Collection.CardResult(Denotation.CollCarrier(U, s, k),
               Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
             ({Some{Z.Nonnegative{1n}} == Some{zb} : Maybe<&2, Z.Integer>} &
              {Arith.eq_bool(za, zb) == True{} : Bool}))) ->
    Collection.HasCard(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n):
  match rest:
    case (+zb, body):
      one_holds_unpack_ab(U, s, m, ctx, env, k, a, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_to_card_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a))) ->
    Collection.HasCard(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n):
  match h:
    case (+za, rest):
      one_holds_unpack_a(U, s, m, ctx, env, k, a, za, rest)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_iff_card_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)),
      Collection.HasCard(Denotation.CollCarrier(U, s, k),
        Denotation.eval_coll(U, s, m, ctx, env, k, a), 1n)):
  (h => denotes_one_holds_to_card_one(U, s, r, m, ctx, env, k, a, h),
   h1 => denotes_one_holds_of_card_one(U, s, r, m, ctx, env, k, a, h1))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_of_eq_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    eq1: {n == 1n : Nat}) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)):
  denotes_one_holds_of_card_one(U, s, r, m, ctx, env, k, a,
    Collection.transport_has_card_nat(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, 1n, eq1, hc))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_to_eq_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a))) ->
    {n == 1n : Nat}:
  Collection.finite_card_unique(Denotation.CollCarrier(U, s, k),
    Denotation.eval_coll(U, s, m, ctx, env, k, a), n, 1n, hc,
    denotes_one_holds_to_card_one(U, s, r, m, ctx, env, k, a, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_one_holds_iff_eq_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)),
      {n == 1n : Nat}):
  match n:
    case 0n:
      (h => denotes_one_holds_to_eq_one(U, s, r, m, ctx, env, k, a, 0n, hc, h),
       bad => Index.absurd(
                Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)),
                nat_zero_ne_one(bad)))
    case 1n+p:
      match p:
        case 0n:
          (_ => {==},
           _ => denotes_one(U, s, r, m, ctx, env, k, a, 1n, hc))
        case 1n+q:
          (h => denotes_one_holds_to_eq_one(U, s, r, m, ctx, env, k, a, 1n+(1n+q), hc, h),
           bad => Index.absurd(
                    Denotation.Holds(U, s, r, m, ctx, env, Expr.one_expr(s, ctx, k, a)),
                    nat_ge_two_ne_one(q, bad)))

# ============================================================================
# 5. `lone` syntactic sugar (`#a < 2`, equivalent to `#a <= 1`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone_lt(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.lone_expr(s, ctx, k, a),
      Some{Arith.lt_bool(Z.Nonnegative{n}, Z.Nonnegative{2n})}):
  Denotation.denote_less_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{2n}),
    Z.Nonnegative{n}, Z.Nonnegative{2n},
    Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{2n}))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.lone_expr(s, ctx, k, a),
      Some{Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n})}):
  (Z.Nonnegative{n},
   (Z.Nonnegative{2n},
    (Collection.finite_card_finite(Denotation.CollCarrier(U, s, k),
       Denotation.eval_coll(U, s, m, ctx, env, k, a), n, hc),
     (Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{2n}),
      lt_two_eq_le_one(n)))))

# [proof->req~clafer-constraint-semantic-laws~1]
def lone_none(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    nf: Collection.NotFinite(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a), None{}):
  Denotation.denotes_less_none_left(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, a),
    Expr.integer_expr(s, ctx, Z.Nonnegative{2n}),
    Collection.finite_card_infinite(Denotation.CollCarrier(U, s, k),
      Denotation.eval_coll(U, s, m, ctx, env, k, a), nf))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone_holds_of_le_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    le: FiniteOrder.LE(n, 1n)) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a)):
  Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
    Expr.lone_expr(s, ctx, k, a),
    Some{Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n})},
    Some{True{}},
    Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b},
      Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n}), True{},
      OrderNat.complete(n, 1n, le)),
    denotes_lone(U, s, r, m, ctx, env, k, a, n, hc))

def lone_holds_unpack_za(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    hza: Collection.CardResult(Denotation.CollCarrier(U, s, k),
           Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}),
    hlt2: {Arith.lt_bool(za, Z.Nonnegative{2n}) == True{} : Bool}) ->
    &n: Nat -> (FiniteOrder.LE(n, 1n) &
                Collection.HasCard(Denotation.CollCarrier(U, s, k),
                  Denotation.eval_coll(U, s, m, ctx, env, k, a), n)):
  match za:
    case Z.Negative{j}:
      Index.absurd(
        &n: Nat -> (FiniteOrder.LE(n, 1n) &
                    Collection.HasCard(Denotation.CollCarrier(U, s, k),
                      Denotation.eval_coll(U, s, m, ctx, env, k, a), n)),
        hza)
    case Z.Nonnegative{n}:
      +hle: {Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n}) == True{} : Bool} =
        Equal.trans(Bool,
          Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n}),
          Arith.lt_bool(Z.Nonnegative{n}, Z.Nonnegative{2n}),
          True{},
          Equal.sym(Bool,
            Arith.lt_bool(Z.Nonnegative{n}, Z.Nonnegative{2n}),
            Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n}),
            lt_two_eq_le_one(n)),
          hlt2)
      (n, (OrderNat.sound(n, 1n, hle), hza))

def lone_holds_unpack_ab(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer, +zb: Z.Integer,
    body: Collection.CardResult(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
          ({Some{Z.Nonnegative{2n}} == Some{zb} : Maybe<&2, Z.Integer>} &
           {Arith.lt_bool(za, zb) == True{} : Bool})) ->
    &n: Nat -> (FiniteOrder.LE(n, 1n) &
                Collection.HasCard(Denotation.CollCarrier(U, s, k),
                  Denotation.eval_coll(U, s, m, ctx, env, k, a), n)):
  match body:
    case (hza, (hzb, heq)):
      +eq2: {Z.Nonnegative{2n} == zb : Z.Integer} =
        Denotation.maybe_some_inj(Z.Integer, Z.Nonnegative{2n}, zb, hzb)
      +hlt2: {Arith.lt_bool(za, Z.Nonnegative{2n}) == True{} : Bool} =
        Equal.trans(Bool, Arith.lt_bool(za, Z.Nonnegative{2n}), Arith.lt_bool(za, zb), True{},
          Equal.cong(Z.Integer, Bool, y => Arith.lt_bool(za, y), Z.Nonnegative{2n}, zb, eq2),
          heq)
      lone_holds_unpack_za(U, s, m, ctx, env, k, a, za, hza, hlt2)

def lone_holds_unpack_a(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +za: Z.Integer,
    rest: &zb: Z.Integer ->
            (Collection.CardResult(Denotation.CollCarrier(U, s, k),
               Denotation.eval_coll(U, s, m, ctx, env, k, a), Some{za}) &
             ({Some{Z.Nonnegative{2n}} == Some{zb} : Maybe<&2, Z.Integer>} &
              {Arith.lt_bool(za, zb) == True{} : Bool}))) ->
    &n: Nat -> (FiniteOrder.LE(n, 1n) &
                Collection.HasCard(Denotation.CollCarrier(U, s, k),
                  Denotation.eval_coll(U, s, m, ctx, env, k, a), n)):
  match rest:
    case (+zb, body):
      lone_holds_unpack_ab(U, s, m, ctx, env, k, a, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone_holds_to_card_le_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a))) ->
    &n: Nat -> (FiniteOrder.LE(n, 1n) &
                Collection.HasCard(Denotation.CollCarrier(U, s, k),
                  Denotation.eval_coll(U, s, m, ctx, env, k, a), n)):
  match h:
    case (+za, rest):
      lone_holds_unpack_a(U, s, m, ctx, env, k, a, za, rest)

def transport_le_left(+m: Nat, +n: Nat, +bound: Nat,
    eq: {m == n : Nat}, le: FiniteOrder.LE(m, bound)) -> FiniteOrder.LE(n, bound):
  %eq : FiniteOrder.LE(_, bound)
  le

def lone_card_le_to_le_at(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    res: &c: Nat -> (FiniteOrder.LE(c, 1n) &
                     Collection.HasCard(Denotation.CollCarrier(U, s, k),
                       Denotation.eval_coll(U, s, m, ctx, env, k, a), c))) ->
    FiniteOrder.LE(n, 1n):
  match res:
    case (+c, (le_c, hc_c)):
      transport_le_left(c, n, 1n,
        Collection.finite_card_unique(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), c, n, hc_c, hc),
        le_c)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone_holds_to_le_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n),
    h: Denotation.Holds(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a))) ->
    FiniteOrder.LE(n, 1n):
  lone_card_le_to_le_at(U, s, m, ctx, env, k, a, n, hc,
    denotes_lone_holds_to_card_le_one(U, s, r, m, ctx, env, k, a, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_lone_holds_iff_le_one(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>, +n: Nat,
    hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
          Denotation.eval_coll(U, s, m, ctx, env, k, a), n)) ->
    Denotation.Iff(
      Denotation.Holds(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a)),
      FiniteOrder.LE(n, 1n)):
  match n:
    case 0n:
      (_ => Unit{},
       _ => denotes_lone(U, s, r, m, ctx, env, k, a, 0n, hc))
    case 1n+p:
      match p:
        case 0n:
          (_ => Unit{},
           _ => denotes_lone(U, s, r, m, ctx, env, k, a, 1n, hc))
        case 1n+q:
          (h => denotes_lone_holds_to_le_one(U, s, r, m, ctx, env, k, a, 1n+(1n+q), hc, h),
           bad => Index.absurd(
                    Denotation.Holds(U, s, r, m, ctx, env, Expr.lone_expr(s, ctx, k, a)),
                    bad))

# ============================================================================
# 6. `implies` syntactic sugar (`not (a and (not b))`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_implies(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ba: Bool, +bb: Bool,
    ha: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}),
    hb: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.implies_expr(s, ctx, a, b), Some{Arith.bimpl(ba, bb)}):
  (Arith.band(ba, Arith.bnot(bb)),
   (Denotation.denote_and_some(U, s, r, m, ctx, env,
      a, Expr.not_expr(s, ctx, b),
      ba, Arith.bnot(bb),
      ha,
      Denotation.denote_not_some(U, s, r, m, ctx, env, b, bb, hb)),
    Arith.bimpl_as_not_and(ba, bb)))

# [proof->req~clafer-constraint-semantic-laws~1]
def implies_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    ha: Denotation.DenotesBool(U, s, r, m, ctx, env, a, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), None{}):
  Denotation.denotes_not_none(U, s, r, m, ctx, env,
    Expr.and_expr(s, ctx, a, Expr.not_expr(s, ctx, b)),
    Denotation.denotes_and_none_left(U, s, r, m, ctx, env, a, Expr.not_expr(s, ctx, b), ha))

# [proof->req~clafer-constraint-semantic-laws~1]
def implies_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    hb: Denotation.DenotesBool(U, s, r, m, ctx, env, b, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), None{}):
  Denotation.denotes_not_none(U, s, r, m, ctx, env,
    Expr.and_expr(s, ctx, a, Expr.not_expr(s, ctx, b)),
    Denotation.denotes_and_none_right(U, s, r, m, ctx, env, a, Expr.not_expr(s, ctx, b),
      Denotation.denotes_not_none(U, s, r, m, ctx, env, b, hb)))

def implies_intro_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +ba: Bool, +bb: Bool,
    body: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}) &
          (Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb}) &
           {Arith.bimpl(ba, bb) == c : Bool})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), Some{c}):
  match body:
    case (ha, (hb, eq)):
      Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
        Expr.implies_expr(s, ctx, a, b),
        Some{Arith.bimpl(ba, bb)}, Some{c},
        Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, Arith.bimpl(ba, bb), c, eq),
        denotes_implies(U, s, r, m, ctx, env, a, b, ba, bb, ha, hb))

def implies_intro_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +ba: Bool,
    rest: &bb: Bool ->
            (Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}) &
             (Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb}) &
              {Arith.bimpl(ba, bb) == c : Bool}))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), Some{c}):
  match rest:
    case (+bb, body):
      implies_intro_ab(U, s, r, m, ctx, env, a, b, c, ba, bb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_implies_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    h: Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
         oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
         ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), out):
  match out:
    case None{}: h
    case Some{c}:
      match h:
        case (+ba, rest):
          implies_intro_a(U, s, r, m, ctx, env, a, b, c, ba, rest)

def implies_elim_finish(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +v_and: Bool, +ba: Bool, +v_nb: Bool, +bb: Bool,
    ha: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}),
    hb: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb}),
    eq_nb: {Arith.bnot(bb) == v_nb : Bool},
    eq_and: {Arith.band(ba, v_nb) == v_and : Bool},
    eq_not: {Arith.bnot(v_and) == c : Bool}) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), Some{c}):
  +eq_band: {Arith.band(ba, Arith.bnot(bb)) == v_and : Bool} =
    Equal.trans(Bool, Arith.band(ba, Arith.bnot(bb)), Arith.band(ba, v_nb), v_and,
      Equal.cong(Bool, Bool, x => Arith.band(ba, x), Arith.bnot(bb), v_nb, eq_nb),
      eq_and)
  +eq_c: {Arith.bimpl(ba, bb) == c : Bool} =
    Equal.trans(Bool, Arith.bimpl(ba, bb), Arith.bnot(Arith.band(ba, Arith.bnot(bb))), c,
      Equal.sym(Bool, Arith.bnot(Arith.band(ba, Arith.bnot(bb))), Arith.bimpl(ba, bb),
        Arith.bimpl_as_not_and(ba, bb)),
      Equal.trans(Bool, Arith.bnot(Arith.band(ba, Arith.bnot(bb))), Arith.bnot(v_and), c,
        Equal.cong(Bool, Bool, Arith.bnot, Arith.band(ba, Arith.bnot(bb)), v_and, eq_band),
        eq_not))
  (ba, (bb, (ha, (hb, eq_c))))

def implies_elim_nb(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +v_and: Bool, +ba: Bool, +v_nb: Bool,
    ha: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}),
    h_nb: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, b), Some{v_nb}),
    eq_and: {Arith.band(ba, v_nb) == v_and : Bool},
    eq_not: {Arith.bnot(v_and) == c : Bool}) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), Some{c}):
  match h_nb:
    case (+bb, (hb, eq_nb)):
      implies_elim_finish(U, s, r, m, ctx, env, a, b, c, v_and, ba, v_nb, bb, ha, hb, eq_nb, eq_and, eq_not)

def implies_elim_and_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +v_and: Bool, +ba: Bool, +v_nb: Bool,
    body: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}) &
          (Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, b), Some{v_nb}) &
           {Arith.band(ba, v_nb) == v_and : Bool}),
    eq_not: {Arith.bnot(v_and) == c : Bool}) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), Some{c}):
  match body:
    case (ha, (h_nb, eq_and)):
      implies_elim_nb(U, s, r, m, ctx, env, a, b, c, v_and, ba, v_nb, ha, h_nb, eq_and, eq_not)

def implies_elim_and_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +v_and: Bool, +ba: Bool,
    rest: &v_nb: Bool ->
            (Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}) &
             (Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.not_expr(s, ctx, b), Some{v_nb}) &
              {Arith.band(ba, v_nb) == v_and : Bool})),
    eq_not: {Arith.bnot(v_and) == c : Bool}) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), Some{c}):
  match rest:
    case (+v_nb, body):
      implies_elim_and_ab(U, s, r, m, ctx, env, a, b, c, v_and, ba, v_nb, body, eq_not)

def implies_elim_not(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +c: Bool, +v_and: Bool,
    pair: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.and_expr(s, ctx, a, Expr.not_expr(s, ctx, b)), Some{v_and}) &
          {Arith.bnot(v_and) == c : Bool}) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), Some{c}):
  match pair:
    case (h_and, eq_not):
      match h_and:
        case (+ba, rest):
          implies_elim_and_a(U, s, r, m, ctx, env, a, b, c, v_and, ba, rest, eq_not)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_implies_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), out)) ->
    Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
      oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), out):
  match out:
    case None{}: h
    case Some{c}:
      match h:
        case (+v_and, pair):
          implies_elim_not(U, s, r, m, ctx, env, a, b, c, v_and, pair)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_implies_iff(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>) ->
    Denotation.Iff(
      Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), out),
      Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
        oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
        ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), out)):
  (h => denotes_implies_elim(U, s, r, m, ctx, env, a, b, out, h),
   h => denotes_implies_intro(U, s, r, m, ctx, env, a, b, out, h))

# ============================================================================
# 7. `iff` syntactic sugar (`(a => b) and (b => a)`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_iff(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +ba: Bool, +bb: Bool,
    ha1: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}),
    ha2: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba}),
    hb1: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb}),
    hb2: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.iff_expr(s, ctx, a, b), Some{Arith.biff(ba, bb)}):
  (Arith.bimpl(ba, bb),
   (Arith.bimpl(bb, ba),
    (denotes_implies(U, s, r, m, ctx, env, a, b, ba, bb, ha1, hb1),
     (denotes_implies(U, s, r, m, ctx, env, b, a, bb, ba, hb2, ha2),
      Arith.biff_as_and_impl(ba, bb)))))

# [proof->req~clafer-constraint-semantic-laws~1]
def iff_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    ha: Denotation.DenotesBool(U, s, r, m, ctx, env, a, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.iff_expr(s, ctx, a, b), None{}):
  Denotation.denotes_and_none_left(U, s, r, m, ctx, env,
    Expr.implies_expr(s, ctx, a, b), Expr.implies_expr(s, ctx, b, a),
    implies_none_left(U, s, r, m, ctx, env, a, b, ha))

# [proof->req~clafer-constraint-semantic-laws~1]
def iff_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    hb: Denotation.DenotesBool(U, s, r, m, ctx, env, b, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.iff_expr(s, ctx, a, b), None{}):
  Denotation.denotes_and_none_left(U, s, r, m, ctx, env,
    Expr.implies_expr(s, ctx, a, b), Expr.implies_expr(s, ctx, b, a),
    implies_none_right(U, s, r, m, ctx, env, a, b, hb))

# ============================================================================
# 8. `ge` syntactic sugar (`not (a < b)`, equivalent to `b <= a`)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_ge(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +za: Z.Integer, +zb: Z.Integer,
    ha: Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}),
    hb: Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.ge_expr(s, ctx, a, b), Some{Order.compare(zb, za)}):
  (Arith.lt_bool(za, zb),
   (Denotation.denote_less_some(U, s, r, m, ctx, env, a, b, za, zb, ha, hb),
    Arith.not_lt_eq_le(za, zb)))

# [proof->req~clafer-constraint-semantic-laws~1]
def ge_none_left(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    ha: Denotation.DenotesInt(U, s, r, m, ctx, env, a, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), None{}):
  Denotation.denotes_not_none(U, s, r, m, ctx, env,
    Expr.less_expr(s, ctx, a, b),
    Denotation.denotes_less_none_left(U, s, r, m, ctx, env, a, b, ha))

# [proof->req~clafer-constraint-semantic-laws~1]
def ge_none_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    hb: Denotation.DenotesInt(U, s, r, m, ctx, env, b, None{})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), None{}):
  Denotation.denotes_not_none(U, s, r, m, ctx, env,
    Expr.less_expr(s, ctx, a, b),
    Denotation.denotes_less_none_right(U, s, r, m, ctx, env, a, b, hb))

def ge_intro_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +c: Bool, +za: Z.Integer, +zb: Z.Integer,
    body: Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}) &
          (Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb}) &
           {Order.compare(zb, za) == c : Bool})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), Some{c}):
  match body:
    case (ha, (hb, eq)):
      Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
        Expr.ge_expr(s, ctx, a, b),
        Some{Order.compare(zb, za)}, Some{c},
        Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, Order.compare(zb, za), c, eq),
        denotes_ge(U, s, r, m, ctx, env, a, b, za, zb, ha, hb))

def ge_intro_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +c: Bool, +za: Z.Integer,
    rest: &zb: Z.Integer ->
            (Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}) &
             (Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb}) &
              {Order.compare(zb, za) == c : Bool}))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), Some{c}):
  match rest:
    case (+zb, body):
      ge_intro_ab(U, s, r, m, ctx, env, a, b, c, za, zb, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_ge_intro(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Bool>,
    h: Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
         oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
         ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), out):
  match out:
    case None{}: h
    case Some{c}:
      match h:
        case (+za, rest):
          ge_intro_a(U, s, r, m, ctx, env, a, b, c, za, rest)

def ge_elim_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +c: Bool, +v_lt: Bool, +za: Z.Integer, +zb: Z.Integer,
    body: Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}) &
          (Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb}) &
           {Arith.lt_bool(za, zb) == v_lt : Bool}),
    eq_not: {Arith.bnot(v_lt) == c : Bool}) ->
    Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
      oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), Some{c}):
  match body:
    case (ha, (hb, eq_lt)):
      +eq_c: {Order.compare(zb, za) == c : Bool} =
        Equal.trans(Bool, Order.compare(zb, za), Arith.bnot(Arith.lt_bool(za, zb)), c,
          Equal.sym(Bool, Arith.bnot(Arith.lt_bool(za, zb)), Order.compare(zb, za),
            Arith.not_lt_eq_le(za, zb)),
          Equal.trans(Bool, Arith.bnot(Arith.lt_bool(za, zb)), Arith.bnot(v_lt), c,
            Equal.cong(Bool, Bool, Arith.bnot, Arith.lt_bool(za, zb), v_lt, eq_lt),
            eq_not))
      (za, (zb, (ha, (hb, eq_c))))

def ge_elim_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +c: Bool, +v_lt: Bool, +za: Z.Integer,
    rest: &zb: Z.Integer ->
            (Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}) &
             (Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb}) &
              {Arith.lt_bool(za, zb) == v_lt : Bool})),
    eq_not: {Arith.bnot(v_lt) == c : Bool}) ->
    Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
      oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), Some{c}):
  match rest:
    case (+zb, body):
      ge_elim_ab(U, s, r, m, ctx, env, a, b, c, v_lt, za, zb, body, eq_not)

def ge_elim_not(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +c: Bool, +v_lt: Bool,
    pair: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.less_expr(s, ctx, a, b), Some{v_lt}) &
          {Arith.bnot(v_lt) == c : Bool}) ->
    Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
      oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), Some{c}):
  match pair:
    case (h_lt, eq_not):
      match h_lt:
        case (+za, rest):
          ge_elim_a(U, s, r, m, ctx, env, a, b, c, v_lt, za, rest, eq_not)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_ge_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), out)) ->
    Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
      oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
      ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), out):
  match out:
    case None{}: h
    case Some{c}:
      match h:
        case (+v_lt, pair):
          ge_elim_not(U, s, r, m, ctx, env, a, b, c, v_lt, pair)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_ge_iff(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +out: Maybe<&2, Bool>) ->
    Denotation.Iff(
      Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), out),
      Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
        oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
        ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), out)):
  (h => denotes_ge_elim(U, s, r, m, ctx, env, a, b, out, h),
   h => denotes_ge_intro(U, s, r, m, ctx, env, a, b, out, h))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_ge_holds_of_leq(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>, +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>,
    +za: Z.Integer, +zb: Z.Integer,
    ha: Denotation.DenotesInt(U, s, r, m, ctx, env, a, Some{za}),
    hb: Denotation.DenotesInt(U, s, r, m, ctx, env, b, Some{zb}),
    le: Order.Leq(zb, za)) ->
    Denotation.Holds(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b)):
  Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
    Expr.ge_expr(s, ctx, a, b),
    Some{Order.compare(zb, za)}, Some{True{}},
    Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, Order.compare(zb, za), True{},
      Order.complete(zb, za, le)),
    denotes_ge(U, s, r, m, ctx, env, a, b, za, zb, ha, hb))

# ============================================================================
# 9. `iff_true` syntactic sugar (`a <=> true` / `a <=> b` when `b` holds)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_iff_holds_right(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    ha1: Denotation.DenotesBool(U, s, r, m, ctx, env, a, out),
    ha2: Denotation.DenotesBool(U, s, r, m, ctx, env, a, out),
    hb1: Denotation.Holds(U, s, r, m, ctx, env, b),
    hb2: Denotation.Holds(U, s, r, m, ctx, env, b)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.iff_expr(s, ctx, a, b), out):
  match out:
    case None{}:
      iff_none_left(U, s, r, m, ctx, env, a, b, ha1)
    case Some{ba}:
      Denotation.denotes_bool_transport(U, s, r, m, ctx, env,
        Expr.iff_expr(s, ctx, a, b),
        Some{Arith.biff(ba, True{})}, Some{ba},
        Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, Arith.biff(ba, True{}), ba,
          Arith.biff_true(ba)),
        denotes_iff(U, s, r, m, ctx, env, a, b, ba, True{}, ha1, ha2, hb1, hb2))

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_iff_true(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    ha1: Denotation.DenotesBool(U, s, r, m, ctx, env, a, out),
    ha2: Denotation.DenotesBool(U, s, r, m, ctx, env, a, out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.iff_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), out):
  denotes_iff_holds_right(U, s, r, m, ctx, env,
    a, Expr.boolean_expr(s, ctx, True{}), out, ha1, ha2,
    Denotation.denote_boolean_intro(U, s, r, m, ctx, env, True{}),
    Denotation.denote_boolean_intro(U, s, r, m, ctx, env, True{}))

def implies_true_right_eq_true_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v1: Bool, +ba1: Bool, +bt1: Bool,
    body: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba1}) &
          ({Some{True{}} == Some{bt1} : Maybe<&2, Bool>} &
           {Arith.bimpl(ba1, bt1) == v1 : Bool})) -> {v1 == True{} : Bool}:
  match body:
    case (ha1, (ht1, eq1)):
      +eq_t: {True{} == bt1 : Bool} = Denotation.maybe_some_inj(Bool, True{}, bt1, ht1)
      Equal.sym(Bool, True{}, v1,
        Equal.trans(Bool, True{}, Arith.bimpl(ba1, True{}), v1,
          Equal.sym(Bool, Arith.bimpl(ba1, True{}), True{}, bimpl_true_right(ba1)),
          Equal.trans(Bool, Arith.bimpl(ba1, True{}), Arith.bimpl(ba1, bt1), v1,
            Equal.cong(Bool, Bool, x => Arith.bimpl(ba1, x), True{}, bt1, eq_t),
            eq1)))

def implies_true_right_eq_true_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v1: Bool, +ba1: Bool,
    rest: &bt1: Bool ->
            (Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba1}) &
             ({Some{True{}} == Some{bt1} : Maybe<&2, Bool>} &
              {Arith.bimpl(ba1, bt1) == v1 : Bool}))) -> {v1 == True{} : Bool}:
  match rest:
    case (+bt1, body):
      implies_true_right_eq_true_ab(U, s, r, m, ctx, env, a, v1, ba1, bt1, body)

def implies_true_right_eq_true_lift(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v1: Bool,
    h1: Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
          oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
          ob => Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, True{}), ob),
          Some{v1})) ->
    {v1 == True{} : Bool}:
  match h1:
    case (+ba1, rest):
      implies_true_right_eq_true_a(U, s, r, m, ctx, env, a, v1, ba1, rest)

def implies_true_right_eq_true(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v1: Bool,
    h1: Denotation.DenotesBool(U, s, r, m, ctx, env,
          Expr.implies_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), Some{v1})) ->
    {v1 == True{} : Bool}:
  implies_true_right_eq_true_lift(U, s, r, m, ctx, env, a, v1,
    denotes_implies_elim(U, s, r, m, ctx, env, a, Expr.boolean_expr(s, ctx, True{}), Some{v1}, h1))

def implies_true_left_to_a_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v2: Bool, +bt2: Bool, +ba2: Bool,
    body: {Some{True{}} == Some{bt2} : Maybe<&2, Bool>} &
          (Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba2}) &
           {Arith.bimpl(bt2, ba2) == v2 : Bool})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{v2}):
  match body:
    case (ht2, (ha2, eq2)):
      +eq_t: {True{} == bt2 : Bool} = Denotation.maybe_some_inj(Bool, True{}, bt2, ht2)
      +eq_val: {ba2 == v2 : Bool} =
        Equal.trans(Bool, ba2, Arith.bimpl(True{}, ba2), v2,
          Equal.sym(Bool, Arith.bimpl(True{}, ba2), ba2, bimpl_true_left(ba2)),
          Equal.trans(Bool, Arith.bimpl(True{}, ba2), Arith.bimpl(bt2, ba2), v2,
            Equal.cong(Bool, Bool, x => Arith.bimpl(x, ba2), True{}, bt2, eq_t),
            eq2))
      Denotation.denotes_bool_transport(U, s, r, m, ctx, env, a,
        Some{ba2}, Some{v2},
        Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, ba2, v2, eq_val),
        ha2)

def implies_true_left_to_a_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v2: Bool, +bt2: Bool,
    rest: &ba2: Bool ->
            ({Some{True{}} == Some{bt2} : Maybe<&2, Bool>} &
             (Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba2}) &
              {Arith.bimpl(bt2, ba2) == v2 : Bool}))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{v2}):
  match rest:
    case (+ba2, body):
      implies_true_left_to_a_ab(U, s, r, m, ctx, env, a, v2, bt2, ba2, body)

def implies_true_left_to_a_lift(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v2: Bool,
    h2: Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
          oa => Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, True{}), oa),
          ob => Denotation.DenotesBool(U, s, r, m, ctx, env, a, ob),
          Some{v2})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{v2}):
  match h2:
    case (+bt2, rest):
      implies_true_left_to_a_a(U, s, r, m, ctx, env, a, v2, bt2, rest)

def implies_true_left_to_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +v2: Bool,
    h2: Denotation.DenotesBool(U, s, r, m, ctx, env,
          Expr.implies_expr(s, ctx, Expr.boolean_expr(s, ctx, True{}), a), Some{v2})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{v2}):
  implies_true_left_to_a_lift(U, s, r, m, ctx, env, a, v2,
    denotes_implies_elim(U, s, r, m, ctx, env, Expr.boolean_expr(s, ctx, True{}), a, Some{v2}, h2))

def iff_true_elim_some_ab(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +c: Bool, +v1: Bool, +v2: Bool,
    body: Denotation.DenotesBool(U, s, r, m, ctx, env,
            Expr.implies_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), Some{v1}) &
          (Denotation.DenotesBool(U, s, r, m, ctx, env,
             Expr.implies_expr(s, ctx, Expr.boolean_expr(s, ctx, True{}), a), Some{v2}) &
           {Arith.band(v1, v2) == c : Bool})) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{c}):
  match body:
    case (h1, (h2, eq_and)):
      +eq_v1: {v1 == True{} : Bool} = implies_true_right_eq_true(U, s, r, m, ctx, env, a, v1, h1)
      +eq_v2_c: {v2 == c : Bool} =
        Equal.trans(Bool, v2, Arith.band(True{}, v2), c,
          Equal.sym(Bool, Arith.band(True{}, v2), v2, band_true_left(v2)),
          Equal.trans(Bool, Arith.band(True{}, v2), Arith.band(v1, v2), c,
            Equal.cong(Bool, Bool, x => Arith.band(x, v2), True{}, v1,
              Equal.sym(Bool, v1, True{}, eq_v1)),
            eq_and))
      Denotation.denotes_bool_transport(U, s, r, m, ctx, env, a,
        Some{v2}, Some{c},
        Equal.cong(Bool, Maybe<&2, Bool>, v => Some{v}, v2, c, eq_v2_c),
        implies_true_left_to_a(U, s, r, m, ctx, env, a, v2, h2))

def iff_true_elim_some_a(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>, +c: Bool, +v1: Bool,
    rest: &v2: Bool ->
            (Denotation.DenotesBool(U, s, r, m, ctx, env,
               Expr.implies_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), Some{v1}) &
             (Denotation.DenotesBool(U, s, r, m, ctx, env,
                Expr.implies_expr(s, ctx, Expr.boolean_expr(s, ctx, True{}), a), Some{v2}) &
              {Arith.band(v1, v2) == c : Bool}))) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{c}):
  match rest:
    case (+v2, body):
      iff_true_elim_some_ab(U, s, r, m, ctx, env, a, c, v1, v2, body)

# [proof->req~clafer-constraint-semantic-laws~1]
def denotes_iff_true_elim(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>,
    +out: Maybe<&2, Bool>,
    h: Denotation.DenotesBool(U, s, r, m, ctx, env,
         Expr.iff_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), out)) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, out):
  match out:
    case None{}:
      match h:
        case Inl{h1}:
          match h1:
            case Inl{ha}: ha
            case Inr{bad}:
              Index.absurd(
                Denotation.DenotesBool(U, s, r, m, ctx, env, a, None{}),
                Denotation.maybe_some_none(Bool, True{}, bad))
        case Inr{h2}:
          match h2:
            case Inl{bad}:
              Index.absurd(
                Denotation.DenotesBool(U, s, r, m, ctx, env, a, None{}),
                Denotation.maybe_some_none(Bool, True{}, bad))
            case Inr{ha}: ha
    case Some{c}:
      match h:
        case (+v1, rest):
          iff_true_elim_some_a(U, s, r, m, ctx, env, a, c, v1, rest)
