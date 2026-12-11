import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past

# Finite history-register machines for mixed past and future temporal formulas
# over finite lassos (Clafer/Behavioral/FiniteMachine.lean, FiniteOrbit.lean,
# PastIntegrationExamples.lean; behavioral paper §5–§6 and issue #187).
#
# Pure Data-first representation (zero closures, zero Copies, zero Fn.Code):
# - Arithmetic state-space bound `mstate_bound(last, h) = clock_bound(last) * 2^h`
#   certified by an explicit base-2 bijection (`encode_mstate` / `decode_mstate`)
#   without enumerating product state spaces (Law 11).
# - Composable history-register AST (`MSpec<last>`) with cycle-detecting
#   reachable-orbit search (`scan_until_spec`) stopping at the first repeated
#   complete machine state (clock + history registers; Laws 12–14, 17).

# ---------------------------------------------------------------------------
# Vector split/append, Fin list helpers, and rewrite combinators (pure Data)
# ---------------------------------------------------------------------------

def vec_append(+m: Nat, -n: Nat, +xs: FinLib.Vec(Bool, m), +ys: FinLib.Vec(Bool, n)) ->
    FinLib.Vec(Bool, Nat.add(m, n)):
  match m:
    case 0n: ys
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{hd, vec_append(p, n, tl, ys)}

def vec_take(+m: Nat, -n: Nat, +xs: FinLib.Vec(Bool, Nat.add(m, n))) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}: FinLib.Cell{hd, vec_take(p, n, tl)}

def vec_drop(+m: Nat, -n: Nat, +xs: FinLib.Vec(Bool, Nat.add(m, n))) -> FinLib.Vec(Bool, n):
  match m:
    case 0n: xs
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}: vec_drop(p, n, tl)

def vec_take_append(+m: Nat, -n: Nat, +xs: FinLib.Vec(Bool, m), +ys: FinLib.Vec(Bool, n)) ->
    {vec_take(m, n, vec_append(m, n, xs, ys)) == xs : FinLib.Vec(Bool, m)}:
  match m:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          %vec_take_append(p, n, tl, ys) : {FinLib.Cell{hd, vec_take(p, n, vec_append(p, n, tl, ys))} == FinLib.Cell{hd, _} : FinLib.Vec(Bool, 1n+p)}
          {==}

def vec_drop_append(+m: Nat, -n: Nat, +xs: FinLib.Vec(Bool, m), +ys: FinLib.Vec(Bool, n)) ->
    {vec_drop(m, n, vec_append(m, n, xs, ys)) == ys : FinLib.Vec(Bool, n)}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{_, tl}: vec_drop_append(p, n, tl, ys)

def list_len(-A: Data, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, tl}: 1n+list_len(A, tl)

def mem_fin(+n: Nat, +x: FinLib.At(n), +xs: List<&2, FinLib.At(n)>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{hd, tl}: Bool.or(FinLib.fin_eq(n, x, hd), mem_fin(n, x, tl))

def nodup_fin(+n: Nat, +xs: List<&2, FinLib.At(n)>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{hd, tl}: Bool.and(Bool.not(mem_fin(n, hd, tl)), nodup_fin(n, tl))

def succ_le_self_empty(+n: Nat, h: NatLib.Le(1n+n, n)) -> Empty:
  match n:
    case 0n: Logic.false_eq_true_absurd(h, Empty)
    case 1n+p: succ_le_self_empty(p, h)

def rw_true(-a: Bool, -b: Bool, e: {a == b : Bool}, hb: {b == True{} : Bool}) -> {a == True{} : Bool}:
  Equal.trans(Bool, a, b, True{}, e, hb)

def rw_not_true(-a: Bool, -b: Bool, e: {a == b : Bool}, hb: {Bool.not(b) == True{} : Bool}) ->
    {Bool.not(a) == True{} : Bool}:
  %Equal.sym(Bool, a, b, e) : {Bool.not(_) == True{} : Bool}
  hb

def rw_not_of_false(-a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def rw_le_r(-a: Nat, -b: Nat, -c: Nat, e: {b == c : Nat}, h: NatLib.Le(a, b)) -> NatLib.Le(a, c):
  %e : NatLib.Le(a, _)
  h

def rw_or_false_l(-a: Bool, -b: Bool, ha: {a == False{} : Bool},
    hor: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  %ha : {Bool.or(_, b) == True{} : Bool}
  hor

# ---------------------------------------------------------------------------
# Clock, arithmetic bounds, and history-register machine state
# ---------------------------------------------------------------------------

# [impl->req~behavioral-past-verification~1]
type MClock<-last: Nat> is Data:
  MClock{+cur: FinLib.At(1n+last), +prev: Maybe<&2, FinLib.At(1n+last)>}

def mclock_cur(-last: Nat, clk: MClock<last>) -> FinLib.At(1n+last):
  match clk:
    case MClock{cur, _}: cur

def mclock_prev(-last: Nat, clk: MClock<last>) -> Maybe<&2, FinLib.At(1n+last)>:
  match clk:
    case MClock{_, prev}: prev

def mclock_init(-last: Nat) -> MClock<last>:
  MClock{FinLib.ZeroIndex{}, None{}}

def mclock_step(+last: Nat, +loop: FinLib.At(1n+last), +clk: MClock<last>) -> MClock<last>:
  match clk:
    case MClock{cur, _}: MClock{Lifetime.slot_step(last, loop, cur), Some{cur}}

def mrun_clock(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) -> MClock<last>:
  match t:
    case 0n: MClock{FinLib.ZeroIndex{}, None{}}
    case 1n+p: mclock_step(last, loop, mrun_clock(last, loop, p))

def mclock_step_cur(+last: Nat, +loop: FinLib.At(1n+last), +clk: MClock<last>) ->
    {mclock_cur(last, mclock_step(last, loop, clk)) ==
     Lifetime.slot_step(last, loop, mclock_cur(last, clk)) : FinLib.At(1n+last)}:
  match clk:
    case MClock{_, _}: {==}

def mrun_clock_cur(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) ->
    {mclock_cur(last, mrun_clock(last, loop, t)) == Lifetime.slot_at(last, loop, t) : FinLib.At(1n+last)}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_clock_cur(last, loop, p) : {mclock_cur(last, mclock_step(last, loop, mrun_clock(last, loop, p))) == Lifetime.slot_step(last, loop, _) : FinLib.At(1n+last)}
      mclock_step_cur(last, loop, mrun_clock(last, loop, p))

# [impl->req~behavioral-past-verification~1]
def clock_bound(+last: Nat) -> Nat:
  Nat.mul(1n+last, 2n+last)

# [impl->req~behavioral-past-verification~1]
def pow2(+h: Nat) -> Nat:
  match h:
    case 0n: 1n
    case 1n+k: Nat.add(pow2(k), pow2(k))

# [impl->req~behavioral-past-verification~1]
def mstate_bound(+last: Nat, +h: Nat) -> Nat:
  Nat.mul(clock_bound(last), pow2(h))

# [impl->req~behavioral-past-verification~1]
type MState<-last: Nat, -h: Nat> is Data:
  MState{+clk: MClock<last>, +regs: FinLib.Vec(Bool, h)}

def mstate_clk(-last: Nat, -h: Nat, st: MState<last, h>) -> MClock<last>:
  match st:
    case MState{clk, _}: clk

def mstate_regs(-last: Nat, -h: Nat, st: MState<last, h>) -> FinLib.Vec(Bool, h):
  match st:
    case MState{_, regs}: regs

def state_left(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, Nat.add(ha, hb)>) -> MState<last, ha>:
  match st:
    case MState{clk, regs}: MState{clk, vec_take(ha, hb, regs)}

def state_right(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, Nat.add(ha, hb)>) -> MState<last, hb>:
  match st:
    case MState{clk, regs}: MState{clk, vec_drop(ha, hb, regs)}

def state_left_clk(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, Nat.add(ha, hb)>) ->
    {mstate_clk(last, ha, state_left(last, ha, hb, st)) == mstate_clk(last, Nat.add(ha, hb), st) : MClock<last>}:
  match st:
    case MState{_, _}: {==}

def state_right_clk(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, Nat.add(ha, hb)>) ->
    {mstate_clk(last, hb, state_right(last, ha, hb, st)) == mstate_clk(last, Nat.add(ha, hb), st) : MClock<last>}:
  match st:
    case MState{_, _}: {==}

# ---------------------------------------------------------------------------
# Injective base-2 state encoder and decoder (Law 11: mstate_encode_inj)
# ---------------------------------------------------------------------------

def fin_inl(+m: Nat, -n: Nat, +i: FinLib.At(m)) -> FinLib.At(Nat.add(m, n)):
  match m:
    case 0n: Empty.absurd(FinLib.At(n), i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: FinLib.ZeroIndex{}
        case FinLib.NextIndex{j}: FinLib.NextIndex{fin_inl(p, n, j)}

def fin_inr(+m: Nat, -n: Nat, j: FinLib.At(n)) -> FinLib.At(Nat.add(m, n)):
  match m:
    case 0n: j
    case 1n+p: FinLib.NextIndex{fin_inr(p, n, j)}

def lift_fin_split(-p: Nat, -n: Nat, res: Logic.OrData(FinLib.At(p), FinLib.At(n))) ->
    Logic.OrData(FinLib.At(1n+p), FinLib.At(n)):
  match res:
    case Inl{a}: Inl{FinLib.NextIndex{a}}
    case Inr{b}: Inr{b}

def fin_split(+m: Nat, -n: Nat, +k: FinLib.At(Nat.add(m, n))) -> Logic.OrData(FinLib.At(m), FinLib.At(n)):
  match m:
    case 0n: Inr{k}
    case 1n+p:
      match k:
        case FinLib.ZeroIndex{}: Inl{FinLib.ZeroIndex{}}
        case FinLib.NextIndex{r}: lift_fin_split(p, n, fin_split(p, n, r))

def fin_split_inl(+m: Nat, -n: Nat, +i: FinLib.At(m)) ->
    {fin_split(m, n, fin_inl(m, n, i)) == Inl{i} : Logic.OrData(FinLib.At(m), FinLib.At(n))}:
  match m:
    case 0n: Empty.absurd({fin_split(0n, n, fin_inl(0n, n, i)) == Inl{i} : Logic.OrData(FinLib.At(0n), FinLib.At(n))}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          %fin_split_inl(p, n, j) : {lift_fin_split(p, n, fin_split(p, n, fin_inl(p, n, j))) == lift_fin_split(p, n, _) : Logic.OrData(FinLib.At(1n+p), FinLib.At(n))}
          {==}

def fin_split_inr(+m: Nat, -n: Nat, +j: FinLib.At(n)) ->
    {fin_split(m, n, fin_inr(m, n, j)) == Inr{j} : Logic.OrData(FinLib.At(m), FinLib.At(n))}:
  match m:
    case 0n: {==}
    case 1n+p:
      %fin_split_inr(p, n, j) : {lift_fin_split(p, n, fin_split(p, n, fin_inr(p, n, j))) == lift_fin_split(p, n, _) : Logic.OrData(FinLib.At(1n+p), FinLib.At(n))}
      {==}

def fin_pair_encode(+a: Nat, +b: Nat, +i: FinLib.At(a), +j: FinLib.At(b)) -> FinLib.At(Nat.mul(a, b)):
  match a:
    case 0n: Empty.absurd(FinLib.At(0n), i)
    case 1n+ap:
      match i:
        case FinLib.ZeroIndex{}: fin_inl(b, Nat.mul(ap, b), j)
        case FinLib.NextIndex{ip}: fin_inr(b, Nat.mul(ap, b), fin_pair_encode(ap, b, ip, j))

def lift_pair_dec(-ap: Nat, -b: Nat,
    res: Logic.OrData(FinLib.At(b), Logic.And(FinLib.At(ap), FinLib.At(b)))) ->
    Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(1n+ap), FinLib.At(b))):
  match res:
    case Inl{j}: Inr{(FinLib.ZeroIndex{}, j)}
    case Inr{p}:
      match p:
        case (ip, j): Inr{(FinLib.NextIndex{ip}, j)}

def lift_rem_next(-a: Nat, -b: Nat, -rp: Nat,
    res: Logic.OrData(FinLib.At(rp), Logic.And(FinLib.At(a), FinLib.At(b)))) ->
    Logic.OrData(FinLib.At(1n+rp), Logic.And(FinLib.At(a), FinLib.At(b))):
  match res:
    case Inl{j}: Inl{FinLib.NextIndex{j}}
    case Inr{p}: Inr{p}

def fin_pair_decode_add(+a: Nat, +b: Nat, +rem: Nat, +k: FinLib.At(Nat.add(rem, Nat.mul(a, b)))) ->
    Logic.OrData(FinLib.At(rem), Logic.And(FinLib.At(a), FinLib.At(b))):
  match a:
    case 0n:
      match rem:
        case 0n: Empty.absurd(Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(0n), FinLib.At(b))), k)
        case 1n+rp:
          match k:
            case FinLib.ZeroIndex{}: Inl{FinLib.ZeroIndex{}}
            case FinLib.NextIndex{kp}: lift_rem_next(0n, b, rp, fin_pair_decode_add(0n, b, rp, kp))
    case 1n+ap:
      match rem:
        case 0n: lift_pair_dec(ap, b, fin_pair_decode_add(ap, b, b, k))
        case 1n+rp:
          match k:
            case FinLib.ZeroIndex{}: Inl{FinLib.ZeroIndex{}}
            case FinLib.NextIndex{kp}: lift_rem_next(1n+ap, b, rp, fin_pair_decode_add(1n+ap, b, rp, kp))

def unwrap_zero_or(-A: Data, res: Logic.OrData(FinLib.At(0n), A)) -> A:
  match res:
    case Inl{e}: Empty.absurd(A, e)
    case Inr{x}: x

def fin_pair_decode(+a: Nat, +b: Nat, +k: FinLib.At(Nat.mul(a, b))) -> Logic.And(FinLib.At(a), FinLib.At(b)):
  unwrap_zero_or(Logic.And(FinLib.At(a), FinLib.At(b)), fin_pair_decode_add(a, b, 0n, k))

def fin_pair_decode_add_inl(+a: Nat, +b: Nat, +rem: Nat, +j: FinLib.At(rem)) ->
    {fin_pair_decode_add(a, b, rem, fin_inl(rem, Nat.mul(a, b), j)) ==
     Inl{j} : Logic.OrData(FinLib.At(rem), Logic.And(FinLib.At(a), FinLib.At(b)))}:
  match a:
    case 0n:
      match rem:
        case 0n: Empty.absurd({fin_pair_decode_add(0n, b, 0n, fin_inl(0n, 0n, j)) == Inl{j} : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(0n), FinLib.At(b)))}, j)
        case 1n+rp:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}:
              %fin_pair_decode_add_inl(0n, b, rp, jp) : {lift_rem_next(0n, b, rp, fin_pair_decode_add(0n, b, rp, fin_inl(rp, 0n, jp))) == lift_rem_next(0n, b, rp, _) : Logic.OrData(FinLib.At(1n+rp), Logic.And(FinLib.At(0n), FinLib.At(b)))}
              {==}
    case 1n+ap:
      match rem:
        case 0n: Empty.absurd({fin_pair_decode_add(1n+ap, b, 0n, fin_inl(0n, Nat.mul(1n+ap, b), j)) == Inl{j} : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(1n+ap), FinLib.At(b)))}, j)
        case 1n+rp:
          match j:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{jp}:
              %fin_pair_decode_add_inl(1n+ap, b, rp, jp) : {lift_rem_next(1n+ap, b, rp, fin_pair_decode_add(1n+ap, b, rp, fin_inl(rp, Nat.mul(1n+ap, b), jp))) == lift_rem_next(1n+ap, b, rp, _) : Logic.OrData(FinLib.At(1n+rp), Logic.And(FinLib.At(1n+ap), FinLib.At(b)))}
              {==}

def fin_pair_decode_add_inr(+a: Nat, +b: Nat, +rem: Nat, +k: FinLib.At(Nat.mul(a, b)),
    +p: Logic.And(FinLib.At(a), FinLib.At(b)),
    h0: {fin_pair_decode_add(a, b, 0n, k) == Inr{p} : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(a), FinLib.At(b)))}) ->
    {fin_pair_decode_add(a, b, rem, fin_inr(rem, Nat.mul(a, b), k)) ==
     Inr{p} : Logic.OrData(FinLib.At(rem), Logic.And(FinLib.At(a), FinLib.At(b)))}:
  match a:
    case 0n:
      match rem:
        case 0n: h0
        case 1n+rp:
          %fin_pair_decode_add_inr(0n, b, rp, k, p, h0) : {lift_rem_next(0n, b, rp, fin_pair_decode_add(0n, b, rp, fin_inr(rp, 0n, k))) == lift_rem_next(0n, b, rp, _) : Logic.OrData(FinLib.At(1n+rp), Logic.And(FinLib.At(0n), FinLib.At(b)))}
          {==}
    case 1n+ap:
      match rem:
        case 0n: h0
        case 1n+rp:
          %fin_pair_decode_add_inr(1n+ap, b, rp, k, p, h0) : {lift_rem_next(1n+ap, b, rp, fin_pair_decode_add(1n+ap, b, rp, fin_inr(rp, Nat.mul(1n+ap, b), k))) == lift_rem_next(1n+ap, b, rp, _) : Logic.OrData(FinLib.At(1n+rp), Logic.And(FinLib.At(1n+ap), FinLib.At(b)))}
          {==}

def fin_pair_decode_add_encode(+a: Nat, +b: Nat, +i: FinLib.At(a), +j: FinLib.At(b)) ->
    {fin_pair_decode_add(a, b, 0n, fin_pair_encode(a, b, i, j)) ==
     Inr{(i, j)} : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(a), FinLib.At(b)))}:
  match a:
    case 0n: Empty.absurd({fin_pair_decode_add(0n, b, 0n, fin_pair_encode(0n, b, i, j)) == Inr{(i, j)} : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(0n), FinLib.At(b)))}, i)
    case 1n+ap:
      match i:
        case FinLib.ZeroIndex{}:
          %fin_pair_decode_add_inl(ap, b, b, j) : {lift_pair_dec(ap, b, fin_pair_decode_add(ap, b, b, fin_inl(b, Nat.mul(ap, b), j))) == lift_pair_dec(ap, b, _) : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(1n+ap), FinLib.At(b)))}
          {==}
        case FinLib.NextIndex{ip}:
          %fin_pair_decode_add_inr(ap, b, b, fin_pair_encode(ap, b, ip, j), (ip, j), fin_pair_decode_add_encode(ap, b, ip, j)) : {lift_pair_dec(ap, b, fin_pair_decode_add(ap, b, b, fin_inr(b, Nat.mul(ap, b), fin_pair_encode(ap, b, ip, j)))) == lift_pair_dec(ap, b, _) : Logic.OrData(FinLib.At(0n), Logic.And(FinLib.At(1n+ap), FinLib.At(b)))}
          {==}

def fin_pair_roundtrip(+a: Nat, +b: Nat, +i: FinLib.At(a), +j: FinLib.At(b)) ->
    {fin_pair_decode(a, b, fin_pair_encode(a, b, i, j)) == (i, j) : Logic.And(FinLib.At(a), FinLib.At(b))}:
  %fin_pair_decode_add_encode(a, b, i, j) : {unwrap_zero_or(Logic.And(FinLib.At(a), FinLib.At(b)), fin_pair_decode_add(a, b, 0n, fin_pair_encode(a, b, i, j))) == unwrap_zero_or(Logic.And(FinLib.At(a), FinLib.At(b)), _) : Logic.And(FinLib.At(a), FinLib.At(b))}
  {==}

# [impl->req~behavioral-past-verification~1]
def encode_bits(+h: Nat, +regs: FinLib.Vec(Bool, h)) -> FinLib.At(pow2(h)):
  match h:
    case 0n:
      match regs:
        case FinLib.VNil{}: FinLib.ZeroIndex{}
    case 1n+k:
      match regs:
        case FinLib.Cell{hd, tl}:
          match hd:
            case False{}: fin_inl(pow2(k), pow2(k), encode_bits(k, tl))
            case True{}: fin_inr(pow2(k), pow2(k), encode_bits(k, tl))

def split_half_bit(-m: Nat, res: Logic.OrData(FinLib.At(m), FinLib.At(m))) -> Bool:
  match res:
    case Inl{_}: False{}
    case Inr{_}: True{}

def split_half_fin(-m: Nat, res: Logic.OrData(FinLib.At(m), FinLib.At(m))) -> FinLib.At(m):
  match res:
    case Inl{lo}: lo
    case Inr{hi}: hi

# [impl->req~behavioral-past-verification~1]
def decode_bits(+h: Nat, +n: FinLib.At(pow2(h))) -> FinLib.Vec(Bool, h):
  match h:
    case 0n: FinLib.VNil{}
    case 1n+k:
      +sp = fin_split(pow2(k), pow2(k), n)
      FinLib.Cell{split_half_bit(pow2(k), sp), decode_bits(k, split_half_fin(pow2(k), sp))}

def decode_bits_step(+k: Nat, +res: Logic.OrData(FinLib.At(pow2(k)), FinLib.At(pow2(k)))) ->
    FinLib.Vec(Bool, 1n+k):
  FinLib.Cell{split_half_bit(pow2(k), res), decode_bits(k, split_half_fin(pow2(k), res))}

# [proof->req~behavioral-past-verification~1]
def decode_encode_bits(+h: Nat, +regs: FinLib.Vec(Bool, h)) ->
    {decode_bits(h, encode_bits(h, regs)) == regs : FinLib.Vec(Bool, h)}:
  match h:
    case 0n:
      match regs:
        case FinLib.VNil{}: {==}
    case 1n+k:
      match regs:
        case FinLib.Cell{hd, tl}:
          match hd:
            case False{}:
              %decode_encode_bits(k, tl) : {decode_bits_step(k, fin_split(pow2(k), pow2(k), fin_inl(pow2(k), pow2(k), encode_bits(k, tl)))) == FinLib.Cell{False{}, _} : FinLib.Vec(Bool, 1n+k)}
              %fin_split_inl(pow2(k), pow2(k), encode_bits(k, tl)) : {decode_bits_step(k, fin_split(pow2(k), pow2(k), fin_inl(pow2(k), pow2(k), encode_bits(k, tl)))) == decode_bits_step(k, _) : FinLib.Vec(Bool, 1n+k)}
              {==}
            case True{}:
              %decode_encode_bits(k, tl) : {decode_bits_step(k, fin_split(pow2(k), pow2(k), fin_inr(pow2(k), pow2(k), encode_bits(k, tl)))) == FinLib.Cell{True{}, _} : FinLib.Vec(Bool, 1n+k)}
              %fin_split_inr(pow2(k), pow2(k), encode_bits(k, tl)) : {decode_bits_step(k, fin_split(pow2(k), pow2(k), fin_inr(pow2(k), pow2(k), encode_bits(k, tl)))) == decode_bits_step(k, _) : FinLib.Vec(Bool, 1n+k)}
              {==}

def encode_bits_inj(+h: Nat, +r1: FinLib.Vec(Bool, h), +r2: FinLib.Vec(Bool, h),
    heq: {encode_bits(h, r1) == encode_bits(h, r2) : FinLib.At(pow2(h))}) -> {r1 == r2 : FinLib.Vec(Bool, h)}:
  %decode_encode_bits(h, r1) : {_ == r2 : FinLib.Vec(Bool, h)}
  %decode_encode_bits(h, r2) : {decode_bits(h, encode_bits(h, r1)) == _ : FinLib.Vec(Bool, h)}
  %heq : {decode_bits(h, encode_bits(h, r1)) == decode_bits(h, _) : FinLib.Vec(Bool, h)}
  {==}

def encode_opt_slot(-last: Nat, +p: Maybe<&2, FinLib.At(1n+last)>) -> FinLib.At(2n+last):
  match p:
    case None{}: FinLib.ZeroIndex{}
    case Some{i}: FinLib.NextIndex{i}

def decode_opt_slot(-last: Nat, +k: FinLib.At(2n+last)) -> Maybe<&2, FinLib.At(1n+last)>:
  match k:
    case FinLib.ZeroIndex{}: None{}
    case FinLib.NextIndex{i}: Some{i}

def decode_encode_opt_slot(-last: Nat, +p: Maybe<&2, FinLib.At(1n+last)>) ->
    {decode_opt_slot(last, encode_opt_slot(last, p)) == p : Maybe<&2, FinLib.At(1n+last)>}:
  match p:
    case None{}: {==}
    case Some{_}: {==}

# [impl->req~behavioral-past-verification~1]
def encode_clock(+last: Nat, +clk: MClock<last>) -> FinLib.At(clock_bound(last)):
  match clk:
    case MClock{cur, prev}: fin_pair_encode(1n+last, 2n+last, cur, encode_opt_slot(last, prev))

def pair_to_clock(-last: Nat, p: Logic.And(FinLib.At(1n+last), FinLib.At(2n+last))) -> MClock<last>:
  match p:
    case (cur, op): MClock{cur, decode_opt_slot(last, op)}

# [impl->req~behavioral-past-verification~1]
def decode_clock(+last: Nat, +k: FinLib.At(clock_bound(last))) -> MClock<last>:
  pair_to_clock(last, fin_pair_decode(1n+last, 2n+last, k))

def decode_encode_clock(+last: Nat, +clk: MClock<last>) ->
    {decode_clock(last, encode_clock(last, clk)) == clk : MClock<last>}:
  match clk:
    case MClock{cur, prev}:
      %decode_encode_opt_slot(last, prev) : {pair_to_clock(last, fin_pair_decode(1n+last, 2n+last, fin_pair_encode(1n+last, 2n+last, cur, encode_opt_slot(last, prev)))) == MClock{cur, _} : MClock<last>}
      %fin_pair_roundtrip(1n+last, 2n+last, cur, encode_opt_slot(last, prev)) : {pair_to_clock(last, fin_pair_decode(1n+last, 2n+last, fin_pair_encode(1n+last, 2n+last, cur, encode_opt_slot(last, prev)))) == pair_to_clock(last, _) : MClock<last>}
      {==}

def encode_clock_inj(+last: Nat, +c1: MClock<last>, +c2: MClock<last>,
    heq: {encode_clock(last, c1) == encode_clock(last, c2) : FinLib.At(clock_bound(last))}) ->
    {c1 == c2 : MClock<last>}:
  %decode_encode_clock(last, c1) : {_ == c2 : MClock<last>}
  %decode_encode_clock(last, c2) : {decode_clock(last, encode_clock(last, c1)) == _ : MClock<last>}
  %heq : {decode_clock(last, encode_clock(last, c1)) == decode_clock(last, _) : MClock<last>}
  {==}

# [impl->req~behavioral-past-verification~1]
def encode_mstate(+last: Nat, +h: Nat, +st: MState<last, h>) -> FinLib.At(mstate_bound(last, h)):
  match st:
    case MState{clk, regs}:
      fin_pair_encode(clock_bound(last), pow2(h), encode_clock(last, clk), encode_bits(h, regs))

def pair_to_mstate(+last: Nat, +h: Nat,
    p: Logic.And(FinLib.At(clock_bound(last)), FinLib.At(pow2(h)))) -> MState<last, h>:
  match p:
    case (ck, rk): MState{decode_clock(last, ck), decode_bits(h, rk)}

# [impl->req~behavioral-past-verification~1]
def decode_mstate(+last: Nat, +h: Nat, +k: FinLib.At(mstate_bound(last, h))) -> MState<last, h>:
  pair_to_mstate(last, h, fin_pair_decode(clock_bound(last), pow2(h), k))

# [proof->req~behavioral-past-verification~1]
def decode_encode_mstate(+last: Nat, +h: Nat, +st: MState<last, h>) ->
    {decode_mstate(last, h, encode_mstate(last, h, st)) == st : MState<last, h>}:
  match st:
    case MState{clk, regs}:
      %decode_encode_clock(last, clk) : {pair_to_mstate(last, h, fin_pair_decode(clock_bound(last), pow2(h), fin_pair_encode(clock_bound(last), pow2(h), encode_clock(last, clk), encode_bits(h, regs)))) == MState{_, regs} : MState<last, h>}
      %decode_encode_bits(h, regs) : {pair_to_mstate(last, h, fin_pair_decode(clock_bound(last), pow2(h), fin_pair_encode(clock_bound(last), pow2(h), encode_clock(last, clk), encode_bits(h, regs)))) == MState{decode_clock(last, encode_clock(last, clk)), _} : MState<last, h>}
      %fin_pair_roundtrip(clock_bound(last), pow2(h), encode_clock(last, clk), encode_bits(h, regs)) : {pair_to_mstate(last, h, fin_pair_decode(clock_bound(last), pow2(h), fin_pair_encode(clock_bound(last), pow2(h), encode_clock(last, clk), encode_bits(h, regs)))) == pair_to_mstate(last, h, _) : MState<last, h>}
      {==}

# Law 11: arithmetic state-space bound certificate (injective state encoding).
# [proof->req~behavioral-past-verification~1]
def mstate_encode_inj(+last: Nat, +h: Nat, +s1: MState<last, h>, +s2: MState<last, h>,
    heq: {encode_mstate(last, h, s1) == encode_mstate(last, h, s2) : FinLib.At(mstate_bound(last, h))}) ->
    {s1 == s2 : MState<last, h>}:
  %decode_encode_mstate(last, h, s1) : {_ == s2 : MState<last, h>}
  %decode_encode_mstate(last, h, s2) : {decode_mstate(last, h, encode_mstate(last, h, s1)) == _ : MState<last, h>}
  %heq : {decode_mstate(last, h, encode_mstate(last, h, s1)) == decode_mstate(last, h, _) : MState<last, h>}
  {==}

# ---------------------------------------------------------------------------
# Finite pigeonhole bound for duplicate-free Fin lists
# ---------------------------------------------------------------------------

def strip_zero(+bp: Nat, +xs: List<&2, FinLib.At(1n+bp)>) -> List<&2, FinLib.At(bp)>:
  match xs:
    case Nil{}: Nil{}
    case Con{hd, tl}:
      match hd:
        case FinLib.ZeroIndex{}: strip_zero(bp, tl)
        case FinLib.NextIndex{j}: Con{j, strip_zero(bp, tl)}

def mem_strip_zero(+bp: Nat, +j: FinLib.At(bp), +xs: List<&2, FinLib.At(1n+bp)>) ->
    {mem_fin(bp, j, strip_zero(bp, xs)) == mem_fin(1n+bp, FinLib.NextIndex{j}, xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{hd, tl}:
      match hd:
        case FinLib.ZeroIndex{}: mem_strip_zero(bp, j, tl)
        case FinLib.NextIndex{h}:
          %mem_strip_zero(bp, j, tl) : {Bool.or(FinLib.fin_eq(bp, j, h), mem_fin(bp, j, strip_zero(bp, tl))) == Bool.or(FinLib.fin_eq(bp, j, h), _) : Bool}
          {==}

def nodup_strip_zero(+bp: Nat, +xs: List<&2, FinLib.At(1n+bp)>,
    +hnd: {nodup_fin(1n+bp, xs) == True{} : Bool}) ->
    {nodup_fin(bp, strip_zero(bp, xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{hd, tl}:
      match hd:
        case FinLib.ZeroIndex{}:
          nodup_strip_zero(bp, tl,
            Logic.and_right(Bool.not(mem_fin(1n+bp, FinLib.ZeroIndex{}, tl)), nodup_fin(1n+bp, tl), hnd))
        case FinLib.NextIndex{j}:
          hnot = Logic.and_left(Bool.not(mem_fin(1n+bp, FinLib.NextIndex{j}, tl)), nodup_fin(1n+bp, tl), hnd)
          hrest = Logic.and_right(Bool.not(mem_fin(1n+bp, FinLib.NextIndex{j}, tl)), nodup_fin(1n+bp, tl), hnd)
          Logic.and_join(Bool.not(mem_fin(bp, j, strip_zero(bp, tl))), nodup_fin(bp, strip_zero(bp, tl)),
            rw_not_true(mem_fin(bp, j, strip_zero(bp, tl)), mem_fin(1n+bp, FinLib.NextIndex{j}, tl),
              mem_strip_zero(bp, j, tl), hnot),
            nodup_strip_zero(bp, tl, hrest))

def no_zero_strip_len(+bp: Nat, +xs: List<&2, FinLib.At(1n+bp)>,
    +hnz: {mem_fin(1n+bp, FinLib.ZeroIndex{}, xs) == False{} : Bool}) ->
    {list_len(FinLib.At(1n+bp), xs) == list_len(FinLib.At(bp), strip_zero(bp, xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{hd, tl}:
      match hd:
        case FinLib.ZeroIndex{}:
          Logic.bool_absurd(hnz, {1n+list_len(FinLib.At(1n+bp), tl) == list_len(FinLib.At(bp), strip_zero(bp, tl)) : Nat})
        case FinLib.NextIndex{_}:
          %no_zero_strip_len(bp, tl, hnz) : {1n+list_len(FinLib.At(1n+bp), tl) == 1n+_ : Nat}
          {==}

def nodup_strip_len_le(+bp: Nat, +xs: List<&2, FinLib.At(1n+bp)>,
    +hnd: {nodup_fin(1n+bp, xs) == True{} : Bool}) ->
    NatLib.Le(list_len(FinLib.At(1n+bp), xs), 1n+list_len(FinLib.At(bp), strip_zero(bp, xs))):
  match xs:
    case Nil{}: {==}
    case Con{hd, tl}:
      match hd:
        case FinLib.ZeroIndex{}:
          hnz = Logic.not_true_to_false(mem_fin(1n+bp, FinLib.ZeroIndex{}, tl),
            Logic.and_left(Bool.not(mem_fin(1n+bp, FinLib.ZeroIndex{}, tl)), nodup_fin(1n+bp, tl), hnd))
          %no_zero_strip_len(bp, tl, hnz) : NatLib.Le(list_len(FinLib.At(1n+bp), tl), _)
          NatLib.le_refl(list_len(FinLib.At(1n+bp), tl))
        case FinLib.NextIndex{j}:
          nodup_strip_len_le(bp, tl,
            Logic.and_right(Bool.not(mem_fin(1n+bp, FinLib.NextIndex{j}, tl)), nodup_fin(1n+bp, tl), hnd))

# [proof->req~behavioral-past-verification~1]
def nodup_len_le(+bound: Nat, +xs: List<&2, FinLib.At(bound)>,
    +hnd: {nodup_fin(bound, xs) == True{} : Bool}) ->
    NatLib.Le(list_len(FinLib.At(bound), xs), bound):
  match bound:
    case 0n:
      match xs:
        case Nil{}: {==}
        case Con{hd, tl}: Empty.absurd(NatLib.Le(1n+list_len(FinLib.At(0n), tl), 0n), hd)
    case 1n+bp:
      NatLib.le_trans(list_len(FinLib.At(1n+bp), xs),
        1n+list_len(FinLib.At(bp), strip_zero(bp, xs)), 1n+bp,
        nodup_strip_len_le(bp, xs, hnd),
        nodup_len_le(bp, strip_zero(bp, xs), nodup_strip_zero(bp, xs, hnd)))

# ---------------------------------------------------------------------------
# Composable history-register machine AST and 3-phase Data evaluator
# ---------------------------------------------------------------------------

# [impl->req~behavioral-past-verification~1]
# [impl->req~behavioral-finite-checker~1]
type MSpec<-last: Nat> is Data:
  MSig{+s: Lifetime.Sig(last)}
  MConst{+b: Bool}
  MNot{+m: MSpec<last>}
  MAnd{+a: MSpec<last>, +b: MSpec<last>}
  MOr{+a: MSpec<last>, +b: MSpec<last>}
  MNext{+m: MSpec<last>}
  MPrev{+m: MSpec<last>}
  MSince{+a: MSpec<last>, +b: MSpec<last>}
  MUntil{+a: MSpec<last>, +b: MSpec<last>}
  MEventually{+m: MSpec<last>}
  MAlways{+m: MSpec<last>}

# [impl->req~behavioral-past-verification~1]
def mslots(-last: Nat, +m: MSpec<last>) -> Nat:
  match m:
    case MSig{_}: 0n
    case MConst{_}: 0n
    case MNot{m1}: mslots(last, m1)
    case MAnd{a, b}: Nat.add(mslots(last, a), mslots(last, b))
    case MOr{a, b}: Nat.add(mslots(last, a), mslots(last, b))
    case MNext{m1}: mslots(last, m1)
    case MPrev{m1}: 1n+mslots(last, m1)
    case MSince{a, b}: 1n+Nat.add(mslots(last, a), mslots(last, b))
    case MUntil{a, b}: Nat.add(mslots(last, a), mslots(last, b))
    case MEventually{m1}: mslots(last, m1)
    case MAlways{m1}: mslots(last, m1)

def minit_regs(-last: Nat, +m: MSpec<last>) -> FinLib.Vec(Bool, mslots(last, m)):
  match m:
    case MSig{_}: FinLib.VNil{}
    case MConst{_}: FinLib.VNil{}
    case MNot{m1}: minit_regs(last, m1)
    case MAnd{a, b}: vec_append(mslots(last, a), mslots(last, b), minit_regs(last, a), minit_regs(last, b))
    case MOr{a, b}: vec_append(mslots(last, a), mslots(last, b), minit_regs(last, a), minit_regs(last, b))
    case MNext{m1}: minit_regs(last, m1)
    case MPrev{m1}: FinLib.Cell{False{}, minit_regs(last, m1)}
    case MSince{a, b}:
      FinLib.Cell{False{}, vec_append(mslots(last, a), mslots(last, b), minit_regs(last, a), minit_regs(last, b))}
    case MUntil{a, b}: vec_append(mslots(last, a), mslots(last, b), minit_regs(last, a), minit_regs(last, b))
    case MEventually{m1}: minit_regs(last, m1)
    case MAlways{m1}: minit_regs(last, m1)

# [impl->req~behavioral-past-verification~1]
def minit(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>) -> MState<last, mslots(last, m)>:
  MState{mclock_init(last), minit_regs(last, m)}

type EvalStep<-h: Nat> is Data:
  EvalStep{+next_regs: FinLib.Vec(Bool, h), +out: Bool}

def eval_next_regs(-h: Nat, e: EvalStep<h>) -> FinLib.Vec(Bool, h):
  match e:
    case EvalStep{nr, _}: nr

def eval_out(-h: Nat, e: EvalStep<h>) -> Bool:
  match e:
    case EvalStep{_, v}: v

# Unified 3-phase lexicographically terminating evaluator over (m, phase, fuel, stage):
#   phase = 2n : Out  (compute current Boolean output; calls phase 0n Scan for future ops)
#   phase = 1n : Step (compute next history registers; skips Scan for future ops)
#   phase = 0n : Scan (short-circuiting cycle-detecting reachable-orbit search on MState)
# [impl->req~behavioral-past-verification~1]
# [impl->req~behavioral-finite-checker~1]
def meval(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +phase: Nat, +fuel: Nat, +stage: Nat, +f1: Bool, +f2: Bool,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, m)))>,
    +st: MState<last, mslots(last, m)>) -> EvalStep<mslots(last, m)>:
  match m:
    case MSig{s}:
      match phase:
        case 2n: EvalStep{mstate_regs(last, 0n, st), FinLib.get(Bool, 1n+last, s, mclock_cur(last, mstate_clk(last, 0n, st)))}
        case _: EvalStep{FinLib.VNil{}, False{}}
    case MConst{b}:
      match phase:
        case 2n: EvalStep{FinLib.VNil{}, b}
        case _: EvalStep{FinLib.VNil{}, False{}}
    case MNot{m1}:
      match phase:
        case 2n:
          v1 = eval_out(mslots(last, m1), meval(last, loop, m1, 2n, 0n, 0n, False{}, False{}, Nil{}, st))
          EvalStep{mstate_regs(last, mslots(last, m1), st), Bool.not(v1)}
        case 1n: meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st)
        case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
    case MAnd{a, b}:
      match phase:
        case 2n:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          va = eval_out(ha, meval(last, loop, a, 2n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
          vb = eval_out(hb, meval(last, loop, b, 2n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
          EvalStep{mstate_regs(last, Nat.add(ha, hb), st), Bool.and(va, vb)}
        case 1n:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
          nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
          EvalStep{vec_append(ha, hb, na, nb), False{}}
        case _: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
    case MOr{a, b}:
      match phase:
        case 2n:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          va = eval_out(ha, meval(last, loop, a, 2n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
          vb = eval_out(hb, meval(last, loop, b, 2n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
          EvalStep{mstate_regs(last, Nat.add(ha, hb), st), Bool.or(va, vb)}
        case 1n:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
          nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
          EvalStep{vec_append(ha, hb, na, nb), False{}}
        case _: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
    case MNext{m1}:
      match phase:
        case 2n:
          +hm = mslots(last, m1)
          nm = eval_next_regs(hm, meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st))
          vn = eval_out(hm, meval(last, loop, m1, 2n, 0n, 0n, False{}, False{}, Nil{},
            MState{mclock_step(last, loop, mstate_clk(last, hm, st)), nm}))
          EvalStep{mstate_regs(last, hm, st), vn}
        case 1n: meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st)
        case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
    case MPrev{m1}:
      match phase:
        case 2n:
          match st:
            case MState{_, regs}:
              match regs:
                case FinLib.Cell{prev_bit, _}: EvalStep{regs, prev_bit}
        case 1n:
          match st:
            case MState{clk, regs}:
              match regs:
                case FinLib.Cell{_, rm}:
                  +hm = mslots(last, m1)
                  vm = eval_out(hm, meval(last, loop, m1, 2n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, rm}))
                  nm = eval_next_regs(hm, meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, rm}))
                  EvalStep{FinLib.Cell{vm, nm}, False{}}
        case _: EvalStep{mstate_regs(last, 1n+mslots(last, m1), st), False{}}
    case MSince{a, b}:
      match phase:
        case 2n:
          match st:
            case MState{clk, regs}:
              match regs:
                case FinLib.Cell{prev_s, rab}:
                  +ha = mslots(last, a)
                  +hb = mslots(last, b)
                  va = eval_out(ha, meval(last, loop, a, 2n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_take(ha, hb, rab)}))
                  vb = eval_out(hb, meval(last, loop, b, 2n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_drop(ha, hb, rab)}))
                  EvalStep{regs, Bool.or(vb, Bool.and(va, prev_s))}
        case 1n:
          match st:
            case MState{clk, regs}:
              match regs:
                case FinLib.Cell{prev_s, rab}:
                  +ha = mslots(last, a)
                  +hb = mslots(last, b)
                  va = eval_out(ha, meval(last, loop, a, 2n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_take(ha, hb, rab)}))
                  vb = eval_out(hb, meval(last, loop, b, 2n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_drop(ha, hb, rab)}))
                  na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_take(ha, hb, rab)}))
                  nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_drop(ha, hb, rab)}))
                  EvalStep{FinLib.Cell{Bool.or(vb, Bool.and(va, prev_s)), vec_append(ha, hb, na, nb)}, False{}}
        case _: EvalStep{mstate_regs(last, 1n+Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
    case MUntil{a, b}:
      match phase:
        case 2n:
          +h = Nat.add(mslots(last, a), mslots(last, b))
          meval(last, loop, MUntil{a, b}, 0n, mstate_bound(last, h), 2n, False{}, False{}, Nil{}, st)
        case 1n:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
          nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
          EvalStep{vec_append(ha, hb, na, nb), False{}}
        case 0n:
          match fuel:
            case 0n: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
            case 1n+fp:
              match stage:
                case 2n:
                  +h = Nat.add(mslots(last, a), mslots(last, b))
                  meval(last, loop, MUntil{a, b}, 0n, 1n+fp, 1n,
                    mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen), False{}, seen, st)
                case 1n:
                  match f1:
                    case True{}: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
                    case False{}:
                      +ha = mslots(last, a)
                      +hb = mslots(last, b)
                      va = eval_out(ha, meval(last, loop, a, 2n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
                      vb = eval_out(hb, meval(last, loop, b, 2n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
                      meval(last, loop, MUntil{a, b}, 0n, 1n+fp, 0n, vb, va, seen, st)
                case 0n:
                  match f1 f2:
                    case True{} _: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), True{}}
                    case False{} False{}: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
                    case False{} True{}:
                      +ha = mslots(last, a)
                      +hb = mslots(last, b)
                      code = encode_mstate(last, Nat.add(ha, hb), st)
                      na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
                      nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
                      meval(last, loop, MUntil{a, b}, 0n, fp, 2n, False{}, False{}, Con{code, seen},
                        MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_append(ha, hb, na, nb)})
                case _: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
        case _: EvalStep{mstate_regs(last, Nat.add(mslots(last, a), mslots(last, b)), st), False{}}
    case MEventually{m1}:
      match phase:
        case 2n: meval(last, loop, MEventually{m1}, 0n, mstate_bound(last, mslots(last, m1)), 2n, False{}, False{}, Nil{}, st)
        case 1n: meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st)
        case 0n:
          match fuel:
            case 0n: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
            case 1n+fp:
              match stage:
                case 2n:
                  +h = mslots(last, m1)
                  meval(last, loop, MEventually{m1}, 0n, 1n+fp, 1n,
                    mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen), False{}, seen, st)
                case 1n:
                  match f1:
                    case True{}: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
                    case False{}:
                      vm = eval_out(mslots(last, m1), meval(last, loop, m1, 2n, 0n, 0n, False{}, False{}, Nil{}, st))
                      meval(last, loop, MEventually{m1}, 0n, 1n+fp, 0n, vm, True{}, seen, st)
                case 0n:
                  match f1:
                    case True{}: EvalStep{mstate_regs(last, mslots(last, m1), st), True{}}
                    case False{}:
                      +hm = mslots(last, m1)
                      code = encode_mstate(last, hm, st)
                      nm = eval_next_regs(hm, meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st))
                      meval(last, loop, MEventually{m1}, 0n, fp, 2n, False{}, False{}, Con{code, seen},
                        MState{mclock_step(last, loop, mstate_clk(last, hm, st)), nm})
                case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
        case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
    case MAlways{m1}:
      match phase:
        case 2n:
          +h = mslots(last, m1)
          bad = eval_out(h, meval(last, loop, MAlways{m1}, 0n, mstate_bound(last, h), 2n, False{}, False{}, Nil{}, st))
          EvalStep{mstate_regs(last, h, st), Bool.not(bad)}
        case 1n: meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st)
        case 0n:
          match fuel:
            case 0n: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
            case 1n+fp:
              match stage:
                case 2n:
                  +h = mslots(last, m1)
                  meval(last, loop, MAlways{m1}, 0n, 1n+fp, 1n,
                    mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen), False{}, seen, st)
                case 1n:
                  match f1:
                    case True{}: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
                    case False{}:
                      vm = eval_out(mslots(last, m1), meval(last, loop, m1, 2n, 0n, 0n, False{}, False{}, Nil{}, st))
                      meval(last, loop, MAlways{m1}, 0n, 1n+fp, 0n, Bool.not(vm), True{}, seen, st)
                case 0n:
                  match f1:
                    case True{}: EvalStep{mstate_regs(last, mslots(last, m1), st), True{}}
                    case False{}:
                      +hm = mslots(last, m1)
                      code = encode_mstate(last, hm, st)
                      nm = eval_next_regs(hm, meval(last, loop, m1, 1n, 0n, 0n, False{}, False{}, Nil{}, st))
                      meval(last, loop, MAlways{m1}, 0n, fp, 2n, False{}, False{}, Con{code, seen},
                        MState{mclock_step(last, loop, mstate_clk(last, hm, st)), nm})
                case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}
        case _: EvalStep{mstate_regs(last, mslots(last, m1), st), False{}}

# [impl->req~behavioral-past-verification~1]
def mstep(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +st: MState<last, mslots(last, m)>) -> MState<last, mslots(last, m)>:
  MState{
    mclock_step(last, loop, mstate_clk(last, mslots(last, m), st)),
    eval_next_regs(mslots(last, m), meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, st))}

# [impl->req~behavioral-past-verification~1]
def mout(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +st: MState<last, mslots(last, m)>) -> Bool:
  eval_out(mslots(last, m), meval(last, loop, m, 2n, 0n, 0n, False{}, False{}, Nil{}, st))

def mrun_state(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    MState<last, mslots(last, m)>:
  match t:
    case 0n: minit(last, loop, m)
    case 1n+p: mstep(last, loop, m, mrun_state(last, loop, m, p))

# [impl->req~behavioral-past-verification~1]
# [impl->req~behavioral-finite-checker~1]
def mrun(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) -> Bool:
  mout(last, loop, m, mrun_state(last, loop, m, t))

def mstep_iter(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +k: Nat,
    +st: MState<last, mslots(last, m)>) -> MState<last, mslots(last, m)>:
  match k:
    case 0n: st
    case 1n+kp: mstep_iter(last, loop, m, kp, mstep(last, loop, m, st))

def scan_until_spec(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +fuel: Nat, +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +st: MState<last, mslots(last, MUntil{a, b})>) -> Bool:
  eval_out(mslots(last, MUntil{a, b}),
    meval(last, loop, MUntil{a, b}, 0n, fuel, 2n, False{}, False{}, seen, st))

# ---------------------------------------------------------------------------
# Basic clock, iteration, and combinator evaluation laws
# ---------------------------------------------------------------------------

def mrun_state_clk(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mstate_clk(last, mslots(last, m), mrun_state(last, loop, m, t)) == mrun_clock(last, loop, t) : MClock<last>}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_state_clk(last, loop, m, p) : {mclock_step(last, loop, mstate_clk(last, mslots(last, m), mrun_state(last, loop, m, p))) == mclock_step(last, loop, _) : MClock<last>}
      {==}

def mstep_iter_succ_r(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +k: Nat,
    +st: MState<last, mslots(last, m)>) ->
    {mstep_iter(last, loop, m, 1n+k, st) ==
     mstep(last, loop, m, mstep_iter(last, loop, m, k, st)) : MState<last, mslots(last, m)>}:
  match k:
    case 0n: {==}
    case 1n+kp: mstep_iter_succ_r(last, loop, m, kp, mstep(last, loop, m, st))

def mrun_state_add(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat, +k: Nat) ->
    {mrun_state(last, loop, m, Nat.add(t, k)) ==
     mstep_iter(last, loop, m, k, mrun_state(last, loop, m, t)) : MState<last, mslots(last, m)>}:
  match k:
    case 0n:
      %NatLib.add_zero_r(t) : {mrun_state(last, loop, m, Nat.add(t, 0n)) == mrun_state(last, loop, m, _) : MState<last, mslots(last, m)>}
      {==}
    case 1n+kp:
      %Equal.sym(Nat, Nat.add(t, 1n+kp), 1n+Nat.add(t, kp), NatLib.add_succ_r(t, kp)) : {mrun_state(last, loop, m, _) == mstep_iter(last, loop, m, 1n+kp, mrun_state(last, loop, m, t)) : MState<last, mslots(last, m)>}
      %Equal.sym(MState<last, mslots(last, m)>, mstep_iter(last, loop, m, 1n+kp, mrun_state(last, loop, m, t)), mstep(last, loop, m, mstep_iter(last, loop, m, kp, mrun_state(last, loop, m, t))), mstep_iter_succ_r(last, loop, m, kp, mrun_state(last, loop, m, t))) : {mstep(last, loop, m, mrun_state(last, loop, m, Nat.add(t, kp))) == _ : MState<last, mslots(last, m)>}
      %mrun_state_add(last, loop, m, t, kp) : {mstep(last, loop, m, mrun_state(last, loop, m, Nat.add(t, kp))) == mstep(last, loop, m, _) : MState<last, mslots(last, m)>}
      {==}

def mrun_sig(+last: Nat, +loop: FinLib.At(1n+last), +s: Lifetime.Sig(last), +t: Nat) ->
    {mrun(last, loop, MSig{s}, t) == Lifetime.sig_at(last, loop, s, t) : Bool}:
  %mrun_clock_cur(last, loop, t) : {FinLib.get(Bool, 1n+last, s, mclock_cur(last, mstate_clk(last, 0n, mrun_state(last, loop, MSig{s}, t)))) == FinLib.get(Bool, 1n+last, s, _) : Bool}
  %mrun_state_clk(last, loop, MSig{s}, t) : {FinLib.get(Bool, 1n+last, s, mclock_cur(last, mstate_clk(last, 0n, mrun_state(last, loop, MSig{s}, t)))) == FinLib.get(Bool, 1n+last, s, mclock_cur(last, _)) : Bool}
  {==}

def mrun_const(+last: Nat, +loop: FinLib.At(1n+last), +b: Bool, +t: Nat) ->
    {mrun(last, loop, MConst{b}, t) == b : Bool}:
  {==}

def mrun_state_not(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun_state(last, loop, MNot{m}, t) == mrun_state(last, loop, m, t) : MState<last, mslots(last, m)>}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_state_not(last, loop, m, p) : {mstep(last, loop, m, mrun_state(last, loop, MNot{m}, p)) == mstep(last, loop, m, _) : MState<last, mslots(last, m)>}
      {==}

def mrun_not(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MNot{m}, t) == Bool.not(mrun(last, loop, m, t)) : Bool}:
  %mrun_state_not(last, loop, m, t) : {Bool.not(mout(last, loop, m, mrun_state(last, loop, MNot{m}, t))) == Bool.not(mout(last, loop, m, _)) : Bool}
  {==}

def mrun_state_next(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun_state(last, loop, MNext{m}, t) == mrun_state(last, loop, m, t) : MState<last, mslots(last, m)>}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_state_next(last, loop, m, p) : {mstep(last, loop, m, mrun_state(last, loop, MNext{m}, p)) == mstep(last, loop, m, _) : MState<last, mslots(last, m)>}
      {==}

def mrun_next(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MNext{m}, t) == mrun(last, loop, m, 1n+t) : Bool}:
  %mrun_state_next(last, loop, m, t) : {mout(last, loop, m, mstep(last, loop, m, mrun_state(last, loop, MNext{m}, t))) == mout(last, loop, m, mstep(last, loop, m, _)) : Bool}
  {==}

def mrun_state_and_left(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_left(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MAnd{a, b}, t)) ==
     mrun_state(last, loop, a, t) : MState<last, mslots(last, a)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_take_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_take(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, ha>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MAnd{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_and_left(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, a, _) : MState<last, ha>}
      %vec_take_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), _} : MState<last, ha>}
      %state_left_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), vec_take(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, ha>}
      {==}

def mrun_state_and_right(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_right(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MAnd{a, b}, t)) ==
     mrun_state(last, loop, b, t) : MState<last, mslots(last, b)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_drop_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_drop(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, hb>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MAnd{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_and_right(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, b, _) : MState<last, hb>}
      %vec_drop_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), _} : MState<last, hb>}
      %state_right_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, hb>}
      {==}

def mrun_and(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MAnd{a, b}, t) == Bool.and(mrun(last, loop, a, t), mrun(last, loop, b, t)) : Bool}:
  +ha = mslots(last, a)
  +hb = mslots(last, b)
  +st = mrun_state(last, loop, MAnd{a, b}, t)
  %mrun_state_and_left(last, loop, a, b, t) : {Bool.and(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, state_right(last, ha, hb, st))) == Bool.and(mout(last, loop, a, _), mrun(last, loop, b, t)) : Bool}
  %mrun_state_and_right(last, loop, a, b, t) : {Bool.and(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, state_right(last, ha, hb, st))) == Bool.and(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, _)) : Bool}
  {==}

def mrun_state_or_left(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_left(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MOr{a, b}, t)) ==
     mrun_state(last, loop, a, t) : MState<last, mslots(last, a)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_take_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_take(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, ha>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MOr{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_or_left(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, a, _) : MState<last, ha>}
      %vec_take_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), _} : MState<last, ha>}
      %state_left_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), vec_take(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, ha>}
      {==}

def mrun_state_or_right(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_right(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MOr{a, b}, t)) ==
     mrun_state(last, loop, b, t) : MState<last, mslots(last, b)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_drop_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_drop(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, hb>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MOr{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_or_right(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, b, _) : MState<last, hb>}
      %vec_drop_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), _} : MState<last, hb>}
      %state_right_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, hb>}
      {==}

def mrun_or(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MOr{a, b}, t) == Bool.or(mrun(last, loop, a, t), mrun(last, loop, b, t)) : Bool}:
  +ha = mslots(last, a)
  +hb = mslots(last, b)
  +st = mrun_state(last, loop, MOr{a, b}, t)
  %mrun_state_or_left(last, loop, a, b, t) : {Bool.or(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, state_right(last, ha, hb, st))) == Bool.or(mout(last, loop, a, _), mrun(last, loop, b, t)) : Bool}
  %mrun_state_or_right(last, loop, a, b, t) : {Bool.or(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, state_right(last, ha, hb, st))) == Bool.or(mout(last, loop, a, state_left(last, ha, hb, st)), mout(last, loop, b, _)) : Bool}
  {==}

# ---------------------------------------------------------------------------
# Law 12: machine_previous_agrees
# ---------------------------------------------------------------------------

def prev_inner(-last: Nat, -h: Nat, st: MState<last, 1n+h>) -> MState<last, h>:
  match st:
    case MState{clk, regs}:
      match regs:
        case FinLib.Cell{_, rm}: MState{clk, rm}

def prev_inner_step(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +st: MState<last, 1n+mslots(last, m)>) ->
    {prev_inner(last, mslots(last, m), mstep(last, loop, MPrev{m}, st)) ==
     mstep(last, loop, m, prev_inner(last, mslots(last, m), st)) : MState<last, mslots(last, m)>}:
  match st:
    case MState{_, regs}:
      match regs:
        case FinLib.Cell{_, _}: {==}

def mrun_state_prev_inner(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {prev_inner(last, mslots(last, m), mrun_state(last, loop, MPrev{m}, t)) ==
     mrun_state(last, loop, m, t) : MState<last, mslots(last, m)>}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_state_prev_inner(last, loop, m, p) : {prev_inner(last, mslots(last, m), mstep(last, loop, MPrev{m}, mrun_state(last, loop, MPrev{m}, p))) == mstep(last, loop, m, _) : MState<last, mslots(last, m)>}
      prev_inner_step(last, loop, m, mrun_state(last, loop, MPrev{m}, p))

def mout_prev_step(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +st: MState<last, 1n+mslots(last, m)>) ->
    {mout(last, loop, MPrev{m}, mstep(last, loop, MPrev{m}, st)) ==
     mout(last, loop, m, prev_inner(last, mslots(last, m), st)) : Bool}:
  match st:
    case MState{_, regs}:
      match regs:
        case FinLib.Cell{_, _}: {==}

# [proof->req~behavioral-past-verification~1]
def machine_previous_zero(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>) ->
    {mrun(last, loop, MPrev{m}, 0n) == False{} : Bool}:
  {==}

# [proof->req~behavioral-past-verification~1]
def machine_previous_succ(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MPrev{m}, 1n+t) == mrun(last, loop, m, t) : Bool}:
  %mrun_state_prev_inner(last, loop, m, t) : {mrun(last, loop, MPrev{m}, 1n+t) == mout(last, loop, m, _) : Bool}
  mout_prev_step(last, loop, m, mrun_state(last, loop, MPrev{m}, t))

# Law 12: strong previous history-register agreement for arbitrary MSpec.
# [proof->req~behavioral-past-verification~1]
def machine_previous_agrees(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    Logic.And(
      {mrun(last, loop, MPrev{m}, 0n) == False{} : Bool},
      {mrun(last, loop, MPrev{m}, 1n+t) == mrun(last, loop, m, t) : Bool}):
  (machine_previous_zero(last, loop, m), machine_previous_succ(last, loop, m, t))

# [proof->req~behavioral-past-verification~1]
def machine_previous_sig_agrees(+last: Nat, +loop: FinLib.At(1n+last), +s: Lifetime.Sig(last), +t: Nat) ->
    {mrun(last, loop, MPrev{MSig{s}}, t) == Past.previous_at(last, loop, s, t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p:
      %mrun_sig(last, loop, s, p) : {mrun(last, loop, MPrev{MSig{s}}, 1n+p) == _ : Bool}
      machine_previous_succ(last, loop, MSig{s}, p)

# ---------------------------------------------------------------------------
# Law 13: machine_since_agrees
# ---------------------------------------------------------------------------

def since_reg(-last: Nat, -ha: Nat, -hb: Nat, st: MState<last, 1n+Nat.add(ha, hb)>) -> Bool:
  match st:
    case MState{_, regs}:
      match regs:
        case FinLib.Cell{ps, _}: ps

def since_left(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, 1n+Nat.add(ha, hb)>) -> MState<last, ha>:
  match st:
    case MState{clk, regs}:
      match regs:
        case FinLib.Cell{_, rab}: MState{clk, vec_take(ha, hb, rab)}

def since_right(-last: Nat, +ha: Nat, -hb: Nat, +st: MState<last, 1n+Nat.add(ha, hb)>) -> MState<last, hb>:
  match st:
    case MState{clk, regs}:
      match regs:
        case FinLib.Cell{_, rab}: MState{clk, vec_drop(ha, hb, rab)}

def since_left_step(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MSince{a, b})>) ->
    {since_left(last, mslots(last, a), mslots(last, b), mstep(last, loop, MSince{a, b}, st)) ==
     mstep(last, loop, a, since_left(last, mslots(last, a), mslots(last, b), st)) : MState<last, mslots(last, a)>}:
  match st:
    case MState{clk, regs}:
      match regs:
        case FinLib.Cell{_, rab}:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_take(ha, hb, rab)}))
          +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_drop(ha, hb, rab)}))
          %vec_take_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, clk), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, clk), _} : MState<last, ha>}
          {==}

def since_right_step(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MSince{a, b})>) ->
    {since_right(last, mslots(last, a), mslots(last, b), mstep(last, loop, MSince{a, b}, st)) ==
     mstep(last, loop, b, since_right(last, mslots(last, a), mslots(last, b), st)) : MState<last, mslots(last, b)>}:
  match st:
    case MState{clk, regs}:
      match regs:
        case FinLib.Cell{_, rab}:
          +ha = mslots(last, a)
          +hb = mslots(last, b)
          +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_take(ha, hb, rab)}))
          +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, MState{clk, vec_drop(ha, hb, rab)}))
          %vec_drop_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, clk), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, clk), _} : MState<last, hb>}
          {==}

def mrun_state_since_left(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {since_left(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MSince{a, b}, t)) ==
     mrun_state(last, loop, a, t) : MState<last, mslots(last, a)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_take_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_take(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, ha>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %mrun_state_since_left(last, loop, a, b, p) : {since_left(last, ha, hb, mstep(last, loop, MSince{a, b}, mrun_state(last, loop, MSince{a, b}, p))) == mstep(last, loop, a, _) : MState<last, ha>}
      since_left_step(last, loop, a, b, mrun_state(last, loop, MSince{a, b}, p))

def mrun_state_since_right(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {since_right(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MSince{a, b}, t)) ==
     mrun_state(last, loop, b, t) : MState<last, mslots(last, b)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_drop_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_drop(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, hb>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %mrun_state_since_right(last, loop, a, b, p) : {since_right(last, ha, hb, mstep(last, loop, MSince{a, b}, mrun_state(last, loop, MSince{a, b}, p))) == mstep(last, loop, b, _) : MState<last, hb>}
      since_right_step(last, loop, a, b, mrun_state(last, loop, MSince{a, b}, p))

def mout_since_eq(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MSince{a, b})>) ->
    {mout(last, loop, MSince{a, b}, st) ==
     Bool.or(mout(last, loop, b, since_right(last, mslots(last, a), mslots(last, b), st)),
       Bool.and(mout(last, loop, a, since_left(last, mslots(last, a), mslots(last, b), st)),
         since_reg(last, mslots(last, a), mslots(last, b), st))) : Bool}:
  match st:
    case MState{_, regs}:
      match regs:
        case FinLib.Cell{_, _}: {==}

def since_reg_step(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MSince{a, b})>) ->
    {since_reg(last, mslots(last, a), mslots(last, b), mstep(last, loop, MSince{a, b}, st)) ==
     mout(last, loop, MSince{a, b}, st) : Bool}:
  match st:
    case MState{_, regs}:
      match regs:
        case FinLib.Cell{_, _}: {==}

# [proof->req~behavioral-past-verification~1]
def machine_since_zero(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>) ->
    {mrun(last, loop, MSince{a, b}, 0n) == mrun(last, loop, b, 0n) : Bool}:
  +ha = mslots(last, a)
  +hb = mslots(last, b)
  +st0 = minit(last, loop, MSince{a, b})
  +va0 = mout(last, loop, a, since_left(last, ha, hb, st0))
  +vb0 = mout(last, loop, b, since_right(last, ha, hb, st0))
  %mrun_state_since_right(last, loop, a, b, 0n) : {Bool.or(vb0, Bool.and(va0, False{})) == mout(last, loop, b, _) : Bool}
  %Lifetime.bool_or_false_r(vb0) : {Bool.or(vb0, Bool.and(va0, False{})) == _ : Bool}
  %Lifetime.bool_and_false_r(va0) : {Bool.or(vb0, Bool.and(va0, False{})) == Bool.or(vb0, _) : Bool}
  {==}

# [proof->req~behavioral-past-verification~1]
def machine_since_succ(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MSince{a, b}, 1n+t) ==
     Bool.or(mrun(last, loop, b, 1n+t), Bool.and(mrun(last, loop, a, 1n+t), mrun(last, loop, MSince{a, b}, t))) : Bool}:
  +ha = mslots(last, a)
  +hb = mslots(last, b)
  +st1 = mrun_state(last, loop, MSince{a, b}, 1n+t)
  %mrun_state_since_right(last, loop, a, b, 1n+t) : {mrun(last, loop, MSince{a, b}, 1n+t) == Bool.or(mout(last, loop, b, _), Bool.and(mrun(last, loop, a, 1n+t), mrun(last, loop, MSince{a, b}, t))) : Bool}
  %mrun_state_since_left(last, loop, a, b, 1n+t) : {mrun(last, loop, MSince{a, b}, 1n+t) == Bool.or(mout(last, loop, b, since_right(last, ha, hb, st1)), Bool.and(mout(last, loop, a, _), mrun(last, loop, MSince{a, b}, t))) : Bool}
  %since_reg_step(last, loop, a, b, mrun_state(last, loop, MSince{a, b}, t)) : {mrun(last, loop, MSince{a, b}, 1n+t) == Bool.or(mout(last, loop, b, since_right(last, ha, hb, st1)), Bool.and(mout(last, loop, a, since_left(last, ha, hb, st1)), _)) : Bool}
  mout_since_eq(last, loop, a, b, st1)

# Law 13: strong since history-register agreement for arbitrary MSpec.
# [proof->req~behavioral-past-verification~1]
def machine_since_agrees(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    Logic.And(
      {mrun(last, loop, MSince{a, b}, 0n) == mrun(last, loop, b, 0n) : Bool},
      {mrun(last, loop, MSince{a, b}, 1n+t) ==
       Bool.or(mrun(last, loop, b, 1n+t), Bool.and(mrun(last, loop, a, 1n+t), mrun(last, loop, MSince{a, b}, t))) : Bool}):
  (machine_since_zero(last, loop, a, b), machine_since_succ(last, loop, a, b, t))

# [proof->req~behavioral-past-verification~1]
def machine_since_sig_agrees(+last: Nat, +loop: FinLib.At(1n+last),
    +sa: Lifetime.Sig(last), +sb: Lifetime.Sig(last), +t: Nat) ->
    {mrun(last, loop, MSince{MSig{sa}, MSig{sb}}, t) == Past.since_at(last, loop, sa, sb, t) : Bool}:
  match t:
    case 0n:
      %mrun_sig(last, loop, sb, 0n) : {mrun(last, loop, MSince{MSig{sa}, MSig{sb}}, 0n) == _ : Bool}
      machine_since_zero(last, loop, MSig{sa}, MSig{sb})
    case 1n+p:
      %mrun_sig(last, loop, sb, 1n+p) : {mrun(last, loop, MSince{MSig{sa}, MSig{sb}}, 1n+p) == Bool.or(_, Bool.and(Lifetime.sig_at(last, loop, sa, 1n+p), Past.since_at(last, loop, sa, sb, p))) : Bool}
      %mrun_sig(last, loop, sa, 1n+p) : {mrun(last, loop, MSince{MSig{sa}, MSig{sb}}, 1n+p) == Bool.or(mrun(last, loop, MSig{sb}, 1n+p), Bool.and(_, Past.since_at(last, loop, sa, sb, p))) : Bool}
      %machine_since_sig_agrees(last, loop, sa, sb, p) : {mrun(last, loop, MSince{MSig{sa}, MSig{sb}}, 1n+p) == Bool.or(mrun(last, loop, MSig{sb}, 1n+p), Bool.and(mrun(last, loop, MSig{sa}, 1n+p), _)) : Bool}
      machine_since_succ(last, loop, MSig{sa}, MSig{sb}, p)

# ---------------------------------------------------------------------------
# Law 14: machine_search_until_agrees (soundness, completeness, fixed point)
# ---------------------------------------------------------------------------

def mout_until_a(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>) -> Bool:
  mout(last, loop, a, state_left(last, mslots(last, a), mslots(last, b), st))

def mout_until_b(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>) -> Bool:
  mout(last, loop, b, state_right(last, mslots(last, a), mslots(last, b), st))

def all_a_before(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +k: Nat, +st: MState<last, mslots(last, MUntil{a, b})>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+kp: Bool.and(mout_until_a(last, loop, a, b, st), all_a_before(last, loop, a, b, kp, mstep(last, loop, MUntil{a, b}, st)))

# Constructive unbounded strong-until witness along the deterministic orbit.
# [impl->req~behavioral-past-verification~1]
type UntilWit<-last: Nat, -loop: FinLib.At(1n+last), -a: MSpec<last>, -b: MSpec<last>,
    -st: MState<last, mslots(last, MUntil{a, b})>> is Data:
  UntilWit{
    +k: Nat,
    +hb: {mout_until_b(last, loop, a, b, mstep_iter(last, loop, MUntil{a, b}, k, st)) == True{} : Bool},
    +ha: {all_a_before(last, loop, a, b, k, st) == True{} : Bool}}

def wit_cons(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    ha0: {mout_until_a(last, loop, a, b, st) == True{} : Bool},
    w: UntilWit<last, loop, a, b, mstep(last, loop, MUntil{a, b}, st)>) ->
    UntilWit<last, loop, a, b, st>:
  match w:
    case UntilWit{k, hb, ha}:
      UntilWit{1n+k, hb,
        Logic.and_join(mout_until_a(last, loop, a, b, st),
          all_a_before(last, loop, a, b, k, mstep(last, loop, MUntil{a, b}, st)), ha0, ha)}

def ValidStage(stage: Nat) -> Data:
  match stage:
    case 0n: Unit
    case 1n: Unit
    case 2n: Unit
    case 3n+_: Empty

def EqAt0(stage: Nat, x: Bool, y: Bool) -> Data:
  match stage:
    case 0n: {x == y : Bool}
    case 1n+_: Unit

def EqAt1(stage: Nat, x: Bool, y: Bool) -> Data:
  match stage:
    case 0n: Unit
    case 1n: {x == y : Bool}
    case 2n+_: Unit

# Soundness of cycle-detecting reachable-orbit scan: True => constructive UntilWit.
def scan_until_sound_go(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +fuel: Nat, +stage: Nat, +f1: Bool, +f2: Bool,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    hf1: EqAt0(stage, mout_until_b(last, loop, a, b, st), f1),
    hf2: EqAt0(stage, mout_until_a(last, loop, a, b, st), f2),
    hres: {eval_out(mslots(last, MUntil{a, b}),
             meval(last, loop, MUntil{a, b}, 0n, fuel, stage, f1, f2, seen, st)) == True{} : Bool}) ->
    UntilWit<last, loop, a, b, st>:
  match fuel:
    case 0n: Logic.false_eq_true_absurd(hres, UntilWit<last, loop, a, b, st>)
    case 1n+fp:
      match stage:
        case 2n:
          +h = mslots(last, MUntil{a, b})
          scan_until_sound_go(last, loop, a, b, 1n+fp, 1n,
            mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen), False{}, seen, st,
            Unit{}, Unit{}, hres)
        case 1n:
          match f1:
            case True{}: Logic.false_eq_true_absurd(hres, UntilWit<last, loop, a, b, st>)
            case False{}:
              scan_until_sound_go(last, loop, a, b, 1n+fp, 0n,
                mout_until_b(last, loop, a, b, st), mout_until_a(last, loop, a, b, st), seen, st,
                {==}, {==}, hres)
        case 0n:
          match f1 f2:
            case True{} _: UntilWit{0n, hf1, {==}}
            case False{} False{}: Logic.false_eq_true_absurd(hres, UntilWit<last, loop, a, b, st>)
            case False{} True{}:
              +h = mslots(last, MUntil{a, b})
              wit_cons(last, loop, a, b, st, hf2,
                scan_until_sound_go(last, loop, a, b, fp, 2n, False{}, False{},
                  Con{encode_mstate(last, h, st), seen}, mstep(last, loop, MUntil{a, b}, st),
                  Unit{}, Unit{}, hres))
        case 3n+_: Logic.false_eq_true_absurd(hres, UntilWit<last, loop, a, b, st>)

# [proof->req~behavioral-past-verification~1]
def machine_search_until_sound(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +st: MState<last, mslots(last, MUntil{a, b})>,
    hres: {mout(last, loop, MUntil{a, b}, st) == True{} : Bool}) ->
    UntilWit<last, loop, a, b, st>:
  scan_until_sound_go(last, loop, a, b, mstate_bound(last, mslots(last, MUntil{a, b})),
    2n, False{}, False{}, Nil{}, st, Unit{}, Unit{}, hres)

# Unified pure Data loop invariant (noGoal ∧ closed-up-to-target) for completeness.
def next_code(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +c: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))) ->
    FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))):
  +h = mslots(last, MUntil{a, b})
  encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, decode_mstate(last, h, c)))

def seen_inv_entry(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +all_seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +target: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +c: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))) -> Bool:
  +h = mslots(last, MUntil{a, b})
  +bnd = mstate_bound(last, h)
  +nx = next_code(last, loop, a, b, c)
  Bool.and(
    Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
    Bool.or(mem_fin(bnd, nx, all_seen), FinLib.fin_eq(bnd, nx, target)))

def seen_inv_bool(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +all_seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +target: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +xs: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{c, tl}:
      Bool.and(seen_inv_entry(last, loop, a, b, all_seen, target, c),
        seen_inv_bool(last, loop, a, b, all_seen, target, tl))

def head_eq_matches(+bnd: Nat, +c: FinLib.At(bnd), +xs: List<&2, FinLib.At(bnd)>, +eqb: Bool) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{hd, _}: Logic.bool_eq(FinLib.fin_eq(bnd, c, hd), eqb)

def mem_seen_inv_go(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +all_seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +target: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +c: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +xs: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +step: Nat, +eqb: Bool,
    heqb: EqAt0(step, head_eq_matches(mstate_bound(last, mslots(last, MUntil{a, b})), c, xs, eqb), True{}),
    hmem: {mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})), c, xs) == True{} : Bool},
    hinv: {seen_inv_bool(last, loop, a, b, all_seen, target, xs) == True{} : Bool}) ->
    {seen_inv_entry(last, loop, a, b, all_seen, target, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      Logic.false_eq_true_absurd(hmem, {seen_inv_entry(last, loop, a, b, all_seen, target, c) == True{} : Bool})
    case Con{hd, tl}:
      match step:
        case 1n:
          +bnd = mstate_bound(last, mslots(last, MUntil{a, b}))
          +eq_now = FinLib.fin_eq(bnd, c, hd)
          mem_seen_inv_go(last, loop, a, b, all_seen, target, c, Con{hd, tl}, 0n, eq_now,
            Logic.bool_eq_refl(eq_now), hmem, hinv)
        case 0n:
          match eqb:
            case True{}:
              +bnd = mstate_bound(last, mslots(last, MUntil{a, b}))
              h_hd = Logic.and_left(seen_inv_entry(last, loop, a, b, all_seen, target, hd),
                seen_inv_bool(last, loop, a, b, all_seen, target, tl), hinv)
              eq_c = FinLib.fin_eq_sound(bnd, c, hd, Logic.bool_eq_sound(FinLib.fin_eq(bnd, c, hd), True{}, heqb))
              %Equal.sym(FinLib.At(bnd), c, hd, eq_c) : {seen_inv_entry(last, loop, a, b, all_seen, target, _) == True{} : Bool}
              h_hd
            case False{}:
              +bnd = mstate_bound(last, mslots(last, MUntil{a, b}))
              h_tl = Logic.and_right(seen_inv_entry(last, loop, a, b, all_seen, target, hd),
                seen_inv_bool(last, loop, a, b, all_seen, target, tl), hinv)
              heq_f = Logic.bool_eq_sound(FinLib.fin_eq(bnd, c, hd), False{}, heqb)
              hmem_tl = rw_or_false_l(FinLib.fin_eq(bnd, c, hd), mem_fin(bnd, c, tl), heq_f, hmem)
              mem_seen_inv_go(last, loop, a, b, all_seen, target, c, tl, 1n, False{}, Unit{}, hmem_tl, h_tl)
        case 2n+sp: mem_seen_inv_go(last, loop, a, b, all_seen, target, c, Con{hd, tl}, 1n+sp, False{}, Unit{}, hmem, hinv)

def seen_inv_lift(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +cur: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +nxt: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +xs: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +hinv: {seen_inv_bool(last, loop, a, b, seen, cur, xs) == True{} : Bool}) ->
    {seen_inv_bool(last, loop, a, b, Con{cur, seen}, nxt, xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{c, tl}:
      +h = mslots(last, MUntil{a, b})
      +bnd = mstate_bound(last, h)
      +nx = next_code(last, loop, a, b, c)
      +h_hd = Logic.and_left(seen_inv_entry(last, loop, a, b, seen, cur, c),
        seen_inv_bool(last, loop, a, b, seen, cur, tl), hinv)
      h_tl = Logic.and_right(seen_inv_entry(last, loop, a, b, seen, cur, c),
        seen_inv_bool(last, loop, a, b, seen, cur, tl), hinv)
      h_ng = Logic.and_left(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
        Bool.or(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, cur)), h_hd)
      h_cl = Logic.and_right(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
        Bool.or(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, cur)), h_hd)
      h_ext = rw_true(Bool.or(FinLib.fin_eq(bnd, nx, cur), mem_fin(bnd, nx, seen)),
        Bool.or(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, cur)),
        Lifetime.bool_or_comm(FinLib.fin_eq(bnd, nx, cur), mem_fin(bnd, nx, seen)), h_cl)
      Logic.and_join(seen_inv_entry(last, loop, a, b, Con{cur, seen}, nxt, c),
        seen_inv_bool(last, loop, a, b, Con{cur, seen}, nxt, tl),
        Logic.and_join(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
          Bool.or(mem_fin(bnd, nx, Con{cur, seen}), FinLib.fin_eq(bnd, nx, nxt)),
          h_ng, Logic.or_left_true(mem_fin(bnd, nx, Con{cur, seen}), FinLib.fin_eq(bnd, nx, nxt), h_ext)),
        seen_inv_lift(last, loop, a, b, seen, cur, nxt, tl, h_tl))

def next_code_encode(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>) ->
    {next_code(last, loop, a, b, encode_mstate(last, mslots(last, MUntil{a, b}), st)) ==
     encode_mstate(last, mslots(last, MUntil{a, b}), mstep(last, loop, MUntil{a, b}, st)) :
     FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))}:
  +h = mslots(last, MUntil{a, b})
  %decode_encode_mstate(last, h, st) : {encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, decode_mstate(last, h, encode_mstate(last, h, st)))) == encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, _)) : FinLib.At(mstate_bound(last, h))}
  {==}

def mem_or_target(+bnd: Nat, +nx: FinLib.At(bnd), +s0: FinLib.At(bnd), +seen: List<&2, FinLib.At(bnd)>,
    hs0: {mem_fin(bnd, s0, seen) == True{} : Bool},
    spl: Logic.OrData({mem_fin(bnd, nx, seen) == True{} : Bool}, {FinLib.fin_eq(bnd, nx, s0) == True{} : Bool})) ->
    {mem_fin(bnd, nx, seen) == True{} : Bool}:
  match spl:
    case Inl{hm}: hm
    case Inr{heq}:
      eq_nx = FinLib.fin_eq_sound(bnd, nx, s0, heq)
      %Equal.sym(FinLib.At(bnd), nx, s0, eq_nx) : {mem_fin(bnd, _, seen) == True{} : Bool}
      hs0

def no_goal_orbit_empty(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +s0: FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))),
    +hs0: {mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})), s0, seen) == True{} : Bool},
    +hinv: {seen_inv_bool(last, loop, a, b, seen, s0, seen) == True{} : Bool},
    +k: Nat, +st: MState<last, mslots(last, MUntil{a, b})>,
    hst: {mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})),
            encode_mstate(last, mslots(last, MUntil{a, b}), st), seen) == True{} : Bool},
    hb: {mout_until_b(last, loop, a, b, mstep_iter(last, loop, MUntil{a, b}, k, st)) == True{} : Bool}) ->
    Empty:
  match k:
    case 0n:
      +h = mslots(last, MUntil{a, b})
      +bnd = mstate_bound(last, h)
      +c = encode_mstate(last, h, st)
      +nx = next_code(last, loop, a, b, c)
      hent = mem_seen_inv_go(last, loop, a, b, seen, s0, c, seen, 1n, False{}, Unit{}, hst, hinv)
      hfalse_dec = Logic.not_true_to_false(mout_until_b(last, loop, a, b, decode_mstate(last, h, c)),
        Logic.and_left(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
          Bool.or(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, s0)), hent))
      hfalse = Equal.trans(Bool, mout_until_b(last, loop, a, b, st),
        mout_until_b(last, loop, a, b, decode_mstate(last, h, c)), False{},
        Equal.cong(MState<last, h>, Bool, s => mout_until_b(last, loop, a, b, s),
          st, decode_mstate(last, h, c), Equal.sym(MState<last, h>, decode_mstate(last, h, c), st, decode_encode_mstate(last, h, st))),
        hfalse_dec)
      Logic.bool_absurd(Equal.trans(Bool, True{}, mout_until_b(last, loop, a, b, st), False{},
        Equal.sym(Bool, mout_until_b(last, loop, a, b, st), True{}, hb), hfalse), Empty)
    case 1n+kp:
      +h = mslots(last, MUntil{a, b})
      +bnd = mstate_bound(last, h)
      +c = encode_mstate(last, h, st)
      +nx = next_code(last, loop, a, b, c)
      hent = mem_seen_inv_go(last, loop, a, b, seen, s0, c, seen, 1n, False{}, Unit{}, hst, hinv)
      hnx_or = Logic.and_right(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, c))),
        Bool.or(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, s0)), hent)
      hnx_in = mem_or_target(bnd, nx, s0, seen, hs0,
        Logic.or_split(mem_fin(bnd, nx, seen), FinLib.fin_eq(bnd, nx, s0), hnx_or))
      hnext_mem = rw_true(mem_fin(bnd, encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, st)), seen),
        mem_fin(bnd, nx, seen),
        Equal.cong(FinLib.At(bnd), Bool, x => mem_fin(bnd, x, seen),
          encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, st)), nx,
          Equal.sym(FinLib.At(bnd), nx, encode_mstate(last, h, mstep(last, loop, MUntil{a, b}, st)),
            next_code_encode(last, loop, a, b, st))),
        hnx_in)
      no_goal_orbit_empty(last, loop, a, b, seen, s0, hs0, hinv, kp,
        mstep(last, loop, MUntil{a, b}, st), hnext_mem, hb)

def zero_fuel_empty(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    +hnd: {nodup_fin(mstate_bound(last, mslots(last, MUntil{a, b})), seen) == True{} : Bool},
    +hbud: NatLib.Le(mstate_bound(last, mslots(last, MUntil{a, b})),
             list_len(FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))), seen)),
    +hinv: {seen_inv_bool(last, loop, a, b, seen, encode_mstate(last, mslots(last, MUntil{a, b}), st), seen) == True{} : Bool},
    +in_seen: Bool,
    +hin: {mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})),
             encode_mstate(last, mslots(last, MUntil{a, b}), st), seen) == in_seen : Bool},
    +w: UntilWit<last, loop, a, b, st>) -> Empty:
  match in_seen:
    case True{}:
      match w:
        case UntilWit{k, hb, _}:
          +h = mslots(last, MUntil{a, b})
          no_goal_orbit_empty(last, loop, a, b, seen, encode_mstate(last, h, st), hin, hinv, k, st, hin, hb)
    case False{}:
      +h = mslots(last, MUntil{a, b})
      +bnd = mstate_bound(last, h)
      hnd_ext = Logic.and_join(Bool.not(mem_fin(bnd, encode_mstate(last, h, st), seen)), nodup_fin(bnd, seen),
        rw_not_of_false(mem_fin(bnd, encode_mstate(last, h, st), seen), hin), hnd)
      hle_ext = nodup_len_le(bnd, Con{encode_mstate(last, h, st), seen}, hnd_ext)
      succ_le_self_empty(list_len(FinLib.At(bnd), seen),
        NatLib.le_trans(1n+list_len(FinLib.At(bnd), seen), bnd, list_len(FinLib.At(bnd), seen), hle_ext, hbud))

def scan_until_complete_go(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +fuel: Nat, +stage: Nat, +f1: Bool, +f2: Bool,
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b})))>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    +hnd: {nodup_fin(mstate_bound(last, mslots(last, MUntil{a, b})), seen) == True{} : Bool},
    +hbud: NatLib.Le(mstate_bound(last, mslots(last, MUntil{a, b})),
             Nat.add(list_len(FinLib.At(mstate_bound(last, mslots(last, MUntil{a, b}))), seen), fuel)),
    +hinv: {seen_inv_bool(last, loop, a, b, seen, encode_mstate(last, mslots(last, MUntil{a, b}), st), seen) == True{} : Bool},
    +hin: EqAt1(stage, mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})),
            encode_mstate(last, mslots(last, MUntil{a, b}), st), seen), f1),
    +hvb: EqAt0(stage, mout_until_b(last, loop, a, b, st), f1),
    +hva: EqAt0(stage, mout_until_a(last, loop, a, b, st), f2),
    +hnm: EqAt0(stage, mem_fin(mstate_bound(last, mslots(last, MUntil{a, b})),
            encode_mstate(last, mslots(last, MUntil{a, b}), st), seen), False{}),
    hvs: ValidStage(stage),
    +w: UntilWit<last, loop, a, b, st>) ->
    {eval_out(mslots(last, MUntil{a, b}),
       meval(last, loop, MUntil{a, b}, 0n, fuel, stage, f1, f2, seen, st)) == True{} : Bool}:
  match fuel:
    case 0n:
      +h = mslots(last, MUntil{a, b})
      +bnd = mstate_bound(last, h)
      hbud0 = rw_le_r(bnd, Nat.add(list_len(FinLib.At(bnd), seen), 0n), list_len(FinLib.At(bnd), seen),
        NatLib.add_zero_r(list_len(FinLib.At(bnd), seen)), hbud)
      Empty.absurd({False{} == True{} : Bool},
        zero_fuel_empty(last, loop, a, b, seen, st, hnd, hbud0, hinv,
          mem_fin(bnd, encode_mstate(last, h, st), seen), {==}, w))
    case 1n+fp:
      match stage:
        case 2n:
          +h = mslots(last, MUntil{a, b})
          +in_s = mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen)
          scan_until_complete_go(last, loop, a, b, 1n+fp, 1n, in_s, False{}, seen, st,
            hnd, hbud, hinv, {==}, Unit{}, Unit{}, Unit{}, Unit{}, w)
        case 1n:
          match f1:
            case True{}:
              match w:
                case UntilWit{k, hb, _}:
                  +h = mslots(last, MUntil{a, b})
                  Empty.absurd({False{} == True{} : Bool},
                    no_goal_orbit_empty(last, loop, a, b, seen, encode_mstate(last, h, st), hin, hinv, k, st, hin, hb))
            case False{}:
              scan_until_complete_go(last, loop, a, b, 1n+fp, 0n,
                mout_until_b(last, loop, a, b, st), mout_until_a(last, loop, a, b, st), seen, st,
                hnd, hbud, hinv, Unit{}, {==}, {==}, hin, Unit{}, w)
        case 0n:
          match f1 f2:
            case True{} _: {==}
            case False{} False{}:
              match w:
                case UntilWit{k, hb, ha}:
                  match k:
                    case 0n:
                      Logic.bool_absurd(Equal.trans(Bool, True{}, mout_until_b(last, loop, a, b, st), False{},
                        Equal.sym(Bool, mout_until_b(last, loop, a, b, st), True{}, hb), hvb), {False{} == True{} : Bool})
                    case 1n+kp:
                      ha0 = Logic.and_left(mout_until_a(last, loop, a, b, st),
                        all_a_before(last, loop, a, b, kp, mstep(last, loop, MUntil{a, b}, st)), ha)
                      Logic.bool_absurd(Equal.trans(Bool, True{}, mout_until_a(last, loop, a, b, st), False{},
                        Equal.sym(Bool, mout_until_a(last, loop, a, b, st), True{}, ha0), hva), {False{} == True{} : Bool})
            case False{} True{}:
              match w:
                case UntilWit{k, hb, ha}:
                  match k:
                    case 0n:
                      Logic.bool_absurd(Equal.trans(Bool, True{}, mout_until_b(last, loop, a, b, st), False{},
                        Equal.sym(Bool, mout_until_b(last, loop, a, b, st), True{}, hb), hvb),
                        {eval_out(mslots(last, MUntil{a, b}),
                           meval(last, loop, MUntil{a, b}, 0n, 1n+fp, 0n, False{}, True{}, seen, st)) == True{} : Bool})
                    case 1n+kp:
                      +h = mslots(last, MUntil{a, b})
                      +bnd = mstate_bound(last, h)
                      +cur = encode_mstate(last, h, st)
                      +next_st = mstep(last, loop, MUntil{a, b}, st)
                      +nxt = encode_mstate(last, h, next_st)
                      ha_rest = Logic.and_right(mout_until_a(last, loop, a, b, st), all_a_before(last, loop, a, b, kp, next_st), ha)
                      hnd_next = Logic.and_join(Bool.not(mem_fin(bnd, cur, seen)), nodup_fin(bnd, seen),
                        rw_not_of_false(mem_fin(bnd, cur, seen), hnm), hnd)
                      hbud_next = rw_le_r(bnd, Nat.add(list_len(FinLib.At(bnd), seen), 1n+fp),
                        1n+Nat.add(list_len(FinLib.At(bnd), seen), fp), NatLib.add_succ_r(list_len(FinLib.At(bnd), seen), fp), hbud)
                      hnx_eq = rw_true(FinLib.fin_eq(bnd, next_code(last, loop, a, b, cur), nxt),
                        FinLib.fin_eq(bnd, nxt, nxt),
                        Equal.cong(FinLib.At(bnd), Bool, x => FinLib.fin_eq(bnd, x, nxt),
                          next_code(last, loop, a, b, cur), nxt, next_code_encode(last, loop, a, b, st)),
                        FinLib.fin_eq_refl(bnd, nxt))
                      hng_hd = rw_not_true(mout_until_b(last, loop, a, b, decode_mstate(last, h, cur)),
                        mout_until_b(last, loop, a, b, st),
                        Equal.cong(MState<last, h>, Bool, s => mout_until_b(last, loop, a, b, s),
                          decode_mstate(last, h, cur), st, decode_encode_mstate(last, h, st)),
                        rw_not_of_false(mout_until_b(last, loop, a, b, st), hvb))
                      hinv_hd = Logic.and_join(Bool.not(mout_until_b(last, loop, a, b, decode_mstate(last, h, cur))),
                        Bool.or(mem_fin(bnd, next_code(last, loop, a, b, cur), Con{cur, seen}), FinLib.fin_eq(bnd, next_code(last, loop, a, b, cur), nxt)),
                        hng_hd, Logic.or_right_true(mem_fin(bnd, next_code(last, loop, a, b, cur), Con{cur, seen}),
                          FinLib.fin_eq(bnd, next_code(last, loop, a, b, cur), nxt), hnx_eq))
                      hinv_next = Logic.and_join(seen_inv_entry(last, loop, a, b, Con{cur, seen}, nxt, cur),
                        seen_inv_bool(last, loop, a, b, Con{cur, seen}, nxt, seen),
                        hinv_hd, seen_inv_lift(last, loop, a, b, seen, cur, nxt, seen, hinv))
                      scan_until_complete_go(last, loop, a, b, fp, 2n, False{}, False{}, Con{cur, seen}, next_st,
                        hnd_next, hbud_next, hinv_next, Unit{}, Unit{}, Unit{}, Unit{}, Unit{}, UntilWit{kp, hb, ha_rest})
        case 3n+_: Empty.absurd({False{} == True{} : Bool}, hvs)

# [proof->req~behavioral-past-verification~1]
def machine_search_until_complete(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +st: MState<last, mslots(last, MUntil{a, b})>,
    +w: UntilWit<last, loop, a, b, st>) ->
    {mout(last, loop, MUntil{a, b}, st) == True{} : Bool}:
  +bnd = mstate_bound(last, mslots(last, MUntil{a, b}))
  scan_until_complete_go(last, loop, a, b, bnd, 2n, False{}, False{}, Nil{}, st,
    {==}, NatLib.le_refl(bnd), {==}, Unit{}, Unit{}, Unit{}, Unit{}, Unit{}, w)

# Exact fixed-point unfolding derived from soundness + completeness of scan_until_spec.
def wit_to_rhs_true(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>, +w: UntilWit<last, loop, a, b, st>) ->
    {Bool.or(mout_until_b(last, loop, a, b, st),
       Bool.and(mout_until_a(last, loop, a, b, st),
         mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))) == True{} : Bool}:
  match w:
    case UntilWit{k, hb, ha}:
      match k:
        case 0n:
          Logic.or_left_true(mout_until_b(last, loop, a, b, st),
            Bool.and(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st))), hb)
        case 1n+kp:
          +next_st = mstep(last, loop, MUntil{a, b}, st)
          ha0 = Logic.and_left(mout_until_a(last, loop, a, b, st), all_a_before(last, loop, a, b, kp, next_st), ha)
          har = Logic.and_right(mout_until_a(last, loop, a, b, st), all_a_before(last, loop, a, b, kp, next_st), ha)
          hnext = machine_search_until_complete(last, loop, a, b, next_st, UntilWit{kp, hb, har})
          Logic.or_right_true(mout_until_b(last, loop, a, b, st),
            Bool.and(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, next_st)),
            Logic.and_join(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, next_st), ha0, hnext))

def rhs_split_to_wit(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    +spl: Logic.OrData({mout_until_b(last, loop, a, b, st) == True{} : Bool},
            {Bool.and(mout_until_a(last, loop, a, b, st),
               mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st))) == True{} : Bool})) ->
    UntilWit<last, loop, a, b, st>:
  match spl:
    case Inl{hb}: UntilWit{0n, hb, {==}}
    case Inr{hpair}:
      +next_st = mstep(last, loop, MUntil{a, b}, st)
      ha0 = Logic.and_left(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, next_st), hpair)
      hnext = Logic.and_right(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, next_st), hpair)
      wit_cons(last, loop, a, b, st, ha0, machine_search_until_sound(last, loop, a, b, next_st, hnext))

def until_unfold_cases(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>,
    +st: MState<last, mslots(last, MUntil{a, b})>,
    +lhs: Bool, hlhs: {mout(last, loop, MUntil{a, b}, st) == lhs : Bool},
    +rhs: Bool, hrhs: {Bool.or(mout_until_b(last, loop, a, b, st),
                         Bool.and(mout_until_a(last, loop, a, b, st),
                           mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))) == rhs : Bool}) ->
    {lhs == rhs : Bool}:
  match lhs rhs:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}:
      ht = wit_to_rhs_true(last, loop, a, b, st, machine_search_until_sound(last, loop, a, b, st, hlhs))
      Logic.bool_absurd(Equal.trans(Bool, True{},
        Bool.or(mout_until_b(last, loop, a, b, st),
          Bool.and(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))),
        False{},
        Equal.sym(Bool, Bool.or(mout_until_b(last, loop, a, b, st),
          Bool.and(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))),
          True{}, ht), hrhs), {True{} == False{} : Bool})
    case False{} True{}:
      w = rhs_split_to_wit(last, loop, a, b, st, Logic.or_split(mout_until_b(last, loop, a, b, st),
        Bool.and(mout_until_a(last, loop, a, b, st), mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st))), hrhs))
      ht = machine_search_until_complete(last, loop, a, b, st, w)
      Logic.bool_absurd(Equal.trans(Bool, True{}, mout(last, loop, MUntil{a, b}, st), False{},
        Equal.sym(Bool, mout(last, loop, MUntil{a, b}, st), True{}, ht), hlhs), {False{} == True{} : Bool})

# Law 14: cycle-detecting reachable-orbit scan satisfies the exact Until fixed point.
# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-finite-checker~1]
def machine_search_until_agrees(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +st: MState<last, mslots(last, MUntil{a, b})>) ->
    {mout(last, loop, MUntil{a, b}, st) ==
     Bool.or(mout_until_b(last, loop, a, b, st),
       Bool.and(mout_until_a(last, loop, a, b, st),
         mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))) : Bool}:
  until_unfold_cases(last, loop, a, b, st,
    mout(last, loop, MUntil{a, b}, st), {==},
    Bool.or(mout_until_b(last, loop, a, b, st),
      Bool.and(mout_until_a(last, loop, a, b, st),
        mout(last, loop, MUntil{a, b}, mstep(last, loop, MUntil{a, b}, st)))), {==})

def mrun_state_until_left(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_left(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MUntil{a, b}, t)) ==
     mrun_state(last, loop, a, t) : MState<last, mslots(last, a)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_take_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_take(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, ha>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MUntil{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_until_left(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, a, _) : MState<last, ha>}
      %vec_take_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), _} : MState<last, ha>}
      %state_left_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_take(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, ha, state_left(last, ha, hb, st))), vec_take(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, ha>}
      {==}

def mrun_state_until_right(+last: Nat, +loop: FinLib.At(1n+last), +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {state_right(last, mslots(last, a), mslots(last, b), mrun_state(last, loop, MUntil{a, b}, t)) ==
     mrun_state(last, loop, b, t) : MState<last, mslots(last, b)>}:
  match t:
    case 0n:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      %vec_drop_append(ha, hb, minit_regs(last, a), minit_regs(last, b)) : {MState{mclock_init(last), vec_drop(ha, hb, vec_append(ha, hb, minit_regs(last, a), minit_regs(last, b)))} == MState{mclock_init(last), _} : MState<last, hb>}
      {==}
    case 1n+p:
      +ha = mslots(last, a)
      +hb = mslots(last, b)
      +st = mrun_state(last, loop, MUntil{a, b}, p)
      +na = eval_next_regs(ha, meval(last, loop, a, 1n, 0n, 0n, False{}, False{}, Nil{}, state_left(last, ha, hb, st)))
      +nb = eval_next_regs(hb, meval(last, loop, b, 1n, 0n, 0n, False{}, False{}, Nil{}, state_right(last, ha, hb, st)))
      %mrun_state_until_right(last, loop, a, b, p) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == mstep(last, loop, b, _) : MState<last, hb>}
      %vec_drop_append(ha, hb, na, nb) : {MState{mclock_step(last, loop, mstate_clk(last, Nat.add(ha, hb), st)), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), _} : MState<last, hb>}
      %state_right_clk(last, ha, hb, st) : {MState{mclock_step(last, loop, _), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} == MState{mclock_step(last, loop, mstate_clk(last, hb, state_right(last, ha, hb, st))), vec_drop(ha, hb, vec_append(ha, hb, na, nb))} : MState<last, hb>}
      {==}

# [proof->req~behavioral-past-verification~1]
def machine_run_until_unfold(+last: Nat, +loop: FinLib.At(1n+last),
    +a: MSpec<last>, +b: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MUntil{a, b}, t) ==
     Bool.or(mrun(last, loop, b, t),
       Bool.and(mrun(last, loop, a, t), mrun(last, loop, MUntil{a, b}, 1n+t))) : Bool}:
  +ha = mslots(last, a)
  +hb = mslots(last, b)
  +st = mrun_state(last, loop, MUntil{a, b}, t)
  %mrun_state_until_right(last, loop, a, b, t) : {mrun(last, loop, MUntil{a, b}, t) == Bool.or(mout(last, loop, b, _), Bool.and(mrun(last, loop, a, t), mrun(last, loop, MUntil{a, b}, 1n+t))) : Bool}
  %mrun_state_until_left(last, loop, a, b, t) : {mrun(last, loop, MUntil{a, b}, t) == Bool.or(mout(last, loop, b, state_right(last, ha, hb, st)), Bool.and(mout(last, loop, a, _), mrun(last, loop, MUntil{a, b}, 1n+t))) : Bool}
  machine_search_until_agrees(last, loop, a, b, st)

def state_right_zero(-last: Nat, -h: Nat, +st: MState<last, h>) ->
    {st == state_right(last, 0n, h, st) : MState<last, h>}:
  match st:
    case MState{_, _}: {==}

def scan_ev_eq_until_go(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +fuel: Nat, +stage: Nat, +f1: Bool, +f2: Bool, hf2: EqAt0(stage, f2, True{}),
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, m)))>,
    +st: MState<last, mslots(last, m)>) ->
    {eval_out(mslots(last, m), meval(last, loop, MEventually{m}, 0n, fuel, stage, f1, f2, seen, st)) ==
     eval_out(mslots(last, m), meval(last, loop, MUntil{MConst{True{}}, m}, 0n, fuel, stage, f1, f2, seen, st)) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+fp:
      match stage:
        case 2n:
          +h = mslots(last, m)
          +in_s = mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen)
          scan_ev_eq_until_go(last, loop, m, 1n+fp, 1n, in_s, False{}, Unit{}, seen, st)
        case 1n:
          match f1:
            case True{}: {==}
            case False{}:
              +h = mslots(last, m)
              %state_right_zero(last, h, st) : {eval_out(h, meval(last, loop, MEventually{m}, 0n, 1n+fp, 0n, mout(last, loop, m, st), True{}, seen, st)) == eval_out(h, meval(last, loop, MUntil{MConst{True{}}, m}, 0n, 1n+fp, 0n, mout(last, loop, m, _), True{}, seen, st)) : Bool}
              scan_ev_eq_until_go(last, loop, m, 1n+fp, 0n, mout(last, loop, m, st), True{}, {==}, seen, st)
        case 0n:
          match f1 f2:
            case True{} _: {==}
            case False{} False{}: Logic.false_eq_true_absurd(hf2, {eval_out(mslots(last, m), meval(last, loop, MEventually{m}, 0n, 1n+fp, 0n, False{}, False{}, seen, st)) == False{} : Bool})
            case False{} True{}:
              +h = mslots(last, m)
              +code = encode_mstate(last, h, st)
              %state_right_zero(last, h, st) : {eval_out(h, meval(last, loop, MEventually{m}, 0n, fp, 2n, False{}, False{}, Con{code, seen}, mstep(last, loop, m, st))) == eval_out(h, meval(last, loop, MUntil{MConst{True{}}, m}, 0n, fp, 2n, False{}, False{}, Con{code, seen}, MState{mclock_step(last, loop, mstate_clk(last, h, st)), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, _))})) : Bool}
              scan_ev_eq_until_go(last, loop, m, fp, 2n, False{}, False{}, Unit{}, Con{code, seen}, mstep(last, loop, m, st))
        case 3n+_: {==}

# [proof->req~behavioral-past-verification~1]
def machine_eventually_eq_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +st: MState<last, mslots(last, m)>) ->
    {mout(last, loop, MEventually{m}, st) == mout(last, loop, MUntil{MConst{True{}}, m}, st) : Bool}:
  scan_ev_eq_until_go(last, loop, m, mstate_bound(last, mslots(last, m)), 2n, False{}, False{}, Unit{}, Nil{}, st)

def scan_alw_eq_until_go(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +fuel: Nat, +stage: Nat, +f1: Bool, +f2: Bool, hf2: EqAt0(stage, f2, True{}),
    +seen: List<&2, FinLib.At(mstate_bound(last, mslots(last, m)))>,
    +st: MState<last, mslots(last, m)>) ->
    {eval_out(mslots(last, m), meval(last, loop, MAlways{m}, 0n, fuel, stage, f1, f2, seen, st)) ==
     eval_out(mslots(last, m), meval(last, loop, MUntil{MConst{True{}}, MNot{m}}, 0n, fuel, stage, f1, f2, seen, st)) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+fp:
      match stage:
        case 2n:
          +h = mslots(last, m)
          +in_s = mem_fin(mstate_bound(last, h), encode_mstate(last, h, st), seen)
          scan_alw_eq_until_go(last, loop, m, 1n+fp, 1n, in_s, False{}, Unit{}, seen, st)
        case 1n:
          match f1:
            case True{}: {==}
            case False{}:
              +h = mslots(last, m)
              %state_right_zero(last, h, st) : {eval_out(h, meval(last, loop, MAlways{m}, 0n, 1n+fp, 0n, Bool.not(mout(last, loop, m, st)), True{}, seen, st)) == eval_out(h, meval(last, loop, MUntil{MConst{True{}}, MNot{m}}, 0n, 1n+fp, 0n, Bool.not(mout(last, loop, m, _)), True{}, seen, st)) : Bool}
              scan_alw_eq_until_go(last, loop, m, 1n+fp, 0n, Bool.not(mout(last, loop, m, st)), True{}, {==}, seen, st)
        case 0n:
          match f1 f2:
            case True{} _: {==}
            case False{} False{}: Logic.false_eq_true_absurd(hf2, {eval_out(mslots(last, m), meval(last, loop, MAlways{m}, 0n, 1n+fp, 0n, False{}, False{}, seen, st)) == False{} : Bool})
            case False{} True{}:
              +h = mslots(last, m)
              +code = encode_mstate(last, h, st)
              %state_right_zero(last, h, st) : {eval_out(h, meval(last, loop, MAlways{m}, 0n, fp, 2n, False{}, False{}, Con{code, seen}, mstep(last, loop, m, st))) == eval_out(h, meval(last, loop, MUntil{MConst{True{}}, MNot{m}}, 0n, fp, 2n, False{}, False{}, Con{code, seen}, MState{mclock_step(last, loop, mstate_clk(last, h, st)), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, _))})) : Bool}
              scan_alw_eq_until_go(last, loop, m, fp, 2n, False{}, False{}, Unit{}, Con{code, seen}, mstep(last, loop, m, st))
        case 3n+_: {==}

# [proof->req~behavioral-past-verification~1]
def machine_always_eq_not_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>,
    +st: MState<last, mslots(last, m)>) ->
    {mout(last, loop, MAlways{m}, st) == Bool.not(mout(last, loop, MUntil{MConst{True{}}, MNot{m}}, st)) : Bool}:
  %scan_alw_eq_until_go(last, loop, m, mstate_bound(last, mslots(last, m)), 2n, False{}, False{}, Unit{}, Nil{}, st) : {Bool.not(eval_out(mslots(last, m), meval(last, loop, MAlways{m}, 0n, mstate_bound(last, mslots(last, m)), 2n, False{}, False{}, Nil{}, st))) == Bool.not(_) : Bool}
  {==}

def mrun_state_ev_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun_state(last, loop, MEventually{m}, t) ==
     mrun_state(last, loop, MUntil{MConst{True{}}, m}, t) : MState<last, mslots(last, m)>}:
  match t:
    case 0n: {==}
    case 1n+p:
      +h = mslots(last, m)
      %mrun_state_ev_until(last, loop, m, p) : {mstep(last, loop, m, mrun_state(last, loop, MEventually{m}, p)) == mstep(last, loop, MUntil{MConst{True{}}, m}, _) : MState<last, h>}
      %state_right_zero(last, h, mrun_state(last, loop, MEventually{m}, p)) : {MState{mclock_step(last, loop, mstate_clk(last, h, mrun_state(last, loop, MEventually{m}, p))), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, mrun_state(last, loop, MEventually{m}, p)))} == MState{mclock_step(last, loop, mstate_clk(last, h, mrun_state(last, loop, MEventually{m}, p))), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, _))} : MState<last, h>}
      {==}

# [proof->req~behavioral-past-verification~1]
def mrun_eventually_eq_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MEventually{m}, t) == mrun(last, loop, MUntil{MConst{True{}}, m}, t) : Bool}:
  %mrun_state_ev_until(last, loop, m, t) : {mrun(last, loop, MEventually{m}, t) == mout(last, loop, MUntil{MConst{True{}}, m}, _) : Bool}
  machine_eventually_eq_until(last, loop, m, mrun_state(last, loop, MEventually{m}, t))

def mrun_state_alw_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun_state(last, loop, MAlways{m}, t) ==
     mrun_state(last, loop, MUntil{MConst{True{}}, MNot{m}}, t) : MState<last, mslots(last, m)>}:
  match t:
    case 0n: {==}
    case 1n+p:
      +h = mslots(last, m)
      %mrun_state_alw_until(last, loop, m, p) : {mstep(last, loop, m, mrun_state(last, loop, MAlways{m}, p)) == mstep(last, loop, MUntil{MConst{True{}}, MNot{m}}, _) : MState<last, h>}
      %state_right_zero(last, h, mrun_state(last, loop, MAlways{m}, p)) : {MState{mclock_step(last, loop, mstate_clk(last, h, mrun_state(last, loop, MAlways{m}, p))), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, mrun_state(last, loop, MAlways{m}, p)))} == MState{mclock_step(last, loop, mstate_clk(last, h, mrun_state(last, loop, MAlways{m}, p))), eval_next_regs(h, meval(last, loop, m, 1n, 0n, 0n, False{}, False{}, Nil{}, _))} : MState<last, h>}
      {==}

# [proof->req~behavioral-past-verification~1]
def mrun_always_eq_not_until(+last: Nat, +loop: FinLib.At(1n+last), +m: MSpec<last>, +t: Nat) ->
    {mrun(last, loop, MAlways{m}, t) == Bool.not(mrun(last, loop, MUntil{MConst{True{}}, MNot{m}}, t)) : Bool}:
  %mrun_state_alw_until(last, loop, m, t) : {mrun(last, loop, MAlways{m}, t) == Bool.not(mout(last, loop, MUntil{MConst{True{}}, MNot{m}}, _)) : Bool}
  machine_always_eq_not_until(last, loop, m, mrun_state(last, loop, MAlways{m}, t))

# ---------------------------------------------------------------------------
# Law 17: equal_clock_different_past and singleState smoke witnesses
# ---------------------------------------------------------------------------

# Law 17: equal base lasso clocks at t = 1 and t = 2 do not identify histories.
# [proof->req~behavioral-past-verification~1]
def equal_clock_different_past() ->
    Logic.And(
      {mrun_clock(0n, FinLib.ZeroIndex{}, 1n) == mrun_clock(0n, FinLib.ZeroIndex{}, 2n) : MClock<0n>},
      Logic.And(
        {mrun(0n, FinLib.ZeroIndex{}, MPrev{MPrev{MConst{True{}}}}, 1n) == False{} : Bool},
        Logic.And(
          {mrun(0n, FinLib.ZeroIndex{}, MPrev{MPrev{MConst{True{}}}}, 2n) == True{} : Bool},
          {mrun(0n, FinLib.ZeroIndex{}, MEventually{MPrev{MPrev{MConst{True{}}}}}, 0n) == True{} : Bool}))):
  ({==}, ({==}, ({==}, {==})))

# Smoke witnesses matching PastIntegrationExamples.lean on singleState (t = 0, 1, 2).
# [proof->req~behavioral-past-verification~1]
def single_state_smoke_witnesses() ->
    Logic.And(
      {mrun(0n, FinLib.ZeroIndex{}, MPrev{MPrev{MConst{True{}}}}, 0n) == False{} : Bool},
      Logic.And(
        {mrun(0n, FinLib.ZeroIndex{}, MEventually{MPrev{MPrev{MConst{True{}}}}}, 1n) == True{} : Bool},
        Logic.And(
          {mrun(0n, FinLib.ZeroIndex{}, MEventually{MPrev{MPrev{MConst{True{}}}}}, 2n) == True{} : Bool},
          Logic.And(
            {mrun(0n, FinLib.ZeroIndex{}, MAlways{MNot{MPrev{MPrev{MConst{True{}}}}}}, 0n) == False{} : Bool},
            Logic.And(
              {mrun(0n, FinLib.ZeroIndex{}, MSince{MConst{True{}}, MPrev{MConst{True{}}}}, 0n) == False{} : Bool},
              Logic.And(
                {mrun(0n, FinLib.ZeroIndex{}, MSince{MConst{True{}}, MPrev{MConst{True{}}}}, 1n) == True{} : Bool},
                Logic.And(
                  {mrun(0n, FinLib.ZeroIndex{}, MSince{MConst{True{}}, MPrev{MConst{True{}}}}, 2n) == True{} : Bool},
                  {mrun(0n, FinLib.ZeroIndex{}, MPrev{MEventually{MConst{True{}}}}, 1n) == True{} : Bool}))))))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))
