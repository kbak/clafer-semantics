import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace

# Finite lassos, raw-lasso admission, predecessor-bearing lasso clocks,
# lifetime boundary agreement, and finite-vs-unfolded validation equivalence.
# Behavioral paper §5 Definitions 2–5 / §6.2, amended by T1/T7/T13.
# Canonical Lean references: Clafer/Behavioral/{Lasso,LassoValidation}.lean.

# ---------------------------------------------------------------------------
# Maybe and Bool helpers
# ---------------------------------------------------------------------------

def is_none_at(-n: Nat, +m: Maybe<&2, FinLib.At(n)>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def is_none_trace(-nc: Nat, -nu: Nat, -last: Nat,
    +m: Maybe<&2, Trace.LassoTrace<nc, nu, last>>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def maybe_unwrap(-A: Data, +d: A, +m: Maybe<&2, A>) -> A:
  match m:
    case None{}: d
    case Some{v}: v

def maybe_some_inj(-A: Data, +x: A, +y: A,
    h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => maybe_unwrap(A, x, m), Some{x}, Some{y}, h)

def MaybeIsNone(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def maybe_none_some_empty(-A: Data, +x: A,
    h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %h : MaybeIsNone(A, _)
  Unit{}

def maybe_none_some_absurd(-A: Data, +x: A,
    h: {None{} == Some{x} : Maybe<&2, A>}, -R: Type) -> R:
  Empty.absurd(R, maybe_none_some_empty(A, x, h))

def bool_and_true_r(+b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_and_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.and(a1, b1), Bool.and(a2, b1), Bool.and(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.and(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Bool.and(a2, y), b1, b2, eb))

# ---------------------------------------------------------------------------
# Raw lassos, checked loop indexing, and admission (Lasso.lean / LassoValidation.lean)
# ---------------------------------------------------------------------------

# Raw decoded lasso carrying an unchecked loop index and a metadata consistency
# flag (`meta_ok`, capturing per-frame head/parent stability against `ids`).
# [impl->req~behavioral-lassos~1]
type RawLasso<-nc: Nat, -nu: Nat, -nstates: Nat> is Data:
  RawLasso{
    +ids: Trace.Identities<nc, nu>,
    +loop_idx: Nat,
    +meta_ok: Bool,
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), nstates),
    +deref: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc), nstates)
  }

def raw_ids(-nc: Nat, -nu: Nat, -nstates: Nat,
    r: RawLasso<nc, nu, nstates>) -> Trace.Identities<nc, nu>:
  match r:
    case RawLasso{ids, _, _, _, _}: ids

def raw_loop_idx(-nc: Nat, -nu: Nat, -nstates: Nat,
    r: RawLasso<nc, nu, nstates>) -> Nat:
  match r:
    case RawLasso{_, lp, _, _, _}: lp

def raw_meta_ok(-nc: Nat, -nu: Nat, -nstates: Nat,
    r: RawLasso<nc, nu, nstates>) -> Bool:
  match r:
    case RawLasso{_, _, mok, _, _}: mok

def raw_live(-nc: Nat, -nu: Nat, -nstates: Nat,
    r: RawLasso<nc, nu, nstates>) -> FinLib.Vec(FinLib.Vec(Bool, nu), nstates):
  match r:
    case RawLasso{_, _, _, lv, _}: lv

def raw_deref(-nc: Nat, -nu: Nat, -nstates: Nat,
    r: RawLasso<nc, nu, nstates>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc), nstates):
  match r:
    case RawLasso{_, _, _, _, dr}: dr

# Helper for checking repeated per-frame head and parent tables against `ids`
# (Clafer/Behavioral/LassoValidation.lean::RawLasso.metadata).
def vec_bool_eq(+n: Nat, +a: FinLib.Vec(Bool, n), +b: FinLib.Vec(Bool, n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(Logic.bool_eq(ha, hb), vec_bool_eq(p, ta, tb))

def mat_bool_eq(+m: Nat, +nu: Nat,
    +a: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +b: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ra, ta} FinLib.Cell{rb, tb}:
          Bool.and(vec_bool_eq(nu, ra, rb), mat_bool_eq(p, nu, ta, tb))

def vec_maybe_fin_eq(+nu: Nat, +m: Nat,
    +a: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m),
    +b: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          Bool.and(MCS.maybe_fin_eq(nu, ha, hb), vec_maybe_fin_eq(nu, p, ta, tb))

# [impl->req~behavioral-lassos~1]
def frames_meta_ok(+nc: Nat, +nu: Nat, +nstates: Nat,
    +ids: Trace.Identities<nc, nu>,
    +frame_heads: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nc), nstates),
    +frame_parents: FinLib.Vec(FinLib.Vec(Maybe<&2, FinLib.At(nu)>, nu), nstates)) -> Bool:
  match nstates:
    case 0n: True{}
    case 1n+p:
      match frame_heads frame_parents:
        case FinLib.Cell{hd, thd} FinLib.Cell{par, tpar}:
          Bool.and(
            Bool.and(
              mat_bool_eq(nc, nu, hd, Trace.ids_head(nc, nu, ids)),
              vec_maybe_fin_eq(nu, nu, par, Trace.ids_parent(nc, nu, ids))),
            frames_meta_ok(nc, nu, p, ids, thd, tpar))

def lift_loop_index(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) ->
    Maybe<&2, FinLib.At(1n+p)>:
  match m:
    case None{}: None{}
    case Some{idx}: Some{FinLib.NextIndex{idx}}

# Range-checked loop index conversion (Clafer/Behavioral/Lasso.lean::Lasso.loopIndex).
# [impl->req~behavioral-lassos~1]
def loop_index(+nstates: Nat, +i: Nat) -> Maybe<&2, FinLib.At(nstates)>:
  match nstates i:
    case 0n _: None{}
    case 1n+_ 0n: Some{FinLib.ZeroIndex{}}
    case 1n+p 1n+ip: lift_loop_index(p, loop_index(p, ip))

def raw_admit_step(-nc: Nat, -nu: Nat, -last: Nat,
    +ids: Trace.Identities<nc, nu>, +meta_ok: Bool,
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +deref: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc), 1n+last),
    +mlp: Maybe<&2, FinLib.At(1n+last)>) ->
    Maybe<&2, Trace.LassoTrace<nc, nu, last>>:
  match meta_ok mlp:
    case _ None{}: None{}
    case False{} Some{_}: None{}
    case True{} Some{lp}: Some{Trace.LassoTrace{ids, lp, live, deref}}

# Admission of a nonempty raw lasso (Clafer/Behavioral/LassoValidation.lean::RawLasso.admit).
# [impl->req~behavioral-lassos~1]
def raw_admit(+nc: Nat, +nu: Nat, +last: Nat,
    +r: RawLasso<nc, nu, 1n+last>) ->
    Maybe<&2, Trace.LassoTrace<nc, nu, last>>:
  match r:
    case RawLasso{ids, loop_idx, meta_ok, live, deref}:
      raw_admit_step(nc, nu, last, ids, meta_ok, live, deref, loop_index(1n+last, loop_idx))

# ---------------------------------------------------------------------------
# Law 1: loop_index_none_iff (and roundtrip to fin_to_nat)
# ---------------------------------------------------------------------------

def is_none_lift_loop_index(-p: Nat, +m: Maybe<&2, FinLib.At(p)>) ->
    {is_none_at(1n+p, lift_loop_index(p, m)) == is_none_at(p, m) : Bool}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

# [proof->req~behavioral-lassos~1]
def loop_index_none_iff(+nstates: Nat, +i: Nat) ->
    {is_none_at(nstates, loop_index(nstates, i)) == NatLib.is_le(nstates, i) : Bool}:
  match nstates i:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+ip:
      Equal.trans(Bool,
        is_none_at(1n+p, lift_loop_index(p, loop_index(p, ip))),
        is_none_at(p, loop_index(p, ip)),
        NatLib.is_le(p, ip),
        is_none_lift_loop_index(p, loop_index(p, ip)),
        loop_index_none_iff(p, ip))

# [proof->req~behavioral-lassos~1]
def loop_index_fin_to_nat(+n: Nat, +i: FinLib.At(n)) ->
    {loop_index(n, FinLib.fin_to_nat(n, i)) == Some{i} : Maybe<&2, FinLib.At(n)>}:
  match n:
    case 0n:
      Empty.absurd(
        {loop_index(0n, FinLib.fin_to_nat(0n, i)) == Some{i} : Maybe<&2, FinLib.At(0n)>}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.cong(Maybe<&2, FinLib.At(p)>, Maybe<&2, FinLib.At(1n+p)>,
            m => lift_loop_index(p, m),
            loop_index(p, FinLib.fin_to_nat(p, j)), Some{j},
            loop_index_fin_to_nat(p, j))

type LoopPrev<-p: Nat, -ip: Nat, -idx: FinLib.At(1n+p)> is Data:
  LoopPrev{
    +j: FinLib.At(p),
    +hj: {loop_index(p, ip) == Some{j} : Maybe<&2, FinLib.At(p)>},
    +eidx: {FinLib.NextIndex{j} == idx : FinLib.At(1n+p)}
  }

def loop_prev_j(-p: Nat, -ip: Nat, -idx: FinLib.At(1n+p),
    lp: LoopPrev<p, ip, idx>) -> FinLib.At(p):
  match lp:
    case LoopPrev{j, _, _}: j

def loop_prev_hj(-p: Nat, -ip: Nat, -idx: FinLib.At(1n+p),
    lp: LoopPrev<p, ip, idx>) ->
    {loop_index(p, ip) == Some{loop_prev_j(p, ip, idx, lp)} : Maybe<&2, FinLib.At(p)>}:
  match lp:
    case LoopPrev{_, hj, _}: hj

def loop_prev_eidx(-p: Nat, -ip: Nat, -idx: FinLib.At(1n+p),
    lp: LoopPrev<p, ip, idx>) ->
    {FinLib.NextIndex{loop_prev_j(p, ip, idx, lp)} == idx : FinLib.At(1n+p)}:
  match lp:
    case LoopPrev{_, _, eidx}: eidx

def loop_index_pred_some(+p: Nat, +ip: Nat, +idx: FinLib.At(1n+p),
    +m: Maybe<&2, FinLib.At(p)>,
    +hm: {loop_index(p, ip) == m : Maybe<&2, FinLib.At(p)>},
    +h: {lift_loop_index(p, m) == Some{idx} : Maybe<&2, FinLib.At(1n+p)>}) ->
    LoopPrev<p, ip, idx>:
  match m:
    case None{}:
      maybe_none_some_absurd(FinLib.At(1n+p), idx, h, LoopPrev<p, ip, idx>)
    case Some{j}:
      LoopPrev{j, hm, maybe_some_inj(FinLib.At(1n+p), FinLib.NextIndex{j}, idx, h)}

# [proof->req~behavioral-lassos~1]
def loop_index_to_nat(+nstates: Nat, +i: Nat, +idx: FinLib.At(nstates),
    +h: {loop_index(nstates, i) == Some{idx} : Maybe<&2, FinLib.At(nstates)>}) ->
    {FinLib.fin_to_nat(nstates, idx) == i : Nat}:
  match nstates i:
    case 0n _:
      maybe_none_some_absurd(FinLib.At(0n), idx, h,
        {FinLib.fin_to_nat(0n, idx) == i : Nat})
    case 1n+p 0n:
      +eidx: {FinLib.ZeroIndex{} == idx : FinLib.At(1n+p)} =
        maybe_some_inj(FinLib.At(1n+p), FinLib.ZeroIndex{}, idx, h)
      %eidx : {FinLib.fin_to_nat(1n+p, _) == 0n : Nat}
      {==}
    case 1n+p 1n+ip:
      +lp: LoopPrev<p, ip, idx> = loop_index_pred_some(p, ip, idx, loop_index(p, ip), {==}, h)
      +j: FinLib.At(p) = loop_prev_j(p, ip, idx, lp)
      %loop_prev_eidx(p, ip, idx, lp) : {FinLib.fin_to_nat(1n+p, _) == 1n+ip : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, FinLib.fin_to_nat(p, j), ip,
        loop_index_to_nat(p, ip, j, loop_prev_hj(p, ip, idx, lp)))

# ---------------------------------------------------------------------------
# Law 2: raw_admit_none_iff
# ---------------------------------------------------------------------------

def is_none_raw_admit_step(-nc: Nat, -nu: Nat, -last: Nat,
    +ids: Trace.Identities<nc, nu>, +meta_ok: Bool,
    +live: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +deref: FinLib.Vec(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc), 1n+last),
    +mlp: Maybe<&2, FinLib.At(1n+last)>) ->
    {is_none_trace(nc, nu, last, raw_admit_step(nc, nu, last, ids, meta_ok, live, deref, mlp)) ==
     Bool.or(is_none_at(1n+last, mlp), Bool.not(meta_ok)) : Bool}:
  match meta_ok mlp:
    case False{} None{}: {==}
    case True{} None{}: {==}
    case False{} Some{_}: {==}
    case True{} Some{_}: {==}

# [proof->req~behavioral-lassos~1]
def raw_admit_none_iff(+nc: Nat, +nu: Nat, +last: Nat,
    +r: RawLasso<nc, nu, 1n+last>) ->
    {is_none_trace(nc, nu, last, raw_admit(nc, nu, last, r)) ==
     Bool.or(NatLib.is_le(1n+last, raw_loop_idx(nc, nu, 1n+last, r)),
       Bool.not(raw_meta_ok(nc, nu, 1n+last, r))) : Bool}:
  match r:
    case RawLasso{ids, loop_idx, meta_ok, live, deref}:
      Equal.trans(Bool,
        is_none_trace(nc, nu, last,
          raw_admit_step(nc, nu, last, ids, meta_ok, live, deref, loop_index(1n+last, loop_idx))),
        Bool.or(is_none_at(1n+last, loop_index(1n+last, loop_idx)), Bool.not(meta_ok)),
        Bool.or(NatLib.is_le(1n+last, loop_idx), Bool.not(meta_ok)),
        is_none_raw_admit_step(nc, nu, last, ids, meta_ok, live, deref,
          loop_index(1n+last, loop_idx)),
        Equal.cong(Bool, Bool, b => Bool.or(b, Bool.not(meta_ok)),
          is_none_at(1n+last, loop_index(1n+last, loop_idx)),
          NatLib.is_le(1n+last, loop_idx),
          loop_index_none_iff(1n+last, loop_idx)))

# ---------------------------------------------------------------------------
# Predecessor-bearing finite lasso clock (Clafer/Behavioral/Lasso.lean::Clock)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-lassos~1]
type LClock<-last: Nat> is Data:
  LClock{
    +cur: FinLib.At(1n+last),
    +prev: Maybe<&2, FinLib.At(1n+last)>
  }

def lclock_cur(-last: Nat, c: LClock<last>) -> FinLib.At(1n+last):
  match c:
    case LClock{cur, _}: cur

def lclock_prev(-last: Nat, c: LClock<last>) -> Maybe<&2, FinLib.At(1n+last)>:
  match c:
    case LClock{_, prev}: prev

def lclock_eq(+last: Nat, +a: LClock<last>, +b: LClock<last>) -> Bool:
  match a b:
    case LClock{ca, pa} LClock{cb, pb}:
      Bool.and(FinLib.fin_eq(1n+last, ca, cb), MCS.maybe_fin_eq(1n+last, pa, pb))

# [impl->req~behavioral-lassos~1]
def clock_start(+last: Nat) -> LClock<last>:
  LClock{FinLib.ZeroIndex{}, None{}}

# [impl->req~behavioral-lassos~1]
def clock_step(+last: Nat, +loop: FinLib.At(1n+last), +c: LClock<last>) -> LClock<last>:
  match c:
    case LClock{cur, _}:
      LClock{Trace.slot_step(last, loop, cur), Some{cur}}

# [impl->req~behavioral-lassos~1]
def clock_iter(+last: Nat, +loop: FinLib.At(1n+last), +k: Nat, +c: LClock<last>) -> LClock<last>:
  match k:
    case 0n: c
    case 1n+kp: clock_step(last, loop, clock_iter(last, loop, kp, c))

# [impl->req~behavioral-lassos~1]
def lasso_clock(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) -> LClock<last>:
  clock_iter(last, loop, t, clock_start(last))

def clock_step_cur(+last: Nat, +loop: FinLib.At(1n+last), +c: LClock<last>) ->
    {lclock_cur(last, clock_step(last, loop, c)) ==
     Trace.slot_step(last, loop, lclock_cur(last, c)) : FinLib.At(1n+last)}:
  match c:
    case LClock{_, _}: {==}

# [proof->req~behavioral-lassos~1]
def lasso_clock_cur(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat) ->
    {lclock_cur(last, lasso_clock(last, loop, t)) == Trace.slot_at(last, loop, t) :
     FinLib.At(1n+last)}:
  match t:
    case 0n: {==}
    case 1n+p:
      Equal.trans(FinLib.At(1n+last),
        lclock_cur(last, clock_step(last, loop, lasso_clock(last, loop, p))),
        Trace.slot_step(last, loop, lclock_cur(last, lasso_clock(last, loop, p))),
        Trace.slot_step(last, loop, Trace.slot_at(last, loop, p)),
        clock_step_cur(last, loop, lasso_clock(last, loop, p)),
        Equal.cong(FinLib.At(1n+last), FinLib.At(1n+last),
          x => Trace.slot_step(last, loop, x),
          lclock_cur(last, lasso_clock(last, loop, p)),
          Trace.slot_at(last, loop, p),
          lasso_clock_cur(last, loop, p)))

# ---------------------------------------------------------------------------
# Law 3: lasso_clock_first (first pass visits every slot i at time fin_to_nat(i))
# ---------------------------------------------------------------------------

def lift_fin_succ_eq_lift_loop(-p: Nat, +m: Maybe<&2, FinLib.At(1n+p)>) ->
    {Trace.lift_fin_succ_opt(p, m) == lift_loop_index(1n+p, m) :
     Maybe<&2, FinLib.At(1n+(1n+p))>}:
  match m:
    case None{}: {==}
    case Some{_}: {==}

def fin_succ_opt_loop_index(+last: Nat, +t: Nat, +x: FinLib.At(1n+last),
    +hx: {loop_index(1n+last, t) == Some{x} : Maybe<&2, FinLib.At(1n+last)>}) ->
    {Trace.fin_succ_opt(last, x) == loop_index(1n+last, 1n+t) :
     Maybe<&2, FinLib.At(1n+last)>}:
  match last t:
    case 0n 0n:
      +ex: {FinLib.ZeroIndex{} == x : FinLib.At(1n)} =
        maybe_some_inj(FinLib.At(1n), FinLib.ZeroIndex{}, x, hx)
      %ex : {Trace.fin_succ_opt(0n, _) == None{} : Maybe<&2, FinLib.At(1n)>}
      {==}
    case 0n 1n+_:
      maybe_none_some_absurd(FinLib.At(1n), x, hx,
        {Trace.fin_succ_opt(0n, x) == None{} : Maybe<&2, FinLib.At(1n)>})
    case 1n+p 0n:
      +ex: {FinLib.ZeroIndex{} == x : FinLib.At(1n+(1n+p))} =
        maybe_some_inj(FinLib.At(1n+(1n+p)), FinLib.ZeroIndex{}, x, hx)
      %ex : {Trace.fin_succ_opt(1n+p, _) ==
             Some{FinLib.NextIndex{FinLib.ZeroIndex{}}} :
             Maybe<&2, FinLib.At(1n+(1n+p))>}
      {==}
    case 1n+p 1n+tp:
      +lp: LoopPrev<1n+p, tp, x> =
        loop_index_pred_some(1n+p, tp, x, loop_index(1n+p, tp), {==}, hx)
      +y: FinLib.At(1n+p) = loop_prev_j(1n+p, tp, x, lp)
      %loop_prev_eidx(1n+p, tp, x, lp) :
        {Trace.fin_succ_opt(1n+p, _) == loop_index(1n+(1n+p), 1n+(1n+tp)) :
         Maybe<&2, FinLib.At(1n+(1n+p))>}
      Equal.trans(Maybe<&2, FinLib.At(1n+(1n+p))>,
        Trace.lift_fin_succ_opt(p, Trace.fin_succ_opt(p, y)),
        lift_loop_index(1n+p, Trace.fin_succ_opt(p, y)),
        lift_loop_index(1n+p, loop_index(1n+p, 1n+tp)),
        lift_fin_succ_eq_lift_loop(p, Trace.fin_succ_opt(p, y)),
        Equal.cong(Maybe<&2, FinLib.At(1n+p)>, Maybe<&2, FinLib.At(1n+(1n+p))>,
          r => lift_loop_index(1n+p, r),
          Trace.fin_succ_opt(p, y), loop_index(1n+p, 1n+tp),
          fin_succ_opt_loop_index(p, tp, y, loop_prev_hj(1n+p, tp, x, lp))))

def loop_index_pred_absurd(+n: Nat, +tp: Nat, +x: FinLib.At(n),
    +hsucc: {loop_index(n, 1n+tp) == Some{x} : Maybe<&2, FinLib.At(n)>},
    +hnone: {loop_index(n, tp) == None{} : Maybe<&2, FinLib.At(n)>}, -R: Type) -> R:
  +hle_tp: NatLib.Le(n, tp) =
    Equal.trans(Bool, NatLib.is_le(n, tp), is_none_at(n, loop_index(n, tp)), True{},
      Equal.sym(Bool, is_none_at(n, loop_index(n, tp)), NatLib.is_le(n, tp),
        loop_index_none_iff(n, tp)),
      Equal.cong(Maybe<&2, FinLib.At(n)>, Bool, m => is_none_at(n, m),
        loop_index(n, tp), None{}, hnone))
  +hle_succ: NatLib.Le(n, 1n+tp) = Span.le_step_r(n, tp, hle_tp)
  +hfalse: {NatLib.is_le(n, 1n+tp) == False{} : Bool} =
    Equal.trans(Bool, NatLib.is_le(n, 1n+tp), is_none_at(n, loop_index(n, 1n+tp)), False{},
      Equal.sym(Bool, is_none_at(n, loop_index(n, 1n+tp)), NatLib.is_le(n, 1n+tp),
        loop_index_none_iff(n, 1n+tp)),
      Equal.cong(Maybe<&2, FinLib.At(n)>, Bool, m => is_none_at(n, m),
        loop_index(n, 1n+tp), Some{x}, hsucc))
  Logic.bool_absurd(
    Equal.trans(Bool, True{}, NatLib.is_le(n, 1n+tp), False{},
      Equal.sym(Bool, NatLib.is_le(n, 1n+tp), True{}, hle_succ), hfalse), R)

type PredSlot<-n: Nat, -tp: Nat> is Data:
  PredSlot{
    +y: FinLib.At(n),
    +hy: {loop_index(n, tp) == Some{y} : Maybe<&2, FinLib.At(n)>}
  }

def pred_slot_y(-n: Nat, -tp: Nat, ps: PredSlot<n, tp>) -> FinLib.At(n):
  match ps:
    case PredSlot{y, _}: y

def pred_slot_hy(-n: Nat, -tp: Nat, ps: PredSlot<n, tp>) ->
    {loop_index(n, tp) == Some{pred_slot_y(n, tp, ps)} : Maybe<&2, FinLib.At(n)>}:
  match ps:
    case PredSlot{_, hy}: hy

def loop_index_pred_exists(+n: Nat, +tp: Nat, +x: FinLib.At(n),
    +hsucc: {loop_index(n, 1n+tp) == Some{x} : Maybe<&2, FinLib.At(n)>},
    +m: Maybe<&2, FinLib.At(n)>,
    +hm: {loop_index(n, tp) == m : Maybe<&2, FinLib.At(n)>}) -> PredSlot<n, tp>:
  match m:
    case None{}: loop_index_pred_absurd(n, tp, x, hsucc, hm, PredSlot<n, tp>)
    case Some{y}: PredSlot{y, hm}

def slot_at_of_loop_index(+last: Nat, +loop: FinLib.At(1n+last),
    +t: Nat, +x: FinLib.At(1n+last),
    +hx: {loop_index(1n+last, t) == Some{x} : Maybe<&2, FinLib.At(1n+last)>}) ->
    {Trace.slot_at(last, loop, t) == x : FinLib.At(1n+last)}:
  match t:
    case 0n:
      maybe_some_inj(FinLib.At(1n+last), FinLib.ZeroIndex{}, x, hx)
    case 1n+tp:
      +ps: PredSlot<1n+last, tp> =
        loop_index_pred_exists(1n+last, tp, x, hx, loop_index(1n+last, tp), {==})
      +y: FinLib.At(1n+last) = pred_slot_y(1n+last, tp, ps)
      +hy: {loop_index(1n+last, tp) == Some{y} : Maybe<&2, FinLib.At(1n+last)>} =
        pred_slot_hy(1n+last, tp, ps)
      +hslot: {Trace.slot_at(last, loop, tp) == y : FinLib.At(1n+last)} =
        slot_at_of_loop_index(last, loop, tp, y, hy)
      +hsucc: {Trace.fin_succ_opt(last, y) == Some{x} : Maybe<&2, FinLib.At(1n+last)>} =
        Equal.trans(Maybe<&2, FinLib.At(1n+last)>,
          Trace.fin_succ_opt(last, y), loop_index(1n+last, 1n+tp), Some{x},
          fin_succ_opt_loop_index(last, tp, y, hy), hx)
      Equal.trans(FinLib.At(1n+last),
        Trace.slot_step(last, loop, Trace.slot_at(last, loop, tp)),
        Trace.slot_step(last, loop, y), x,
        Equal.cong(FinLib.At(1n+last), FinLib.At(1n+last),
          u => Trace.slot_step(last, loop, u),
          Trace.slot_at(last, loop, tp), y, hslot),
        Equal.cong(Maybe<&2, FinLib.At(1n+last)>, FinLib.At(1n+last),
          r => Trace.slot_step_from(last, loop, r),
          Trace.fin_succ_opt(last, y), Some{x}, hsucc))

# [proof->req~behavioral-lassos~1]
def slot_at_fin(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(1n+last)) ->
    {Trace.slot_at(last, loop, FinLib.fin_to_nat(1n+last, i)) == i : FinLib.At(1n+last)}:
  slot_at_of_loop_index(last, loop, FinLib.fin_to_nat(1n+last, i), i,
    loop_index_fin_to_nat(1n+last, i))

# [proof->req~behavioral-lassos~1]
def lasso_clock_first(+last: Nat, +loop: FinLib.At(1n+last), +i: FinLib.At(1n+last)) ->
    {lclock_cur(last, lasso_clock(last, loop, FinLib.fin_to_nat(1n+last, i))) == i :
     FinLib.At(1n+last)}:
  Equal.trans(FinLib.At(1n+last),
    lclock_cur(last, lasso_clock(last, loop, FinLib.fin_to_nat(1n+last, i))),
    Trace.slot_at(last, loop, FinLib.fin_to_nat(1n+last, i)), i,
    lasso_clock_cur(last, loop, FinLib.fin_to_nat(1n+last, i)),
    slot_at_fin(last, loop, i))

# ---------------------------------------------------------------------------
# Law 4: lasso_clock_add
# ---------------------------------------------------------------------------

# [proof->req~behavioral-lassos~1]
def lasso_clock_add(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat, +k: Nat) ->
    {lasso_clock(last, loop, Nat.add(t, k)) ==
     clock_iter(last, loop, k, lasso_clock(last, loop, t)) : LClock<last>}:
  match k:
    case 0n:
      Equal.cong(Nat, LClock<last>, u => lasso_clock(last, loop, u),
        Nat.add(t, 0n), t, NatLib.add_zero_r(t))
    case 1n+kp:
      Equal.trans(LClock<last>,
        lasso_clock(last, loop, Nat.add(t, 1n+kp)),
        lasso_clock(last, loop, 1n+Nat.add(t, kp)),
        clock_step(last, loop, clock_iter(last, loop, kp, lasso_clock(last, loop, t))),
        Equal.cong(Nat, LClock<last>, u => lasso_clock(last, loop, u),
          Nat.add(t, 1n+kp), 1n+Nat.add(t, kp), NatLib.add_succ_r(t, kp)),
        Equal.cong(LClock<last>, LClock<last>, c => clock_step(last, loop, c),
          lasso_clock(last, loop, Nat.add(t, kp)),
          clock_iter(last, loop, kp, lasso_clock(last, loop, t)),
          lasso_clock_add(last, loop, t, kp)))

# ---------------------------------------------------------------------------
# Clock-indexed starts / ends / parent presence & Law 5
# ---------------------------------------------------------------------------

def live_at_slot(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +s: FinLib.At(1n+last), +x: FinLib.At(nu)) -> Bool:
  FinLib.get(Bool, nu,
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s), x)

def prev_not_live(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +mp: Maybe<&2, FinLib.At(1n+last)>, +x: FinLib.At(nu)) -> Bool:
  match mp:
    case None{}: True{}
    case Some{p}: Bool.not(live_at_slot(nc, nu, last, tr, p, x))

# [impl->req~behavioral-lassos~1]
def clock_starts(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +c: LClock<last>, +x: FinLib.At(nu)) -> Bool:
  match c:
    case LClock{cur, prev}:
      Bool.and(live_at_slot(nc, nu, last, tr, cur, x),
        prev_not_live(nc, nu, last, tr, prev, x))

# [impl->req~behavioral-lassos~1]
def clock_ends(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +c: LClock<last>, +x: FinLib.At(nu)) -> Bool:
  +cur: FinLib.At(1n+last) = lclock_cur(last, c)
  Bool.and(live_at_slot(nc, nu, last, tr, cur, x),
    Bool.not(live_at_slot(nc, nu, last, tr,
      Trace.slot_step(last, Trace.trace_loop(nc, nu, last, tr), cur), x)))

def parent_present_opt(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +mp: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match mp:
    case None{}: False{}
    case Some{p}: FinLib.get(Bool, nu, lv, p)

def parent_present_on(+nc: Nat, +nu: Nat, +ids: Trace.Identities<nc, nu>,
    +lv: FinLib.Vec(Bool, nu), +x: FinLib.At(nu)) -> Bool:
  Bool.or(
    FinLib.fin_eq(nu, x, Trace.ids_root(nc, nu, ids)),
    parent_present_opt(nu, lv,
      FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x)))

# Matches Clafer/Behavioral/Lasso.lean::Lasso.parentPresent and Environment.parent_present_sig.
# [impl->req~behavioral-lassos~1]
def clock_parent_present(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>,
    +c: LClock<last>, +x: FinLib.At(nu)) -> Bool:
  parent_present_on(nc, nu, Trace.trace_ids(nc, nu, last, tr),
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last,
      Trace.trace_live(nc, nu, last, tr), lclock_cur(last, c)), x)

# Unfolded parent presence at absolute time t (Trace.ParentPresent).
# [impl->req~behavioral-lassos~1]
def parent_present_at(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat, +x: FinLib.At(nu)) -> Bool:
  parent_present_on(nc, nu, Trace.trace_ids(nc, nu, last, tr),
    Trace.live_mask_at(nc, nu, last, tr, t), x)

def clock_starts_step(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +c: LClock<last>, +x: FinLib.At(nu)) ->
    {clock_starts(nc, nu, last, tr,
       clock_step(last, Trace.trace_loop(nc, nu, last, tr), c), x) ==
     Bool.and(
       live_at_slot(nc, nu, last, tr,
         Trace.slot_step(last, Trace.trace_loop(nc, nu, last, tr), lclock_cur(last, c)), x),
       Bool.not(live_at_slot(nc, nu, last, tr, lclock_cur(last, c), x))) : Bool}:
  match c:
    case LClock{_, _}: {==}

# [proof->req~behavioral-lassos~1]
def clock_starts_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat, +x: FinLib.At(nu)) ->
    {clock_starts(nc, nu, last, tr,
       lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
     Trace.starts_at(nc, nu, last, tr, t, x) : Bool}:
  match t:
    case 0n:
      bool_and_true_r(live_at_slot(nc, nu, last, tr, FinLib.ZeroIndex{}, x))
    case 1n+p:
      +lp: FinLib.At(1n+last) = Trace.trace_loop(nc, nu, last, tr)
      +cp: LClock<last> = lasso_clock(last, lp, p)
      Equal.trans(Bool,
        clock_starts(nc, nu, last, tr, clock_step(last, lp, cp), x),
        Bool.and(
          live_at_slot(nc, nu, last, tr, Trace.slot_step(last, lp, lclock_cur(last, cp)), x),
          Bool.not(live_at_slot(nc, nu, last, tr, lclock_cur(last, cp), x))),
        Bool.and(
          live_at_slot(nc, nu, last, tr, Trace.slot_step(last, lp, Trace.slot_at(last, lp, p)), x),
          Bool.not(live_at_slot(nc, nu, last, tr, Trace.slot_at(last, lp, p), x))),
        clock_starts_step(nc, nu, last, tr, cp, x),
        Equal.cong(FinLib.At(1n+last), Bool,
          s => Bool.and(
            live_at_slot(nc, nu, last, tr, Trace.slot_step(last, lp, s), x),
            Bool.not(live_at_slot(nc, nu, last, tr, s, x))),
          lclock_cur(last, cp), Trace.slot_at(last, lp, p),
          lasso_clock_cur(last, lp, p)))

# [proof->req~behavioral-lassos~1]
def clock_ends_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat, +x: FinLib.At(nu)) ->
    {clock_ends(nc, nu, last, tr,
       lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
     Trace.ends_at(nc, nu, last, tr, t, x) : Bool}:
  +lp: FinLib.At(1n+last) = Trace.trace_loop(nc, nu, last, tr)
  Equal.cong(FinLib.At(1n+last), Bool,
    s => Bool.and(
      live_at_slot(nc, nu, last, tr, s, x),
      Bool.not(live_at_slot(nc, nu, last, tr, Trace.slot_step(last, lp, s), x))),
    lclock_cur(last, lasso_clock(last, lp, t)), Trace.slot_at(last, lp, t),
    lasso_clock_cur(last, lp, t))

# [proof->req~behavioral-lassos~1]
def clock_parent_present_agrees(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat, +x: FinLib.At(nu)) ->
    {clock_parent_present(nc, nu, last, tr,
       lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
     parent_present_at(nc, nu, last, tr, t, x) : Bool}:
  +lp: FinLib.At(1n+last) = Trace.trace_loop(nc, nu, last, tr)
  Equal.cong(FinLib.At(1n+last), Bool,
    s => parent_present_on(nc, nu, Trace.trace_ids(nc, nu, last, tr),
      FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s), x),
    lclock_cur(last, lasso_clock(last, lp, t)), Trace.slot_at(last, lp, t),
    lasso_clock_cur(last, lp, t))

# Law 5: starts, ends, and parentPresent on the finite clock agree with the
# infinite unfolding at every absolute time t.
# [proof->req~behavioral-lassos~1]
def lasso_starts_ends_parent_agree(+nc: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<nc, nu, last>, +t: Nat, +x: FinLib.At(nu)) ->
    Logic.And(
      {clock_starts(nc, nu, last, tr,
         lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
       Trace.starts_at(nc, nu, last, tr, t, x) : Bool},
      Logic.And(
        {clock_ends(nc, nu, last, tr,
           lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
         Trace.ends_at(nc, nu, last, tr, t, x) : Bool},
        {clock_parent_present(nc, nu, last, tr,
           lasso_clock(last, Trace.trace_loop(nc, nu, last, tr), t), x) ==
         parent_present_at(nc, nu, last, tr, t, x) : Bool})):
  (clock_starts_agrees(nc, nu, last, tr, t, x),
   (clock_ends_agrees(nc, nu, last, tr, t, x),
    clock_parent_present_agrees(nc, nu, last, tr, t, x)))

# ---------------------------------------------------------------------------
# Finite lasso checks vs infinite unfolding & Law 6
# ---------------------------------------------------------------------------

# [impl->req~behavioral-lassos~1]
def lasso_checks(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>) -> Bool:
  Trace.trace_valid_bool(nc, nu, last, core, tr)

# [impl->req~behavioral-lassos~1]
def unfolded_valid_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +t: Nat) -> Bool:
  Bool.and(
    Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr)),
    Trace.slot_valid_bool(nc, nu, last, core, tr,
      Trace.slot_at(last, Trace.trace_loop(nc, nu, last, tr), t)))

def unfolded_slots_valid_over(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(
            unfolded_valid_at(nc, nu, last, core, tr, FinLib.fin_to_nat(1n+last, s)),
            unfolded_slots_valid_over(nc, nu, last, core, tr, k, tl))

# [impl->req~behavioral-lassos~1]
def unfolded_valid_all_slots(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>) -> Bool:
  unfolded_slots_valid_over(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last))

# [proof->req~behavioral-lassos~1]
def lasso_valid_to_unfold(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +t: Nat, +h: {lasso_checks(nc, nu, last, core, tr) == True{} : Bool}) ->
    {unfolded_valid_at(nc, nu, last, core, tr, t) == True{} : Bool}:
  +id_ok: Bool = Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr))
  +s: FinLib.At(1n+last) = Trace.slot_at(last, Trace.trace_loop(nc, nu, last, tr), t)
  Logic.and_join(id_ok, Trace.slot_valid_bool(nc, nu, last, core, tr, s),
    Logic.and_left(id_ok,
      Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)), h),
    Trace.trace_valid_slot(nc, nu, last, core, tr, s, h))

def unfolded_slots_eq_all_slots(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +hid: {Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr)) == True{} : Bool},
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) ->
    {unfolded_slots_valid_over(nc, nu, last, core, tr, m, ss) ==
     Trace.all_slots_valid(nc, nu, last, core, tr, m, ss) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          +id_ok: Bool = Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr))
          +lp: FinLib.At(1n+last) = Trace.trace_loop(nc, nu, last, tr)
          +eslot: {Trace.slot_valid_bool(nc, nu, last, core, tr,
                     Trace.slot_at(last, lp, FinLib.fin_to_nat(1n+last, s))) ==
                   Trace.slot_valid_bool(nc, nu, last, core, tr, s) : Bool} =
            Equal.cong(FinLib.At(1n+last), Bool,
              u => Trace.slot_valid_bool(nc, nu, last, core, tr, u),
              Trace.slot_at(last, lp, FinLib.fin_to_nat(1n+last, s)), s,
              slot_at_fin(last, lp, s))
          +ehd: {unfolded_valid_at(nc, nu, last, core, tr, FinLib.fin_to_nat(1n+last, s)) ==
                 Trace.slot_valid_bool(nc, nu, last, core, tr, s) : Bool} =
            Equal.trans(Bool,
              Bool.and(id_ok,
                Trace.slot_valid_bool(nc, nu, last, core, tr,
                  Trace.slot_at(last, lp, FinLib.fin_to_nat(1n+last, s)))),
              Bool.and(True{},
                Trace.slot_valid_bool(nc, nu, last, core, tr, s)),
              Trace.slot_valid_bool(nc, nu, last, core, tr, s),
              bool_and_congr(id_ok, True{},
                Trace.slot_valid_bool(nc, nu, last, core, tr,
                  Trace.slot_at(last, lp, FinLib.fin_to_nat(1n+last, s))),
                Trace.slot_valid_bool(nc, nu, last, core, tr, s),
                hid, eslot),
              {==})
          bool_and_congr(
            unfolded_valid_at(nc, nu, last, core, tr, FinLib.fin_to_nat(1n+last, s)),
            Trace.slot_valid_bool(nc, nu, last, core, tr, s),
            unfolded_slots_valid_over(nc, nu, last, core, tr, k, tl),
            Trace.all_slots_valid(nc, nu, last, core, tr, k, tl),
            ehd,
            unfolded_slots_eq_all_slots(nc, nu, last, core, tr, hid, k, tl))

def lasso_checks_eq_unfolded_step(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +id_b: Bool,
    +hid: {Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr)) == id_b : Bool}) ->
    {lasso_checks(nc, nu, last, core, tr) ==
     unfolded_valid_all_slots(nc, nu, last, core, tr) : Bool}:
  match id_b:
    case False{}:
      +id_ok: Bool = Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr))
      +tail_idx: FinLib.Vec(FinLib.At(1n+last), last) =
        FinLib.vec_map_next(last, last, FinLib.indices(last))
      %Equal.sym(Bool, id_ok, False{}, hid) :
        {Bool.and(_, Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last))) ==
         Bool.and(
           Bool.and(_, Trace.slot_valid_bool(nc, nu, last, core, tr, FinLib.ZeroIndex{})),
           unfolded_slots_valid_over(nc, nu, last, core, tr, last, tail_idx)) : Bool}
      {==}
    case True{}:
      +id_ok: Bool = Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr))
      +elhs: {lasso_checks(nc, nu, last, core, tr) ==
              Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)) : Bool} =
        Equal.cong(Bool, Bool,
          b => Bool.and(b, Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last))),
          id_ok, True{}, hid)
      Equal.trans(Bool,
        lasso_checks(nc, nu, last, core, tr),
        Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)),
        unfolded_valid_all_slots(nc, nu, last, core, tr),
        elhs,
        Equal.sym(Bool,
          unfolded_valid_all_slots(nc, nu, last, core, tr),
          Trace.all_slots_valid(nc, nu, last, core, tr, 1n+last, FinLib.indices(1n+last)),
          unfolded_slots_eq_all_slots(nc, nu, last, core, tr, hid, 1n+last, FinLib.indices(1n+last))))

# [proof->req~behavioral-lassos~1]
def lasso_checks_eq_unfolded_all_slots(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>) ->
    {lasso_checks(nc, nu, last, core, tr) ==
     unfolded_valid_all_slots(nc, nu, last, core, tr) : Bool}:
  lasso_checks_eq_unfolded_step(nc, nu, last, core, tr,
    Trace.identities_valid_bool(nc, nu, core, Trace.trace_ids(nc, nu, last, tr)), {==})

# [proof->req~behavioral-lassos~1]
def unfolded_all_slots_to_lasso_valid(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +hall: {unfolded_valid_all_slots(nc, nu, last, core, tr) == True{} : Bool}) ->
    {lasso_checks(nc, nu, last, core, tr) == True{} : Bool}:
  Equal.trans(Bool,
    lasso_checks(nc, nu, last, core, tr),
    unfolded_valid_all_slots(nc, nu, last, core, tr), True{},
    lasso_checks_eq_unfolded_all_slots(nc, nu, last, core, tr), hall)

# Law 6: finite lasso checks imply unfolded validity at every absolute time t,
# and agree identically with unfolded validity across all first-pass slots.
# [proof->req~behavioral-lassos~1]
def lasso_valid_iff_unfold(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +t: Nat) ->
    Logic.And(
      {Logic.imp_bool(lasso_checks(nc, nu, last, core, tr),
         unfolded_valid_at(nc, nu, last, core, tr, t)) == True{} : Bool},
      {lasso_checks(nc, nu, last, core, tr) ==
       unfolded_valid_all_slots(nc, nu, last, core, tr) : Bool}):
  (Logic.imp_complete(lasso_checks(nc, nu, last, core, tr),
     unfolded_valid_at(nc, nu, last, core, tr, t),
     h => lasso_valid_to_unfold(nc, nu, last, core, tr, t, h)),
   lasso_checks_eq_unfolded_all_slots(nc, nu, last, core, tr))
