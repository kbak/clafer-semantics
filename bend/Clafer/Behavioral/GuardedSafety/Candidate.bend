import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS

# Pure executable 1-step guarded-safety evaluators (zero proofs) for the #433 slice.
# ALL laws in LAWS.bend and ALL observations in Comparison.bend target these sole
# evaluators directly; the mutation gate in bend/check.py mutates the `OSNext`
# branch of `next_denote_step` inside `eval_os_denote_batch` itself to drop T2
# parent-lifetime cancellation under negative polarity.

def polarity(+pos: Bool, +b: Bool) -> Bool:
  match pos:
    case True{}: b
    case False{}: Bool.not(b)

def maybe_is_some(+m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def eval_var_pos_opt(+m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{z}: IntLib.int_lt_bool(IntLib.zero(), z)

def eval_pair_lt_opt(+ma: Maybe<&2, IntLib.Integer>, +mb: Maybe<&2, IntLib.Integer>) -> Bool:
  match ma mb:
    case Some{a} Some{b}: IntLib.int_lt_bool(a, b)
    case _ _: False{}

# ---------------------------------------------------------------------------
# 1. Single-state strict Defined, classical Raw, and signed Denote (`IsStateLocal`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def eval_sl_def(+f: GS.SLForm, +env: GS.Env(), +s: GS.AdsState) -> Bool:
  match f:
    case GS.SLTruth{}: True{}
    case GS.SLMrm{}: True{}
    case GS.SLBraking{}: True{}
    case GS.SLVarPos{idx}: maybe_is_some(GS.env_extract(env, idx))
    case GS.SLSpeedLtVar{idx}:
      Bool.and(maybe_is_some(GS.st_speed(s)), maybe_is_some(GS.env_extract(env, idx)))
    case GS.SLVarLtSpeed{idx}:
      Bool.and(maybe_is_some(GS.env_extract(env, idx)), maybe_is_some(GS.st_speed(s)))
    case GS.SLVarLtVar{i, j}:
      Bool.and(maybe_is_some(GS.env_extract(env, i)), maybe_is_some(GS.env_extract(env, j)))
    case GS.SLPAtom{}: True{}
    case GS.SLQAtom{}: True{}
    case GS.SLUndef{}: False{}
    case GS.SLNot{a}: eval_sl_def(a, env, s)
    case GS.SLAnd{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case GS.SLOr{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case GS.SLImp{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case GS.SLIte{c, a, b}:
      Bool.and(eval_sl_def(c, env, s),
        Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s)))

def signed_and(+pos: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.and(at, bt)
    case False{}: Bool.or(af, bf)

def signed_or(+pos: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.or(at, bt)
    case False{}: Bool.and(af, bf)

def signed_imp(+pos: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.or(af, bt)
    case False{}: Bool.and(at, bf)

def signed_iff(+pos: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.and(Bool.or(af, bt), Bool.or(bf, at))
    case False{}: Bool.or(Bool.and(at, bf), Bool.and(bt, af))

def signed_xor(+pos: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.or(Bool.and(at, bf), Bool.and(af, bt))
    case False{}: Bool.and(Bool.or(af, bt), Bool.or(at, bf))

def signed_ite(+pos: Bool, +ct: Bool, +cf: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match pos:
    case True{}: Bool.and(Bool.or(cf, at), Bool.or(ct, bt))
    case False{}: Bool.or(Bool.and(ct, af), Bool.and(cf, bf))

def bool_ite(+c: Bool, +a: Bool, +b: Bool) -> Bool:
  match c:
    case True{}: a
    case False{}: b

# [impl->req~behavioral-k-induction~1]
def eval_sl_raw(+f: GS.SLForm, +env: GS.Env(), +s: GS.AdsState) -> Bool:
  match f:
    case GS.SLTruth{}: True{}
    case GS.SLMrm{}: GS.st_mrm(s)
    case GS.SLBraking{}: GS.st_braking(s)
    case GS.SLVarPos{idx}: eval_var_pos_opt(GS.env_extract(env, idx))
    case GS.SLSpeedLtVar{idx}: eval_pair_lt_opt(GS.st_speed(s), GS.env_extract(env, idx))
    case GS.SLVarLtSpeed{idx}: eval_pair_lt_opt(GS.env_extract(env, idx), GS.st_speed(s))
    case GS.SLVarLtVar{i, j}: eval_pair_lt_opt(GS.env_extract(env, i), GS.env_extract(env, j))
    case GS.SLPAtom{}: GS.st_p(s)
    case GS.SLQAtom{}: GS.st_q(s)
    case GS.SLUndef{}: False{}
    case GS.SLNot{a}: Bool.not(eval_sl_raw(a, env, s))
    case GS.SLAnd{a, b}: Bool.and(eval_sl_raw(a, env, s), eval_sl_raw(b, env, s))
    case GS.SLOr{a, b}: Bool.or(eval_sl_raw(a, env, s), eval_sl_raw(b, env, s))
    case GS.SLImp{a, b}: Logic.imp_bool(eval_sl_raw(a, env, s), eval_sl_raw(b, env, s))
    case GS.SLIte{c, a, b}:
      bool_ite(eval_sl_raw(c, env, s), eval_sl_raw(a, env, s), eval_sl_raw(b, env, s))

# [impl->req~behavioral-k-induction~1]
def eval_sl_denote(+f: GS.SLForm, +pos: Bool, +env: GS.Env(), +s: GS.AdsState) -> Bool:
  match f:
    case GS.SLTruth{}: polarity(pos, True{})
    case GS.SLMrm{}: polarity(pos, GS.st_mrm(s))
    case GS.SLBraking{}: polarity(pos, GS.st_braking(s))
    case GS.SLVarPos{idx}: polarity(pos, eval_var_pos_opt(GS.env_extract(env, idx)))
    case GS.SLSpeedLtVar{idx}: polarity(pos, eval_pair_lt_opt(GS.st_speed(s), GS.env_extract(env, idx)))
    case GS.SLVarLtSpeed{idx}: polarity(pos, eval_pair_lt_opt(GS.env_extract(env, idx), GS.st_speed(s)))
    case GS.SLVarLtVar{i, j}: polarity(pos, eval_pair_lt_opt(GS.env_extract(env, i), GS.env_extract(env, j)))
    case GS.SLPAtom{}: polarity(pos, GS.st_p(s))
    case GS.SLQAtom{}: polarity(pos, GS.st_q(s))
    case GS.SLUndef{}: polarity(pos, False{})
    case GS.SLNot{a}: eval_sl_denote(a, Bool.not(pos), env, s)
    case GS.SLAnd{a, b}:
      signed_and(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case GS.SLOr{a, b}:
      signed_or(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case GS.SLImp{a, b}:
      signed_imp(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case GS.SLIte{c, a, b}:
      signed_ite(pos,
        eval_sl_denote(c, True{}, env, s), eval_sl_denote(c, False{}, env, s),
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))

# ---------------------------------------------------------------------------
# 2. Data-first batch environment helpers for finite-list quantifiers
# ---------------------------------------------------------------------------

def head_bool(+xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> _: h

def list_len_opt(+xs: List<&2, Maybe<&2, IntLib.Integer>>) -> Nat:
  match xs:
    case Nil{}: 0n
    case _ <> t: 1n+list_len_opt(t)

def list_append_env(+xs: List<&2, GS.Env()>, +ys: List<&2, GS.Env()>) -> List<&2, GS.Env()>:
  match xs:
    case Nil{}: ys
    case h <> t: h <> list_append_env(t, ys)

def push_val_all(+v: Maybe<&2, IntLib.Integer>, +envs: List<&2, GS.Env()>) -> List<&2, GS.Env()>:
  match envs:
    case Nil{}: Nil{}
    case e <> rest: (v <> e) <> push_val_all(v, rest)

def extend_one_env(+dom: List<&2, Maybe<&2, IntLib.Integer>>, +env: GS.Env()) -> List<&2, GS.Env()>:
  match dom:
    case Nil{}: Nil{}
    case x <> xs: (x <> env) <> extend_one_env(xs, env)

def flat_extend_envs(+dom: List<&2, Maybe<&2, IntLib.Integer>>, +envs: List<&2, GS.Env()>) -> List<&2, GS.Env()>:
  match envs:
    case Nil{}: Nil{}
    case e <> rest: list_append_env(extend_one_env(dom, e), flat_extend_envs(dom, rest))

def take_bool(+k: Nat, +xs: List<&2, Bool>) -> List<&2, Bool>:
  match k xs:
    case 0n _: Nil{}
    case 1n+_ Nil{}: Nil{}
    case 1n+kp Con{h, t}: h <> take_bool(kp, t)

def drop_bool(+k: Nat, +xs: List<&2, Bool>) -> List<&2, Bool>:
  match k xs:
    case 0n ys: ys
    case 1n+_ Nil{}: Nil{}
    case 1n+kp Con{_, t}: drop_bool(kp, t)

def fold_all_bool(+xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(h, fold_all_bool(t))

def fold_any_bool(+xs: List<&2, Bool>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(h, fold_any_bool(t))

def count_true_bool(+xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{True{}, t}: 1n+count_true_bool(t)
    case Con{False{}, t}: count_true_bool(t)

def eval_quant_raw_chunk(+q: GS.QuantKind, +chunk: List<&2, Bool>) -> Bool:
  match q:
    case GS.QAll{}: fold_all_bool(chunk)
    case GS.QSome{}: fold_any_bool(chunk)
    case GS.QNo{}: Bool.not(fold_any_bool(chunk))
    case GS.QOne{}: NatLib.nat_eq(count_true_bool(chunk), 1n)
    case GS.QLone{}: NatLib.is_le(count_true_bool(chunk), 1n)

def reduce_chunks_all(+k: Nat, +envs: List<&2, GS.Env()>, +bs: List<&2, Bool>) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case _ <> rest:
      fold_all_bool(take_bool(k, bs)) <> reduce_chunks_all(k, rest, drop_bool(k, bs))

def reduce_chunks_any(+k: Nat, +envs: List<&2, GS.Env()>, +bs: List<&2, Bool>) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case _ <> rest:
      fold_any_bool(take_bool(k, bs)) <> reduce_chunks_any(k, rest, drop_bool(k, bs))

def reduce_chunks_quant_raw(+q: GS.QuantKind, +k: Nat, +envs: List<&2, GS.Env()>,
    +bs: List<&2, Bool>) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case _ <> rest:
      eval_quant_raw_chunk(q, take_bool(k, bs)) <> reduce_chunks_quant_raw(q, k, rest, drop_bool(k, bs))

def zip_and_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Con{a, ta} Con{b, tb}: Bool.and(a, b) <> zip_and_bool(ta, tb)
    case _ _: Nil{}

def zip_or_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Con{a, ta} Con{b, tb}: Bool.or(a, b) <> zip_or_bool(ta, tb)
    case _ _: Nil{}

def zip_imp_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Con{a, ta} Con{b, tb}: Logic.imp_bool(a, b) <> zip_imp_bool(ta, tb)
    case _ _: Nil{}

def zip_iff_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Con{a, ta} Con{b, tb}: Logic.bool_eq(a, b) <> zip_iff_bool(ta, tb)
    case _ _: Nil{}

def zip_xor_bool(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Con{a, ta} Con{b, tb}: Bool.not(Logic.bool_eq(a, b)) <> zip_xor_bool(ta, tb)
    case _ _: Nil{}

def zip_ite_raw_bool(+cs: List<&2, Bool>, +xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match cs xs ys:
    case Con{c, tc} Con{a, ta} Con{b, tb}:
      bool_ite(c, a, b) <> zip_ite_raw_bool(tc, ta, tb)
    case _ _ _: Nil{}

def map_not_bool(+xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}: Nil{}
    case a <> t: Bool.not(a) <> map_not_bool(t)

def map_polarity_bool(+pos: Bool, +xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}: Nil{}
    case a <> t: polarity(pos, a) <> map_polarity_bool(pos, t)

def zip_signed_and(+pos: Bool, +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match ats afs bts bfs:
    case Con{at, t1} Con{af, t2} Con{bt, t3} Con{bf, t4}:
      signed_and(pos, at, af, bt, bf) <> zip_signed_and(pos, t1, t2, t3, t4)
    case _ _ _ _: Nil{}

def zip_signed_or(+pos: Bool, +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match ats afs bts bfs:
    case Con{at, t1} Con{af, t2} Con{bt, t3} Con{bf, t4}:
      signed_or(pos, at, af, bt, bf) <> zip_signed_or(pos, t1, t2, t3, t4)
    case _ _ _ _: Nil{}

def zip_signed_imp(+pos: Bool, +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match ats afs bts bfs:
    case Con{at, t1} Con{af, t2} Con{bt, t3} Con{bf, t4}:
      signed_imp(pos, at, af, bt, bf) <> zip_signed_imp(pos, t1, t2, t3, t4)
    case _ _ _ _: Nil{}

def zip_signed_iff(+pos: Bool, +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match ats afs bts bfs:
    case Con{at, t1} Con{af, t2} Con{bt, t3} Con{bf, t4}:
      signed_iff(pos, at, af, bt, bf) <> zip_signed_iff(pos, t1, t2, t3, t4)
    case _ _ _ _: Nil{}

def zip_signed_xor(+pos: Bool, +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match ats afs bts bfs:
    case Con{at, t1} Con{af, t2} Con{bt, t3} Con{bf, t4}:
      signed_xor(pos, at, af, bt, bf) <> zip_signed_xor(pos, t1, t2, t3, t4)
    case _ _ _ _: Nil{}

def zip_signed_ite(+pos: Bool, +cts: List<&2, Bool>, +cfs: List<&2, Bool>,
    +ats: List<&2, Bool>, +afs: List<&2, Bool>,
    +bts: List<&2, Bool>, +bfs: List<&2, Bool>) -> List<&2, Bool>:
  match cts cfs ats afs bts bfs:
    case Con{ct, t1} Con{cf, t2} Con{at, t3} Con{af, t4} Con{bt, t5} Con{bf, t6}:
      signed_ite(pos, ct, cf, at, af, bt, bf) <> zip_signed_ite(pos, t1, t2, t3, t4, t5, t6)
    case _ _ _ _ _ _: Nil{}

def map_sl_def(+a: GS.SLForm, +envs: List<&2, GS.Env()>, +s: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest: eval_sl_def(a, env, s) <> map_sl_def(a, rest, s)

def map_next_def(+a: GS.SLForm, +envs: List<&2, GS.Env()>, +s_next: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest:
      Logic.imp_bool(GS.st_parent(s_next), eval_sl_def(a, env, s_next)) <>
        map_next_def(a, rest, s_next)

def map_sl_raw(+a: GS.SLForm, +envs: List<&2, GS.Env()>, +s: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest: eval_sl_raw(a, env, s) <> map_sl_raw(a, rest, s)

def map_next_raw(+a: GS.SLForm, +envs: List<&2, GS.Env()>, +s_next: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest:
      Logic.imp_bool(GS.st_parent(s_next), eval_sl_raw(a, env, s_next)) <>
        map_next_raw(a, rest, s_next)

def map_sl_denote(+a: GS.SLForm, +pos: Bool, +envs: List<&2, GS.Env()>, +s: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest: eval_sl_denote(a, pos, env, s) <> map_sl_denote(a, pos, rest, s)

# Single-site mutation target for T2 signed-next cancellation:
# Both positive and negative polarities cancel (`parent_alive(s_next) => inner`).
def next_denote_step(+a: GS.SLForm, +pos: Bool, +env: GS.Env(), +s_next: GS.AdsState) -> Bool:
  Logic.imp_bool(GS.st_parent(s_next), eval_sl_denote(a, pos, env, s_next))

def map_next_denote(+a: GS.SLForm, +pos: Bool, +envs: List<&2, GS.Env()>, +s_next: GS.AdsState) -> List<&2, Bool>:
  match envs:
    case Nil{}: Nil{}
    case env <> rest: next_denote_step(a, pos, env, s_next) <> map_next_denote(a, pos, rest, s_next)

# ---------------------------------------------------------------------------
# 3. 2-state strict Defined, Raw, and signed T2 Denote evaluators (`IsOneStep`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def eval_os_def_batch(+f: GS.OSForm, +envs: List<&2, GS.Env()>,
    +s: GS.AdsState, +s_next: GS.AdsState) -> List<&2, Bool>:
  match f:
    case GS.OSLocal{a}: map_sl_def(a, envs, s)
    case GS.OSNext{a}: map_next_def(a, envs, s_next)
    case GS.OSNot{a}: eval_os_def_batch(a, envs, s, s_next)
    case GS.OSAnd{a, b}:
      zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next))
    case GS.OSOr{a, b}:
      zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next))
    case GS.OSImp{a, b}:
      zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next))
    case GS.OSIff{a, b}:
      zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next))
    case GS.OSXor{a, b}:
      zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next))
    case GS.OSIte{c, a, b}:
      zip_and_bool(eval_os_def_batch(c, envs, s, s_next),
        zip_and_bool(eval_os_def_batch(a, envs, s, s_next), eval_os_def_batch(b, envs, s, s_next)))
    case GS.OSLetSpeed{body}:
      eval_os_def_batch(body, push_val_all(GS.st_speed(s), envs), s, s_next)
    case GS.OSLetLimit{lim, body}:
      eval_os_def_batch(body, push_val_all(Some{lim}, envs), s, s_next)
    case GS.OSQuant{_, dom, body}:
      reduce_chunks_all(list_len_opt(dom), envs,
        eval_os_def_batch(body, flat_extend_envs(dom, envs), s, s_next))

# [impl->req~behavioral-k-induction~1]
def eval_os_raw_batch(+f: GS.OSForm, +envs: List<&2, GS.Env()>,
    +s: GS.AdsState, +s_next: GS.AdsState) -> List<&2, Bool>:
  match f:
    case GS.OSLocal{a}: map_sl_raw(a, envs, s)
    case GS.OSNext{a}: map_next_raw(a, envs, s_next)
    case GS.OSNot{a}: map_not_bool(eval_os_raw_batch(a, envs, s, s_next))
    case GS.OSAnd{a, b}:
      zip_and_bool(eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSOr{a, b}:
      zip_or_bool(eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSImp{a, b}:
      zip_imp_bool(eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSIff{a, b}:
      zip_iff_bool(eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSXor{a, b}:
      zip_xor_bool(eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSIte{c, a, b}:
      zip_ite_raw_bool(eval_os_raw_batch(c, envs, s, s_next),
        eval_os_raw_batch(a, envs, s, s_next), eval_os_raw_batch(b, envs, s, s_next))
    case GS.OSLetSpeed{body}:
      eval_os_raw_batch(body, push_val_all(GS.st_speed(s), envs), s, s_next)
    case GS.OSLetLimit{lim, body}:
      eval_os_raw_batch(body, push_val_all(Some{lim}, envs), s, s_next)
    case GS.OSQuant{q, dom, body}:
      reduce_chunks_quant_raw(q, list_len_opt(dom), envs,
        eval_os_raw_batch(body, flat_extend_envs(dom, envs), s, s_next))

# [impl->req~behavioral-k-induction~1]
def eval_os_denote_batch(+f: GS.OSForm, +pos: Bool, +envs: List<&2, GS.Env()>,
    +s: GS.AdsState, +s_next: GS.AdsState) -> List<&2, Bool>:
  match f:
    case GS.OSLocal{a}: map_sl_denote(a, pos, envs, s)
    case GS.OSNext{a}: map_next_denote(a, pos, envs, s_next)
    case GS.OSNot{a}: eval_os_denote_batch(a, Bool.not(pos), envs, s, s_next)
    case GS.OSAnd{a, b}:
      zip_signed_and(pos,
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSOr{a, b}:
      zip_signed_or(pos,
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSImp{a, b}:
      zip_signed_imp(pos,
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSIff{a, b}:
      zip_signed_iff(pos,
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSXor{a, b}:
      zip_signed_xor(pos,
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSIte{c, a, b}:
      zip_signed_ite(pos,
        eval_os_denote_batch(c, True{}, envs, s, s_next), eval_os_denote_batch(c, False{}, envs, s, s_next),
        eval_os_denote_batch(a, True{}, envs, s, s_next), eval_os_denote_batch(a, False{}, envs, s, s_next),
        eval_os_denote_batch(b, True{}, envs, s, s_next), eval_os_denote_batch(b, False{}, envs, s, s_next))
    case GS.OSLetSpeed{body}:
      eval_os_denote_batch(body, pos, push_val_all(GS.st_speed(s), envs), s, s_next)
    case GS.OSLetLimit{lim, body}:
      eval_os_denote_batch(body, pos, push_val_all(Some{lim}, envs), s, s_next)
    case GS.OSQuant{q, dom, body}:
      match q pos:
        case GS.QAll{} True{}:
          reduce_chunks_all(list_len_opt(dom), envs,
            eval_os_denote_batch(body, True{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QAll{} False{}:
          reduce_chunks_any(list_len_opt(dom), envs,
            eval_os_denote_batch(body, False{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QSome{} True{}:
          reduce_chunks_any(list_len_opt(dom), envs,
            eval_os_denote_batch(body, True{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QSome{} False{}:
          reduce_chunks_all(list_len_opt(dom), envs,
            eval_os_denote_batch(body, False{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QNo{} True{}:
          reduce_chunks_all(list_len_opt(dom), envs,
            eval_os_denote_batch(body, False{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QNo{} False{}:
          reduce_chunks_any(list_len_opt(dom), envs,
            eval_os_denote_batch(body, True{}, flat_extend_envs(dom, envs), s, s_next))
        case GS.QOne{} p:
          map_polarity_bool(p,
            reduce_chunks_quant_raw(GS.QOne{}, list_len_opt(dom), envs,
              eval_os_raw_batch(body, flat_extend_envs(dom, envs), s, s_next)))
        case GS.QLone{} p:
          map_polarity_bool(p,
            reduce_chunks_quant_raw(GS.QLone{}, list_len_opt(dom), envs,
              eval_os_raw_batch(body, flat_extend_envs(dom, envs), s, s_next)))

# Single-environment public wrappers.
# [impl->req~behavioral-k-induction~1]
def eval_os_def(+f: GS.OSForm, +env: GS.Env(), +s: GS.AdsState, +s_next: GS.AdsState) -> Bool:
  head_bool(eval_os_def_batch(f, env <> Nil{}, s, s_next))

# [impl->req~behavioral-k-induction~1]
def eval_os_denote(+f: GS.OSForm, +pos: Bool, +env: GS.Env(),
    +s: GS.AdsState, +s_next: GS.AdsState) -> Bool:
  head_bool(eval_os_denote_batch(f, pos, env <> Nil{}, s, s_next))

# [impl->req~behavioral-k-induction~1]
def eval_os_sat(+f: GS.OSForm, +pos: Bool, +env: GS.Env(),
    +s: GS.AdsState, +s_next: GS.AdsState) -> Bool:
  Bool.and(eval_os_def(f, env, s, s_next), eval_os_denote(f, pos, env, s, s_next))

# ---------------------------------------------------------------------------
# 4. Deterministic 1-step delayed monitor (`DetMonitor.ofStep`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def monitor_step_loop(+f: GS.OSForm, +rest: List<&2, GS.AdsState>, +prev: GS.AdsState) -> List<&2, Bool>:
  match rest:
    case Nil{}: Nil{}
    case cur <> tail:
      eval_os_sat(f, True{}, Nil{}, prev, cur) <> monitor_step_loop(f, tail, cur)

def monitor_of_step(+f: GS.OSForm, +trace: List<&2, GS.AdsState>) -> List<&2, Bool>:
  match trace:
    case Nil{}: Nil{}
    case s <> rest: True{} <> monitor_step_loop(f, rest, s)
