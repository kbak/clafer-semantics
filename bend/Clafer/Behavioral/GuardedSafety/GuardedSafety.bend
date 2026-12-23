import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib

# Data-first 1-step relational safety duality and deterministic monitor for
# let-captured 1-step guarded assertions (`let s = x.dref in (g => X P)`,
# `X p => X q`, nested `let`, quantifiers, arbitrary Boolean connectives),
# preserving both strict D3 `Defined` and signed T2 parent-lifetime cancellation
# over unbounded `IntLib.Integer` state spaces.
# Canonical Lean references:
#   Clafer/Behavioral/TemporalTester.lean (SafetyDuality.IsOneStep / evalOneStep*)
#   Clafer/Behavioral/ModelVerification.lean (DetMonitor.ofStep / SafetySpec.ofOneStep)

# ---------------------------------------------------------------------------
# 1. Unbounded-integer state and captured lexical environment
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type AdsState is Data:
  AdsState{
    +mrm_active: Bool,
    +parent_alive: Bool,
    +child_alive: Bool,
    +speed: IntLib.Integer
  }

def st_mrm(s: AdsState) -> Bool:
  match s:
    case AdsState{m, _, _, _}: m

def st_parent(s: AdsState) -> Bool:
  match s:
    case AdsState{_, p, _, _}: p

def st_child(s: AdsState) -> Bool:
  match s:
    case AdsState{_, _, c, _}: c

def st_speed(s: AdsState) -> IntLib.Integer:
  match s:
    case AdsState{_, _, _, sp}: sp

def env_lookup(+env: List<&2, IntLib.Integer>, +idx: Nat) -> Maybe<&2, IntLib.Integer>:
  match env idx:
    case Nil{} _: None{}
    case h <> _ 0n: Some{h}
    case _ <> t 1n+p: env_lookup(t, p)

# ---------------------------------------------------------------------------
# 2. State-local and 1-step relational formula ASTs
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type SLForm is Data:
  SLTruth{}
  SLMrm{}
  SLVarPos{+idx: Nat}
  SLSpeedLtVar{+idx: Nat}
  SLSpeedLeVar{+idx: Nat}
  SLVarGtVar{+i: Nat, +j: Nat}
  SLPAtom{}
  SLQAtom{}
  SLUndef{}
  SLNot{+a: SLForm}
  SLAnd{+a: SLForm, +b: SLForm}
  SLOr{+a: SLForm, +b: SLForm}
  SLImp{+a: SLForm, +b: SLForm}
  SLIte{+c: SLForm, +a: SLForm, +b: SLForm}

# [impl->req~behavioral-k-induction~1]
type OSForm is Data:
  OSLocal{+a: SLForm}
  OSNext{+a: SLForm}
  OSNot{+a: OSForm}
  OSAnd{+a: OSForm, +b: OSForm}
  OSOr{+a: OSForm, +b: OSForm}
  OSImp{+a: OSForm, +b: OSForm}
  OSIff{+a: OSForm, +b: OSForm}
  OSXor{+a: OSForm, +b: OSForm}
  OSIte{+c: OSForm, +a: OSForm, +b: OSForm}
  OSLetSpeed{+body: OSForm}
  OSLetLimit{+lim: IntLib.Integer, +body: OSForm}
  OSAllSingle{+body: OSForm}

# ---------------------------------------------------------------------------
# 3. Single-state strict Defined and signed Denote evaluators (`IsStateLocal`)
# ---------------------------------------------------------------------------

def polarity(+pos: Bool, +b: Bool) -> Bool:
  match pos:
    case True{}: b
    case False{}: Bool.not(b)

def maybe_is_some_int(+m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def eval_var_pos_opt(+m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{z}: IntLib.int_lt_bool(IntLib.zero(), z)

def eval_speed_lt_opt(+sp: IntLib.Integer, +m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{z}: IntLib.int_lt_bool(sp, z)

def eval_speed_le_opt(+sp: IntLib.Integer, +m: Maybe<&2, IntLib.Integer>) -> Bool:
  match m:
    case None{}: False{}
    case Some{z}: IntLib.int_le_bool(sp, z)

def eval_var_gt_opt(+mi: Maybe<&2, IntLib.Integer>, +mj: Maybe<&2, IntLib.Integer>) -> Bool:
  match mi mj:
    case Some{zi} Some{zj}: IntLib.int_lt_bool(zj, zi)
    case _ _: False{}

# [impl->req~behavioral-k-induction~1]
def eval_sl_def(+f: SLForm, +env: List<&2, IntLib.Integer>, +s: AdsState) -> Bool:
  match f:
    case SLTruth{}: True{}
    case SLMrm{}: True{}
    case SLVarPos{idx}: maybe_is_some_int(env_lookup(env, idx))
    case SLSpeedLtVar{idx}: maybe_is_some_int(env_lookup(env, idx))
    case SLSpeedLeVar{idx}: maybe_is_some_int(env_lookup(env, idx))
    case SLVarGtVar{i, j}:
      Bool.and(maybe_is_some_int(env_lookup(env, i)), maybe_is_some_int(env_lookup(env, j)))
    case SLPAtom{}: True{}
    case SLQAtom{}: True{}
    case SLUndef{}: False{}
    case SLNot{a}: eval_sl_def(a, env, s)
    case SLAnd{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case SLOr{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case SLImp{a, b}: Bool.and(eval_sl_def(a, env, s), eval_sl_def(b, env, s))
    case SLIte{c, a, b}:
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

# [impl->req~behavioral-k-induction~1]
def eval_sl_denote(+f: SLForm, +pos: Bool, +env: List<&2, IntLib.Integer>,
    +s: AdsState) -> Bool:
  match f:
    case SLTruth{}: polarity(pos, True{})
    case SLMrm{}: polarity(pos, st_mrm(s))
    case SLVarPos{idx}: polarity(pos, eval_var_pos_opt(env_lookup(env, idx)))
    case SLSpeedLtVar{idx}: polarity(pos, eval_speed_lt_opt(st_speed(s), env_lookup(env, idx)))
    case SLSpeedLeVar{idx}: polarity(pos, eval_speed_le_opt(st_speed(s), env_lookup(env, idx)))
    case SLVarGtVar{i, j}:
      polarity(pos, eval_var_gt_opt(env_lookup(env, i), env_lookup(env, j)))
    case SLPAtom{}: polarity(pos, st_parent(s))
    case SLQAtom{}: polarity(pos, st_child(s))
    case SLUndef{}: polarity(pos, False{})
    case SLNot{a}: eval_sl_denote(a, Bool.not(pos), env, s)
    case SLAnd{a, b}:
      signed_and(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case SLOr{a, b}:
      signed_or(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case SLImp{a, b}:
      signed_imp(pos,
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))
    case SLIte{c, a, b}:
      signed_ite(pos,
        eval_sl_denote(c, True{}, env, s), eval_sl_denote(c, False{}, env, s),
        eval_sl_denote(a, True{}, env, s), eval_sl_denote(a, False{}, env, s),
        eval_sl_denote(b, True{}, env, s), eval_sl_denote(b, False{}, env, s))

# ---------------------------------------------------------------------------
# 4. 2-state strict Defined and signed T2 Denote evaluators (`IsOneStep`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def eval_os_def(+f: OSForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState) -> Bool:
  match f:
    case OSLocal{a}: eval_sl_def(a, env, s)
    case OSNext{a}: Logic.imp_bool(st_parent(s_next), eval_sl_def(a, env, s_next))
    case OSNot{a}: eval_os_def(a, env, s, s_next)
    case OSAnd{a, b}: Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next))
    case OSOr{a, b}: Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next))
    case OSImp{a, b}: Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next))
    case OSIff{a, b}: Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next))
    case OSXor{a, b}: Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next))
    case OSIte{c, a, b}:
      Bool.and(eval_os_def(c, env, s, s_next),
        Bool.and(eval_os_def(a, env, s, s_next), eval_os_def(b, env, s, s_next)))
    case OSLetSpeed{body}: eval_os_def(body, st_speed(s) <> env, s, s_next)
    case OSLetLimit{lim, body}: eval_os_def(body, lim <> env, s, s_next)
    case OSAllSingle{body}: eval_os_def(body, env, s, s_next)

# [impl->req~behavioral-k-induction~1]
def eval_os_denote(+f: OSForm, +pos: Bool, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState) -> Bool:
  match f:
    case OSLocal{a}: eval_sl_denote(a, pos, env, s)
    case OSNext{a}:
      # T2 parent-lifetime cancellation in BOTH positive and negative signs!
      Logic.imp_bool(st_parent(s_next), eval_sl_denote(a, pos, env, s_next))
    case OSNot{a}: eval_os_denote(a, Bool.not(pos), env, s, s_next)
    case OSAnd{a, b}:
      signed_and(pos,
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSOr{a, b}:
      signed_or(pos,
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSImp{a, b}:
      signed_imp(pos,
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSIff{a, b}:
      signed_iff(pos,
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSXor{a, b}:
      signed_xor(pos,
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSIte{c, a, b}:
      signed_ite(pos,
        eval_os_denote(c, True{}, env, s, s_next), eval_os_denote(c, False{}, env, s, s_next),
        eval_os_denote(a, True{}, env, s, s_next), eval_os_denote(a, False{}, env, s, s_next),
        eval_os_denote(b, True{}, env, s, s_next), eval_os_denote(b, False{}, env, s, s_next))
    case OSLetSpeed{body}: eval_os_denote(body, pos, st_speed(s) <> env, s, s_next)
    case OSLetLimit{lim, body}: eval_os_denote(body, pos, lim <> env, s, s_next)
    case OSAllSingle{body}: eval_os_denote(body, pos, env, s, s_next)

# [impl->req~behavioral-k-induction~1]
def eval_os_sat(+f: OSForm, +pos: Bool, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState) -> Bool:
  Bool.and(eval_os_def(f, env, s, s_next), eval_os_denote(f, pos, env, s, s_next))

# Buggy classical-negation variant (omits T2 cancellation under `!X`):
# used ONLY by Candidate.bend's single-site mutation gate.
def eval_neg_next_classical(+a: SLForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState) -> Bool:
  Bool.and(
    eval_os_def(OSNot{OSNext{a}}, env, s, s_next),
    Bool.not(eval_os_denote(OSNext{a}, True{}, env, s, s_next)))

# ---------------------------------------------------------------------------
# 5. Deterministic 1-step delayed monitor (`DetMonitor.ofStep`)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
def monitor_step_loop(+f: OSForm, +rest: List<&2, AdsState>, +prev: AdsState) -> List<&2, Bool>:
  match rest:
    case Nil{}: Nil{}
    case cur <> tail:
      eval_os_sat(f, True{}, Nil{}, prev, cur) <> monitor_step_loop(f, tail, cur)

def monitor_of_step(+f: OSForm, +trace: List<&2, AdsState>) -> List<&2, Bool>:
  match trace:
    case Nil{}: Nil{}
    case s <> rest: True{} <> monitor_step_loop(f, rest, s)

# ---------------------------------------------------------------------------
# 6. ADS deceleration assertion and transition predicate
# ---------------------------------------------------------------------------

# `let s = Ego.speed.dref in ((Ego.mode.mrmActive && s > 0) => X (Ego.speed < s))`
# [impl->req~behavioral-k-induction~1]
def ads_decel_assertion() -> OSForm:
  OSLetSpeed{
    OSImp{
      OSAnd{OSLocal{SLMrm{}}, OSLocal{SLVarPos{0n}}},
      OSNext{SLSpeedLtVar{0n}}}}

# Unbounded-Int 1-step transition relation for ADS deceleration.
def ads_step_ok(+s: AdsState, +s_next: AdsState) -> Bool:
  Logic.imp_bool(
    Bool.and(st_mrm(s), IntLib.int_lt_bool(IntLib.zero(), st_speed(s))),
    IntLib.int_lt_bool(st_speed(s_next), st_speed(s)))

# ---------------------------------------------------------------------------
# 7. Kernel-checked BendTT laws (unbounded IntLib.Integer + T2 cancellation)
# ---------------------------------------------------------------------------

# [proof->req~behavioral-k-induction~1]
def next_t2_cancelled_def(+a: SLForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState,
    hdead: {st_parent(s_next) == False{} : Bool}) ->
    {eval_os_def(OSNext{a}, env, s, s_next) == True{} : Bool}:
  %Equal.sym(Bool, st_parent(s_next), False{}, hdead) :
    {Logic.imp_bool(_, eval_sl_def(a, env, s_next)) == True{} : Bool}
  {==}

# [proof->req~behavioral-k-induction~1]
def next_t2_cancelled_denote(+a: SLForm, +pos: Bool, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState,
    hdead: {st_parent(s_next) == False{} : Bool}) ->
    {eval_os_denote(OSNext{a}, pos, env, s, s_next) == True{} : Bool}:
  %Equal.sym(Bool, st_parent(s_next), False{}, hdead) :
    {Logic.imp_bool(_, eval_sl_denote(a, pos, env, s_next)) == True{} : Bool}
  {==}

# [proof->req~behavioral-k-induction~1]
def neg_next_t2_cancelled(+a: SLForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState,
    +hdead: {st_parent(s_next) == False{} : Bool}) ->
    {eval_os_sat(OSNot{OSNext{a}}, True{}, env, s, s_next) == True{} : Bool}:
  +hd: {eval_os_def(OSNext{a}, env, s, s_next) == True{} : Bool} =
    next_t2_cancelled_def(a, env, s, s_next, hdead)
  +hv: {eval_os_denote(OSNext{a}, False{}, env, s, s_next) == True{} : Bool} =
    next_t2_cancelled_denote(a, False{}, env, s, s_next, hdead)
  Logic.and_join(eval_os_def(OSNext{a}, env, s, s_next),
    eval_os_denote(OSNext{a}, False{}, env, s, s_next), hd, hv)

# [proof->req~behavioral-k-induction~1]
def next_imp_t2_cancelled(+p: SLForm, +q: SLForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState,
    +hdead: {st_parent(s_next) == False{} : Bool}) ->
    {eval_os_sat(OSImp{OSNext{p}, OSNext{q}}, True{}, env, s, s_next) == True{} : Bool}:
  +hdp: {eval_os_def(OSNext{p}, env, s, s_next) == True{} : Bool} =
    next_t2_cancelled_def(p, env, s, s_next, hdead)
  +hdq: {eval_os_def(OSNext{q}, env, s, s_next) == True{} : Bool} =
    next_t2_cancelled_def(q, env, s, s_next, hdead)
  +hdef: {Bool.and(eval_os_def(OSNext{p}, env, s, s_next),
            eval_os_def(OSNext{q}, env, s, s_next)) == True{} : Bool} =
    Logic.and_join(eval_os_def(OSNext{p}, env, s, s_next),
      eval_os_def(OSNext{q}, env, s, s_next), hdp, hdq)
  +hvp: {eval_os_denote(OSNext{p}, False{}, env, s, s_next) == True{} : Bool} =
    next_t2_cancelled_denote(p, False{}, env, s, s_next, hdead)
  +hval: {Bool.or(eval_os_denote(OSNext{p}, False{}, env, s, s_next),
            eval_os_denote(OSNext{q}, True{}, env, s, s_next)) == True{} : Bool} =
    Logic.or_left_true(eval_os_denote(OSNext{p}, False{}, env, s, s_next),
      eval_os_denote(OSNext{q}, True{}, env, s, s_next), hvp)
  Logic.and_join(
    Bool.and(eval_os_def(OSNext{p}, env, s, s_next),
      eval_os_def(OSNext{q}, env, s, s_next)),
    Bool.or(eval_os_denote(OSNext{p}, False{}, env, s, s_next),
      eval_os_denote(OSNext{q}, True{}, env, s, s_next)),
    hdef, hval)

# [proof->req~behavioral-k-induction~1]
def undef_guard_rejected(+body: OSForm, +env: List<&2, IntLib.Integer>,
    +s: AdsState, +s_next: AdsState) ->
    {eval_os_def(OSImp{OSLocal{SLUndef{}}, body}, env, s, s_next) == False{} : Bool}:
  {==}

def bool_or_true_r(+a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def imp_bool_true_r(+a: Bool) -> {Logic.imp_bool(a, True{}) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def ads_decel_case(+mrm: Bool, +pos: Bool, +par: Bool, +dec: Bool,
    hok: {Logic.imp_bool(Bool.and(mrm, pos), dec) == True{} : Bool}) ->
    {Bool.or(Bool.or(Bool.not(mrm), Bool.not(pos)), Logic.imp_bool(par, dec)) == True{} : Bool}:
  match mrm pos:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      %Equal.sym(Bool, dec, True{}, hok) :
        {Logic.imp_bool(par, _) == True{} : Bool}
      imp_bool_true_r(par)

# Unbounded-Int 1-step inductive proof of the ADS deceleration assertion (#433):
# holds for ALL states `s, s_next : AdsState` with arbitrary `IntLib.Integer` speeds!
# [proof->req~behavioral-k-induction~1]
def ads_decel_step_sound(+s: AdsState, +s_next: AdsState,
    hok: {ads_step_ok(s, s_next) == True{} : Bool}) ->
    {eval_os_sat(ads_decel_assertion(), True{}, Nil{}, s, s_next) == True{} : Bool}:
  match s s_next:
    case AdsState{mrm, p1, c1, sp} AdsState{m2, par, c2, sp_next}:
      +hdef: {Logic.imp_bool(par, True{}) == True{} : Bool} = imp_bool_true_r(par)
      +hval: {Bool.or(Bool.or(Bool.not(mrm), Bool.not(IntLib.int_lt_bool(IntLib.zero(), sp))),
                Logic.imp_bool(par, IntLib.int_lt_bool(sp_next, sp))) == True{} : Bool} =
        ads_decel_case(mrm, IntLib.int_lt_bool(IntLib.zero(), sp), par,
          IntLib.int_lt_bool(sp_next, sp), hok)
      Logic.and_join(
        Logic.imp_bool(par, True{}),
        Bool.or(Bool.or(Bool.not(mrm), Bool.not(IntLib.int_lt_bool(IntLib.zero(), sp))),
          Logic.imp_bool(par, IntLib.int_lt_bool(sp_next, sp))),
        hdef, hval)

# [proof->req~behavioral-k-induction~1]
def monitor_first_step_true(+f: OSForm, +s: AdsState, +rest: List<&2, AdsState>) ->
    {monitor_of_step(f, s <> rest) == True{} <> monitor_step_loop(f, rest, s) : List<&2, Bool>}:
  {==}

def monitor_second_step_eq(+f: OSForm, +s0: AdsState, +s1: AdsState, +rest: List<&2, AdsState>) ->
    {monitor_of_step(f, s0 <> (s1 <> rest)) ==
     True{} <> (eval_os_sat(f, True{}, Nil{}, s0, s1) <> monitor_step_loop(f, rest, s1)) :
     List<&2, Bool>}:
  {==}
