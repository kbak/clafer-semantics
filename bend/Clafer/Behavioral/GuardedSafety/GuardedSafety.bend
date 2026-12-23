import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Int.bend as IntLib

# Data-first executable companion slice for 1-step relational safety assertions
# (`IsOneStep` / `SafetySpec.ofOneStep` / `DetMonitor.ofStep`) over unbounded
# `IntLib.Integer` states with strict `Maybe` singleton extraction, fixed ADS/T2
# state-local atoms, finite-list quantifiers (`QAll`/`QSome`/`QNo`/`QOne`/`QLone`),
# nested `let` bindings, arbitrary Boolean connectives, strict D3 `Defined`, and
# signed T2 parent-lifetime cancellation.
#
# Arbitrary infinite-universe quantifier domains and general `scopedBehavioralModel`
# k-induction bridges remain canonical in Lean 4:
#   Clafer/Behavioral/TemporalTester.lean (SafetyDuality.IsOneStep / evalOneStep*)
#   Clafer/Behavioral/ModelVerification.lean (DetMonitor.ofStep / SafetySpec.ofOneStep)
#   Clafer/Behavioral/KInductionExamples.lean (Section 11)

# ---------------------------------------------------------------------------
# 1. Unbounded-integer state with separate flags and optional speed
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type AdsState is Data:
  AdsState{
    +mrm_active: Bool,
    +braking: Bool,
    +parent_alive: Bool,
    +p_flag: Bool,
    +q_flag: Bool,
    +speed: Maybe<&2, IntLib.Integer>
  }

def st_mrm(s: AdsState) -> Bool:
  match s:
    case AdsState{m, _, _, _, _, _}: m

def st_braking(s: AdsState) -> Bool:
  match s:
    case AdsState{_, b, _, _, _, _}: b

def st_parent(s: AdsState) -> Bool:
  match s:
    case AdsState{_, _, par, _, _, _}: par

def st_p(s: AdsState) -> Bool:
  match s:
    case AdsState{_, _, _, pf, _, _}: pf

def st_q(s: AdsState) -> Bool:
  match s:
    case AdsState{_, _, _, _, qf, _}: qf

def st_speed(s: AdsState) -> Maybe<&2, IntLib.Integer>:
  match s:
    case AdsState{_, _, _, _, _, sp}: sp

# Captured environment: each entry models a captured collection extracted to
# `Maybe Integer` (`Some{z}` for a singleton integer, `None{}` for absent/empty).
def Env() -> Data:
  List<&2, Maybe<&2, IntLib.Integer>>

def env_extract(+env: Env(), +idx: Nat) -> Maybe<&2, IntLib.Integer>:
  match env idx:
    case Nil{} _: None{}
    case h <> _ 0n: h
    case _ <> t 1n+p: env_extract(t, p)

# ---------------------------------------------------------------------------
# 2. State-local and 1-step relational formula ASTs (with finite-list quantifiers)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-k-induction~1]
type QuantKind is Data:
  QAll{}
  QSome{}
  QNo{}
  QOne{}
  QLone{}

# [impl->req~behavioral-k-induction~1]
type SLForm is Data:
  SLTruth{}
  SLMrm{}
  SLBraking{}
  SLVarPos{+idx: Nat}
  SLSpeedLtVar{+idx: Nat}
  SLVarLtSpeed{+idx: Nat}
  SLVarLtVar{+i: Nat, +j: Nat}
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
  OSQuant{+q: QuantKind, +dom: List<&2, Maybe<&2, IntLib.Integer>>, +body: OSForm}

# ---------------------------------------------------------------------------
# 3. ADS deceleration assertion and two independent model constraints
# ---------------------------------------------------------------------------

# `let s = this.speed.dref in ((this.mrmActive && 0 < extract s) => X (extract this.speed.dref < extract s))`
# [impl->req~behavioral-k-induction~1]
def ads_decel_assertion() -> OSForm:
  OSLetSpeed{
    OSImp{
      OSAnd{OSLocal{SLMrm{}}, OSLocal{SLVarPos{0n}}},
      OSNext{SLSpeedLtVar{0n}}}}

# Constraint 0 (policy): `this.mrmActive => this.braking`
# [impl->req~behavioral-k-induction~1]
def ads_policy_ok(+s: AdsState) -> Bool:
  Logic.imp_bool(st_mrm(s), st_braking(s))

# Constraint 1 (structural 1..1 speed + braking actuator dynamics):
# both `s` and `s_next` carry a present speed, and `this.braking => next speed == speed - 1`.
# Neither constraint states `mrmActive && s > 0 => X (speed < s)` directly.
# [impl->req~behavioral-k-induction~1]
def ads_dynamics_speeds(+brk: Bool, +sp: Maybe<&2, IntLib.Integer>,
    +sp_next: Maybe<&2, IntLib.Integer>) -> Bool:
  match sp sp_next:
    case Some{v} Some{v_next}:
      Logic.imp_bool(brk, IntLib.int_eq(v_next, IntLib.int_sub(v, IntLib.one())))
    case _ _: False{}

def ads_dynamics_ok(+s: AdsState, +s_next: AdsState) -> Bool:
  match s s_next:
    case AdsState{_, brk, _, _, _, sp} AdsState{_, _, _, _, _, sp_next}:
      ads_dynamics_speeds(brk, sp, sp_next)

# ---------------------------------------------------------------------------
# 4. Pure integer/boolean helper lemmas (independent of Candidate evaluators)
# ---------------------------------------------------------------------------

def nat_sub_int_zero(+m: Nat) -> {IntLib.nat_sub_int(m, 0n) == IntLib.Nonnegative{m} : IntLib.Integer}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def int_sub_one_lt(+v: IntLib.Integer) ->
    {IntLib.int_lt_bool(IntLib.int_sub(v, IntLib.one()), v) == True{} : Bool}:
  match v:
    case IntLib.Nonnegative{0n}: {==}
    case IntLib.Nonnegative{1n+m}:
      %Equal.sym(IntLib.Integer, IntLib.nat_sub_int(m, 0n), IntLib.Nonnegative{m}, nat_sub_int_zero(m)) :
        {IntLib.int_lt_bool(_, IntLib.Nonnegative{1n+m}) == True{} : Bool}
      NatLib.le_refl(m)
    case IntLib.Negative{k}:
      %Equal.sym(Nat, Nat.add(k, 0n), k, NatLib.add_zero_r(k)) :
        {NatLib.is_le(k, _) == True{} : Bool}
      NatLib.le_refl(k)

def imp_bool_true_r(+a: Bool) -> {Logic.imp_bool(a, True{}) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}
