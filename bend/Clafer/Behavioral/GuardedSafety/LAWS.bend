import Base
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/GuardedSafety semantic laws (#433).
# Every law quantifies directly over `Candidate.eval_os_*` (the sole evaluator).

# [proof->req~behavioral-k-induction~1]
law next_t2_cancelled_def:
  for +a: GS.SLForm
  for +env: GS.Env()
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hdead: {GS.st_parent(s_next) == False{} : Bool}
  {Candidate.eval_os_def(GS.OSNext{a}, env, s, s_next) == True{} : Bool}

# Mutation-sensitive T2 law directly over `Candidate.eval_os_denote`:
# mutating `next_denote_step` to drop T2 cancellation for `pos = False{}` fails here!
# [proof->req~behavioral-k-induction~1]
law next_t2_cancelled_denote:
  for +a: GS.SLForm
  for +pos: Bool
  for +env: GS.Env()
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hdead: {GS.st_parent(s_next) == False{} : Bool}
  {Candidate.eval_os_denote(GS.OSNext{a}, pos, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law neg_next_t2_cancelled:
  for +a: GS.SLForm
  for +env: GS.Env()
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for +hdead: {GS.st_parent(s_next) == False{} : Bool}
  {Candidate.eval_os_sat(GS.OSNot{GS.OSNext{a}}, True{}, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law next_imp_t2_cancelled:
  for +p: GS.SLForm
  for +q: GS.SLForm
  for +env: GS.Env()
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for +hdead: {GS.st_parent(s_next) == False{} : Bool}
  {Candidate.eval_os_sat(GS.OSImp{GS.OSNext{p}, GS.OSNext{q}}, True{}, env, s, s_next) == True{} : Bool}

# Strict extraction definedness: absent speed at `t` fails `Defined` even if `mrm = False{}`.
# [proof->req~behavioral-k-induction~1]
law absent_speed_curr_rejected:
  for +mrm: Bool
  for +brk: Bool
  for +par: Bool
  for +pf: Bool
  for +qf: Bool
  for +s_next: GS.AdsState
  {Candidate.eval_os_def(GS.ads_decel_assertion(), Nil{},
    GS.AdsState{mrm, brk, par, pf, qf, None{}}, s_next) == False{} : Bool}

# Strict extraction definedness: absent speed at `t + 1` with parent alive fails `Defined`.
# [proof->req~behavioral-k-induction~1]
law absent_speed_next_rejected:
  for +mrm: Bool
  for +brk: Bool
  for +par: Bool
  for +pf: Bool
  for +qf: Bool
  for +v: IntLib.Integer
  for +m2: Bool
  for +b2: Bool
  for +p2: Bool
  for +q2: Bool
  {Candidate.eval_os_def(GS.ads_decel_assertion(), Nil{},
    GS.AdsState{mrm, brk, par, pf, qf, Some{v}},
    GS.AdsState{m2, b2, True{}, p2, q2, None{}}) == False{} : Bool}

# Two-constraint unbounded-Int derivation of ADS deceleration:
# `ads_policy_ok(s)` (`mrm => braking`) + `ads_dynamics_ok(s, s_next)` (`braking => v' == v - 1`)
# imply `ads_decel_assertion` for ALL states `s, s_next : AdsState` with arbitrary `IntLib.Integer` speeds.
# [proof->req~behavioral-k-induction~1]
law ads_decel_step_sound:
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hpol: {GS.ads_policy_ok(s) == True{} : Bool}
  for hdyn: {GS.ads_dynamics_ok(s, s_next) == True{} : Bool}
  {Candidate.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{}, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law monitor_step_delayed_equations:
  for +f: GS.OSForm
  for +s0: GS.AdsState
  for +s1: GS.AdsState
  for +rest: List<&2, GS.AdsState>
  {Candidate.monitor_of_step(f, s0 <> (s1 <> rest)) ==
   True{} <> (Candidate.eval_os_sat(f, True{}, Nil{}, s0, s1) <> Candidate.monitor_step_loop(f, rest, s1)) :
   List<&2, Bool>}

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 0n, 0n, 0n, 1n, 1n, 0n, 0n, 1n, 1n, 0n] : List<&2, Nat>}
