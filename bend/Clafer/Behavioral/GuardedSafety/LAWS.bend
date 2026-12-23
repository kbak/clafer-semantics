import Base
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/GuardedSafety semantic laws (#433).

# [proof->req~behavioral-k-induction~1]
law next_t2_cancelled_def:
  for +a: GS.SLForm
  for +env: List<&2, IntLib.Integer>
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hdead: {GS.st_parent(s_next) == False{} : Bool}
  {GS.eval_os_def(GS.OSNext{a}, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law next_t2_cancelled_denote:
  for +a: GS.SLForm
  for +pos: Bool
  for +env: List<&2, IntLib.Integer>
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hdead: {GS.st_parent(s_next) == False{} : Bool}
  {GS.eval_os_denote(GS.OSNext{a}, pos, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law neg_next_t2_cancelled:
  for +a: GS.SLForm
  for +env: List<&2, IntLib.Integer>
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for +hdead: {GS.st_parent(s_next) == False{} : Bool}
  {GS.eval_os_sat(GS.OSNot{GS.OSNext{a}}, True{}, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law next_imp_t2_cancelled:
  for +p: GS.SLForm
  for +q: GS.SLForm
  for +env: List<&2, IntLib.Integer>
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for +hdead: {GS.st_parent(s_next) == False{} : Bool}
  {GS.eval_os_sat(GS.OSImp{GS.OSNext{p}, GS.OSNext{q}}, True{}, env, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law undef_guard_rejected:
  for +body: GS.OSForm
  for +env: List<&2, IntLib.Integer>
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  {GS.eval_os_def(GS.OSImp{GS.OSLocal{GS.SLUndef{}}, body}, env, s, s_next) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law ads_decel_step_sound:
  for +s: GS.AdsState
  for +s_next: GS.AdsState
  for hok: {GS.ads_step_ok(s, s_next) == True{} : Bool}
  {GS.eval_os_sat(GS.ads_decel_assertion(), True{}, Nil{}, s, s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law monitor_step_delayed_equations:
  for +f: GS.OSForm
  for +s0: GS.AdsState
  for +s1: GS.AdsState
  for +rest: List<&2, GS.AdsState>
  {GS.monitor_of_step(f, s0 <> (s1 <> rest)) ==
   True{} <> (GS.eval_os_sat(f, True{}, Nil{}, s0, s1) <> GS.monitor_step_loop(f, rest, s1)) :
   List<&2, Bool>}

# Mutation-sensitive T2 signed-negation law: classical `¬(X p)` fails here.
# [proof->req~behavioral-k-induction~1]
law neg_next_parent_dead_cancelled:
  {Candidate.check_neg_next_parent_dead() == True{} : Bool}

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 0n, 1n, 1n, 0n, 0n, 1n, 1n] : List<&2, Nat>}
