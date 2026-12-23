import Base
import ./GuardedSafety.bend as GS
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.next_t2_cancelled_def(a, env, s, s_next, hdead):
  GS.next_t2_cancelled_def(a, env, s, s_next, hdead)

def Laws.next_t2_cancelled_denote(a, pos, env, s, s_next, hdead):
  GS.next_t2_cancelled_denote(a, pos, env, s, s_next, hdead)

def Laws.neg_next_t2_cancelled(a, env, s, s_next, hdead):
  GS.neg_next_t2_cancelled(a, env, s, s_next, hdead)

def Laws.next_imp_t2_cancelled(p, q, env, s, s_next, hdead):
  GS.next_imp_t2_cancelled(p, q, env, s, s_next, hdead)

def Laws.undef_guard_rejected(body, env, s, s_next):
  GS.undef_guard_rejected(body, env, s, s_next)

def Laws.ads_decel_step_sound(s, s_next, hok):
  GS.ads_decel_step_sound(s, s_next, hok)

def Laws.monitor_step_delayed_equations(f, s0, s1, rest):
  GS.monitor_second_step_eq(f, s0, s1, rest)

def Laws.neg_next_parent_dead_cancelled():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
