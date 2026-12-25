import Base
import ../../../Common/Logic.bend as Logic
import ./L2SStrengthening.bend as LS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.strengthen_lemma_init_ok():
  LS.strengthen_lemma_init_ok()

def Laws.strengthen_lemma_step_preserved(s, s_next, hl, htr):
  LS.strengthen_lemma_step_preserved(s, s_next, hl, htr)

def Laws.strengthen_lemma_path_invariant(s0, rest, hp):
  LS.strengthen_lemma_path_invariant(s0, rest, hp)

def Laws.strengthen_restrict_l2s_seen_viol_step(st, next_cur, snap, hsv, htr):
  LS.strengthen_restrict_l2s_seen_viol_step(st, next_cur, snap, hsv, htr)

def Laws.strengthen_restrict_l2s_never_bad(steps, end_st, hrun):
  LS.strengthen_restrict_l2s_never_bad(steps, end_st, hrun)

def Laws.saved_ok_strengthened_l2s_step1_sound(st, next_cur, snap, hprev, htr):
  LS.saved_ok_strengthened_l2s_step1_sound(st, next_cur, snap, hprev, htr)

def Laws.inf_branch_obs_congruence(p1, p2, q, heq):
  LS.inf_branch_obs_congruence(p1, p2, q, heq)

def Laws.inf_branch_lemma_not_invariant():
  LS.inf_branch_lemma_not_invariant()

def Laws.inf_branch_strengthened_certifies_bad():
  LS.inf_branch_strengthened_certifies_bad()

def Laws.hidden_base_obs_congruence(s1, s2, s_next, heq):
  LS.hidden_base_obs_congruence(s1, s2, s_next, heq)

def Laws.restrict_preserves_obs_congruence(s1, s2, s_next, heq):
  LS.restrict_preserves_obs_congruence(s1, s2, s_next, heq)

def Laws.hidden_non_obs_lemma_breaks_congruence():
  LS.hidden_non_obs_lemma_breaks_congruence()

def Laws.non_inv_restrict_l2s_never_bad(steps, end_st, hrun):
  LS.non_inv_restrict_l2s_never_bad(steps, end_st, hrun)

def Laws.non_inv_unrestricted_has_bad_lasso():
  LS.non_inv_unrestricted_has_bad_lasso()

def Laws.vacuous_all_prefixes_valid(n):
  LS.vacuous_all_prefixes_valid(n)

def Laws.vacuous_emptiness_inv_init():
  LS.vacuous_emptiness_inv_init()

def Laws.vacuous_emptiness_inv_step(st, next_cur, snap, hinv, htr):
  LS.vacuous_emptiness_inv_step(st, next_cur, snap, hinv, htr)

def Laws.vacuous_emptiness_never_bad(steps, end_st, hrun):
  LS.vacuous_emptiness_never_bad(steps, end_st, hrun)

def Laws.vacuous_asserts_all(traces, kind, hvac):
  LS.vacuous_asserts_all(traces, kind, hvac)

def Laws.vacuous_iff_asserts_false(traces):
  LS.vacuous_iff_asserts_false(traces)

def Laws.feasible_inf_obs_congruence(p1, p2, q, heq):
  LS.feasible_inf_obs_congruence(p1, p2, q, heq)

def Laws.feasible_inf_emptiness_certifies_bad():
  LS.feasible_inf_emptiness_certifies_bad()

def Laws.counter_has_succ(x):
  LS.counter_has_succ(x)

def Laws.counter_no_loop_012():
  LS.counter_no_loop_012()

def Laws.candidate_admits_only_congruent_lemmas(lem, s1, s2, s_next, hadm, heq):
  match lem:
    case LS.ValidObsInvLemma{}:
      ({==}, LS.restrict_preserves_obs_congruence(s1, s2, s_next, heq))
    case LS.HiddenInvLemma{}:
      Logic.false_eq_true_absurd(hadm,
        Logic.And(
          {LS.lemma_is_invariant(LS.HiddenInvLemma{}) == True{} : Bool},
          {LS.hidden_restrict_by(LS.HiddenInvLemma{}, s1, s_next) ==
           LS.hidden_restrict_by(LS.HiddenInvLemma{}, s2, s_next) : Bool}))
    case LS.NonInvLemma{}:
      Logic.false_eq_true_absurd(hadm,
        Logic.And(
          {LS.lemma_is_invariant(LS.NonInvLemma{}) == True{} : Bool},
          {LS.hidden_restrict_by(LS.NonInvLemma{}, s1, s_next) ==
           LS.hidden_restrict_by(LS.NonInvLemma{}, s2, s_next) : Bool}))

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
