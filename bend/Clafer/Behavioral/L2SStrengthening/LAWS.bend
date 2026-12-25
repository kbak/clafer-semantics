import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./L2SStrengthening.bend as LS
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# Clafer/Behavioral/L2SStrengthening semantic laws (#440).

# [proof->req~behavioral-k-induction~1]
law strengthen_lemma_init_ok:
  {LS.strengthen_lemma(LS.S0{}) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law strengthen_lemma_step_preserved:
  for +s: LS.St3
  for +s_next: LS.St3
  for hl: {LS.strengthen_lemma(s) == True{} : Bool}
  for htr: {LS.strengthen_trans(s, s_next) == True{} : Bool}
  {LS.strengthen_lemma(s_next) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law strengthen_lemma_path_invariant:
  for +s0: LS.St3
  for +rest: List<&2, LS.St3>
  for hp: {LS.strengthen_is_init_path(s0 <> rest) == True{} : Bool}
  {LS.all_strengthen_lemma(s0 <> rest) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law strengthen_restrict_l2s_seen_viol_step:
  for +st: LS.L2S3
  for +next_cur: LS.St3
  for +snap: Bool
  for hsv: {LS.l2s3_seen_viol(st) == False{} : Bool}
  for htr: {LS.strengthen_restrict_trans(LS.l2s3_cur(st), next_cur) == True{} : Bool}
  {LS.l2s3_seen_viol(LS.l2s3_step_state(st, next_cur, snap)) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law strengthen_restrict_l2s_never_bad:
  for +steps: List<&2, LS.Step3>
  for +end_st: LS.L2S3
  for hrun: {LS.l2s3_run_strengthen(steps) == Some{end_st} : Maybe<&2, LS.L2S3>}
  {LS.l2s3_bad(end_st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law saved_ok_strengthened_l2s_step1_sound:
  for +st: LS.L2SBit
  for +next_cur: LS.BitSt
  for +snap: Bool
  for hprev: {LS.l2sbit_bad(st) == False{} : Bool}
  for htr: {LS.saved_ok_restrict_trans(LS.l2sbit_cur(st), next_cur) == True{} : Bool}
  {LS.l2sbit_bad(LS.l2sbit_step_state(st, next_cur, snap)) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law inf_branch_obs_congruence:
  for +p1: LS.InfBranchState
  for +p2: LS.InfBranchState
  for +q: LS.InfBranchState
  for heq: {LS.st4_eq(LS.inf_branch_obs(p1), LS.inf_branch_obs(p2)) == True{} : Bool}
  Logic.And(
    {LS.inf_branch_trans(p1, q) == LS.inf_branch_trans(p2, q) : Bool},
    Logic.And(
      {LS.inf_branch_fair(p1) == LS.inf_branch_fair(p2) : Bool},
      Logic.And(
        {LS.inf_branch_viol(p1) == LS.inf_branch_viol(p2) : Bool},
        {LS.inf_branch_lemma(p1) == LS.inf_branch_lemma(p2) : Bool})))

# [proof->req~behavioral-k-induction~1]
law inf_branch_lemma_not_invariant:
  {Bool.and(
    LS.inf_branch_trans(LS.InfBranchState{LS.B0{}, IntLib.zero()},
      LS.InfBranchState{LS.B3{}, IntLib.zero()}),
    Bool.not(LS.inf_branch_lemma(LS.InfBranchState{LS.B3{}, IntLib.zero()}))) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law inf_branch_strengthened_certifies_bad:
  {LS.maybe_inf_branch_is_bad(LS.inf_branch_run_restrict(LS.inf_branch_witness_steps())) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law hidden_base_obs_congruence:
  for +s1: LS.HidState
  for +s2: LS.HidState
  for +s_next: LS.HidState
  for heq: {Logic.bool_eq(LS.hid_obs(s1), LS.hid_obs(s2)) == True{} : Bool}
  {LS.hidden_inv_trans(s1, s_next) == LS.hidden_inv_trans(s2, s_next) : Bool}

# [proof->req~behavioral-k-induction~1]
law restrict_preserves_obs_congruence:
  for +s1: LS.HidState
  for +s2: LS.HidState
  for +s_next: LS.HidState
  for heq: {Logic.bool_eq(LS.hid_obs(s1), LS.hid_obs(s2)) == True{} : Bool}
  {LS.hidden_restrict_obs_trans(s1, s_next) == LS.hidden_restrict_obs_trans(s2, s_next) : Bool}

# [proof->req~behavioral-k-induction~1]
law hidden_non_obs_lemma_breaks_congruence:
  {Bool.and(
    Logic.bool_eq(LS.hid_obs(LS.HidState{False{}, False{}}), LS.hid_obs(LS.HidState{False{}, True{}})),
    Bool.and(
      LS.hidden_restrict_hid_trans(LS.HidState{False{}, False{}}, LS.HidState{False{}, False{}}),
      Bool.not(LS.hidden_restrict_hid_trans(LS.HidState{False{}, True{}}, LS.HidState{False{}, False{}}))))
    == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law non_inv_restrict_l2s_never_bad:
  for +steps: List<&2, LS.Step3>
  for +end_st: LS.L2S3
  for hrun: {LS.non_inv_run_restrict(steps) == Some{end_st} : Maybe<&2, LS.L2S3>}
  {LS.l2s3_bad(end_st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law non_inv_unrestricted_has_bad_lasso:
  {LS.maybe_l2s3_is_bad(LS.non_inv_run_unrestricted(LS.non_inv_bad_witness_steps())) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_all_prefixes_valid:
  for +n: Nat
  {LS.vac_is_init_path(LS.vac_prefix(n)) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_emptiness_inv_init:
  {LS.vac_emp_inv(LS.l2s_emp_init()) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_emptiness_inv_step:
  for +st: LS.L2SEmp
  for +next_cur: Bool
  for +snap: Bool
  for hinv: {LS.vac_emp_inv(st) == True{} : Bool}
  for htr: {LS.vac_trans(LS.l2s_emp_cur(st), next_cur) == True{} : Bool}
  {LS.vac_emp_inv(LS.l2s_emp_step_state(st, next_cur, snap)) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_emptiness_never_bad:
  for +steps: List<&2, LS.EmpStep>
  for +end_st: LS.L2SEmp
  for hrun: {LS.vac_emp_run(steps) == Some{end_st} : Maybe<&2, LS.L2SEmp>}
  {LS.l2s_emp_bad(end_st) == False{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_asserts_all:
  for +traces: List<&2, LS.TraceItem>
  for +kind: LS.AssertKind
  for hvac: {LS.model_possible(traces) == False{} : Bool}
  {LS.model_asserts(traces, kind) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law vacuous_iff_asserts_false:
  for +traces: List<&2, LS.TraceItem>
  {Bool.not(LS.model_possible(traces)) == LS.model_asserts(traces, LS.AssertFalse{}) : Bool}

# [proof->req~behavioral-k-induction~1]
law feasible_inf_obs_congruence:
  for +p1: LS.FeasInfState
  for +p2: LS.FeasInfState
  for +q: LS.FeasInfState
  for heq: {Logic.bool_eq(LS.feas_obs(p1), LS.feas_obs(p2)) == True{} : Bool}
  Logic.And(
    {LS.feas_trans(p1, q) == LS.feas_trans(p2, q) : Bool},
    {LS.feas_fair(p1) == LS.feas_fair(p2) : Bool})

# [proof->req~behavioral-k-induction~1]
law feasible_inf_emptiness_certifies_bad:
  {LS.maybe_feas_is_bad(LS.feas_run(LS.feas_witness_steps())) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_has_succ:
  for +x: IntLib.Integer
  {LS.counter_trans(x, IntLib.int_add(x, IntLib.one())) == True{} : Bool}

# [proof->req~behavioral-k-induction~1]
law counter_no_loop_012:
  {Bool.and(
    Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.one())),
    Bool.and(
      Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.of_nat(2n))),
      Bool.not(IntLib.int_eq(IntLib.one(), IntLib.of_nat(2n))))) == True{} : Bool}

# Mutation-sensitive universal law: every lemma admitted by `Candidate.admit_lemma`
# is both an invariant AND preserves `FairObsCongruence` on `HidState` transitions
# (`hidden_restrict_by`).
# [proof->req~behavioral-k-induction~1]
law candidate_admits_only_congruent_lemmas:
  for +lem: LS.LemmaKind
  for +s1: LS.HidState
  for +s2: LS.HidState
  for +s_next: LS.HidState
  for hadm: {Candidate.admit_lemma(lem) == True{} : Bool}
  for heq: {Logic.bool_eq(LS.hid_obs(s1), LS.hid_obs(s2)) == True{} : Bool}
  Logic.And(
    {LS.lemma_is_invariant(lem) == True{} : Bool},
    {LS.hidden_restrict_by(lem, s1, s_next) == LS.hidden_restrict_by(lem, s2, s_next) : Bool})

# [utest->req~behavioral-k-induction~1]
law observations:
  {Comparison.main() == [1n, 0n, 1n, 1n, 0n, 0n, 1n, 1n, 1n, 0n] : List<&2, Nat>}
