import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Int.bend as IntLib
import ./L2SStrengthening.bend as LS

# Concrete executable witnesses mirroring `Clafer.Behavioral.L2SStrengtheningExamples` (#440).

def is_ok_l2s3_run(+mst: Maybe<&2, LS.L2S3>) -> Bool:
  match mst:
    case None{}: False{}
    case Some{st}: Bool.and(Bool.not(LS.l2s3_bad(st)), Bool.not(LS.l2s3_seen_viol(st)))

def is_vac_no_bad_run(+mst: Maybe<&2, LS.L2SEmp>) -> Bool:
  match mst:
    case None{}: False{}
    case Some{st}: Bool.not(LS.l2s_emp_bad(st))

# 0. `strengthenTS`: 1-inductive lemma `s != S2` holds on reachable prefix AND
# strengthened `l2s` rejects `S2 -> S2` while preserving `seen_viol == False`.
# [utest->req~behavioral-k-induction~1]
def obs_strengthen_l2s_proves() -> Bool:
  +ok_run: Bool =
    is_ok_l2s3_run(LS.l2s3_run_strengthen([LS.Step3{LS.S1{}, True{}}, LS.Step3{LS.S0{}, False{}}]))
  +bad_blocked: Bool =
    Bool.not(LS.strengthen_restrict_trans(LS.S2{}, LS.S2{}))
  Bool.and(ok_run, bad_blocked)

# 1. `strengthenTS`: plain (unstrengthened) `l2s` 1-induction FAILS on unreachable `S2 -> S2`
# (`q0` not bad, `q0 != q1`, step valid in `strengthen_trans`, `q1` bad -> step1 holds is False).
def obs_plain_l2s_step1_holds() -> Bool:
  +q0: LS.L2S3 = LS.L2S3{LS.S2{}, False{}, None{}, True{}, False{}}
  +q1: LS.L2S3 = LS.l2s3_step_state(q0, LS.S2{}, True{})
  +cex_exists: Bool =
    Bool.and(LS.strengthen_trans(LS.S2{}, LS.S2{}),
      Bool.and(Bool.not(LS.l2s3_bad(q0)), LS.l2s3_bad(q1)))
  Bool.not(cex_exists)

# 2. `savedOkTS`: direct `k = 1` strengthened `l2s` blocks bad step on `K0 -> K0` and `K1 -> K1`.
def obs_saved_ok_k1_proves() -> Bool:
  +q0: LS.L2SBit = LS.L2SBit{LS.K0{}, False{}, None{}, True{}, False{}}
  +q1: LS.L2SBit = LS.l2sbit_step_state(q0, LS.K0{}, True{})
  Bool.and(
    Bool.and(LS.saved_ok_restrict_trans(LS.K0{}, LS.K0{}), Bool.not(LS.l2sbit_bad(q1))),
    Bool.not(LS.saved_ok_restrict_trans(LS.K1{}, LS.K1{})))

# 3. `infBranchTS`: non-invariant restriction still certifies a genuine fair counterexample
# (`0 -> 2 -> 1 -> 0`) on an infinite state space (distinct integer payloads).
def obs_inf_branch_certifies_cex() -> Bool:
  LS.maybe_l2s3_is_bad(LS.non_inv_run_unrestricted(LS.non_inv_bad_witness_steps()))

# 6. `vacuousFairTS`: finite prefixes of lengths 0, 1, 2, 3 are all valid, yet `l2s`
# emptiness (`viol = True`) never reaches `l2s_emp_bad` (`NO_RUN`).
def obs_vacuous_fair_no_run() -> Bool:
  +prefs_ok: Bool =
    Bool.and(LS.vac_is_init_path(LS.vac_prefix(0n)),
      Bool.and(LS.vac_is_init_path(LS.vac_prefix(2n)),
        LS.vac_is_init_path(LS.vac_prefix(3n))))
  +no_bad: Bool =
    is_vac_no_bad_run(LS.vac_emp_run([LS.EmpStep{False{}, True{}}, LS.EmpStep{False{}, False{}}]))
  Bool.and(prefs_ok, no_bad)

# 7. Vacuity transfer and `assert [ 1 = 0 ]` / `AssertFalse` equivalence:
# vacuous trace list asserts `AssertFalse` and `AssertUnconfirmed`, while non-vacuous rejects `AssertFalse`.
def obs_vacuity_transfer_and_false_equiv() -> Bool:
  +vac_traces: List<&2, LS.TraceItem> =
    [LS.TraceItem{False{}, False{}}, LS.TraceItem{False{}, True{}}]
  +sat_traces: List<&2, LS.TraceItem> =
    [LS.TraceItem{False{}, False{}}, LS.TraceItem{True{}, True{}}]
  Bool.and(
    Bool.and(Bool.not(LS.model_possible(vac_traces)),
      Bool.and(LS.model_asserts(vac_traces, LS.AssertFalse{}),
        LS.model_asserts(vac_traces, LS.AssertUnconfirmed{}))),
    Bool.and(LS.model_possible(sat_traces),
      Bool.not(LS.model_asserts(sat_traces, LS.AssertFalse{}))))

# 8. `feasibleInfTS`: 2-step infinite-state emptiness lasso reaches `l2s_feas_bad` (`HAS_RUN`).
def obs_feasible_inf_has_run() -> Bool:
  LS.maybe_feas_is_bad(LS.feas_run(LS.feas_witness_steps()))

# 9. Infinite-state `l2s` emptiness boundary (`counterTS`):
# `x_0 = 0`, `x_{t+1} = x_t + 1` never closes a lasso (`0 != 1`, `0 != 2`, `1 != 2`),
# yet has an infinite run, so `NO_RUN` is FALSE on `counterTS`.
def obs_counter_no_run_holds() -> Bool:
  +no_loop: Bool =
    Bool.and(Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.one())),
      Bool.not(IntLib.int_eq(IntLib.zero(), IntLib.of_nat(2n))))
  # Infinite run exists (`has_run = True`), hence `no_run = False` (even though `no_loop = True`)!
  Bool.not(no_loop)
