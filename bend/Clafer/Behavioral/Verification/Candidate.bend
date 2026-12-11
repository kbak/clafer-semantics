import Base
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Environment.bend as Environment
import ../Observation/Partial.bend as Partial
import ./Composition.bend as Composition
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-11 behavioral
# verification gate.
# Single-site mutation toggle: when False{}, strict partial domain checking is
# dropped and `check_program` falls back to `Composition.program_check_truth_only`,
# simultaneously flipping:
#   - obs_14 (`check_once_missing_at_zero_undef`:   1 -> 0),
#   - obs_19 (`check_strict_false_implication_sat`: 0 -> 1),
#   - obs_21 (`check_partial_domain_cases_undef`:   1 -> 0).
# [impl->req~behavioral-qualification~1]
def check_strict_domain() -> Bool:
  True{}

def run_program_check(+strict: Bool, +nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +prog: Composition.FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) -> Composition.ProgVerdict:
  match strict:
    case True{}: Composition.program_check(nc, nu, last, pctx, prog, env, t)
    case False{}: Composition.program_check_truth_only(nc, nu, last, pctx, prog, env, t)

# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-verification~1]
def check_program(+nc: Nat, +nu: Nat, +last: Nat,
    +pctx: Partial.PartCtx<nc, nu, last>,
    +prog: Composition.FormulaProgram,
    +env: Environment.ListEnv<nu>, +t: Nat) -> Composition.ProgVerdict:
  run_program_check(check_strict_domain(), nc, nu, last, pctx, prog, env, t)

# Mutation witness 1 (obs_14, 1 -> 0): partial `once` at t = 2 is ProgUndefined{}
# despite a true witness at slot 1 because t = 0 is undefined.
# [impl->req~behavioral-qualification~1]
# [impl->req~behavioral-past-verification~1]
def check_once_missing_at_zero_undef() -> Bool:
  Composition.prog_verdict_eq(
    check_program(1n, 1n, 1n,
      Composition.smoke_pctx_missing_at_zero(),
      Composition.smoke_prog_once(),
      Composition.smoke_env_root(), 2n),
    Composition.ProgUndefined{})

# Mutation witness 2 (obs_19, 0 -> 1): strict partial implication `¬⊤ → atom`
# is ProgUndefined{} (so comparing to ProgSatisfied{} is False{}), whereas the
# truth-only mutant wrongly accepts it as ProgSatisfied{} (True{}).
# [impl->req~behavioral-qualification~1]
def check_strict_false_implication_sat() -> Bool:
  Composition.prog_verdict_eq(
    check_program(1n, 1n, 0n,
      Composition.smoke_pctx_missing0(),
      Composition.smoke_prog_implies(),
      Composition.smoke_env_root(), 0n),
    Composition.ProgSatisfied{})

def check_early_truth_undef() -> Bool:
  Composition.prog_verdict_eq(
    check_program(4n, 8n, 3n,
      Examples.partial_table_pctx(1n, True{}),
      Examples.prog_ev_atom0(),
      Examples.env8(TracesExamples.f8_3()), 0n),
    Composition.ProgUndefined{})

def check_missing_domain_undef() -> Bool:
  Composition.prog_verdict_eq(
    check_program(4n, 8n, 3n,
      Examples.missing_domain_pctx(),
      Examples.prog_quant_all_truth(),
      Examples.env8(TracesExamples.f8_0()), 0n),
    Composition.ProgUndefined{})

def check_mixed_members_undef() -> Bool:
  Composition.prog_verdict_eq(
    check_program(4n, 8n, 3n,
      Examples.mixed_members_pctx(),
      Examples.prog_quant_some_mixed(),
      Examples.env8(TracesExamples.f8_0()), 0n),
    Composition.ProgUndefined{})

def check_rebirth_new_domain_undef() -> Bool:
  Composition.prog_verdict_eq(
    check_program(4n, 8n, 3n,
      Examples.partial_table_pctx(2n, False{}),
      Examples.prog_ev_atom0(),
      Examples.env8(TracesExamples.f8_3()), 3n),
    Composition.ProgUndefined{})

# Mutation witness 3 (obs_21, 1 -> 0): strict partial domains remain ProgUndefined{}
# for early truth, missing quantifier domain, partially undefined counted member,
# and rebirth new domain.
# [impl->req~behavioral-qualification~1]
def check_partial_domain_cases_undef() -> Bool:
  Bool.and(check_early_truth_undef(),
    Bool.and(check_missing_domain_undef(),
      Bool.and(check_mixed_members_undef(), check_rebirth_new_domain_undef())))
