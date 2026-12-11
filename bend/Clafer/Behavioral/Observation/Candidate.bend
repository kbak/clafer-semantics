import Base
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ./Partial.bend as Partial
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-08 behavioral
# observation gate.
# Single-site mutation toggle: when False{}, partial Boolean disjunction switches
# from strict D3 definedness (`Partial.satisfies_partial_at`) to buggy short-circuit
# definedness (`Partial.short_circuit_satisfies_sig`), allowing `truth ∨ missing`
# to satisfy despite an undefined right-hand operand.
# [impl->req~behavioral-reference-atoms~1]
def strict_boolean_definedness() -> Bool:
  True{}

def or_truth_missing() -> Partial.PFormula:
  Partial.POr{Partial.PTruth{}, Partial.PAtom{0n}}

def dispatch_or_truth_missing(mode: Bool) -> Bool:
  match mode:
    case True{}:
      Partial.satisfies_partial_at(4n, 8n, 3n,
        Examples.missing_pctx(), True{}, FormulaExamples.source_env(),
        or_truth_missing(), 0n)
    case False{}:
      Lifetime.sig_at(3n,
        Trace.trace_loop(4n, 8n, 3n, TracesExamples.cycling()),
        Partial.short_circuit_satisfies_sig(4n, 8n, 3n,
          Examples.missing_pctx(), True{}, FormulaExamples.source_env(),
          or_truth_missing()),
        0n)

# Evaluates `truth ∨ missing` on `missing_pctx` at t = 0:
# returns False{} under strict D3 definedness, and flips to True{} under the
# short-circuit mutant.
# [impl->req~behavioral-reference-atoms~1]
def check_or_truth_missing() -> Bool:
  dispatch_or_truth_missing(strict_boolean_definedness())
