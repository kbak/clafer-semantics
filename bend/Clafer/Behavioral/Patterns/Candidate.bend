import Base
import ../FormulasIntegers/Formula.bend as Formula
import ../FormulasIntegers/Examples.bend as FormulaExamples
import ./Patterns.bend as Patterns
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-09 behavioral
# patterns, modifiers, transitions, properties, absent-reference, and abstract
# multiplicity gate.
# Single-site mutation toggle: when False{}, pattern expansion switches from the
# accepted D2 formulas (`Patterns.pattern_expand`) to the historical pre-D2
# compiler formulas (`Patterns.pinned_pre_d2_expand`), flipping both the
# `between` late-trigger regression (`obs_13`) and the `after` first-opener
# regression (`obs_14`) from `False{}` to `True{}`.
# [impl->req~behavioral-patterns~1]
def d2_corrected_patterns() -> Bool:
  True{}

def expand_pattern_mode(+mode: Bool, +pat: Patterns.PatKind, +sc: Patterns.Scope) ->
    Formula.SourceFormula:
  match mode:
    case True{}: Patterns.pattern_expand(pat, sc)
    case False{}: Patterns.pinned_pre_d2_expand(pat, sc)

# [impl->req~behavioral-patterns~1]
def expand_pattern(+pat: Patterns.PatKind, +sc: Patterns.Scope) -> Formula.SourceFormula:
  expand_pattern_mode(d2_corrected_patterns(), pat, sc)

# Evaluates `follow s p` in scope `between q r` on `Examples.later_trigger_ctx()`
# at root t = 0: returns False{} under accepted D2 expansion and flips to True{}
# under the pre-D2 mutant.
# [impl->req~behavioral-patterns~1]
def check_follow_between_later_trigger() -> Bool:
  Formula.eval_at(4n, 8n, 3n, Examples.later_trigger_ctx(), True{},
    FormulaExamples.root_env(),
    expand_pattern(
      Patterns.PFollow{Examples.pat_s(), Examples.pat_p()},
      Patterns.SBetween{Examples.pat_q(), Examples.pat_r()}),
    0n)

# Evaluates `precede s p` in scope `after q` on `Examples.repeated_opener_ctx()`
# at root t = 0: returns False{} under accepted D2 expansion and flips to True{}
# under the pre-D2 mutant.
# [impl->req~behavioral-patterns~1]
def check_precede_after_repeated_opener() -> Bool:
  Formula.eval_at(4n, 8n, 3n, Examples.repeated_opener_ctx(), True{},
    FormulaExamples.root_env(),
    expand_pattern(
      Patterns.PPrecede{Examples.pat_s(), Examples.pat_p()},
      Patterns.SAfter{Examples.pat_q()}),
    0n)
