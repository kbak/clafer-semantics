import Base
import ./Formula.bend as Formula
import ./NormLower.bend as NormLower
import ./Examples.bend as Examples

# Pure executable candidate module (zero proofs) for the V2-07 behavioral
# formulas and integers gate.
# Single-site mutation toggle: when False{}, source formula lowering bypasses
# signed normalization (`NormLower.lower`) and falls back to naive raw lowering
# (`NormLower.naive_lower_without_norm`), negating after lifetime lowering and
# violating the adopted D1 signed-polarity rule.
# [impl->req~behavioral-signed-normalization~1]
def normalize_before_lower() -> Bool:
  True{}

def dispatch_lower(mode: Bool, +f: Formula.SourceFormula) -> Formula.CoreFormula:
  match mode:
    case True{}: NormLower.lower(f)
    case False{}: NormLower.naive_lower_without_norm(f)

# [impl->req~behavioral-signed-normalization~1]
def lower_formula(+f: Formula.SourceFormula) -> Formula.CoreFormula:
  dispatch_lower(normalize_before_lower(), f)

# Evaluates lowered `¬(F error)` on the canonical cycling source fixture at t = 0:
# parent 1 is absent at t = 2, so signed normalization lowers `¬(F error)` to
# parent-bounded `G(¬error)`, returning True{}. Under the mutant, naive lowering
# negates the already parent-cancelled `F error` after lowering and returns False{}.
# [impl->req~behavioral-signed-normalization~1]
def eval_source_not_eventually() -> Bool:
  Formula.core_eval_at(4n, 8n, 3n,
    Examples.cycling_ctx(), Examples.source_env(),
    lower_formula(Formula.FNot{Formula.FEventually{Formula.FAtom{Formula.AConstFalse{}}}}),
    0n)
