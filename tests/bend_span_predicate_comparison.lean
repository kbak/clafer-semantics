import DPGraph.BendSpanPredicateExamples
import Lean.Data.Json

-- [itest->req~predicate-inverse~1]
-- [itest->req~predicate-commutation~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendSpanPredicateExamples.observations).compress
