import DPGraph.BendPredicateSignatureExamples
import Lean.Data.Json

-- [itest->req~predicate-arities~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendPredicateSignatureExamples.observations).compress
