import DPGraph.BendPredicateInterpretationExamples
import Lean.Data.Json

-- [itest->req~predicate-interpretation~1]
-- [itest->req~dpgraph-model-reduct~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendPredicateInterpretationExamples.observations).compress
