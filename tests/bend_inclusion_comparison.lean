import DPGraph.BendInclusionExamples
import Lean.Data.Json

-- [itest->req~predicate-unary-maps~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendInclusionExamples.observations).compress
