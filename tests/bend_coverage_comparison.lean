import DPGraph.BendCoverageExamples
import Lean.Data.Json

-- [itest->req~predicate-cover~1]
-- [itest->req~predicate-disjointness~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendCoverageExamples.observations).compress
