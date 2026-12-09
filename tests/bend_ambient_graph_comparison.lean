import DPGraph.BendAmbientGraphExamples
import Lean.Data.Json

-- [itest->req~setmap-semantic-graph~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendAmbientGraphExamples.observations).compress
