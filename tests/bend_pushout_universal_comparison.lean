import DPGraph.BendPushoutUniversalExamples
import Lean.Data.Json

-- [itest->req~dpgraph-pushout-universal~1]
-- [itest->req~dpgraph-morphisms~1]
-- [itest->req~formula-translation~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendPushoutUniversalExamples.observations).compress
