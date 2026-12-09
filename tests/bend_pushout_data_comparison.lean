import DPGraph.BendPushoutDataExamples
import Lean.Data.Json

-- [itest->req~dpgraph-pushout-data~1]
-- [itest->req~formula-translation~1]
-- [itest->req~dpgraph-model-reduct~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendPushoutDataExamples.observations).compress
