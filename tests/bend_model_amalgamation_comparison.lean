import DPGraph.BendModelAmalgamationExamples
import Lean.Data.Json

-- [itest->req~dpgraph-model-amalgamation~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendModelAmalgamationExamples.observations).compress
