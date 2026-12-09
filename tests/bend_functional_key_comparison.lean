import DPGraph.BendFunctionalKeyExamples
import Lean.Data.Json

-- [itest->req~predicate-key-functional~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendFunctionalKeyExamples.observations).compress
