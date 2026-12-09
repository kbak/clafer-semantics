import DPGraph.BendBagKeyExamples
import Lean.Data.Json

-- [itest->req~predicate-key~1]
-- [itest->req~predicate-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendBagKeyExamples.observations).compress
