import DPGraph.BendUnaryExamples
import Lean.Data.Json

-- [itest->req~predicate-unary-maps~1]
-- [itest->req~predicate-examples~1]
-- [itest->req~span-family-correspondence~1]
-- [itest->req~span-set-valuedness~1]
-- [itest->req~span-examples~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendUnaryExamples.observations).compress
