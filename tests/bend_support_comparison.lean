import DPGraph.BendSupportExamples
import Lean.Data.Json

-- [itest->req~span-representation~1]
-- [itest->req~span-composition~1]
-- [itest->req~span-set-valuedness~1]
-- [itest->req~span-relation-composition~1]
-- [itest->req~span-examples~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendSupportExamples.observations).compress
