import DPGraph.BendRelation
import Lean.Data.Json

-- [itest->req~span-set-valuedness~1]
-- [itest->req~span-examples~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendRelation.Fixture.observations).compress
