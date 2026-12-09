import DPGraph.BendMultiplicityBoundsExamples
import Lean.Data.Json

-- [itest->req~predicate-multiplicity~1]
-- [itest->req~predicate-examples~1]
-- [itest->req~span-family-correspondence~1]
-- [itest->req~span-set-valuedness~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendMultiplicityBoundsExamples.observations).compress
