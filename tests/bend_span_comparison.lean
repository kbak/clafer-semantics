import DPGraph.BendSpan
import Lean

-- [itest->req~span-representation~1]
-- [itest->req~span-inversion~1]
-- [itest->req~span-examples~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendSpan.Fixture.observations).compress
