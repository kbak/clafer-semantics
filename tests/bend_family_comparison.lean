import DPGraph.BendFamily
import Lean

-- [itest->req~span-family-correspondence~1]
-- [itest->req~span-examples~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendFamily.Fixture.observations).compress
