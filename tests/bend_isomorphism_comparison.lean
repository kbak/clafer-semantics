import DPGraph.BendIsomorphismExamples
import Lean.Data.Json

-- [itest->req~span-representation~1]
-- [itest->req~span-examples~1]
def main : IO Unit :=
  IO.println (Lean.toJson DPGraph.BendIsomorphismExamples.observations).compress
