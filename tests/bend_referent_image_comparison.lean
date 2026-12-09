import DPGraph.BendReferentImageExamples
import Lean.Data.Json

-- [itest->req~dpgraph-referent-image~1]
-- [itest->req~dpgraph-declaration-image~1]
def main : IO Unit := IO.println (Lean.toJson DPGraph.BendReferentImageExamples.observations).compress
