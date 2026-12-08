import DPGraph.BendRestriction
import Lean

-- [itest->req~dpgraph-semantics-examples~1]
def main : IO Unit := do
  let infinite : Nat := DPGraph.BendRestriction.Infinite.restricted.val.obj (5 : Nat)
  IO.println (Lean.toJson (DPGraph.BendRestriction.Fixture.finiteObservations ++ [infinite])).compress
