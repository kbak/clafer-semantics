import DPGraph.BendFoundation
import Lean.Data.Json.Parser

open DPGraph.BendFoundation

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected fixture JSON path"
  let input ← IO.FS.readFile path
  let cases ← IO.ofExcept <| (Lean.Json.parse input).bind Lean.Json.getArr?
  let mut results : Array Lean.Json := #[]
  for item in cases do
    let collapse ← IO.ofExcept <| item.getObjValAs? Bool "collapse"
    let vshift ← IO.ofExcept <| item.getObjValAs? Nat "vshift"
    let eshift ← IO.ofExcept <| item.getObjValAs? Nat "eshift"
    results := results.push <| Lean.toJson (observations collapse vshift eshift)
  IO.println <| (Lean.Json.arr results).compress

-- [utest->req~dpgraph-core~1]
-- [utest->req~dpgraph-interpretation~1]
def smokeTests : IO Unit := do
  unless observations false 0 0 == [0,2,4,5,6,1] &&
      observations true 0 0 == [0,0,0,5,6,0] do
    throw <| IO.userError "full graph binding witnesses failed"

#eval smokeTests
