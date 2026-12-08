import Clafer.Examples.BendMultiplicity
import Lean.Data.Json.Parser

open Clafer.Examples.BendMultiplicity

/-- Compare the actual Lean structural checker on externally supplied count vectors. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected one fixture JSON path"
  let input ← IO.FS.readFile path
  let cases ← IO.ofExcept <| (Lean.Json.parse input).bind Lean.Json.getArr?
  let mut results : Array Lean.Json := #[]
  for item in cases do
    let optionalChild ← IO.ofExcept <| item.getObjValAs? Bool "optional"
    let counts ← IO.ofExcept <| item.getObjValAs? (List Nat) "counts"
    results := results.push <| Lean.toJson (verdict optionalChild counts)
  IO.println <| (Lean.Json.arr results).compress

-- [utest->req~clafer-checker-witnesses~1]
def smokeTests : IO Unit := do
  unless verdict false [1, 1] && !verdict false [2, 0] &&
      verdict true [0] && verdict true [1] && !verdict true [2] do
    throw <| IO.userError "per-parent multiplicity witnesses failed"

#eval smokeTests
