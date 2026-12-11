import Clafer.Examples.BendInitializer
import Lean.Data.Json.Parser

open Clafer.Examples.BendInitializer

/-- Postfix: nonnegative literals, -1 empty, -2 division (left before right). -/
def expression (code : List Int) : Except String Expr :=
  code.mapM fun token =>
    if token = -1 then .ok .empty
    else if token = -2 then .ok .divide
    else if token ≥ 0 then .ok (.literal token.toNat)
    else .error "unknown expression token"

def result (rhs : Observation) (accepted : Bool) : Lean.Json :=
  let (tag, value) : Nat × Int := match rhs with
    | none => (0, 0)
    | some none => (1, 0)
    | some (some n) => (2, n)
  Lean.toJson [Lean.toJson tag, Lean.toJson value,
    Lean.toJson (if accepted then (1 : Nat) else 0)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected fixture JSON path"
  let input ← IO.FS.readFile path
  let cases ← IO.ofExcept <| (Lean.Json.parse input).bind Lean.Json.getArr?
  let mut results : Array Lean.Json := #[]
  for item in cases do
    let code ← IO.ofExcept <| item.getObjValAs? (List Int) "code"
    let present ← IO.ofExcept <| item.getObjValAs? Bool "present"
    let target ← IO.ofExcept <| item.getObjValAs? Nat "target"
    let expr ← IO.ofExcept <| expression code
    let rhs ← IO.ofExcept <| observe expr
    let accepted ← IO.ofExcept <| check expr present target
    results := results.push (result rhs accepted)
  IO.println <| (Lean.Json.arr results).compress

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-integer-arithmetic~1]
def smokeTests : IO Unit := do
  let quotient ← IO.ofExcept <| expression [7, 2, -2]
  let missing ← IO.ofExcept <| expression [6, 0, -2, 2, -2]
  let quotientValue ← IO.ofExcept <| observe quotient
  let missingValue ← IO.ofExcept <| observe missing
  let absent ← IO.ofExcept <| check missing false 3
  let present ← IO.ofExcept <| check missing true 3
  unless quotientValue == some (some 3) && missingValue == none && absent && !present do
    throw <| IO.userError "partial initializer witnesses failed"
  for code in [[], [-2], [0, 1]] do
    let malformed ← IO.ofExcept <| expression code
    match observe malformed with
    | .error _ => pure ()
    | .ok _ => throw <| IO.userError "malformed expression became an RHS observation"

#eval smokeTests
