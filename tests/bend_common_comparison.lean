-- Standalone Lean comparison oracle for bend/Common/Comparison.bend (V2-01).
-- [itest->req~clafer-finite-checker~1]
-- [itest->req~behavioral-integer-arithmetic~1]

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def inRange (lo : Nat) (hi : Option Nat) (k : Nat) : Bool :=
  decide (lo ≤ k) && match hi with
    | none => true
    | some u => decide (k ≤ u)

private def tdivOpt (a b : Int) : Option Int :=
  if b == 0 then none else some (Int.tdiv a b)

private def tmodOpt (a b : Int) : Option Int :=
  if b == 0 then none else some (Int.tmod a b)

private def nodupNat : List Nat → Bool
  | [] => true
  | h :: t => !t.contains h && nodupNat t

def observations : List Nat :=
  [ b2n (inRange 1 (some 2) 2),
    b2n (inRange 0 none 5),
    b2n (inRange 2 (some 3) 1),
    b2n ((-3 : Int) + 5 == 2),
    b2n (decide ((2 : Int) ≤ -1)),
    b2n ((-3 : Int) * 4 == -12),
    b2n (tdivOpt (-7) 2 == some (-3)),
    b2n (tdivOpt 6 0 == some 0),
    b2n (tmodOpt (-7) 2 == some (-1)),
    b2n ((2 : Int) * (-3) + (-1) == -7),
    b2n (([true, false, true, true].countP id) == 3),
    b2n (nodupNat [10, 20, 30]),
    b2n ("root" == "root" && !("root" == "clafer")),
    b2n (inRange 0 (some 1) 2) ]

theorem observations_exact :
    observations = [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0] := rfl

def main : IO Unit :=
  IO.println observations
