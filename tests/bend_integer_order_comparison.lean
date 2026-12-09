import FormalCD.BendIntegerOrder

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

-- [itest->req~formalcd-vc-semantics~1]
def main : IO Unit := IO.println ([bit ((7 : Int) ≤ 9), bit ((7 : Int) ≤ 7),
  bit ((9 : Int) ≤ 7), bit ((-5 : Int) ≤ -2), bit ((-2 : Int) ≤ -5),
  bit ((-1 : Int) ≤ 0), bit ((0 : Int) ≤ -1)] : List Nat)
