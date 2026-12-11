import Clafer.BendVerificationFiniteExamples

example : Clafer.BendVerificationFiniteExamples.observations =
    [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] := rfl

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
def main : IO Unit :=
  IO.println s!"{Clafer.BendVerificationFiniteExamples.observations}"
