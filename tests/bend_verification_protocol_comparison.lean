import Clafer.BendVerificationProtocolExamples

example : Clafer.BendVerificationProtocolExamples.observations =
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] := rfl

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [itest->req~clafer-effective-core~1]
def main : IO Unit :=
  IO.println s!"{Clafer.BendVerificationProtocolExamples.observations}"
