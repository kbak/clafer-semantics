import Clafer.BendCompileConstraintMeaningExamples

example : Clafer.BendCompileConstraintMeaningExamples.observations =
    [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1] := rfl

-- [itest->req~clafer-compile-groups~1]
def main : IO Unit :=
  IO.println s!"{Clafer.BendCompileConstraintMeaningExamples.observations}"
