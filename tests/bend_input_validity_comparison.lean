import Clafer.BendInputValidityExamples

-- [itest->req~clafer-input-wellformedness~1]
-- [itest->req~clafer-finite-traversal~1]
-- [itest->req~clafer-constraint-boundary~1]
def main : IO Unit := IO.println (Clafer.BendInputValidityExamples.observations 2)
