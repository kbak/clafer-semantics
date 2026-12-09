import FormalCD.BendCanonicalReflectionExamples

-- [itest->req~formalcd-metamodel-realization~1]
-- [itest->req~formalcd-realization-boundaries~1]
def main : IO Unit := IO.println (repr (FormalCD.BendCanonicalReflectionExamples.observations false))
