import FormalCD.BendCanonicalRestrictionsExamples

-- [itest->req~formalcd-metamodel-realization~1]
-- [itest->req~formalcd-realization-boundaries~1]
-- [itest->req~predicate-key~1]
def main : IO Unit :=
  IO.println (repr FormalCD.BendCanonicalRestrictionsExamples.observations)
