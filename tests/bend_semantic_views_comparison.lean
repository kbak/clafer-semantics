import DPGraph.BendSemanticViewsExamples

-- [itest->req~span-representation~1]
-- [itest->req~dpgraph-morphisms~1]
def main : IO Unit := IO.println (repr (DPGraph.BendSemanticViewsExamples.observations false))
