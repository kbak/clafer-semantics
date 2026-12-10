import FormalCD.BendMetamodelInventoryExamples

def main : IO Unit :=
  IO.println (Lean.toJson FormalCD.BendMetamodelInventoryExamples.observations).compress
