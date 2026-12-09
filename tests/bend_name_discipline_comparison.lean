import FormalCD.BendNameDisciplineExamples
import Lean

def main : IO Unit := IO.println (Lean.Json.compress (Lean.toJson FormalCD.BendNameDisciplineExamples.observations))
