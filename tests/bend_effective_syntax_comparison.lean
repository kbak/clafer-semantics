import FormalCD.BendEffectiveSyntaxExamples

def main : IO Unit :=
  IO.println (Lean.toJson FormalCD.BendEffectiveSyntaxExamples.observations).compress
