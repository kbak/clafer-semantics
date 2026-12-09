import Base
import ./Fixture.bend as Fixture

# [itest->req~formalcd-metamodel-self-instance~1]
def main() -> List<&2,Nat>:
  [Fixture.formulas(),Fixture.arguments(),Fixture.name_arguments(),
   Fixture.arity_arguments(),Fixture.second_name_index()]
