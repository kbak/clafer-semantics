import Base
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent

def number(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# [itest->req~formalcd-realization-boundaries~1]
# [itest->req~formalcd-formula-identity~1]
def main() -> List<&2,Nat>:
  [number(Fixture.empty_status()),number(Fixture.zero_status()),number(Fixture.positive_total_status()),
   number(Candidate.key_check([True{}])),number(Candidate.key_check([False{},True{}])),
   Fixture.count(Vertex.Box<Dependent.Head<Bool,Fixture.collision_indices>>,Fixture.original_links(True{})),
   number(Fixture.same_symbol_status()),number(Fixture.distinct_symbol_status()),
   number(Fixture.isolated_image(False{})),number(Fixture.isolated_image(True{}))]
