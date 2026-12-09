import Base

# SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ../../DPGraph/ambient/Vertex.bend as Vertex

def number(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def unit_number(value: Vertex.Box<Unit>) -> Nat:
  match value:
    case Vertex.Box{Unit{}}: 0n

# Original indices, actual repeated targets, retained isolated full bindings,
# empty-fiber size, and the two explicitly rejected descriptor observations.
# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [number(Candidate.recovered(False{})),number(Candidate.recovered(True{})),
   unit_number(Fixture.target(False{})),unit_number(Fixture.target(True{})),
   Fixture.isolated(0n),Fixture.isolated(1n),Fixture.zero_count(0n),
   number(Fixture.collapsed_observed(False{})),number(Fixture.collapsed_observed(True{})),number(Fixture.wrong_observed())]
