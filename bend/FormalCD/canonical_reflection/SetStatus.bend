import Base
import ./KeyFixture.bend as Key
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Fixture.bend as Logic

# The record retains the original fixed packet's entire rejection proposition.
type Evidence is Type:
  Rejected{proof: Key.RepeatedSet() -> Empty}

# Inline the established two-original-occurrence argument at the expected
# callback type, avoiding eta synthesis for the imported dependent arity family.
# [proof->req~span-representation~1]
def checked() -> Evidence:
  Rejected{proof => Logic.false_true(Equal.cong(Vertex.Box<Dependent.Head<Unit,u => Bool>>,Bool,Key.position,Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},
    proof(Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},Ends.Ends{{==},{==}})))}

def report(evidence: Evidence) -> Nat:
  match evidence:
    case Rejected{proof}: 0n

def main() -> Nat:
  report(checked())
