import Base

# SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
import ./Fixture.bend as Fixture
import ./Fiber.bend as Fiber
import ./Descriptor.bend as Canonical
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as Packet
import ../realization/Repeated.bend as Repeated
import ../../DPGraph/ambient/Vertex.bend as Vertex

# The candidate changes the actual optional occurrence index, with the same
# admitted encoding and complete selected formula.
# [impl->req~formalcd-metamodel-realization~1]
def occurrence(i: Vertex.Box<Bool>) -> Vertex.Box<Bool>:
  i

def index(-f: Vertex.Box<Unit>, l: Packet.args_Fiber(Fixture.Ambient(),Fixture.packet(),f)) -> Vertex.Box<Bool>:
  occurrence(Fiber.index(Unit,Unit,Repeated.indices,Repeated.evaluate,f,l))

def code() -> Descriptor.Code<Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet()>:
  Descriptor.Code{Canonical.candidate(Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode),f => l => Some{index(f,l)}}

# Live observation certifies this exact candidate descriptor, including mutants.
def observed(+f: Vertex.Box<Unit>, +l: Packet.args_Fiber(Fixture.Ambient(),Fixture.packet(),f)) ->
    &i: Vertex.Box<Bool> -> Descriptor.IndexAt(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),code(),f,l,i):
  (index(f,l),{==})

def result(-f: Vertex.Box<Unit>, -l: Packet.args_Fiber(Fixture.Ambient(),Fixture.packet(),f),
    value: &i: Vertex.Box<Bool> -> Descriptor.IndexAt(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),code(),f,l,i)) -> Bool:
  match value:
    case (i,proof): Vertex.unbox(Bool,i)

def recovered(+i: Bool) -> Bool:
  result(Vertex.Box{Unit{}},Fixture.link(i),observed(Vertex.Box{Unit{}},Fixture.link(i)))
