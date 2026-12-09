import Base
import ./ArityFixture.bend as Fixture
import ./ArityPacket.bend as Packet
import ./Descriptor.bend as Descriptor
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Function.bend as Fn

# The implementation supplies occurrence indices on the actual argument keys.
# [impl->req~formalcd-metamodel-disciplines~1]
def index(b: Bool) -> Bool:
  b

def descriptor() -> Descriptor.Code<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool)>:
  Descriptor.Code{Fn.Code{f => Some{Fixture.candidate(Bool)}},f => c => i => Some{index(Vertex.unbox(Bool,i))}}

def selected(+b: Bool) -> Maybe<&2,Bool>:
  Fn.observe(Packet.args_Identity(String,Fixture.packet(Bool)),Maybe<&2,Bool>,
    Descriptor.index_code(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool),descriptor(),Vertex.Box{Unit{}},Fixture.candidate(Bool)),
    Vertex.Box{b},i => (Some{index(Vertex.unbox(Bool,i))},{==}))

def observe_value(m: Maybe<&2,Bool>) -> Nat:
  match m:
    case None{}: 2n
    case Some{value}:
      match value:
        case False{}: 0n
        case True{}: 1n

def observe(b: Bool) -> Nat:
  observe_value(selected(b))

def first(-T: Nat -> Type, pair: &n: Nat -> T(n)) -> Nat:
  match pair:
    case (n,proof): n

def natural_image(+n: Nat) -> Nat:
  first(e => (Descriptor.IndexAt(String,Unit,Fixture.vertices,Fixture.edges(Nat),Unit,Unit,Fixture.packet(Nat),Fixture.descriptor(Nat),Vertex.Box{Unit{}},Fixture.candidate(Nat),Fixture.args_fiber(Nat,Vertex.Box{Unit{}},n),e) & Descriptor.ArgumentValue(String,Unit,Fixture.vertices,Fixture.edges(Nat),Unit,Unit,Fixture.context(),Fixture.packet(Nat),Vertex.Box{Unit{}},Fixture.candidate(Nat),Fixture.args_fiber(Nat,Vertex.Box{Unit{}},n),e)),Fixture.forward(Nat,Vertex.Box{Unit{}},Fixture.args_fiber(Nat,Vertex.Box{Unit{}},n)))

def main() -> List<&2,Nat>:
  [observe(False{}),observe(True{}),natural_image(5n)]
