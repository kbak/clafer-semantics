import Base
import ./Candidate.bend as Candidate
import ./Primary.bend as Primary
import ./Packet.bend as SourcePacket
import ../reification/Candidate.bend as Registry
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

def packet() -> Packet.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>:
  SourcePacket.packet(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image())

# [proof->req~formalcd-metamodel-realization~1]
def names_at(+h: Arrow.Head(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Packet.edge(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,packet(),Shape.NName{}))) ->
    Law.LinkName(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Candidate.code(),Packet.edge(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,packet(),Shape.NName{}),h):
  match h:
    case Vertex.Box{Vertex.Box{Basic.Class{v}}}: {==}
    case Vertex.Box{Vertex.Box{Basic.Map{e}}}: match e:

# [proof->req~formalcd-metamodel-realization~1]
def names() -> Law.Names(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Candidate.code(),packet()):
  h => names_at(h)
