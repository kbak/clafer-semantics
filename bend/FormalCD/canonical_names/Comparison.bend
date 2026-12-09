import Base
import ./Candidate.bend as Candidate
import ./Primary.bend as Primary
import ./User.bend as User
import ./InclusionFixture.bend as InclusionFixture
import ../../DPGraph/semantic/Function.bend as Fn
import ../reification/Fixture.bend as RegistryProof
import ./Context.bend as Source
import ./Kinds.bend as Kinds
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/NamePacket.bend as Packet
import ../metamodel/Shape.bend as Shape
import ../encoding/Observation.bend as Observation
import ../reification/Candidate.bend as Registry
import ../reification/Tags.bend as Tags
import ../reification/Subset.bend as Subset
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/ambient/Vertex.bend as Vertex

def identifier(a: Metadata.Annotation<Bool>) -> Nat:
  match a:
    case Metadata.NoPredefined{}: 2n
    case Metadata.Predefined{i}: Observation.number(i)

def singleton_number(found: (Vertex.Contains(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Packet.vertex(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,SourcePacket.packet(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image()),Shape.NClass{}),Tags.Vertex{False{}}) &
    (&i: Bool -> (Context.IdentifierAt(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Tags.Vertex{False{}},i) & Context.KindAt(Bool,Registry.registry(),i,Metadata.Singleton{}))))) -> Nat:
  match found:
    case (owned,(i,evidence)): Observation.number(i)

def singleton() -> Nat:
  singleton_number(Kinds.single_forward(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),
      Primary.annotations(),i => (Registry.kind(i),{==}))(Tags.Vertex{False{}},(Vertex.Box{Subset.Member{False{},{==}}},{==})))

def primitive_number(found: (Vertex.Contains(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Packet.vertex(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,SourcePacket.packet(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image()),Shape.NClass{}),Tags.Vertex{True{}}) &
    (&i: Bool -> (Context.IdentifierAt(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Tags.Vertex{True{}},i) & Context.KindAt(Bool,Registry.registry(),i,Metadata.Primitive{}))))) -> Nat:
  match found:
    case (owned,(i,evidence)): Observation.number(i)

def primitive() -> Nat:
  primitive_number(Kinds.domain_forward(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),
      Primary.annotations(),i => (Registry.kind(i),{==}))(Tags.Vertex{True{}},(Vertex.Box{Subset.Member{True{},{==}}},{==})))

def decoded_name(-U: Data, -Id: Data, +code: Context.Code<U,Id>, +x: U, valid: Context.Valid<U,Id,code>) -> Name.Name:
  match valid:
    case Context.Valid{text_live,name_live,identifier_live,respects,injective}:
      Fn.observe(U,Name.Name,Context.name(U,Id,code),x,name_live)

def user_name(+v: Bool) -> Name.Name:
  decoded_name(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata()),Tags.Vertex{v},User.context())

def inclusion_name() -> Name.Name:
  decoded_name(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Bool,Empty,Symbol.Symbol,Bool,RegistryProof.kind_metadata()),Tags.Arrow{False{}},
    Source.valid(Bool,Bool,Empty,Symbol.Symbol,Bool,RegistryProof.kind_metadata(),InclusionFixture.metadata_live()))

def reserved_name(member: Vertex.Contains(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Packet.vertex(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,SourcePacket.packet(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()),Shape.NPredefStr{}),Tags.TextValue{Name.Name{"Reserved",{==}}})) -> Name.Name:
  match member:
    case (x,owned):
      Tags.read_text(Bool,Bool,Empty,Symbol.Symbol,Name.Name{"",{==}},Observation.embed(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Registry.vertex(Shape.PredefStr{}),x,RegistryProof.extents_valid(Shape.PredefStr{})))

# Executable observations of the actual decoder and extracted original identifiers.
def main() -> List<&2,Nat>:
  [Observation.number(String.eq(Name.text(Candidate.name(Tags.Vertex{False{}})),"Reserved")),
   Observation.number(String.eq(Name.text(Candidate.name(Tags.Vertex{True{}})),"Reserved")),
   Observation.number(String.eq(Name.text(Candidate.name(Tags.Symbol{Symbol.Cover{42n}})),"")),
   identifier(Source.identifier(Bool,Empty,Empty,Symbol.Symbol,Bool,v => Metadata.Predefined{v},Tags.Vertex{False{}})),
   identifier(Source.identifier(Bool,Empty,Empty,Symbol.Symbol,Bool,v => Metadata.Predefined{v},Tags.Vertex{True{}})),
   singleton(),primitive(),Observation.number(String.eq(Name.text(reserved_name(User.unrealized_alias())),"Reserved")),
   Observation.number(String.eq(Name.text(user_name(False{})),"User")),Observation.number(String.eq(Name.text(user_name(True{})),"User")),
   Observation.number(String.eq(Name.text(inclusion_name()),"isA"))]
