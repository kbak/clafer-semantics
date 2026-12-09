import Base
import ./Primary.bend as Primary
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ./Square.bend as Square
import ./Construct.bend as Construct
import ../encoding/Construct.bend as Encoding
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/Tags.bend as Tags
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NameMeaning.bend as Meaning
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# The two realized identifiers alias a name while retaining distinct source objects.
def agreement() -> Square.AgreementInputs<Bool,Empty,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image()>:
  Square.AgreementInputs{Primary.naming(),RegistryProof.exact_image(),Primary.annotations(),Primary.classes(),i => (Registry.registry_name(i),{==})}

def square() -> Square.Inputs<Bool,Empty,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image()>:
  Square.Inputs{agreement(),agreement(),agreement(),agreement(),Primary.metadata_live(),RegistryProof.exact_image(),Primary.metadata_live(),RegistryProof.exact_image()}

def inputs() -> Construct.Inputs<Bool,Empty,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image()>:
  Construct.Inputs{Primary.naming(),Primary.naming(),Primary.naming(),Primary.naming(),Primary.annotations(),RegistryProof.exact_image(),RegistryProof.exact_image(),
    Primary.annotations(),i => (Registry.kind(i),{==}),Primary.annotations(),i => (Registry.kind(i),{==}),Primary.modes(),square()}

# [proof->req~formalcd-metamodel-realization~1]
def context() -> Context.Valid<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata())>:
  Source.valid(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata(),Primary.metadata_live())

# [proof->req~formalcd-metamodel-realization~1]
def discipline() -> Law.Discipline<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,
    Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Registry.registry(),
    SourcePacket.packet(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image())>:
  Construct.discipline(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),inputs())

# The actual restricted full binding satisfies every name obligation.
# [proof->req~formalcd-metamodel-realization~1]
def meaning() -> Meaning.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,
    Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Registry.registry(),
    Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,
      Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,
      Shape.name_binding(),Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
        Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))):
  Construct.meaning(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Arity.vertices,Arity.edges,
    Primary.shape(),Primary.decode,Primary.evaluate,Primary.admitted(),inputs())
