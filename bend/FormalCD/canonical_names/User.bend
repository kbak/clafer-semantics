import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ./Square.bend as Square
import ./Construct.bend as Construct
import ./Reserved.bend as ReservedLaw
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/Classification.bend as Classification
import ../reification/Tags.bend as Tags
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex

def annotations() -> Fn.Realizes(Bool,Metadata.Annotation<Bool>,Metadata.annotations(Bool,Bool,Bool,Registry.metadata())):
  v => (Metadata.NoPredefined{},{==})

def classes() -> Fn.Realizes(Bool,Name.Name,Metadata.class_names(Bool,Bool,Bool,Registry.metadata())):
  v => (Name.Name{"User",{==}},{==})

def modes() -> Fn.Realizes(Bool,Metadata.Mode,Metadata.modes(Bool,Bool,Bool,Registry.metadata())):
  e => (Metadata.Bag{},{==})

def metadata_live() -> Metadata.Live(Bool,Bool,Bool,Registry.metadata()):
  ((classes(),e => (Name.Name{"edge",{==}},{==})),(annotations(),modes()))

def impossible_annotation(+i: Bool, same: {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Bool>}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Annotation<Bool>,Bool,Classification.annotated(Bool),Metadata.NoPredefined{},Metadata.Predefined{i},same))

def impossible_name(same: {"Reserved" == "User" : String}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,s => String.eq(s,"Reserved"),"Reserved","User",same)))

def impossible_mode(same: {Metadata.Bag{} == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,Classification.inclusion,Metadata.Bag{},Metadata.Inclusion{},same))

# Source naming permits the two different user classifiers to share a name.
def naming() -> Metadata.Naming<Bool,Bool,Bool,Registry.registry(),Registry.metadata()>:
  Metadata.Naming{v => i => h => Empty.absurd(Metadata.CanonicalAt(Bool,Bool,Bool,Registry.registry(),Registry.metadata(),v,i),impossible_annotation(i,h)),
    v => h => i => same => impossible_name(same),
    v => w => i => h => k => Empty.absurd({v == w : Bool},impossible_annotation(i,h)),
    e => h => Empty.absurd(Metadata.InclusionNameAt(Bool,Bool,Bool,Registry.metadata(),e),impossible_mode(h))}

def agreement() -> Square.AgreementInputs<Bool,Bool,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()>:
  Square.AgreementInputs{naming(),RegistryProof.exact_image(),annotations(),classes(),i => (Registry.registry_name(i),{==})}

def square() -> Square.Inputs<Bool,Bool,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()>:
  Square.Inputs{agreement(),agreement(),agreement(),agreement(),metadata_live(),RegistryProof.exact_image(),metadata_live(),RegistryProof.exact_image()}

def inputs() -> Construct.Inputs<Bool,Bool,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()>:
  Construct.Inputs{naming(),naming(),naming(),naming(),annotations(),RegistryProof.exact_image(),RegistryProof.exact_image(),
    annotations(),i => (Registry.kind(i),{==}),annotations(),i => (Registry.kind(i),{==}),modes(),square()}

# [proof->req~formalcd-metamodel-realization~1]
def context() -> Context.Valid<Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,Source.code(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata())>:
  Source.valid(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata(),metadata_live())

# [proof->req~formalcd-metamodel-realization~1]
def discipline() -> Law.Discipline<Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,
    Source.code(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata()),Registry.registry(),
    SourcePacket.packet(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image())>:
  Construct.discipline(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image(),inputs())

# [proof->req~formalcd-realization-boundaries~1]
def unrealized_alias() -> Vertex.Contains(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Packet.vertex(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,SourcePacket.packet(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()),Shape.NPredefStr{}),Tags.TextValue{Name.Name{"Reserved",{==}}}):
  ReservedLaw.backward(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image(),RegistryProof.exact_image())(Tags.TextValue{Name.Name{"Reserved",{==}}},True{},{==})
