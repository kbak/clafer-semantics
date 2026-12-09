import Base
import ./Primary.bend as Primary
import ./Context.bend as Source
import ./Inclusion.bend as Inclusion
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/Tags.bend as Tags
import ../reification/Subset.bend as Subset
import ../disciplines/NameContext.bend as Context
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/ambient/Vertex.bend as Vertex

# The metadata of a source with actual inclusions; declaration defaults remain
# the separate source-CD obligation, not an assumption of the naming rule.
def metadata_live() -> Metadata.Live(Bool,Bool,Bool,RegistryProof.kind_metadata()):
  ((v => (Name.Name{"Reserved",{==}},{==}),e => (Name.inclusion(),{==})),
   (v => (Metadata.Predefined{v},{==}),e => (Metadata.Inclusion{},{==})))

def naming() -> Metadata.Naming<Bool,Bool,Bool,Registry.registry(),RegistryProof.kind_metadata()>:
  Metadata.Naming{v => i => h => {==},v => h => i => same => Primary.impossible_user(v,h),
    v => w => i => h => k => Equal.trans(Bool,v,i,w,Equal.cong(Metadata.Annotation<Bool>,Bool,Primary.recover,Metadata.Predefined{v},Metadata.Predefined{i},h),
      Equal.sym(Bool,w,i,Equal.cong(Metadata.Annotation<Bool>,Bool,Primary.recover,Metadata.Predefined{w},Metadata.Predefined{i},k))),e => h => {==}}

# [proof->req~formalcd-naming~1]
def name() -> Context.NameAt(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,
    Source.code(Bool,Bool,Empty,Symbol.Symbol,Bool,RegistryProof.kind_metadata()),Tags.Arrow{False{}},Name.inclusion()):
  Inclusion.inclusion_names(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),RegistryProof.kind_metadata(),Registry.image(),naming(),e => (Metadata.Inclusion{},{==}))(Tags.Arrow{False{}},(Vertex.Box{Subset.Member{False{},{==}}},{==}))
