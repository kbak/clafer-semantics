import Base
import ./Context.bend as Source
import ./Primary.bend as Primary
import ../encoding/Isolated.bend as Isolated
import ../reification/Tags.bend as Tags
import ../disciplines/NameContext.bend as Context
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn

# Mutate the actual context decoder while retaining the source packet and law.
def class_name(v: Bool) -> Name.Name:
  Name.Name{"Reserved",{==}}

def metadata() -> Metadata.Code<Bool,Empty,Bool>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{Isolated.empty(Name.Name)},
    Fn.Code{v => Metadata.Predefined{v}},Fn.Code{Isolated.empty(Metadata.Mode)}}

def metadata_live() -> Metadata.Live(Bool,Empty,Bool,metadata()):
  ((v => (class_name(v),{==}),e => Isolated.empty(Fn.RealizationAt(Empty,Name.Name,Fn.Code{Isolated.empty(Name.Name)},e),e)),
   (Primary.annotations(),Primary.modes()))

def name(x: Tags.Object<Bool,Empty,Empty,Symbol.Symbol>) -> Name.Name:
  Source.name(Bool,Empty,Empty,Symbol.Symbol,class_name,Isolated.empty(Name.Name),x)

def code() -> Context.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool>:
  Source.code(Bool,Empty,Empty,Symbol.Symbol,Bool,metadata())

# [proof->req~formalcd-metamodel-realization~1]
def valid() -> Context.Valid<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,code()>:
  Source.valid(Bool,Empty,Empty,Symbol.Symbol,Bool,metadata(),metadata_live())
