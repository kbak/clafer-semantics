import Base
import ./BankFixture.bend as Banks
import ./UnaryBankFixture.bend as Unary
import ./MetadataFixture.bend as Names
import ./Metadata.bend as Metadata
import ./Defaults.bend as Defaults
import ./Naming.bend as Naming
import ./Raw.bend as Descent
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_gluing/FamilyNamingFixture.bend as FamilyNaming
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_family/Canonical.bend as Canonical
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/structure/Metadata.bend as Meta
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/descent/Defaults.bend as Generic

def SourceDefaults(+complete: Bool) -> Type:
  Defaults.Source(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(complete),Builtins.code())

# [proof->req~clafer-gluing-examples~1]
def ordinary_declared(+e: Source.Maps()) -> Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.Owner,Source.Maps(),Source.graph(),Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.code(True{})),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),Source.graph(),e)):
  (Unary.valid(Source.Owner,Source.Maps(),Source.graph(),Unary.SetTag{},e,Source.endpoints()),
   Bank.contains(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.code(True{}),e,Banks.formula(True{},e),{==}))

# [proof->req~clafer-gluing-examples~1]
def source_defaults() -> SourceDefaults(True{}):
  Raw.Defaults{e => h => Logic.absurd(Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.Owner,Source.Maps(),Source.graph(),Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.code(True{})),Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),Source.graph(),e)),Names.no_inclusion(e,h)),
    e => h => ordinary_declared(e)}

def inputs(+complete: Bool) -> Defaults.Inputs(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(complete),Builtins.code()):
  Generic.Inputs{Images.maps_valid(),Images.maps_valid(),Builtins.at(Symbol.Inclusion{}),Builtins.at(Symbol.Inclusion{}),Builtins.at(Symbol.SetValued{}),Builtins.at(Symbol.SetValued{}),Images.graph_valid(),Images.graph_valid(),Images.label_valid(),Images.label_valid()}

def TargetDefaults(+complete: Bool) -> Type:
  Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Builtins.code(),Images.graph(),Bank.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.translated(complete)),Metadata.descend(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source.family(),Labels.labels(),Names.annotations(),Images.code())>

# [proof->req~clafer-gluing-examples~1]
def target_defaults() -> TargetDefaults(True{}):
  Defaults.descend(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(True{}),Builtins.code(),inputs(True{}),source_defaults())

# Source structural validity is independent of having complete effective defaults.
# [proof->req~clafer-gluing-examples~1]
def model(+complete: Bool) -> Bundle.Model<Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape>:
  Bundle.Model{Bundle.Code{Source.family(),Source.roles(),Labels.labels(),Banks.code(complete)},Source.endpoints(),Banks.admission(complete),
    Bundle.ValidParts{FamilyNaming.family_valid(),Canonical.cojoining(Source.Owner,Source.family()),FamilyNaming.naming_valid(),Banks.valid(complete)}}

def raw(+complete: Bool) -> Raw.Raw<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,Unit>:
  Descent.raw(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(complete),Builtins.code(),Images.graph_valid())

# Actual supported target, with the exact translated bank and full admission.
# [proof->req~clafer-gluing-examples~1]
def diagram() -> Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code()>:
  Descent.build(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(True{}),Builtins.code(),Names.registry(),Builtins.valid(),Images.graph_valid(),Names.compatible(),Names.naming_inputs(),Names.source_naming(),inputs(True{}),source_defaults(),Banks.signature(),Images.inputs(),Banks.admission(True{}))

# The certificate names the actual raw result, including its exact bank.
# [proof->req~clafer-gluing-examples~1]
def raw_valid() -> Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code(),raw(True{})):
  (Naming.descend(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source.family(),Labels.labels(),Names.annotations(),Names.registry(),Images.code(),Names.naming_inputs(),Names.source_naming()),target_defaults())
