import Base
import ./Construct.bend as Construct
import ./Annotations.bend as Annotations
import ./Registry.bend as Registry
import ./Naming.bend as Naming
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_gluing/FamilyNamingFixture.bend as FamilyNaming
import ../mcs_descent/BankFixture.bend as Banks
import ../mcs_descent/PositiveFixture.bend as Positive
import ../mcs_descent/MetadataFixture.bend as Names
import ../mcs_descent/Metadata.bend as Metadata
import ../mcs_descent/Defaults.bend as Defaults
import ../mcs_descent/Naming.bend as SourceNaming
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../FormalCD/structure/Metadata.bend as Meta
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

# Same complete source and intentional referent merges as the preceding slice.
def valid() -> Bundle.ValidParts<Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Banks.code(True{})>:
  Bundle.ValidParts{FamilyNaming.family_valid(),Canonical.cojoining(Source.Owner,Source.family()),FamilyNaming.naming_valid(),Banks.valid(True{})}

def owners() -> Fn.Code<Source.Owner,Source.Owner>:
  Construct.owners(Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Banks.code(True{}),valid())

def annotations() -> Fn.Code<Source.Owner,Meta.Annotation<Registry.Id>>:
  Construct.annotations(Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Banks.code(True{}),valid())

def owner_at(+v: Source.Owner) -> Annotations.At(Source.Owner,Source.Owner,Roles.heads(Source.Owner,Source.Owner,Source.family(),Source.roles()),owners(),v):
  Construct.owner_at(Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Banks.code(True{}),valid(),v)

def naming_inputs() -> Naming.Inputs<Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),owners()>:
  Naming.Inputs{v => owner_at(v),v => owner_at(v),v => owner_at(v),v => owner_at(v),Source.live(),Source.live(),Source.live(),Source.live(),Source.live(),FamilyNaming.family_valid(),FamilyNaming.naming_valid()}

# [proof->req~clafer-gluing-examples~1]
def naming() -> SourceNaming.Source(Source.Owner,Source.Owner,Bool,Labels.MapRef,Registry.Id,Source.family(),Labels.labels(),annotations(),Registry.registry()):
  Construct.naming_of_valid(Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Banks.code(True{}),valid(),naming_inputs())

def annotation(v: Source.Owner) -> Meta.Annotation<Registry.Id>:
  Registry.annotation(Source.origin(v))

# [proof->req~clafer-gluing-examples~1]
def annotation_exact(+v: Source.Owner) -> Fn.At(Source.Owner,Meta.Annotation<Registry.Id>,annotations(),v,annotation(v)):
  {==}

def annotation_same(+v: Source.Owner,+w: Source.Owner,h: {Labels.class_ref(v) == Labels.class_ref(w) : Bool}) -> {annotation(v) == annotation(w) : Meta.Annotation<Registry.Id>}:
  match v w:
    case Source.Root{} Source.Root{}: {==}
    case Source.Root{} Source.Left{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Registry.Id>},Logic.false_true(h))
    case Source.Root{} Source.Right{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Registry.Id>},Logic.false_true(h))
    case Source.Left{} Source.Root{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Registry.Id>},Names.true_false(h))
    case Source.Right{} Source.Root{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Registry.Id>},Names.true_false(h))
    case Source.Left{} Source.Left{}: {==}
    case Source.Left{} Source.Right{}: {==}
    case Source.Right{} Source.Left{}: {==}
    case Source.Right{} Source.Right{}: {==}


# [proof->req~clafer-gluing-examples~1]
def compatible() -> Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Registry.Id,Source.family(),Source.roles(),Labels.labels(),annotations()>:
  Metadata.Compatible{Labels.incidence(),Descend.Compatible{Names.class_same,
    x => y => h => Equal.cong(Labels.MapRef,String,z => Name.text(Labels.referent_name(z)),Labels.map_ref(x),Labels.map_ref(y),h),
    annotation_same,x => y => h => Equal.trans(Meta.Mode,Names.mode(x),Meta.Ordinary{},Names.mode(y),Names.ordinary(x),Equal.sym(Meta.Mode,Names.mode(y),Meta.Ordinary{},Names.ordinary(y)))}}

def SourceDefaults() -> Type:
  Defaults.Source(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Registry.Id,Source.family(),Source.roles(),Labels.labels(),annotations(),Images.code(),Banks.code(True{}),Builtins.code())


# [proof->req~clafer-gluing-examples~1]
def defaults() -> SourceDefaults():
  Raw.Defaults{e => h => Logic.absurd(Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.Owner,Source.Maps(),Source.graph(),Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.code(True{})),Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),Source.graph(),e)),Names.no_inclusion(e,h)),
    e => h => Positive.ordinary_declared(e)}

# Actual result uses canonical origin-derived annotations and naming. The
# complete source defaults and compatible resolved referents remain explicit.
# [proof->req~clafer-gluing-examples~1]
def diagram() -> Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Registry.Id,Registry.registry(),Builtins.code()>:
  Construct.of_valid(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Source.family(),Source.roles(),Labels.labels(),Images.code(),Banks.code(True{}),Builtins.code(),valid(),naming_inputs(),Builtins.valid(),Images.graph_valid(),compatible(),Names.naming_inputs(),Positive.inputs(True{}),defaults(),Banks.signature(),Images.inputs(),Banks.admission(True{}))
