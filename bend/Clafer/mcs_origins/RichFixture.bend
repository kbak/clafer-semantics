import Base
import ./Construct.bend as Construct
import ./Annotations.bend as Annotations
import ./Registry.bend as Registry
import ./Naming.bend as Naming
import ../mcs_labels/SourceFixture.bend as Source
import ../mcs_labels/NameFixture.bend as Labels
import ../mcs_labels/PositiveFixture.bend as MCSNaming
import ../mcs_formulas/FamilyValidFixture.bend as FamilyValid
import ../mcs_descent/RichBankFixture.bend as Bank
import ../mcs_descent/Naming.bend as SourceNaming
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Roles.bend as Roles
import ../syntax/Data.bend as Syntax
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../FormalCD/structure/Metadata.bend as Metadata

# All structural inputs come from the actual eight-owner MCS and complete
# unary bank. No predefined annotation or gluing Naming proof is supplied.
# [proof->req~clafer-gluing-examples~1]
def valid() -> Bundle.ValidParts<Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code()>:
  Bundle.ValidParts{FamilyValid.valid(),Canonical.cojoining(Source.Owner,Source.family()),MCSNaming.valid(),Bank.valid()}

# [impl->req~clafer-gluing-examples~1]
def owners() -> Fn.Code<Source.Owner,Source.Owner>:
  Construct.owners(Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code(),valid())

def annotations() -> Fn.Code<Source.Owner,Metadata.Annotation<Registry.Id>>:
  Construct.annotations(Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code(),valid())

# [proof->req~clafer-gluing-examples~1]
def owner_at(+v: Source.Owner) -> Annotations.At(Source.Owner,Source.Owner,Roles.heads(Source.Owner,Source.Owner,Source.family(),Source.roles()),owners(),v):
  Construct.owner_at(Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code(),valid(),v)

def owner_result(-v: Source.Owner,observed: Annotations.At(Source.Owner,Source.Owner,Roles.heads(Source.Owner,Source.Owner,Source.family(),Source.roles()),owners(),v)) -> Fn.RealizationAt(Source.Owner,Source.Owner,owners(),v):
  match observed:
    case (c,(same,head)): (c,same)

def owners_live() -> Fn.Realizes(Source.Owner,Source.Owner,owners()):
  v => owner_result(v,owner_at(v))

# Runtime observation follows the actual retained owner choice and family rows.
# [proof->req~clafer-gluing-examples~1]
def live() -> Fn.Realizes(Source.Owner,Metadata.Annotation<Registry.Id>,annotations()):
  Fn.realize_compose(Source.Owner,Source.Owner,Metadata.Annotation<Registry.Id>,owners(),
    Fn.compose(Source.Owner,Syntax.Origin,Metadata.Annotation<Registry.Id>,Annotations.origins(Source.Owner,Source.family()),Fn.Code{Registry.annotation}),owners_live(),
    Fn.realize_compose(Source.Owner,Syntax.Origin,Metadata.Annotation<Registry.Id>,Annotations.origins(Source.Owner,Source.family()),Fn.Code{Registry.annotation},Annotations.origins_live(Source.Owner,Source.family(),Source.live()),o => (Registry.annotation(o),{==})))

def value(+v: Source.Owner) -> Metadata.Annotation<Registry.Id>:
  Fn.observe(Source.Owner,Metadata.Annotation<Registry.Id>,annotations(),v,live())

# [proof->req~clafer-gluing-examples~1]
def head_action() -> Fn.Same(Source.Owner,Metadata.Annotation<Registry.Id>,
    Fn.compose(Source.Owner,Source.Owner,Metadata.Annotation<Registry.Id>,Roles.heads(Source.Owner,Source.Owner,Source.family(),Source.roles()),annotations()),
    Fn.compose(Source.Owner,Syntax.Origin,Metadata.Annotation<Registry.Id>,Annotations.origins(Source.Owner,Source.family()),Fn.Code{Registry.annotation})):
  Construct.annotations_head(Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code(),valid(),Fn.realize_identity(Source.Owner))

def inputs() -> Naming.Inputs<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Labels.code(),owners()>:
  Naming.Inputs{owner_at,owner_at,owner_at,owner_at,Source.live(),Source.live(),Source.live(),Source.live(),Source.live(),FamilyValid.valid(),MCSNaming.valid()}

# [proof->req~clafer-gluing-examples~1]
def naming() -> SourceNaming.Source(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Registry.Id,Source.family(),Labels.code(),annotations(),Registry.registry()):
  Construct.naming_of_valid(Source.Owner,Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.code(),Bank.code(),valid(),inputs())

# [proof->req~clafer-gluing-examples~1]
def root_annotation() -> Fn.At(Source.Owner,Metadata.Annotation<Registry.Id>,annotations(),Source.Root{},Metadata.Predefined{Registry.Sing{}}):
  {==}

# Covers all primitive domains independently of their displayed names.
# [proof->req~clafer-gluing-examples~1]
def primitive_annotation(+domain: Syntax.PrimitiveDomain) -> Fn.At(Source.Owner,Metadata.Annotation<Registry.Id>,annotations(),FamilyValid.primitive_owner(domain),Metadata.Predefined{Registry.Primitive{domain}}):
  match domain:
    case Syntax.IntDomain{}: {==}
    case Syntax.StringDomain{}: {==}
    case Syntax.BoolDomain{}: {==}
