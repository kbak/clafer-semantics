import Base
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1 and Table 8: semantic origins select predefined identities.
# The registry has one singleton identity and one for each primitive domain.
# [impl->req~clafer-gluing-formalcd~1]
type Id is Data:
  Sing{}
  Primitive{+domain: Syntax.PrimitiveDomain}

def name(id: Id) -> Name.Name:
  match id:
    case Sing{}: Name.Name{"Sing",{==}}
    case Primitive{domain}: Syntax.primitive_name(domain)

def kind(id: Id) -> Metadata.PredefinedKind:
  match id:
    case Sing{}: Metadata.Singleton{}
    case Primitive{domain}: Metadata.Primitive{}

# [impl->req~clafer-gluing-formalcd~1]
def registry() -> Metadata.Registry<Id>:
  Metadata.Registry{Fn.Code{name},Fn.Code{kind}}

# Classification uses no name observation and retains every user origin.
# [impl->req~clafer-gluing-formalcd~1]
def annotation(origin: Syntax.Origin) -> Metadata.Annotation<Id>:
  match origin:
    case Syntax.SyntheticRoot{}: Metadata.Predefined{Sing{}}
    case Syntax.Primitive{domain}: Metadata.Predefined{Primitive{domain}}
    case Syntax.User{}: Metadata.NoPredefined{}

def origin(annotation: Metadata.Annotation<Id>) -> Syntax.Origin:
  match annotation:
    case Metadata.NoPredefined{}: Syntax.User{}
    case Metadata.Predefined{Sing{}}: Syntax.SyntheticRoot{}
    case Metadata.Predefined{Primitive{domain}}: Syntax.Primitive{domain}

# [proof->req~clafer-gluing-formalcd~1]
def origin_roundtrip(+value: Syntax.Origin) -> {origin(annotation(value)) == value : Syntax.Origin}:
  match value:
    case Syntax.SyntheticRoot{}: {==}
    case Syntax.Primitive{domain}: {==}
    case Syntax.User{}: {==}

# [proof->req~clafer-gluing-formalcd~1]
def annotation_roundtrip(+value: Metadata.Annotation<Id>) -> {annotation(origin(value)) == value : Metadata.Annotation<Id>}:
  match value:
    case Metadata.NoPredefined{}: {==}
    case Metadata.Predefined{Sing{}}: {==}
    case Metadata.Predefined{Primitive{domain}}: {==}

# [proof->req~clafer-gluing-formalcd~1]
def injective(+first: Syntax.Origin,+second: Syntax.Origin,equal: {annotation(first) == annotation(second) : Metadata.Annotation<Id>}) -> {first == second : Syntax.Origin}:
  Equal.trans(Syntax.Origin,first,origin(annotation(first)),second,Equal.sym(Syntax.Origin,origin(annotation(first)),first,origin_roundtrip(first)),
    Equal.trans(Syntax.Origin,origin(annotation(first)),origin(annotation(second)),second,Equal.cong(Metadata.Annotation<Id>,Syntax.Origin,origin,annotation(first),annotation(second),equal),origin_roundtrip(second)))

# [proof->req~clafer-gluing-formalcd~1]
def live() -> Metadata.RegistryLive(Id,registry()):
  (id => (name(id),{==}),id => (kind(id),{==}))
