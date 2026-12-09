import Base
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# Source metadata determines subclasses; there is no target model assumption.
def annotated(-Id: Data, a: Metadata.Annotation<Id>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: True{}

def inclusion(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: True{}

def singleton(k: Metadata.PredefinedKind) -> Bool:
  match k:
    case Metadata.Singleton{}: True{}
    case Metadata.Primitive{}: False{}

def primitive(k: Metadata.PredefinedKind) -> Bool:
  match k:
    case Metadata.Singleton{}: False{}
    case Metadata.Primitive{}: True{}

def kind_at(-Id: Data, kinds: Id -> Metadata.PredefinedKind, test: Metadata.PredefinedKind -> Bool, a: Metadata.Annotation<Id>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: test(kinds(i))

# [impl->req~formalcd-metamodel-realization~1]
def predefined(-V: Data, -E: Data, -Id: Data, m: Metadata.Code<V,E,Id>) -> Fn.Code<V,Bool>:
  match m:
    case Metadata.Code{names,maps,Fn.Code{p},mode}:
      Fn.Code{x => annotated(Id,p(x))}

# [impl->req~formalcd-metamodel-realization~1]
def inclusions(-V: Data, -E: Data, -Id: Data, m: Metadata.Code<V,E,Id>) -> Fn.Code<E,Bool>:
  match m:
    case Metadata.Code{names,maps,p,Fn.Code{mode}}:
      Fn.Code{x => inclusion(mode(x))}

# [impl->req~formalcd-metamodel-realization~1]
def singles(-V: Data, -E: Data, -Id: Data, r: Metadata.Registry<Id>, m: Metadata.Code<V,E,Id>) -> Fn.Code<V,Bool>:
  match r m:
    case Metadata.Registry{reserved,Fn.Code{k}} Metadata.Code{names,maps,Fn.Code{p},mode}:
      Fn.Code{x => kind_at(Id,k,singleton,p(x))}

# [impl->req~formalcd-metamodel-realization~1]
def domains(-V: Data, -E: Data, -Id: Data, r: Metadata.Registry<Id>, m: Metadata.Code<V,E,Id>) -> Fn.Code<V,Bool>:
  match r m:
    case Metadata.Registry{reserved,Fn.Code{k}} Metadata.Code{names,maps,Fn.Code{p},mode}:
      Fn.Code{x => kind_at(Id,k,primitive,p(x))}
