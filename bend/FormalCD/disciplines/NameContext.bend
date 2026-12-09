import Base
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1.3: explicit name decoding and optional predefined identities.
# String encoding identifies semantic text, never admission-proof identities.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data, -Id: Data> is Data:
  Code{+text: Fn.Code<Name.Name,U>, +name: Fn.Code<U,Name.Name>, +identifier: Fn.Code<U,Metadata.Annotation<Id>>}

def text(-U: Data, -Id: Data, c: Code<U,Id>) -> Fn.Code<Name.Name,U>:
  match c:
    case Code{t,n,i}: t

def name(-U: Data, -Id: Data, c: Code<U,Id>) -> Fn.Code<U,Name.Name>:
  match c:
    case Code{t,n,i}: n

def identifier(-U: Data, -Id: Data, c: Code<U,Id>) -> Fn.Code<U,Metadata.Annotation<Id>>:
  match c:
    case Code{t,n,i}: i

def TextEqual(-U: Data, -Id: Data, c: Code<U,Id>, -a: Name.Name, -b: Name.Name) -> Data:
  match c:
    case Code{Fn.Code{t},n,i}: {t(a) == t(b) : U}

def TextAt(-U: Data, -Id: Data, c: Code<U,Id>, -n: Name.Name, -u: U) -> Data:
  match c:
    case Code{Fn.Code{t},name,i}: {t(n) == u : U}

def NameAt(-U: Data, -Id: Data, c: Code<U,Id>, -u: U, -n: Name.Name) -> Data:
  match c:
    case Code{t,Fn.Code{name},i}: Name.Same(name(u),n)

def IdentifierAt(-U: Data, -Id: Data, c: Code<U,Id>, -u: U, -i: Id) -> Data:
  match c:
    case Code{t,n,Fn.Code{id}}: {id(u) == Metadata.Predefined{i} : Metadata.Annotation<Id>}

def UserAt(-U: Data, -Id: Data, c: Code<U,Id>, -u: U) -> Data:
  match c:
    case Code{t,n,Fn.Code{id}}: {id(u) == Metadata.NoPredefined{} : Metadata.Annotation<Id>}

def EncodedNameAt(-U: Data, -Id: Data, c: Code<U,Id>, -u: U, -v: U) -> Data:
  match c:
    case Code{Fn.Code{t},Fn.Code{name},i}: {v == t(name(u)) : U}

def CanonicalAt(-U: Data, -Id: Data, c: Code<U,Id>, r: Metadata.Registry<Id>, -u: U, -i: Id) -> Data:
  match c r:
    case Code{t,Fn.Code{name},id} Metadata.Registry{Fn.Code{canonical},kind}:
      Name.Same(name(u),canonical(i))

def ReservedAt(-U: Data, -Id: Data, c: Code<U,Id>, r: Metadata.Registry<Id>, -u: U, -i: Id) -> Data:
  match c r:
    case Code{t,Fn.Code{name},id} Metadata.Registry{Fn.Code{canonical},kind}:
      Name.Same(canonical(i),name(u))

def RegistryTextAt(-U: Data, -Id: Data, c: Code<U,Id>, r: Metadata.Registry<Id>, -i: Id, -u: U) -> Data:
  match c r:
    case Code{Fn.Code{text},name,id} Metadata.Registry{Fn.Code{canonical},kind}:
      {text(canonical(i)) == u : U}

def KindAt(-Id: Data, r: Metadata.Registry<Id>, -i: Id, -expected: Metadata.PredefinedKind) -> Data:
  match r:
    case Metadata.Registry{name,Fn.Code{kind}}: {kind(i) == expected : Metadata.PredefinedKind}

# Context carries exactly an injective string encoding and live fixed functions.
# It carries no discipline validity and imposes no classifier-name injectivity.
# [impl->req~formalcd-metamodel-disciplines~1]
type Valid<-U: Data, -Id: Data, -c: Code<U,Id>> is Type:
  Valid{text_live: Fn.Realizes(Name.Name,U,text(U,Id,c)),
        name_live: Fn.Realizes(U,Name.Name,name(U,Id,c)),
        identifier_live: Fn.Realizes(U,Metadata.Annotation<Id>,identifier(U,Id,c)),
        text_respects: @+a: Name.Name -> @+b: Name.Name -> Name.Same(a,b) -> TextEqual(U,Id,c,a,b),
        text_injective: @+a: Name.Name -> @+b: Name.Name -> TextEqual(U,Id,c,a,b) -> Name.Same(a,b)}

# [proof->req~formalcd-metamodel-disciplines~1]
def respects(-U: Data, -Id: Data, +c: Code<U,Id>, valid: Valid<U,Id,c>, +a: Name.Name, +b: Name.Name, same: Name.Same(a,b)) -> TextEqual(U,Id,c,a,b):
  match valid:
    case Valid{tl,nl,il,respect,injective}: respect(a,b,same)

# [proof->req~formalcd-metamodel-disciplines~1]
def injective(-U: Data, -Id: Data, +c: Code<U,Id>, valid: Valid<U,Id,c>, +a: Name.Name, +b: Name.Name, same: TextEqual(U,Id,c,a,b)) -> Name.Same(a,b):
  match valid:
    case Valid{tl,nl,il,respect,injective}: injective(a,b,same)
