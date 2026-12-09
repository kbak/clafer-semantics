import Base
import ./NameContext.bend as Context
import ./NamePacket.bend as Packet
import ./NameSquare.bend as Square
import ../metamodel/Shape.bend as Shape
import ../structure/Metadata.bend as Registry
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Actual ambient endpoint observations of the original represented link.
def source(-U: Data, +e: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U,e),U>:
  Fn.compose(Arrow.Head(U,e),Vertex.Carrier(U,Arrow.source(U,e)),U,
    Span.source(Vertex.Carrier(U,Arrow.source(U,e)),Vertex.Carrier(U,Arrow.target(U,e)),Arrow.Head(U,e),Arrow.span(U,e)),
    Vertex.embedding(U,Arrow.source(U,e)))

def target(-U: Data, +e: Arrow.Code<U>) -> Fn.Code<Arrow.Head(U,e),U>:
  Fn.compose(Arrow.Head(U,e),Vertex.Carrier(U,Arrow.target(U,e)),U,
    Span.target(Vertex.Carrier(U,Arrow.source(U,e)),Vertex.Carrier(U,Arrow.target(U,e)),Arrow.Head(U,e),Arrow.span(U,e)),
    Vertex.embedding(U,Arrow.target(U,e)))

def LinkNameCodes(-U: Data, -Id: Data, -H: Data, c: Context.Code<U,Id>, source: Fn.Code<H,U>, target: Fn.Code<H,U>, -h: H) -> Data:
  match c source target:
    case Context.Code{Fn.Code{text},Fn.Code{name},identifier} Fn.Code{s} Fn.Code{t}:
      {t(h) == text(name(s(h))) : U}

def LinkName(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +e: Arrow.Code<U>, -h: Arrow.Head(U,e)) -> Data:
  LinkNameCodes(U,Id,Arrow.Head(U,e),c,source(U,e),target(U,e),h)

def Names(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +p: Packet.Code<U>) -> Type:
  @+h: Arrow.Head(U,Packet.edge(U,p,Shape.NName{})) -> LinkName(U,Id,c,Packet.edge(U,p,Shape.NName{}),h)

def PredefinedNames(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) -> @+i: Id ->
    Context.IdentifierAt(U,Id,c,u,i) -> Context.CanonicalAt(U,Id,c,r,u,i)

def UserNames(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) -> Context.UserAt(U,Id,c,u) -> @+i: Id ->
    Context.ReservedAt(U,Id,c,r,u,i) -> Empty

def UniqueIdentifier(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) ->
    @+v: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),v) -> @+i: Id ->
    Context.IdentifierAt(U,Id,c,u,i) -> Context.IdentifierAt(U,Id,c,v,i) -> {u == v : U}

def RealizedForward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NPredef{}),u) ->
    (Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) & (&i: Id -> Context.IdentifierAt(U,Id,c,u,i)))

def RealizedBackward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) -> @+i: Id -> Context.IdentifierAt(U,Id,c,u,i) ->
    Vertex.Contains(U,Packet.vertex(U,p,Shape.NPredef{}),u)

def ReservedForward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NPredefStr{}),u) -> &i: Id -> Context.RegistryTextAt(U,Id,c,r,i,u)

def ReservedBackward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> @+i: Id -> Context.RegistryTextAt(U,Id,c,r,i,u) -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NPredefStr{}),u)

def KindForward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, +node: Shape.NameNode, +kind: Registry.PredefinedKind) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,node),u) ->
    (Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) &
      (&i: Id -> (Context.IdentifierAt(U,Id,c,u,i) & Context.KindAt(Id,r,i,kind))))

def KindBackward(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, +node: Shape.NameNode, +kind: Registry.PredefinedKind) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NClass{}),u) -> @+i: Id ->
    Context.IdentifierAt(U,Id,c,u,i) -> Context.KindAt(Id,r,i,kind) -> Vertex.Contains(U,Packet.vertex(U,p,node),u)

def InclusionNames(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +p: Packet.Code<U>) -> Type:
  @+u: U -> Vertex.Contains(U,Packet.vertex(U,p,Shape.NIncl{}),u) -> Context.NameAt(U,Id,c,u,Name.inclusion())

# Exactly the ten existing obligations. Set equivalences return actual carrier
# and identifier witnesses; name restriction retains the original link keys.
# [impl->req~formalcd-metamodel-disciplines~1]
type Discipline<-U: Data, -Id: Data, -c: Context.Code<U,Id>, -r: Registry.Registry<Id>, -p: Packet.Code<U>> is Type:
  Discipline{names: Names(U,Id,c,p), predefined_names: PredefinedNames(U,Id,c,r,p),
    user_names: UserNames(U,Id,c,r,p), unique_identifier: UniqueIdentifier(U,Id,c,p),
    realized: RealizedForward(U,Id,c,p) & RealizedBackward(U,Id,c,p),
    reserved: ReservedForward(U,Id,c,r,p) & ReservedBackward(U,Id,c,r,p),
    singleton_kind: KindForward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}) & KindBackward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}),
    primitive_kind: KindForward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}) & KindBackward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}),
    inclusion_names: InclusionNames(U,Id,c,p), restriction: Square.Restriction(U,p)}

# [proof->req~formalcd-metamodel-disciplines~1]
def names(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> Names(U,Id,c,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p0

# [proof->req~formalcd-metamodel-disciplines~1]
def predefined_names(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> PredefinedNames(U,Id,c,r,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p1

# [proof->req~formalcd-metamodel-disciplines~1]
def user_names(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> UserNames(U,Id,c,r,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p2

# [proof->req~formalcd-metamodel-disciplines~1]
def unique_identifier(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> UniqueIdentifier(U,Id,c,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p3

# [proof->req~formalcd-metamodel-disciplines~1]
def realized(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> RealizedForward(U,Id,c,p) & RealizedBackward(U,Id,c,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p4

# [proof->req~formalcd-metamodel-disciplines~1]
def reserved(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> ReservedForward(U,Id,c,r,p) & ReservedBackward(U,Id,c,r,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p5

# [proof->req~formalcd-metamodel-disciplines~1]
def singleton_kind(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> KindForward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}) & KindBackward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p6

# [proof->req~formalcd-metamodel-disciplines~1]
def primitive_kind(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> KindForward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}) & KindBackward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p7

# [proof->req~formalcd-metamodel-disciplines~1]
def inclusion_names(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> InclusionNames(U,Id,c,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p8

# [proof->req~formalcd-metamodel-disciplines~1]
def restriction(-U: Data, -Id: Data, +c: Context.Code<U,Id>, +r: Registry.Registry<Id>, +p: Packet.Code<U>, proof: Discipline<U,Id,c,r,p>) -> Square.Restriction(U,p):
  match proof:
    case Discipline{p0,p1,p2,p3,p4,p5,p6,p7,p8,p9}: p9
