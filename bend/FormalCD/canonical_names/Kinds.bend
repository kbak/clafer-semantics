import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Membership.bend as Membership
import ../reification/Classification.bend as Classification
import ../reification/Subset.bend as Subset
import ../reification/Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ../metamodel/Shape.bend as Shape
import ./Realized.bend as Realized
import ../../DPGraph/semantic/Fixture.bend as Logic

def registry_kinds(-Id: Data, registry: Metadata.Registry<Id>) -> Fn.Code<Id,Metadata.PredefinedKind>:
  match registry:
    case Metadata.Registry{names,kinds}: kinds

def test(expected: Metadata.PredefinedKind) -> Metadata.PredefinedKind -> Bool:
  match expected:
    case Metadata.Singleton{}: Classification.singleton
    case Metadata.Primitive{}: Classification.primitive

def test_self(+kind: Metadata.PredefinedKind) -> {test(kind,kind) == True{} : Bool}:
  match kind:
    case Metadata.Singleton{}: {==}
    case Metadata.Primitive{}: {==}

def reflect(+expected: Metadata.PredefinedKind, +observed: Metadata.PredefinedKind,
    same: {test(expected,observed) == True{} : Bool}) -> {observed == expected : Metadata.PredefinedKind}:
  match expected observed:
    case Metadata.Singleton{} Metadata.Singleton{}: {==}
    case Metadata.Primitive{} Metadata.Primitive{}: {==}
    case Metadata.Singleton{} Metadata.Primitive{}: Logic.absurd({Metadata.Primitive{} == Metadata.Singleton{} : Metadata.PredefinedKind},Logic.false_true(same))
    case Metadata.Primitive{} Metadata.Singleton{}: Logic.absurd({Metadata.Singleton{} == Metadata.Primitive{} : Metadata.PredefinedKind},Logic.false_true(same))

def observed_kind(-original: Metadata.PredefinedKind, +expected: Metadata.PredefinedKind, +observed: Metadata.PredefinedKind,
    +same: {observed == original : Metadata.PredefinedKind}, admitted: {test(expected,original) == True{} : Bool}) ->
    {original == expected : Metadata.PredefinedKind}:
  Equal.trans(Metadata.PredefinedKind,original,observed,expected,Equal.sym(Metadata.PredefinedKind,observed,original,same),
    reflect(expected,observed,Equal.trans(Bool,test(expected,observed),test(expected,original),True{},
      Equal.cong(Metadata.PredefinedKind,Bool,test(expected),observed,original,same),admitted)))

def observed_at(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, +i: Id, +expected: Metadata.PredefinedKind,
    admitted: {test(expected,kinds(i)) == True{} : Bool}, observed: Fn.RealizationAt(Id,Metadata.PredefinedKind,Fn.Code{kinds},i)) ->
    {kinds(i) == expected : Metadata.PredefinedKind}:
  match observed:
    case (k,same): observed_kind(kinds(i),expected,k,same,admitted)

def selected(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -original: Metadata.Annotation<Id>, +expected: Metadata.PredefinedKind,
    live: Fn.Realizes(Id,Metadata.PredefinedKind,Fn.Code{kinds}), +observed: Metadata.Annotation<Id>, +same: {observed == original : Metadata.Annotation<Id>},
    admitted: {Classification.kind_at(Id,kinds,test(expected),original) == True{} : Bool}) ->
    &i: Id -> ({original == Metadata.Predefined{i} : Metadata.Annotation<Id>} & {kinds(i) == expected : Metadata.PredefinedKind}):
  match observed:
    case Metadata.NoPredefined{}:
      Logic.absurd(&i: Id -> ({original == Metadata.Predefined{i} : Metadata.Annotation<Id>} & {kinds(i) == expected : Metadata.PredefinedKind}),
        Logic.false_true(Equal.trans(Bool,False{},Classification.kind_at(Id,kinds,test(expected),original),True{},
          Equal.cong(Metadata.Annotation<Id>,Bool,Classification.kind_at(Id,kinds,test(expected)),Metadata.NoPredefined{},original,same),admitted)))
    case Metadata.Predefined{i}:
      (i,(Equal.sym(Metadata.Annotation<Id>,Metadata.Predefined{i},original,same),
        observed_at(Id,kinds,i,expected,Equal.trans(Bool,test(expected,kinds(i)),Classification.kind_at(Id,kinds,test(expected),original),True{},
          Equal.cong(Metadata.Annotation<Id>,Bool,Classification.kind_at(Id,kinds,test(expected)),Metadata.Predefined{i},original,same),admitted),live(i))))

def extract(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -original: Metadata.Annotation<Id>, +expected: Metadata.PredefinedKind,
    live: Fn.Realizes(Id,Metadata.PredefinedKind,Fn.Code{kinds}),
    admitted: {Classification.kind_at(Id,kinds,test(expected),original) == True{} : Bool},
    observed: &a: Metadata.Annotation<Id> -> {a == original : Metadata.Annotation<Id>}) ->
    &i: Id -> ({original == Metadata.Predefined{i} : Metadata.Annotation<Id>} & {kinds(i) == expected : Metadata.PredefinedKind}):
  match observed:
    case (a,same): selected(Id,kinds,original,expected,live,a,same,admitted)

def admit(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -original: Metadata.Annotation<Id>, +i: Id, +expected: Metadata.PredefinedKind,
    p: {original == Metadata.Predefined{i} : Metadata.Annotation<Id>}, k: {kinds(i) == expected : Metadata.PredefinedKind}) ->
    {True{} == Classification.kind_at(Id,kinds,test(expected),original) : Bool}:
  Equal.sym(Bool,Classification.kind_at(Id,kinds,test(expected),original),True{},
    Equal.trans(Bool,Classification.kind_at(Id,kinds,test(expected),original),test(expected,kinds(i)),True{},
      Equal.cong(Metadata.Annotation<Id>,Bool,Classification.kind_at(Id,kinds,test(expected)),original,Metadata.Predefined{i},p),
      Equal.trans(Bool,test(expected,kinds(i)),test(expected,expected),True{},Equal.cong(Metadata.PredefinedKind,Bool,test(expected),kinds(i),expected,k),test_self(expected))))

def single_finish(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>},
    +i: Id, p0: Metadata.PredefinedAt(V,E,Id,metadata,v,i), k0: Context.KindAt(Id,registry,i,Metadata.Singleton{})) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Singleton{})))):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      ((Vertex.Box{v},owned),(i,(Realized.identifier_at(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(p0),k0)))

def single_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>},
    selected: &i: Id -> (Metadata.PredefinedAt(V,E,Id,metadata,v,i) & Context.KindAt(Id,registry,i,Metadata.Singleton{}))) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Singleton{})))):
  match selected:
    case (i,both):
      match both:
        case (p,k): single_finish(V,E,F,S,Id,H,registry,metadata,image,v,u,owned,i,p,k)

def single_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    kinds: Fn.Realizes(Id,Metadata.PredefinedKind,registry_kinds(Id,registry)), +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{}),u)) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Singleton{})))):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match member:
        case (Vertex.Box{x},owned):
          single_selected(V,E,F,S,Id,H,registry,metadata,image,Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x),u,owned,
            extract(Id,k,p(Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x)),Metadata.Singleton{},kinds,
              Equal.sym(Bool,True{},Classification.kind_at(Id,k,test(Metadata.Singleton{}),p(Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x))),Subset.admitted(V,Classification.singles(V,E,Id,registry,metadata),x)),
              annotations(Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x))))

# [proof->req~formalcd-metamodel-realization~1]
def single_forward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    kinds: Fn.Realizes(Id,Metadata.PredefinedKind,registry_kinds(Id,registry))) -> Law.KindForward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{},Metadata.Singleton{}):
  u => member => single_member(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds,u,member)

def single_back_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}, +i: Id,
    predefined: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i), kind: Context.KindAt(Id,registry,i,Metadata.Singleton{})) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{}),u):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      (Vertex.Box{Subset.make(V,Classification.singles(V,E,Id,registry,metadata),v,
        admit(Id,k,p(v),i,Metadata.Singleton{},Realized.identifier_back(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(predefined),kind))},owned)

def single_back_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u), +i: Id,
    predefined: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i), kind: Context.KindAt(Id,registry,i,Metadata.Singleton{})) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{}),u):
  match member:
    case (Vertex.Box{v},owned): single_back_at(V,E,F,S,Id,H,registry,metadata,image,v,u,owned,i,predefined,kind)

# [proof->req~formalcd-metamodel-realization~1]
def single_backward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Law.KindBackward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{},Metadata.Singleton{}):
  u => member => i => predefined => kind => single_back_member(V,E,F,S,Id,H,registry,metadata,image,u,member,i,predefined,kind)

def domain_finish(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>},
    +i: Id, p0: Metadata.PredefinedAt(V,E,Id,metadata,v,i), k0: Context.KindAt(Id,registry,i,Metadata.Primitive{})) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Primitive{})))):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      ((Vertex.Box{v},owned),(i,(Realized.identifier_at(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(p0),k0)))

def domain_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>},
    selected: &i: Id -> (Metadata.PredefinedAt(V,E,Id,metadata,v,i) & Context.KindAt(Id,registry,i,Metadata.Primitive{}))) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Primitive{})))):
  match selected:
    case (i,both):
      match both:
        case (p,k): domain_finish(V,E,F,S,Id,H,registry,metadata,image,v,u,owned,i,p,k)

def domain_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    kinds: Fn.Realizes(Id,Metadata.PredefinedKind,registry_kinds(Id,registry)), +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{}),u)) -> (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> (Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) & Context.KindAt(Id,registry,i,Metadata.Primitive{})))):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match member:
        case (Vertex.Box{x},owned):
          domain_selected(V,E,F,S,Id,H,registry,metadata,image,Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x),u,owned,
            extract(Id,k,p(Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x)),Metadata.Primitive{},kinds,
              Equal.sym(Bool,True{},Classification.kind_at(Id,k,test(Metadata.Primitive{}),p(Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x))),Subset.admitted(V,Classification.domains(V,E,Id,registry,metadata),x)),
              annotations(Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x))))

# [proof->req~formalcd-metamodel-realization~1]
def domain_forward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    kinds: Fn.Realizes(Id,Metadata.PredefinedKind,registry_kinds(Id,registry))) -> Law.KindForward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{},Metadata.Primitive{}):
  u => member => domain_member(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds,u,member)

def domain_back_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}, +i: Id,
    predefined: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i), kind: Context.KindAt(Id,registry,i,Metadata.Primitive{})) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{}),u):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      (Vertex.Box{Subset.make(V,Classification.domains(V,E,Id,registry,metadata),v,
        admit(Id,k,p(v),i,Metadata.Primitive{},Realized.identifier_back(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(predefined),kind))},owned)

def domain_back_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u), +i: Id,
    predefined: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i), kind: Context.KindAt(Id,registry,i,Metadata.Primitive{})) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{}),u):
  match member:
    case (Vertex.Box{v},owned): domain_back_at(V,E,F,S,Id,H,registry,metadata,image,v,u,owned,i,predefined,kind)

# [proof->req~formalcd-metamodel-realization~1]
def domain_backward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Law.KindBackward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{},Metadata.Primitive{}):
  u => member => i => predefined => kind => domain_back_member(V,E,F,S,Id,H,registry,metadata,image,u,member,i,predefined,kind)
