import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/referent/Image.bend as Image
import ../metamodel/Shape.bend as Shape

def names_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    +h: Arrow.Head(Tags.Object<V,E,F,S>,Packet.edge(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NName{}))) ->
    Law.LinkName(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Packet.edge(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NName{}),h):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match h:
        case Vertex.Box{Vertex.Box{Basic.Class{v}}}: {==}
        case Vertex.Box{Vertex.Box{Basic.Map{e}}}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def names(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) ->
    Law.Names(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      h => names_at(V,E,F,S,Id,H,registry,Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode},image,h)

def canonical_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    +v: V, +i: Id, h: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i)) ->
    Context.CanonicalAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,Tags.Vertex{v},i):
  match registry metadata:
    case Metadata.Registry{Fn.Code{reserved},kinds} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      Metadata.canonical(V,E,Id,Metadata.Registry{Fn.Code{reserved},kinds},Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode},naming,v,i,h)

def canonical_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    +v: V, +i: Id, -u: Tags.Object<V,E,F,S>, owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) ->
      Context.CanonicalAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,u,i):
  %owned : Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,i) ->
    Context.CanonicalAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,_,i)
  h => canonical_vertex(V,E,F,S,Id,registry,metadata,naming,v,i,h)

def canonical_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    naming: Metadata.Naming<V,E,Id,registry,metadata>, +u: Tags.Object<V,E,F,S>,
    member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u), +i: Id,
    h: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i)) ->
    Context.CanonicalAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,u,i):
  match member:
    case (Vertex.Box{v},owned): canonical_at(V,E,F,S,Id,registry,metadata,naming,v,i,u,owned)(h)

# [proof->req~formalcd-metamodel-realization~1]
def predefined_names(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>) ->
    Law.PredefinedNames(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => i => h => canonical_member(V,E,F,S,Id,H,registry,metadata,image,naming,u,member,i,h)

def user_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>, +v: V, +i: Id,
    user: Context.UserAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v}),
    reserved: Context.ReservedAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,Tags.Vertex{v},i)) -> Empty:
  match registry metadata:
    case Metadata.Registry{Fn.Code{names},kinds} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      Metadata.unreserved(V,E,Id,Metadata.Registry{Fn.Code{names},kinds},Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode},naming,v,user,i,reserved)

def user_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    +v: V, +i: Id, -u: Tags.Object<V,E,F,S>, owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}) ->
    Context.UserAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u) ->
      Context.ReservedAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,u,i) -> Empty:
  %owned : Context.UserAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_) ->
    Context.ReservedAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,_,i) -> Empty
  h => reserved => user_vertex(V,E,F,S,Id,registry,metadata,naming,v,i,h,reserved)

def user_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    naming: Metadata.Naming<V,E,Id,registry,metadata>, +u: Tags.Object<V,E,F,S>,
    member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u), +i: Id,
    h: Context.UserAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u),
    reserved: Context.ReservedAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,u,i)) -> Empty:
  match member:
    case (Vertex.Box{v},owned): user_at(V,E,F,S,Id,registry,metadata,naming,v,i,u,owned)(h,reserved)

# [proof->req~formalcd-metamodel-realization~1]
def user_names(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>) ->
    Law.UserNames(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => h => i => reserved => user_member(V,E,F,S,Id,H,registry,metadata,image,naming,u,member,i,h,reserved)

def unique_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>, +v: V, +w: V, +i: Id,
    first: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i),
    second: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{w},i)) ->
    {Tags.Vertex{v} == Tags.Vertex{w} : Tags.Object<V,E,F,S>}:
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      Equal.cong(V,Tags.Object<V,E,F,S>,Tags.vertex(V,E,F,S),v,w,
        Metadata.unique(V,E,Id,registry,Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode},naming,v,w,i,first,second))

def unique_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, naming: Metadata.Naming<V,E,Id,registry,metadata>,
    +v: V, +w: V, +i: Id, -u: Tags.Object<V,E,F,S>, -z: Tags.Object<V,E,F,S>,
    first: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}, second: {Tags.Vertex{w} == z : Tags.Object<V,E,F,S>}) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) ->
      Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),z,i) -> {u == z : Tags.Object<V,E,F,S>}:
  %first : Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,i) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),z,i) -> {_ == z : Tags.Object<V,E,F,S>}
  %second : Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,i) -> {Tags.Vertex{v} == _ : Tags.Object<V,E,F,S>}
  h => k => unique_vertex(V,E,F,S,Id,registry,metadata,naming,v,w,i,h,k)

def unique_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    naming: Metadata.Naming<V,E,Id,registry,metadata>, +u: Tags.Object<V,E,F,S>, +z: Tags.Object<V,E,F,S>,
    first: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u),
    second: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),z), +i: Id,
    h: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i),
    k: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),z,i)) -> {u == z : Tags.Object<V,E,F,S>}:
  match first:
    case (Vertex.Box{v},owned):
      match second:
        case (Vertex.Box{w},owned2): unique_at(V,E,F,S,Id,registry,metadata,naming,v,w,i,u,z,owned,owned2)(h,k)

# [proof->req~formalcd-metamodel-realization~1]
def unique_identifier(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>) ->
    Law.UniqueIdentifier(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => first => z => second => i => h => k => unique_member(V,E,F,S,Id,H,registry,metadata,image,naming,u,z,first,second,i,h,k)
