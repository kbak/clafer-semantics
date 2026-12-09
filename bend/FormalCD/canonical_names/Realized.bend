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

def identifier_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +i: Id, -u: Tags.Object<V,E,F,S>, owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i) -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i):
  %owned : Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i) -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,i)
  h => h

def identifier_back(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +i: Id, -u: Tags.Object<V,E,F,S>, owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}) ->
    Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i) -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i):
  %owned : Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,i) -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Vertex{v},i)
  h => h

def forward_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>},
    selected: &i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i)) ->
    (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i))):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match selected:
        case (i,h):
          +i: Id = i
          ((Vertex.Box{v},owned),(i,identifier_at(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(h)))

def forward_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NPredef{}),u)) ->
    (Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u) & (&i: Id -> Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i))):
  match member:
    case (Vertex.Box{x},owned):
      forward_selected(V,E,F,S,Id,H,registry,metadata,image,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),u,owned,
        Membership.predefined_index(V,E,Id,metadata,live,x))

# [proof->req~formalcd-metamodel-realization~1]
def forward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) ->
    Law.RealizedForward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => forward_member(V,E,F,S,Id,H,registry,metadata,image,live,u,member)

def backward_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +v: V, +u: Tags.Object<V,E,F,S>, +owned: {Tags.Vertex{v} == u : Tags.Object<V,E,F,S>}, +i: Id, h: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i)) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NPredef{}),u):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      (Vertex.Box{Membership.predefined_member(V,E,Id,metadata,v,i,identifier_back(V,E,F,S,Id,H,registry,metadata,image,v,i,u,owned)(h))},owned)

def backward_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NClass{}),u), +i: Id, h: Context.IdentifierAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,i)) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NPredef{}),u):
  match member:
    case (Vertex.Box{v},owned): backward_at(V,E,F,S,Id,H,registry,metadata,image,v,u,owned,i,h)

# [proof->req~formalcd-metamodel-realization~1]
def backward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Law.RealizedBackward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => i => h => backward_member(V,E,F,S,Id,H,registry,metadata,image,u,member,i,h)
