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

def inclusion_at(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +e: E, -u: Tags.Object<V,E,F,S>, owned: {Tags.Arrow{e} == u : Tags.Object<V,E,F,S>}) ->
    Context.NameAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Arrow{e},Name.inclusion()) -> Context.NameAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,Name.inclusion()):
  %owned : Context.NameAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),Tags.Arrow{e},Name.inclusion()) -> Context.NameAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),_,Name.inclusion())
  h => h

def inclusion_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>, live: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata)),
    +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NIncl{}),u)) -> Context.NameAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),u,Name.inclusion()):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match member:
        case (Vertex.Box{x},owned):
          inclusion_at(V,E,F,S,Id,H,registry,metadata,image,Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x),u,owned)(
            Metadata.inclusion_named(V,E,Id,registry,metadata,naming,Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x),
              Membership.inclusion_exact(V,E,Id,metadata,live,x)))

# [proof->req~formalcd-metamodel-realization~1]
def inclusion_names(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, naming: Metadata.Naming<V,E,Id,registry,metadata>, live: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata))) ->
    Law.InclusionNames(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => inclusion_member(V,E,F,S,Id,H,registry,metadata,image,naming,live,u,member)
