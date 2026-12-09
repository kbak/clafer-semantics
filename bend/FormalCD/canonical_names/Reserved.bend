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

def Owned(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data, image: Image.Code<Id,Name.Name,H>, -h: H, -u: Tags.Object<V,E,F,S>) -> Data:
  match image:
    case Image.Code{label,Fn.Code{referent},representative}: {Tags.text(V,E,F,S,referent(h)) == u : Tags.Object<V,E,F,S>}

def forward_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +h: H, +u: Tags.Object<V,E,F,S>, owned: Owned(V,E,F,S,Id,H,image,h,u),
    selected: &i: Id -> Reserved.HasName(Id,H,registry,image,i,h)) -> &i: Id -> Context.RegistryTextAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,i,u):
  match registry metadata image:
    case Metadata.Registry{Fn.Code{names},kinds} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode} Image.Code{label,Fn.Code{referent},representative}:
      match selected:
        case (i,same): (i,Equal.trans(Tags.Object<V,E,F,S>,Tags.text(V,E,F,S,names(i)),Tags.text(V,E,F,S,referent(h)),u,
          Equal.cong(Name.Name,Tags.Object<V,E,F,S>,Tags.text(V,E,F,S),names(i),referent(h),Equal.sym(Name.Name,referent(h),names(i),same)),owned))

def forward_member(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, valid: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, +u: Tags.Object<V,E,F,S>, member: Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NPredefStr{}),u)) ->
    &i: Id -> Context.RegistryTextAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,i,u):
  match image:
    case Image.Code{label,Fn.Code{referent},representative}:
      match member:
        case (Vertex.Box{h},owned): forward_selected(V,E,F,S,Id,H,registry,metadata,image,h,u,owned,Reserved.only_names(Id,H,registry,image,valid,h))

# [proof->req~formalcd-metamodel-realization~1]
def forward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, valid: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>) -> Law.ReservedForward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => member => forward_member(V,E,F,S,Id,H,registry,metadata,image,valid,u,member)

def backward_selected(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +u: Tags.Object<V,E,F,S>, +i: Id, same: Context.RegistryTextAt(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,i,u),
    selected: &h: H -> Reserved.HasName(Id,H,registry,image,i,h)) -> Vertex.Contains(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NPredefStr{}),u):
  match registry metadata image:
    case Metadata.Registry{Fn.Code{names},kinds} Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode} Image.Code{label,Fn.Code{referent},representative}:
      match selected:
        case (h,factor): (Vertex.Box{h},Equal.trans(Tags.Object<V,E,F,S>,Tags.text(V,E,F,S,referent(h)),Tags.text(V,E,F,S,names(i)),u,
          Equal.cong(Name.Name,Tags.Object<V,E,F,S>,Tags.text(V,E,F,S),referent(h),names(i),factor),same))

# [proof->req~formalcd-metamodel-realization~1]
def backward(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, valid: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>) -> Law.ReservedBackward(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)):
  u => i => same => backward_selected(V,E,F,S,Id,H,registry,metadata,image,u,i,same,Reserved.all_names(Id,H,registry,image,valid,i))
