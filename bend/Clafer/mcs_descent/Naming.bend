import Base
import ./Metadata.bend as MCSMetadata
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_labels/Code.bend as Labels
import ../mcs_gluing/Code.bend as Gluing
import ../../DPGraph/semantic/Function.bend as Fn
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/descent/Naming.bend as Descend

# SoSyM §§6.1.1–3/Table 8; Clafer.MCS.Gluing.Naming.
# Predefined uniqueness is at original referent identity, not role identity.
# [impl->req~clafer-gluing-formalcd~1]
def Source(-C: Data,-V: Data,-CR: Data,-MR: Data,-Id: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+registry: Metadata.Registry<Id>) -> Type:
  Descend.SourceNaming<V,Occurrence.MapId<C,family>,CR,Id,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),registry,MCSMetadata.code(C,V,CR,MR,Id,family,labels,annotations)>

# Independent consumers observe the same used-image descriptions.
def Inputs(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>) -> Type:
  match image:
    case Gluing.Code{classes,maps}: Descend.Inputs<V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps>

# [proof->req~clafer-gluing-formalcd~1]
def descend(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-Id: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+registry: Metadata.Registry<Id>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    inputs: Inputs(C,V,CR,MR,UV,UE,family,labels,image),naming: Source(C,V,CR,MR,Id,family,labels,annotations,registry)) ->
    Metadata.Naming<UV,UE,Id,registry,MCSMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image)>:
  match image:
    case Gluing.Code{classes,maps}:
      Descend.descend(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Id,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps,registry,MCSMetadata.code(C,V,CR,MR,Id,family,labels,annotations),inputs,naming)
