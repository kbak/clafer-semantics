import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../mcs_gluing/Code.bend as Gluing
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../FormalCD/descent/Value.bend as Value

# SoSyM §6.2.5 / accepted Q4. Metadata uses the original role names,
# optional semantic registry identities, and the mode of each actual MCS role.
# [impl->req~clafer-gluing-formalcd~1]
def code(-C: Data,-V: Data,-CR: Data,-MR: Data,-Id: Data,+family: Family.Code<C>,labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,annotations: Fn.Code<V,Metadata.Annotation<Id>>) -> Metadata.Code<V,Occurrence.MapId<C,family>,Id>:
  match labels:
    case Labels.Code{cr,mr,cn,mn}: Metadata.Code{cn,mn,annotations,Occurrence.modes(C,family)}

# Incidence precedes graph transport; the other four fields reject metadata
# conflicts on exactly the same referent fibers. They never repair a conflict.
# [impl->req~clafer-gluing-identity~1]
type Compatible<-C: Data,-V: Data,-CR: Data,-MR: Data,-Id: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-annotations: Fn.Code<V,Metadata.Annotation<Id>>> is Type:
  Compatible{incidence: Gluing.Incidence(C,V,CR,MR,family,roles,labels),metadata: Descend.Compatible<V,Occurrence.MapId<C,family>,CR,MR,Id,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),code(C,V,CR,MR,Id,family,labels,annotations)>}

# [proof->req~clafer-gluing-identity~1]
def incidence(-C: Data,-V: Data,-CR: Data,-MR: Data,-Id: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,valid: Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>) -> Gluing.Incidence(C,V,CR,MR,family,roles,labels):
  match valid:
    case Compatible{incidence,metadata}: incidence

# [proof->req~clafer-gluing-identity~1]
def compatible(-C: Data,-V: Data,-CR: Data,-MR: Data,-Id: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,valid: Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>) -> Descend.Compatible<V,Occurrence.MapId<C,family>,CR,MR,Id,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),code(C,V,CR,MR,Id,family,labels,annotations)>:
  match valid:
    case Compatible{incidence,metadata}: metadata

# [impl->req~clafer-gluing-formalcd~1]
def descend(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-Id: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,image: Gluing.Code<C,V,CR,MR,UV,UE,family>) -> Metadata.Code<UV,UE,Id>:
  match image:
    case Gluing.Code{classes,maps}: Descend.descend(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Id,classes,maps,code(C,V,CR,MR,Id,family,labels,annotations))

# Each certificate is for this same fixed image; it is not a new semantic law.
def Inputs(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>) -> Type:
  match image:
    case Gluing.Code{classes,maps}: Descend.Inputs<V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps>

def Preserved(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-Id: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>) -> Type:
  match image:
    case Gluing.Code{classes,maps}: Descend.Labels<V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Id,classes,maps,code(C,V,CR,MR,Id,family,labels,annotations)>

# Original names, annotations and map modes are preserved at the actual labels.
# [proof->req~clafer-gluing-formalcd~1]
def labeling(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-Id: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    inputs: Inputs(C,V,CR,MR,UV,UE,family,labels,image),valid: Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>) -> Preserved(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image):
  match image valid:
    case Gluing.Code{classes,maps} Compatible{incidence,metadata}: Descend.labeling(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Id,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps,code(C,V,CR,MR,Id,family,labels,annotations),inputs,metadata)

def kind_value(-Id: Data,kind: Id -> Metadata.PredefinedKind,annotation: Metadata.Annotation<Id>) -> Metadata.Annotation<Metadata.PredefinedKind>:
  match annotation:
    case Metadata.NoPredefined{}: Metadata.NoPredefined{}
    case Metadata.Predefined{i}: Metadata.Predefined{kind(i)}

def kinds(-Id: Data,registry: Metadata.Registry<Id>) -> Fn.Code<Metadata.Annotation<Id>,Metadata.Annotation<Metadata.PredefinedKind>>:
  match registry:
    case Metadata.Registry{names,Fn.Code{kind}}: Fn.Code{kind_value(Id,kind)}

# Registry identity determines kind; no string classifier is involved.
# [proof->req~clafer-gluing-formalcd~1]
def kind_label(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-Id: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,+registry: Metadata.Registry<Id>,-v: V,
    same: Value.LabelAt(V,CR,UV,Metadata.Annotation<Id>,Metadata.Annotation<Id>,Gluing.classes(C,V,CR,MR,UV,UE,family,image),Metadata.annotations(V,Occurrence.MapId<C,family>,Id,code(C,V,CR,MR,Id,family,labels,annotations)),Fn.identity(Metadata.Annotation<Id>),v)) ->
    Value.LabelAt(V,CR,UV,Metadata.Annotation<Id>,Metadata.Annotation<Metadata.PredefinedKind>,Gluing.classes(C,V,CR,MR,UV,UE,family,image),Metadata.annotations(V,Occurrence.MapId<C,family>,Id,code(C,V,CR,MR,Id,family,labels,annotations)),kinds(Id,registry),v):
  Descend.annotation_observation(V,Occurrence.MapId<C,family>,CR,UV,Id,Metadata.Annotation<Metadata.PredefinedKind>,Gluing.classes(C,V,CR,MR,UV,UE,family,image),code(C,V,CR,MR,Id,family,labels,annotations),kinds(Id,registry),v,same)
