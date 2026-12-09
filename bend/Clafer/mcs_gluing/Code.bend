import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/referent/Image.bend as Image

# SoSyM §6.2.5 / accepted Q4: used class and map identities are exactly the
# images of the resolved referent functions, independently of displayed names.
# [impl->req~clafer-gluing-identity~1]
type Code<-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-family: Family.Code<C>> is Data:
  Code{+classes: Image.Code<V,CR,UV>,+maps: Image.Code<Occurrence.MapId<C,family>,MR,UE>}

def classes(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-family: Family.Code<C>,
    code: Code<C,V,CR,MR,UV,UE,family>) -> Image.Code<V,CR,UV>:
  match code:
    case Code{classes,maps}: classes

def maps(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-family: Family.Code<C>,
    code: Code<C,V,CR,MR,UV,UE,family>) -> Image.Code<Occurrence.MapId<C,family>,MR,UE>:
  match code:
    case Code{classes,maps}: maps

# Both consistency conditions concern resolved referents of actual endpoints.
# [impl->req~clafer-gluing-identity~1]
def Incidence(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>) -> Type:
  Referent.Incidence(V,Occurrence.MapId<C,family>,CR,MR,Roles.graph(C,V,family,roles),
    Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels))

# [impl->req~clafer-gluing-identity~1]
def graph(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +code: Code<C,V,CR,MR,UV,UE,family>) -> Graph.Shape<UV,UE>:
  match code:
    case Code{classes,maps}: Referent.shape(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Roles.graph(C,V,family,roles),classes,maps)

def label(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-family: Family.Code<C>,
    code: Code<C,V,CR,MR,UV,UE,family>) -> Graph.Code<V,Occurrence.MapId<C,family>,UV,UE>:
  match code:
    case Code{classes,maps}: Referent.label(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,classes,maps)

# Repeated affine resources certify the same fixed image descriptions. Their
# ordinary availability is separate from incidence, not an injectivity premise.
def Inputs(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code<C,V,CR,MR,UV,UE,family>) -> Type:
  match code:
    case Code{classes,maps}:
      Referent.Inputs<V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Roles.graph(C,V,family,roles),
        Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps>

# [proof->req~clafer-gluing-identity~1]
def label_valid(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code<C,V,CR,MR,UV,UE,family>,
    inputs: Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)) ->
    Graph.Valid(V,Occurrence.MapId<C,family>,UV,UE,Roles.graph(C,V,family,roles),graph(C,V,CR,MR,UV,UE,family,roles,code),label(C,V,CR,MR,UV,UE,family,code)):
  match code:
    case Code{classes,maps}:
      Referent.label_valid(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Roles.graph(C,V,family,roles),
        Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),classes,maps,inputs)

# [proof->req~clafer-gluing-identity~1]
def graph_valid(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +code: Code<C,V,CR,MR,UV,UE,family>,original: Roles.Endpoints(C,V,family,roles),
    source_representatives: Fn.Realizes(UE,Occurrence.MapId<C,family>,Image.representative(Occurrence.MapId<C,family>,MR,UE,maps(C,V,CR,MR,UV,UE,family,code))),
    target_representatives: Fn.Realizes(UE,Occurrence.MapId<C,family>,Image.representative(Occurrence.MapId<C,family>,MR,UE,maps(C,V,CR,MR,UV,UE,family,code))),
    source_labels: Fn.Realizes(V,UV,Image.label(V,CR,UV,classes(C,V,CR,MR,UV,UE,family,code))),
    target_labels: Fn.Realizes(V,UV,Image.label(V,CR,UV,classes(C,V,CR,MR,UV,UE,family,code)))) ->
    Graph.ShapeValid(UV,UE,graph(C,V,CR,MR,UV,UE,family,roles,code)):
  match code:
    case Code{classes,maps}:
      Referent.shape_valid(V,Occurrence.MapId<C,family>,CR,MR,UV,UE,Roles.graph(C,V,family,roles),classes,maps,
        original,source_representatives,target_representatives,source_labels,target_labels)
