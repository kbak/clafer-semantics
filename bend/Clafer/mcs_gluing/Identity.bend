import Base
import ./Code.bend as Code
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Referent

# SoSyM §6.2.5 / Q4: exact used identities, never names or endpoint pairs.

# [proof->req~clafer-gluing-identity~1]
def class_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<V,CR,UV,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.classes(C,V,CR,MR,UV,UE,family,code)>,+x: V,+y: V,same: Image.Same(V,UV,Image.label(V,CR,UV,Code.classes(C,V,CR,MR,UV,UE,family,code)),x,y)) -> Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.same_forward(V,CR,UV,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.classes(C,V,CR,MR,UV,UE,family,code),x,y,f(x,y),same)

# [proof->req~clafer-gluing-identity~1]
def class_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<V,CR,UV,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.classes(C,V,CR,MR,UV,UE,family,code)>,+x: V,+y: V,same: Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y)) -> Image.Same(V,UV,Image.label(V,CR,UV,Code.classes(C,V,CR,MR,UV,UE,family,code)),x,y):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.same_backward(V,CR,UV,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.classes(C,V,CR,MR,UV,UE,family,code),l,f,i,x,y,same)

# Surjectivity returns an actual original occurrence, including isolated classes.
# [proof->req~clafer-gluing-identity~1]
def class_surjective(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<V,CR,UV,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.classes(C,V,CR,MR,UV,UE,family,code)>) -> @+used: UV -> &original: V -> Image.EqAt(V,UV,Image.label(V,CR,UV,Code.classes(C,V,CR,MR,UV,UE,family,code)),original,used):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.surjective(V,CR,UV,Code.classes(C,V,CR,MR,UV,UE,family,code),r,section)

# [proof->req~clafer-gluing-identity~1]
def map_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code)>,+x: Occurrence.MapId<C,family>,+y: Occurrence.MapId<C,family>,same: Image.Same(Occurrence.MapId<C,family>,UE,Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y)) -> Image.Same(Occurrence.MapId<C,family>,MR,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.same_forward(Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code),x,y,f(x,y),same)

# [proof->req~clafer-gluing-identity~1]
def map_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code)>,+x: Occurrence.MapId<C,family>,+y: Occurrence.MapId<C,family>,same: Image.Same(Occurrence.MapId<C,family>,MR,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y)) -> Image.Same(Occurrence.MapId<C,family>,UE,Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.same_backward(Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code),l,f,i,x,y,same)

# Surjectivity returns an actual original map occurrence at each used identity.
# [proof->req~clafer-gluing-identity~1]
def map_surjective(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,valid: Image.Valid<Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code)>) -> @+used: UE -> &original: Occurrence.MapId<C,family> -> Image.EqAt(Occurrence.MapId<C,family>,UE,Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),original,used):
  match valid:
    case Image.Valid{l,e,r,f,i,section}:
      Image.surjective(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code),r,section)
