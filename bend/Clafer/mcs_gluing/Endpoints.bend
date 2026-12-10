import Base
import ./Code.bend as Code
import ./Identity.bend as Identity
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image

# Endpoint equations of the actual fixed graph map. Both results describe the
# same labeled original arrow, so source and target are not independently chosen.
def Equations(-V: Data,-E: Data,-W: Data,-F: Data,source: Graph.Shape<V,E>,target: Graph.Shape<W,F>,map: Graph.Code<V,E,W,F>,-x: E) -> Type:
  match source target map:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Graph.Shape{Fn.Code{u},Fn.Code{v}} Graph.Code{Fn.Code{lv},Fn.Code{le}}:
      {u(le(x)) == lv(s(x)) : W} & {v(le(x)) == lv(t(x)) : W}

def at(-V: Data,-E: Data,-W: Data,-F: Data,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,F>,+map: Graph.Code<V,E,W,F>,-x: E,
    observed: Graph.EdgeAt(V,E,W,F,source,target,map,x)) -> Equations(V,E,W,F,source,target,map,x):
  match source target map:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Graph.Shape{Fn.Code{u},Fn.Code{v}} Graph.Code{Fn.Code{lv},Fn.Code{le}}:
      match observed:
        case (y,(equal,(hs,ht))):
          +equal: {y == le(x) : F} = equal
          (Equal.trans(W,u(le(x)),u(y),lv(s(x)),Equal.cong(F,W,u,le(x),y,Equal.sym(F,y,le(x),equal)),hs),
           Equal.trans(W,v(le(x)),v(y),lv(t(x)),Equal.cong(F,W,v,le(x),y,Equal.sym(F,y,le(x),equal)),ht))

def valid_at(-V: Data,-E: Data,-W: Data,-F: Data,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,F>,+map: Graph.Code<V,E,W,F>,valid: Graph.Valid(V,E,W,F,source,target,map),+x: E) -> Equations(V,E,W,F,source,target,map,x):
  match valid:
    case (vertices,arrows): at(V,E,W,F,source,target,map,x,arrows(x))

# [proof->req~clafer-gluing-identity~1]
def label(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,
    inputs: Code.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code),+x: Occurrence.MapId<C,family>) ->
    Equations(V,Occurrence.MapId<C,family>,UV,UE,Roles.graph(C,V,family,roles),Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Code.label(C,V,CR,MR,UV,UE,family,code),x):
  valid_at(V,Occurrence.MapId<C,family>,UV,UE,Roles.graph(C,V,family,roles),Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Code.label(C,V,CR,MR,UV,UE,family,code),Code.label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs),x)

# Complete arrow agreement includes its original used identity. Equal endpoint
# pairs alone never identify arrows; the converse uses the fixed endpoint maps.
def FullSame(-V: Data,-E: Data,-H: Data,shape: Graph.Shape<V,H>,labels: Fn.Code<E,H>,-x: E,-y: E) -> Type:
  match shape labels:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Fn.Code{l}:
      {l(x) == l(y) : H} & ({s(l(x)) == s(l(y)) : V} & {t(l(x)) == t(l(y)) : V})

def complete(-V: Data,-E: Data,-H: Data,+shape: Graph.Shape<V,H>,+labels: Fn.Code<E,H>,-x: E,-y: E,same: Image.Same(E,H,labels,x,y)) -> FullSame(V,E,H,shape,labels,x,y):
  match shape labels:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Fn.Code{l}:
      +same: {l(x) == l(y) : H} = same
      (same,(Equal.cong(H,V,s,l(x),l(y),same),Equal.cong(H,V,t,l(x),l(y),same)))

def identity(-V: Data,-E: Data,-H: Data,+shape: Graph.Shape<V,H>,+labels: Fn.Code<E,H>,-x: E,-y: E,same: FullSame(V,E,H,shape,labels,x,y)) -> Image.Same(E,H,labels,x,y):
  match shape labels:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Fn.Code{l}:
      match same:
        case (equal,endpoints): equal

# Full labeled-arrow equality is exactly original map-referent equality.
# [proof->req~clafer-gluing-identity~1]
def labeled_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,
    valid: Image.Valid<Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code)>,
    +x: Occurrence.MapId<C,family>,+y: Occurrence.MapId<C,family>,
    same: FullSame(UV,Occurrence.MapId<C,family>,UE,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y)) ->
    Image.Same(Occurrence.MapId<C,family>,MR,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y):
  Identity.map_forward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,
    identity(UV,Occurrence.MapId<C,family>,UE,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y,same))

# [proof->req~clafer-gluing-identity~1]
def labeled_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    +labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+code: Code.Code<C,V,CR,MR,UV,UE,family>,
    valid: Image.Valid<Occurrence.MapId<C,family>,MR,UE,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Code.maps(C,V,CR,MR,UV,UE,family,code)>,
    +x: Occurrence.MapId<C,family>,+y: Occurrence.MapId<C,family>,
    same: Image.Same(Occurrence.MapId<C,family>,MR,Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),x,y)) ->
    FullSame(UV,Occurrence.MapId<C,family>,UE,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y):
  complete(UV,Occurrence.MapId<C,family>,UE,Code.graph(C,V,CR,MR,UV,UE,family,roles,code),Image.label(Occurrence.MapId<C,family>,MR,UE,Code.maps(C,V,CR,MR,UV,UE,family,code)),x,y,
    Identity.map_backward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same))
