import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../structure/Metadata.bend as Metadata
import ./Metadata.bend as Descend
import ./Representative.bend as Representative

# SoSyM §§6.1.1–3 and 6.2.5: occurrences with one predefined identifier
# need the same referent, not the same source occurrence. Identification remains
# exactly referent equality; naming never enlarges or repairs that relation.
# [impl->req~formalcd-referent-descent~1]
type SourceNaming<-V: Data, -E: Data, -CV: Data, -Id: Data,
                  -fv: Fn.Code<V,CV>, -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>> is Type:
  SourceNaming{
    predefined_name: @+v: V -> @+i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i) -> Metadata.CanonicalAt(V,E,Id,registry,metadata,v,i),
    user_name: @+v: V -> Metadata.UserAt(V,E,Id,metadata,v) -> @+i: Id -> Metadata.UnreservedAt(V,E,Id,registry,metadata,v,i) -> Empty,
    unique_predefined: @+v: V -> @+w: V -> @+i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i) -> Metadata.PredefinedAt(V,E,Id,metadata,w,i) -> Image.Same(V,CV,fv,v,w),
    inclusion_name: @+e: E -> Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{}) -> Metadata.InclusionNameAt(V,E,Id,metadata,e)}

# Independent consumers certify the identical fixed image descriptions.
# [impl->req~formalcd-referent-descent~1]
type Inputs<-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
            -fv: Fn.Code<V,CV>, -fe: Fn.Code<E,CE>, -vertices: Image.Code<V,CV,UV>, -edges: Image.Code<E,CE,UE>> is Type:
  Inputs{canonical: Image.Valid<V,CV,UV,fv,vertices>,user: Image.Valid<V,CV,UV,fv,vertices>,
    first: Image.Valid<V,CV,UV,fv,vertices>,second: Image.Valid<V,CV,UV,fv,vertices>,labels: Image.Valid<V,CV,UV,fv,vertices>,
    inclusion: Image.Valid<E,CE,UE,fe,edges>}

def representatives(-A: Data, -B: Data, -H: Data, -f: Fn.Code<A,B>, +image: Image.Code<A,B,H>, valid: Image.Valid<A,B,H,f,image>) ->
    Fn.Realizes(H,A,Image.representative(A,B,H,image)):
  match valid:
    case Image.Valid{labels,referents,representatives,factor,injective,section}: representatives

# Source canonical naming is used at the actually returned representative.
# [proof->req~formalcd-referent-descent~1]
def canonical(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
              +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
              rule: @+v: V -> @+i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i) -> Metadata.CanonicalAt(V,E,Id,registry,metadata,v,i),
              live: Fn.Realizes(UV,V,Image.representative(V,CV,UV,vertices)), +u: UV, +i: Id,
              given: Metadata.PredefinedAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i)) ->
    Metadata.CanonicalAt(UV,UE,Id,registry,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i):
  match vertices registry metadata:
    case Image.Code{labels,embed,Fn.Code{rep}} Metadata.Registry{Fn.Code{reserved},kinds} Metadata.Code{Fn.Code{names},Fn.Code{maps},Fn.Code{annotations},Fn.Code{modes}}:
      Representative.rule_at(V,UV,rep,x => Metadata.PredefinedAt(V,E,Id,metadata,x,i),x => Metadata.CanonicalAt(V,E,Id,registry,metadata,x,i),
        x => h => rule(x,i,h),u,live(u),given)

# [proof->req~formalcd-referent-descent~1]
def user(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
         +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
         rule: @+v: V -> Metadata.UserAt(V,E,Id,metadata,v) -> @+i: Id -> Metadata.UnreservedAt(V,E,Id,registry,metadata,v,i) -> Empty,
         live: Fn.Realizes(UV,V,Image.representative(V,CV,UV,vertices)), +u: UV,
         given: Metadata.UserAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u)) ->
    (@+i: Id -> Metadata.UnreservedAt(UV,UE,Id,registry,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i) -> Empty):
  match vertices registry metadata:
    case Image.Code{labels,embed,Fn.Code{rep}} Metadata.Registry{Fn.Code{reserved},kinds} Metadata.Code{Fn.Code{names},Fn.Code{maps},Fn.Code{annotations},Fn.Code{modes}}:
      Representative.rule_at(V,UV,rep,x => Metadata.UserAt(V,E,Id,metadata,x),x => (@+i: Id -> Metadata.UnreservedAt(V,E,Id,registry,metadata,x,i) -> Empty),
        rule,u,live(u),given)

# [proof->req~formalcd-referent-descent~1]
def inclusion(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
              +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +metadata: Metadata.Code<V,E,Id>,
              rule: @+e: E -> Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{}) -> Metadata.InclusionNameAt(V,E,Id,metadata,e),
              live: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges)), +e: UE,
              given: Metadata.ModeAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),e,Metadata.Inclusion{})) ->
    Metadata.InclusionNameAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),e):
  match edges metadata:
    case Image.Code{labels,embed,Fn.Code{rep}} Metadata.Code{Fn.Code{names},Fn.Code{maps},Fn.Code{annotations},Fn.Code{modes}}:
      Representative.rule_at(E,UE,rep,x => Metadata.ModeAt(V,E,Id,metadata,x,Metadata.Inclusion{}),x => Metadata.InclusionNameAt(V,E,Id,metadata,x),
        rule,e,live(e),given)

def unique_at(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
              +fv: Fn.Code<V,CV>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +metadata: Metadata.Code<V,E,Id>,
              rule: @+v: V -> @+w: V -> @+i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i) -> Metadata.PredefinedAt(V,E,Id,metadata,w,i) -> Image.Same(V,CV,fv,v,w),
              +u: UV, +w: UV, +i: Id,
              first: Representative.At<V,CV,UV,vertices,u>, second: Representative.At<V,CV,UV,vertices,w>,
              valid: Image.Valid<V,CV,UV,fv,vertices>,
              hu: Metadata.PredefinedAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i),
              hw: Metadata.PredefinedAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),w,i)) -> {u == w : UV}:
  match fv vertices metadata:
    case Fn.Code{referents} Image.Code{Fn.Code{label},embed,Fn.Code{rep}} Metadata.Code{cn,mn,Fn.Code{annotations},mode}:
      match first second valid:
        case Representative.At{+x,+hx,+lx} Representative.At{+y,+hy,+ly} Image.Valid{labels,values,reps,factor,injective,section}:
          Equal.trans(UV,u,label(x),w,Equal.sym(UV,label(x),u,lx),
            Equal.trans(UV,label(x),label(y),w,
              Image.same_backward(V,CV,UV,Fn.Code{referents},vertices,labels,factor,injective,x,y,
                rule(x,y,i,
                  Representative.transport(V,z => Metadata.PredefinedAt(V,E,Id,metadata,z,i),rep(u),x,Equal.sym(V,x,rep(u),hx),hu),
                  Representative.transport(V,z => Metadata.PredefinedAt(V,E,Id,metadata,z,i),rep(w),y,Equal.sym(V,y,rep(w),hy),hw))),ly))

# Both actual representatives and their section equations participate in this
# proof. Referent equality is reflected back to used identity, not guessed from
# a name or a shared predefined annotation.
# [proof->req~formalcd-referent-descent~1]
def unique(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
           +fv: Fn.Code<V,CV>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +metadata: Metadata.Code<V,E,Id>,
           rule: @+v: V -> @+w: V -> @+i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i) -> Metadata.PredefinedAt(V,E,Id,metadata,w,i) -> Image.Same(V,CV,fv,v,w),
           first: Image.Valid<V,CV,UV,fv,vertices>, second: Image.Valid<V,CV,UV,fv,vertices>, labels: Image.Valid<V,CV,UV,fv,vertices>,
           +u: UV, +w: UV, +i: Id,
           hu: Metadata.PredefinedAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i),
           hw: Metadata.PredefinedAt(UV,UE,Id,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),w,i)) -> {u == w : UV}:
  unique_at(V,E,CV,CE,UV,UE,Id,fv,vertices,edges,metadata,rule,u,w,i,
    Representative.pick(V,CV,UV,fv,vertices,first,u),Representative.pick(V,CV,UV,fv,vertices,second,w),labels,hu,hw)

# [proof->req~formalcd-referent-descent~1]
def descend(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
            +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>,
            +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
            inputs: Inputs<V,E,CV,CE,UV,UE,fv,fe,vertices,edges>, source: SourceNaming<V,E,CV,Id,fv,registry,metadata>) ->
    Metadata.Naming<UV,UE,Id,registry,Descend.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)>:
  match inputs source:
    case Inputs{canon,user_image,first,second,labels,inc} SourceNaming{predefined_name,user_name,unique_predefined,inclusion_name}:
      Metadata.Naming{
        u => i => h => canonical(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,predefined_name,representatives(V,CV,UV,fv,vertices,canon),u,i,h),
        u => h => user(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,user_name,representatives(V,CV,UV,fv,vertices,user_image),u,h),
        u => w => i => hu => hw => unique(V,E,CV,CE,UV,UE,Id,fv,vertices,edges,metadata,unique_predefined,first,second,labels,u,w,i,hu,hw),
        e => h => inclusion(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata,inclusion_name,representatives(E,CE,UE,fe,edges,inc),e,h)}
