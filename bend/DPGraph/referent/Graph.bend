import Base
import ./Image.bend as Image
import ./Endpoint.bend as Endpoint
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph

# Used graph elements are exactly the supplied image identities, not occurrences.
# [impl->req~dpgraph-referent-image~1]
def shape(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
          original: Graph.Shape<V,E>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>) -> Graph.Shape<UV,UE>:
  match original:
    case Graph.Shape{s,t}:
      Graph.Shape{Endpoint.descend(V,E,CV,CE,UV,UE,s,vertices,edges),Endpoint.descend(V,E,CV,CE,UV,UE,t,vertices,edges)}

def label(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
          vertices: Image.Code<V,CV,UV>, edges: Image.Code<E,CE,UE>) -> Graph.Code<V,E,UV,UE>:
  Graph.Code{Image.label(V,CV,UV,vertices),Image.label(E,CE,UE,edges)}

def Incidence(-V: Data, -E: Data, -CV: Data, -CE: Data,
              original: Graph.Shape<V,E>, +vertices: Fn.Code<V,CV>, +edges: Fn.Code<E,CE>) -> Type:
  match original:
    case Graph.Shape{s,t}:
      Endpoint.Respect(V,E,CV,CE,s,vertices,edges) & Endpoint.Respect(V,E,CV,CE,t,vertices,edges)

def Endpoints(-V: Data, -E: Data, original: Graph.Shape<V,E>) -> Type:
  match original:
    case Graph.Shape{s,t}:
      Image.PairRealizes(E,V,s) & Image.PairRealizes(E,V,t)

# Every affine resource below refers to the same fixed image descriptions.
# [impl->req~dpgraph-referent-image~1]
type Inputs<-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
            -original: Graph.Shape<V,E>, -fv: Fn.Code<V,CV>, -fe: Fn.Code<E,CE>,
            -vertices: Image.Code<V,CV,UV>, -edges: Image.Code<E,CE,UE>> is Type:
  Inputs{vertex_map: Image.Valid<V,CV,UV,fv,vertices>,
         vertex_source: Image.Valid<V,CV,UV,fv,vertices>, vertex_target: Image.Valid<V,CV,UV,fv,vertices>,
         edge_map: Image.Valid<E,CE,UE,fe,edges>, endpoints: Endpoints(V,E,original), incidence: Incidence(V,E,CV,CE,original,fv,fe)}

def edge_finish(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
                +original: Graph.Shape<V,E>, +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>,
                +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>,
                source_valid: Image.Valid<V,CV,UV,fv,vertices>, target_valid: Image.Valid<V,CV,UV,fv,vertices>,
                endpoints: Endpoints(V,E,original), incidence: Incidence(V,E,CV,CE,original,fv,fe),
                +e: E, result: Endpoint.Representative<E,CE,UE,fe,edges,e>) ->
    Graph.EdgeAt(V,E,UV,UE,original,shape(V,E,CV,CE,UV,UE,original,vertices,edges),label(V,E,CV,CE,UV,UE,vertices,edges),e):
  match original vertices edges:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Image.Code{Fn.Code{vl},ve,vr} Image.Code{Fn.Code{el},ee,Fn.Code{er}}:
      match source_valid target_valid:
        case Image.Valid{sl,srefs,sreps,sfac,sinj,ssec} Image.Valid{tl,trefs,treps,tfac,tinj,tsec}:
          match endpoints:
            case (ls,lt):
              match incidence:
                case (hs,ht):
                  match result:
                    case Endpoint.Representative{h,r,he,hr,same}:
                      (h,(he,
                        (Endpoint.on_representative(V,E,CV,CE,UV,UE,Fn.Code{s},fv,fe,Image.Code{Fn.Code{vl},ve,vr},Image.Code{Fn.Code{el},ee,Fn.Code{er}},
                            ls,sl,sfac,sinj,hs,e,h,r,hr,same),
                         Endpoint.on_representative(V,E,CV,CE,UV,UE,Fn.Code{t},fv,fe,Image.Code{Fn.Code{vl},ve,vr},Image.Code{Fn.Code{el},ee,Fn.Code{er}},
                            lt,tl,tfac,tinj,ht,e,h,r,hr,same))))

# [proof->req~dpgraph-referent-image~1]
def label_valid(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
                +original: Graph.Shape<V,E>, +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>,
                +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>,
                inputs: Inputs<V,E,CV,CE,UV,UE,original,fv,fe,vertices,edges>) ->
    Graph.Valid(V,E,UV,UE,original,shape(V,E,CV,CE,UV,UE,original,vertices,edges),label(V,E,CV,CE,UV,UE,vertices,edges)):
  match inputs:
    case Inputs{Image.Valid{vl,vrefs,vreps,vfac,vinj,vsec},sv,tv,Image.Valid{el,erefs,ereps,efac,einj,esec},ends,inc}:
      (Image.realize_label(V,UV,Image.label(V,CV,UV,vertices),vl),
       e => edge_finish(V,E,CV,CE,UV,UE,original,fv,fe,vertices,edges,sv,tv,ends,inc,e,
         Endpoint.choose(E,CE,UE,fe,edges,Image.realize_label(E,UE,Image.label(E,CE,UE,edges),el),ereps,esec,efac,e)))

# The constructed source/target functions also have actual live evaluations.
# [proof->req~dpgraph-referent-image~1]
def shape_valid(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
                +original: Graph.Shape<V,E>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>,
                source_original: Graph.ShapeValid(V,E,original),
                source_representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges)),
                target_representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges)),
                source_labels: Fn.Realizes(V,UV,Image.label(V,CV,UV,vertices)),
                target_labels: Fn.Realizes(V,UV,Image.label(V,CV,UV,vertices))) ->
    Graph.ShapeValid(UV,UE,shape(V,E,CV,CE,UV,UE,original,vertices,edges)):
  match original:
    case Graph.Shape{s,t}:
      match source_original:
        case (ls,lt):
          (Fn.realize_compose(UE,V,UV,Fn.compose(UE,E,V,Image.representative(E,CE,UE,edges),s),Image.label(V,CV,UV,vertices),
             Fn.realize_compose(UE,E,V,Image.representative(E,CE,UE,edges),s,source_representatives,ls),source_labels),
           Fn.realize_compose(UE,V,UV,Fn.compose(UE,E,V,Image.representative(E,CE,UE,edges),t),Image.label(V,CV,UV,vertices),
             Fn.realize_compose(UE,E,V,Image.representative(E,CE,UE,edges),t,target_representatives,lt),target_labels))

# Surjectivity retains original occurrences on both carriers, including vertices
# which have no incident arrow. No endpoint-pair quotient is used for arrows.
# [proof->req~dpgraph-referent-image~1]
def vertices_surjective(-V: Data, -CV: Data, -UV: Data, +fv: Fn.Code<V,CV>, +vertices: Image.Code<V,CV,UV>,
                        valid: Image.Valid<V,CV,UV,fv,vertices>) ->
    (@+h: UV -> (&v: V -> Image.EqAt(V,UV,Image.label(V,CV,UV,vertices),v,h))):
  match valid:
    case Image.Valid{l,e,r,f,i,s}:
      Image.surjective(V,CV,UV,vertices,r,s)

# [proof->req~dpgraph-referent-image~1]
def arrows_surjective(-E: Data, -CE: Data, -UE: Data, +fe: Fn.Code<E,CE>, +edges: Image.Code<E,CE,UE>,
                      valid: Image.Valid<E,CE,UE,fe,edges>) ->
    (@+h: UE -> (&e: E -> Image.EqAt(E,UE,Image.label(E,CE,UE,edges),e,h))):
  match valid:
    case Image.Valid{l,e,r,f,i,s}:
      Image.surjective(E,CE,UE,edges,r,s)
