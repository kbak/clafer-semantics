import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ./Value.bend as Value

# Names have semantic string equality; annotations and modes retain their values.
def text() -> Fn.Code<Name.Name,String>:
  Fn.Code{Name.text}

# [impl->req~formalcd-referent-descent~1]
def descend(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
            +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, metadata: Metadata.Code<V,E,Id>) -> Metadata.Code<UV,UE,Id>:
  match metadata:
    case Metadata.Code{classes,maps,predefined,modes}:
      Metadata.Code{Value.descend(V,CV,UV,Name.Name,vertices,classes),Value.descend(E,CE,UE,Name.Name,edges,maps),
        Value.descend(V,CV,UV,Metadata.Annotation<Id>,vertices,predefined),Value.descend(E,CE,UE,Metadata.Mode,edges,modes)}

# [impl->req~formalcd-referent-descent~1]
type Compatible<-V: Data, -E: Data, -CV: Data, -CE: Data, -Id: Data,
                -fv: Fn.Code<V,CV>, -fe: Fn.Code<E,CE>, -metadata: Metadata.Code<V,E,Id>> is Type:
  Compatible{
    class_name: Value.Compatible(V,CV,Name.Name,String,fv,Metadata.class_names(V,E,Id,metadata),text()),
    map_name: Value.Compatible(E,CE,Name.Name,String,fe,Metadata.map_names(V,E,Id,metadata),text()),
    predefined: Value.Compatible(V,CV,Metadata.Annotation<Id>,Metadata.Annotation<Id>,fv,Metadata.annotations(V,E,Id,metadata),Fn.identity(Metadata.Annotation<Id>)),
    mode: Value.Compatible(E,CE,Metadata.Mode,Metadata.Mode,fe,Metadata.modes(V,E,Id,metadata),Fn.identity(Metadata.Mode))}

# Each metadata consumer gets a certificate of the same fixed image description.
# [impl->req~formalcd-referent-descent~1]
type Inputs<-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
            -fv: Fn.Code<V,CV>, -fe: Fn.Code<E,CE>, -vertices: Image.Code<V,CV,UV>, -edges: Image.Code<E,CE,UE>> is Type:
  Inputs{class_names: Image.Valid<V,CV,UV,fv,vertices>,map_names: Image.Valid<E,CE,UE,fe,edges>,
    predefined: Image.Valid<V,CV,UV,fv,vertices>,modes: Image.Valid<E,CE,UE,fe,edges>}

type Labels<-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
            -vertices: Image.Code<V,CV,UV>, -edges: Image.Code<E,CE,UE>, -metadata: Metadata.Code<V,E,Id>> is Type:
  Labels{
    class_name: Value.Preserved(V,UV,Name.Name,String,Image.label(V,CV,UV,vertices),Metadata.class_names(V,E,Id,metadata),Metadata.class_names(UV,UE,Id,descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)),text()),
    map_name: Value.Preserved(E,UE,Name.Name,String,Image.label(E,CE,UE,edges),Metadata.map_names(V,E,Id,metadata),Metadata.map_names(UV,UE,Id,descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)),text()),
    predefined: Value.Preserved(V,UV,Metadata.Annotation<Id>,Metadata.Annotation<Id>,Image.label(V,CV,UV,vertices),Metadata.annotations(V,E,Id,metadata),Metadata.annotations(UV,UE,Id,descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)),Fn.identity(Metadata.Annotation<Id>)),
    mode: Value.Preserved(E,UE,Metadata.Mode,Metadata.Mode,Image.label(E,CE,UE,edges),Metadata.modes(V,E,Id,metadata),Metadata.modes(UV,UE,Id,descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)),Fn.identity(Metadata.Mode))}

# [proof->req~formalcd-referent-descent~1]
def labeling(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data, -Id: Data,
             +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>, +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>, +metadata: Metadata.Code<V,E,Id>,
             inputs: Inputs<V,E,CV,CE,UV,UE,fv,fe,vertices,edges>, compatible: Compatible<V,E,CV,CE,Id,fv,fe,metadata>) ->
    Labels<V,E,CV,CE,UV,UE,Id,vertices,edges,metadata>:
  match metadata inputs compatible:
    case Metadata.Code{cn,mn,annotations,modes_code} Inputs{classes,maps,predefined,modes} Compatible{hc,hm,hp,hs}:
      Labels{Value.labeling_same(V,CV,UV,Name.Name,String,fv,vertices,Metadata.class_names(V,E,Id,metadata),text(),classes,hc),
        Value.labeling_same(E,CE,UE,Name.Name,String,fe,edges,Metadata.map_names(V,E,Id,metadata),text(),maps,hm),
        Value.labeling_same(V,CV,UV,Metadata.Annotation<Id>,Metadata.Annotation<Id>,fv,vertices,Metadata.annotations(V,E,Id,metadata),Fn.identity(Metadata.Annotation<Id>),predefined,hp),
        Value.labeling_same(E,CE,UE,Metadata.Mode,Metadata.Mode,fe,edges,Metadata.modes(V,E,Id,metadata),Fn.identity(Metadata.Mode),modes,hs)}

# Registry kinds are observations of the optional registry identity.
# [proof->req~formalcd-referent-descent~1]
def annotation_observation(-V: Data, -E: Data, -CV: Data, -UV: Data, -Id: Data, -O: Data,
             +vertices: Image.Code<V,CV,UV>, +metadata: Metadata.Code<V,E,Id>, +observe: Fn.Code<Metadata.Annotation<Id>,O>, -v: V,
             same: Value.LabelAt(V,CV,UV,Metadata.Annotation<Id>,Metadata.Annotation<Id>,vertices,Metadata.annotations(V,E,Id,metadata),Fn.identity(Metadata.Annotation<Id>),v)) ->
    Value.LabelAt(V,CV,UV,Metadata.Annotation<Id>,O,vertices,Metadata.annotations(V,E,Id,metadata),observe,v):
  match vertices metadata observe:
    case Image.Code{Fn.Code{label},embed,Fn.Code{rep}} Metadata.Code{cn,mn,Fn.Code{annotations},mode} Fn.Code{observation}:
      Equal.cong(Metadata.Annotation<Id>,O,observation,annotations(rep(label(v))),annotations(v),same)
