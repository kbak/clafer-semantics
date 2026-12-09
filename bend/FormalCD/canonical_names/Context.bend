import Base
import ../disciplines/NameContext.bend as Context
import ../reification/Tags.bend as Tags
import ../reification/Names.bend as Names
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM Figure 21c: name/identifier data is external to the bare graph.
# Off-tag defaults carry no assertion about classifiers or registry membership.
def name(-V: Data, -E: Data, -F: Data, -S: Data, classes: V -> Name.Name, maps: E -> Name.Name,
    x: Tags.Object<V,E,F,S>) -> Name.Name:
  match x:
    case Tags.Vertex{v}: classes(v)
    case Tags.Arrow{e}: maps(e)
    case Tags.Formula{f}: Name.Name{"",{==}}
    case Tags.Symbol{s}: Name.Name{"",{==}}
    case Tags.TextValue{t}: Name.Name{"",{==}}

def identifier(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, annotations: V -> Metadata.Annotation<Id>,
    x: Tags.Object<V,E,F,S>) -> Metadata.Annotation<Id>:
  match x:
    case Tags.Vertex{v}: annotations(v)
    case Tags.Arrow{e}: Metadata.NoPredefined{}
    case Tags.Formula{f}: Metadata.NoPredefined{}
    case Tags.Symbol{s}: Metadata.NoPredefined{}
    case Tags.TextValue{t}: Metadata.NoPredefined{}

# [impl->req~formalcd-metamodel-realization~1]
def code(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, metadata: Metadata.Code<V,E,Id>) -> Context.Code<Tags.Object<V,E,F,S>,Id>:
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      Context.Code{Fn.Code{Tags.text(V,E,F,S)},Fn.Code{name(V,E,F,S,cn,mn)},Fn.Code{identifier(V,E,F,S,Id,p)}}

def name_live(-V: Data, -E: Data, -F: Data, -S: Data, -classes: V -> Name.Name, -maps: E -> Name.Name,
    cn: Fn.Realizes(V,Name.Name,Fn.Code{classes}), mn: Fn.Realizes(E,Name.Name,Fn.Code{maps}), +x: Tags.Object<V,E,F,S>) ->
    Fn.RealizationAt(Tags.Object<V,E,F,S>,Name.Name,Fn.Code{name(V,E,F,S,classes,maps)},x):
  match x:
    case Tags.Vertex{v}: cn(v)
    case Tags.Arrow{e}: mn(e)
    case Tags.Formula{f}: (Name.Name{"",{==}},{==})
    case Tags.Symbol{s}: (Name.Name{"",{==}},{==})
    case Tags.TextValue{t}: (Name.Name{"",{==}},{==})

def identifier_live(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -annotations: V -> Metadata.Annotation<Id>,
    live: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{annotations}), +x: Tags.Object<V,E,F,S>) ->
    Fn.RealizationAt(Tags.Object<V,E,F,S>,Metadata.Annotation<Id>,Fn.Code{identifier(V,E,F,S,Id,annotations)},x):
  match x:
    case Tags.Vertex{v}: live(v)
    case Tags.Arrow{e}: (Metadata.NoPredefined{},{==})
    case Tags.Formula{f}: (Metadata.NoPredefined{},{==})
    case Tags.Symbol{s}: (Metadata.NoPredefined{},{==})
    case Tags.TextValue{t}: (Metadata.NoPredefined{},{==})

# [proof->req~formalcd-metamodel-realization~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>, live: Metadata.Live(V,E,Id,metadata)) ->
    Context.Valid<Tags.Object<V,E,F,S>,Id,code(V,E,F,S,Id,metadata)>:
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},Fn.Code{p},mode}:
      match live:
        case ((classes,maps),(annotations,modes)):
          Context.Valid{n => (Tags.text(V,E,F,S,n),{==}),x => name_live(V,E,F,S,cn,mn,classes,maps,x),
            x => identifier_live(V,E,F,S,Id,p,annotations,x),
            a => b => same => Equal.cong(Name.Name,Tags.Object<V,E,F,S>,Tags.text(V,E,F,S),a,b,Names.same_to_equal(a,b,same)),
            a => b => same => Equal.cong(Name.Name,String,Name.text,a,b,Tags.text_reflect(V,E,F,S,a,b,same))}
