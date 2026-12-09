import Base
import ./Actions.bend as Actions
import ./Functions.bend as Functions
import ./Predefined.bend as Predefined
import ../reification/Basic.bend as Basic
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image

# [proof->req~formalcd-metamodel-realization~1]
def class_in(-V: Data, -E: Data) -> Fn.Realizes(Vertex.Box<V>,Vertex.Box<Basic.Classifier<V,E>>,Fn.Code{Actions.class_in(V,E)}):
  x => (Actions.class_in(V,E,x),{==})

# [proof->req~formalcd-metamodel-realization~1]
def map_in(-V: Data, -E: Data) -> Fn.Realizes(Vertex.Box<E>,Vertex.Box<Basic.Classifier<V,E>>,Fn.Code{Actions.map_in(V,E)}):
  x => (Actions.map_in(V,E,x),{==})

# [proof->req~formalcd-metamodel-realization~1]
def subset_in(-A: Data, +predicate: Fn.Code<A,Bool>) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(A,predicate)>,Vertex.Box<A>,Fn.Code{Actions.subset_in(A,predicate)}):
  x => (Actions.subset_in(A,predicate,x),{==})

# [proof->req~formalcd-metamodel-realization~1]
def singles_in(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    live: Metadata.Live(V,E,Id,metadata)) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,
      Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match live:
        case ((classes,maps),(annotations,modes)):
          Functions.boxed_live(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.singleton,p(v))>,
            Subset.Member<V,v => Classification.annotated(Id,p(v))>,Fn.Code{Actions.refine_kind(V,Id,p,k,Classification.singleton)},
            x => Actions.refine_live(V,Id,p,k,Classification.singleton,annotations,x))

# [proof->req~formalcd-metamodel-realization~1]
def domains_in(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    live: Metadata.Live(V,E,Id,metadata)) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,
      Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.domains_in(V,E,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match live:
        case ((classes,maps),(annotations,modes)):
          Functions.boxed_live(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.primitive,p(v))>,
            Subset.Member<V,v => Classification.annotated(Id,p(v))>,Fn.Code{Actions.refine_kind(V,Id,p,k,Classification.primitive)},
            x => Actions.refine_live(V,Id,p,k,Classification.primitive,annotations,x))

# [proof->req~formalcd-metamodel-realization~1]
def predefined_name(-V: Data, -E: Data, -Id: Data, -H: Data, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>,
    live: Metadata.Live(V,E,Id,metadata), labels: Fn.Realizes(Id,H,Image.label(Id,Name.Name,H,image))) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Vertex.Box<H>,Predefined.action(V,E,Id,H,metadata,image)):
  match metadata image:
    case Metadata.Code{cn,mn,Fn.Code{p},mode} Image.Code{Fn.Code{label},referent,representative}:
      match live:
        case ((classes,maps),(annotations,modes)):
          Functions.boxed_live(Subset.Member<V,v => Classification.annotated(Id,p(v))>,H,Fn.Code{Predefined.name(V,Id,H,p,label)},
            x => Predefined.names_live(V,Id,H,p,label,annotations,labels,x))

def source(-V: Data, -E: Data, +shape: Graph.Shape<V,E>, valid: Graph.ShapeValid(V,E,shape)) -> Fn.Realizes(E,V,Functions.source(V,E,shape)):
  match shape:
    case Graph.Shape{s,t}:
      match valid:
        case (source,target): source

def target(-V: Data, -E: Data, +shape: Graph.Shape<V,E>, valid: Graph.ShapeValid(V,E,shape)) -> Fn.Realizes(E,V,Functions.target(V,E,shape)):
  match shape:
    case Graph.Shape{s,t}:
      match valid:
        case (source,target): target
