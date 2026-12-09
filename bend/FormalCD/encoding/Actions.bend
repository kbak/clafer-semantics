import Base
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../reification/Membership.bend as Membership
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex

# These actions only change the carrier view of the same tagged object.
def class_in(-V: Data, -E: Data, x: Vertex.Box<V>) -> Vertex.Box<Basic.Classifier<V,E>>:
  Vertex.Box{Basic.Class{Vertex.unbox(V,x)}}

def map_in(-V: Data, -E: Data, x: Vertex.Box<E>) -> Vertex.Box<Basic.Classifier<V,E>>:
  Vertex.Box{Basic.Map{Vertex.unbox(E,x)}}

def subset_in(-A: Data, +predicate: Fn.Code<A,Bool>, x: Vertex.Box<Subset.Carrier(A,predicate)>) -> Vertex.Box<A>:
  Vertex.Box{Subset.underlying(A,predicate,Vertex.unbox(Subset.Carrier(A,predicate),x))}

# [proof->req~formalcd-metamodel-realization~1]
def class_identity(-V: Data, -E: Data, -F: Data, -S: Data, +x: Vertex.Box<V>) ->
    Vertex.Equal(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.classifiers(V,E,F,S),x,class_in(V,E,x)):
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def map_identity(-V: Data, -E: Data, -F: Data, -S: Data, +x: Vertex.Box<E>) ->
    Vertex.Equal(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),x,map_in(V,E,x)):
  {==}

# Kind membership implies predefined membership before any model is considered.
def predefined_of_kind(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -test: Metadata.PredefinedKind -> Bool,
    +a: Metadata.Annotation<Id>, proof: {Classification.kind_at(Id,kinds,test,a) == True{} : Bool}) ->
    {Classification.annotated(Id,a) == True{} : Bool}:
  match a:
    case Metadata.NoPredefined{}: Logic.absurd({False{} == True{} : Bool},Logic.false_true(proof))
    case Metadata.Predefined{i}: {==}

def refine_kind(-V: Data, -Id: Data, annotations: V -> Metadata.Annotation<Id>, -kinds: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool,
    x: Subset.Member<V,v => Classification.kind_at(Id,kinds,test,annotations(v))>) ->
    Subset.Member<V,v => Classification.annotated(Id,annotations(v))>:
  match x:
    case Subset.Member{v,proof}: Subset.Member{v,predefined_of_kind(Id,kinds,test,annotations(v),proof)}

def singles_in(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>) ->
    Fn.Code<Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>>:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Fn.Code{x => Vertex.Box{refine_kind(V,Id,p,k,Classification.singleton,Vertex.unbox(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.singleton,p(v))>,x))}}

def domains_in(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>) ->
    Fn.Code<Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>>:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Fn.Code{x => Vertex.Box{refine_kind(V,Id,p,k,Classification.primitive,Vertex.unbox(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.primitive,p(v))>,x))}}

# Refining a kind classification never changes the represented source vertex.
# [proof->req~formalcd-metamodel-realization~1]
def refine_value(-V: Data, -Id: Data, -annotations: V -> Metadata.Annotation<Id>, -kinds: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool,
    +x: Subset.Member<V,v => Classification.kind_at(Id,kinds,test,annotations(v))>) ->
    {Subset.value(V,v => Classification.annotated(Id,annotations(v)),refine_kind(V,Id,annotations,kinds,test,x)) ==
     Subset.value(V,v => Classification.kind_at(Id,kinds,test,annotations(v)),x) : V}:
  match x:
    case Subset.Member{v,proof}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def subset_identity(-A: Data, -U: Data, +predicate: Fn.Code<A,Bool>, +embedding: Fn.Code<A,U>,
    +x: Vertex.Box<Subset.Carrier(A,predicate)>) ->
    Vertex.Equal(U,Basic.subset(A,U,predicate,embedding),Vertex.Code{A,embedding},x,subset_in(A,predicate,x)):
  match embedding:
    case Fn.Code{e}: {==}

def predefined_compute(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -test: Metadata.PredefinedKind -> Bool,
    +a: Metadata.Annotation<Id>, +proof: {Classification.kind_at(Id,kinds,test,a) == True{} : Bool}) ->
    &certificate: {Classification.annotated(Id,a) == True{} : Bool} ->
      {certificate == predefined_of_kind(Id,kinds,test,a,proof) : {Classification.annotated(Id,a) == True{} : Bool}}:
  +certificate: {Classification.annotated(Id,a) == True{} : Bool} = predefined_of_kind(Id,kinds,test,a,proof)
  (certificate,{==})

def predefined_computation(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -test: Metadata.PredefinedKind -> Bool,
    +a: Metadata.Annotation<Id>, -b: Metadata.Annotation<Id>, same: {a == b : Metadata.Annotation<Id>}) ->
    @+proof: {Classification.kind_at(Id,kinds,test,b) == True{} : Bool} ->
      (&certificate: {Classification.annotated(Id,b) == True{} : Bool} ->
        {certificate == predefined_of_kind(Id,kinds,test,b,proof) : {Classification.annotated(Id,b) == True{} : Bool}}):
  %same : @+proof: {Classification.kind_at(Id,kinds,test,_) == True{} : Bool} ->
      (&certificate: {Classification.annotated(Id,_) == True{} : Bool} ->
        {certificate == predefined_of_kind(Id,kinds,test,_,proof) : {Classification.annotated(Id,_) == True{} : Bool}})
  proof => predefined_compute(Id,kinds,test,a,proof)

def refine_certificate(-V: Data, -Id: Data, -annotations: V -> Metadata.Annotation<Id>, -kinds: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +v: V, -proof: {Classification.kind_at(Id,kinds,test,annotations(v)) == True{} : Bool},
    result: &certificate: {Classification.annotated(Id,annotations(v)) == True{} : Bool} ->
      {certificate == predefined_of_kind(Id,kinds,test,annotations(v),proof) : {Classification.annotated(Id,annotations(v)) == True{} : Bool}}) ->
    &y: Subset.Member<V,v => Classification.annotated(Id,annotations(v))> ->
      {y == refine_kind(V,Id,annotations,kinds,test,Subset.Member{v,proof}) : Subset.Member<V,v => Classification.annotated(Id,annotations(v))>}:
  match result:
    case (certificate,same):
      (Subset.Member{v,certificate},Equal.cong({Classification.annotated(Id,annotations(v)) == True{} : Bool},
        Subset.Member<V,v => Classification.annotated(Id,annotations(v))>,p => Subset.Member{v,p},certificate,predefined_of_kind(Id,kinds,test,annotations(v),proof),same))

def refine_observation(-V: Data, -Id: Data, -annotations: V -> Metadata.Annotation<Id>, -kinds: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +v: V, +proof: {Classification.kind_at(Id,kinds,test,annotations(v)) == True{} : Bool},
    observed: Fn.RealizationAt(V,Metadata.Annotation<Id>,Fn.Code{annotations},v)) ->
    &y: Subset.Member<V,v => Classification.annotated(Id,annotations(v))> ->
      {y == refine_kind(V,Id,annotations,kinds,test,Subset.Member{v,proof}) : Subset.Member<V,v => Classification.annotated(Id,annotations(v))>}:
  match observed:
    case (a,same): refine_certificate(V,Id,annotations,kinds,test,v,proof,predefined_computation(Id,kinds,test,a,annotations(v),same)(proof))

# [proof->req~formalcd-metamodel-realization~1]
def refine_live(-V: Data, -Id: Data, -annotations: V -> Metadata.Annotation<Id>, -kinds: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, live: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{annotations}),
    +x: Subset.Member<V,v => Classification.kind_at(Id,kinds,test,annotations(v))>) ->
    &y: Subset.Member<V,v => Classification.annotated(Id,annotations(v))> ->
      {y == refine_kind(V,Id,annotations,kinds,test,x) : Subset.Member<V,v => Classification.annotated(Id,annotations(v))>}:
  match x:
    case Subset.Member{v,proof}: refine_observation(V,Id,annotations,kinds,test,v,proof,live(v))
