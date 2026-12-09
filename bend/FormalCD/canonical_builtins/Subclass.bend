import Base
import ./PairIn.bend as Pair
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../reification/Membership.bend as Membership
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

# Refinement changes only a membership proof, never the underlying source vertex.
def refine_same_observed(-V: Data, -Id: Data, -p: V -> Metadata.Annotation<Id>, -k: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +x: Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>,
    +y: Subset.Member<V,v => Classification.annotated(Id,p(v))>,
    same: {Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x) == Subset.value(V,v => Classification.annotated(Id,p(v)),y) : V},
    +z: Subset.Member<V,v => Classification.annotated(Id,p(v))>, +observed: {z == Actions.refine_kind(V,Id,p,k,test,x) : Subset.Member<V,v => Classification.annotated(Id,p(v))>}) ->
    {Vertex.Box{Actions.refine_kind(V,Id,p,k,test,x)} == Vertex.Box{y} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}:
  Equal.cong(Subset.Member<V,v => Classification.annotated(Id,p(v))>,Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>,x => Vertex.Box{x},Actions.refine_kind(V,Id,p,k,test,x),y,
    Equal.trans(Subset.Member<V,v => Classification.annotated(Id,p(v))>,Actions.refine_kind(V,Id,p,k,test,x),z,y,
      Equal.sym(Subset.Member<V,v => Classification.annotated(Id,p(v))>,z,Actions.refine_kind(V,Id,p,k,test,x),observed),
      Subset.injective(V,v => Classification.annotated(Id,p(v)),z,y,
        Equal.trans(V,Subset.value(V,v => Classification.annotated(Id,p(v)),z),Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,test,x)),Subset.value(V,v => Classification.annotated(Id,p(v)),y),
          Equal.cong(Subset.Member<V,v => Classification.annotated(Id,p(v))>,V,Subset.value(V,v => Classification.annotated(Id,p(v))),z,Actions.refine_kind(V,Id,p,k,test,x),observed),
          Equal.trans(V,Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,test,x)),Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x),Subset.value(V,v => Classification.annotated(Id,p(v)),y),Actions.refine_value(V,Id,p,k,test,x),same)))))

def refine_same_result(-V: Data, -Id: Data, -p: V -> Metadata.Annotation<Id>, -k: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +x: Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>,
    +y: Subset.Member<V,v => Classification.annotated(Id,p(v))>,
    same: {Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x) == Subset.value(V,v => Classification.annotated(Id,p(v)),y) : V},
    result: &z: Subset.Member<V,v => Classification.annotated(Id,p(v))> -> {z == Actions.refine_kind(V,Id,p,k,test,x) : Subset.Member<V,v => Classification.annotated(Id,p(v))>}) ->
    {Vertex.Box{Actions.refine_kind(V,Id,p,k,test,x)} == Vertex.Box{y} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}:
  match result:
    case (z,observed): refine_same_observed(V,Id,p,k,test,x,y,same,z,observed)

def refine_same(-V: Data, -Id: Data, -p: V -> Metadata.Annotation<Id>, -k: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +x: Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>,
    +y: Subset.Member<V,v => Classification.annotated(Id,p(v))>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{p}),
    same: {Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x) == Subset.value(V,v => Classification.annotated(Id,p(v)),y) : V}) ->
    {Vertex.Box{Actions.refine_kind(V,Id,p,k,test,x)} == Vertex.Box{y} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}:
  refine_same_result(V,Id,p,k,test,x,y,same,Actions.refine_live(V,Id,p,k,test,annotations,x))

def refine_preimage(-V: Data, -Id: Data, -p: V -> Metadata.Annotation<Id>, -k: Id -> Metadata.PredefinedKind,
    -test: Metadata.PredefinedKind -> Bool, +x: Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>,
    +y: Subset.Member<V,v => Classification.annotated(Id,p(v))>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{p}),
    same: {Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x) == Subset.value(V,v => Classification.annotated(Id,p(v)),y) : V}) ->
    (&z: Vertex.Box<Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>> ->
      {Vertex.Box{Actions.refine_kind(V,Id,p,k,test,Vertex.unbox(Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>,z))} == Vertex.Box{y} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}):
  (Vertex.Box{x},refine_same(V,Id,p,k,test,x,y,annotations,same))

def preimages_result(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata)),
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    found: Either<(&y: Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),y) == Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x) : V}),
      (&y: Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),y) == Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x) : V})>) ->
    Pair.PreimagesCodes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),Vertex.Box{x}):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match found:
        case Inl{selected}:
          match selected:
            case (y,same): Inl{refine_preimage(V,Id,p,k,Classification.singleton,y,x,annotations,same)}
        case Inr{selected}:
          match selected:
            case (y,same): Inr{refine_preimage(V,Id,p,k,Classification.primitive,y,x,annotations,same)}

# [proof->req~predicate-cover~1]
def preimages(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    +x: Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>) ->
    Pair.PreimagesCodes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),x):
  match x:
    case Vertex.Box{x}:
      preimages_result(V,E,Id,registry,metadata,x,refinement,Membership.subclass_carriers(V,E,Id,registry,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),Membership.class_partition(V,E,Id,registry,metadata,kinds,annotations,x)))

def at_transport(-V: Data, +predicate: Fn.Code<V,Bool>, -a: V, -b: V, same: {a == b : V}, proof: Fn.At(V,Bool,predicate,b,True{})) -> Fn.At(V,Bool,predicate,a,True{}):
  match predicate:
    case Fn.Code{p}:
      Equal.trans(Bool,True{},p(b),p(a),proof,Equal.sym(Bool,p(a),p(b),Equal.cong(V,Bool,p,a,b,same)))

def refine_projection(-V: Data, -Id: Data, -p: V -> Metadata.Annotation<Id>, -k: Id -> Metadata.PredefinedKind,
    +x: Subset.Member<V,v => Classification.kind_at(Id,k,Classification.singleton,p(v))>,
    +y: Subset.Member<V,v => Classification.kind_at(Id,k,Classification.primitive,p(v))>,
    same: {Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.singleton,x)} == Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.primitive,y)} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}) ->
    {Subset.value(V,v => Classification.kind_at(Id,k,Classification.singleton,p(v)),x) == Subset.value(V,v => Classification.kind_at(Id,k,Classification.primitive,p(v)),y) : V}:
  Equal.trans(V,Subset.value(V,v => Classification.kind_at(Id,k,Classification.singleton,p(v)),x),Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,Classification.singleton,x)),Subset.value(V,v => Classification.kind_at(Id,k,Classification.primitive,p(v)),y),
    Equal.sym(V,Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,Classification.singleton,x)),Subset.value(V,v => Classification.kind_at(Id,k,Classification.singleton,p(v)),x),Actions.refine_value(V,Id,p,k,Classification.singleton,x)),
    Equal.trans(V,Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,Classification.singleton,x)),Subset.value(V,v => Classification.annotated(Id,p(v)),Actions.refine_kind(V,Id,p,k,Classification.primitive,y)),Subset.value(V,v => Classification.kind_at(Id,k,Classification.primitive,p(v)),y),
      Equal.cong(Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>,V,z => Subset.value(V,v => Classification.annotated(Id,p(v)),Vertex.unbox(Subset.Member<V,v => Classification.annotated(Id,p(v))>,z)),Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.singleton,x)},Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.primitive,y)},same),Actions.refine_value(V,Id,p,k,Classification.primitive,y)))

def Apart(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    -x: Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,
    -y: Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>) -> Type:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      {Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.singleton,Vertex.unbox(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.singleton,p(v))>,x))} ==
       Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.primitive,Vertex.unbox(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.primitive,p(v))>,y))} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>}

# Target coincidence is enough for rejection; source objects need not be equal.
# [proof->req~predicate-disjointness~1]
def apart(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    +x: Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,
    +y: Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>, same: Apart(V,E,Id,registry,metadata,x,y)) -> Empty:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Membership.class_disjoint(V,E,Id,registry,metadata,
        Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x)),kinds,annotations,
        Subset.admitted(V,Classification.singles(V,E,Id,registry,metadata),Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x)),
        at_transport(V,Classification.domains(V,E,Id,registry,metadata),
          Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x)),
          Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),Vertex.unbox(Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)),y)),
          refine_projection(V,Id,p,k,Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x),Vertex.unbox(Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)),y),same),
          Subset.admitted(V,Classification.domains(V,E,Id,registry,metadata),Vertex.unbox(Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)),y))))

def singles_live(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Functions.boxed_live(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.singleton,p(v))>,Subset.Member<V,v => Classification.annotated(Id,p(v))>,Fn.Code{Actions.refine_kind(V,Id,p,k,Classification.singleton)},x => Actions.refine_live(V,Id,p,k,Classification.singleton,annotations,x))

def domains_live(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) ->
    Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.domains_in(V,E,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Functions.boxed_live(Subset.Member<V,v => Classification.kind_at(Id,k,Classification.primitive,p(v))>,Subset.Member<V,v => Classification.annotated(Id,p(v))>,Fn.Code{Actions.refine_kind(V,Id,p,k,Classification.primitive)},x => Actions.refine_live(V,Id,p,k,Classification.primitive,annotations,x))
