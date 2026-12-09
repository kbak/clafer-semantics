import Base
import ./Classification.bend as Classification
import ./Subset.bend as Subset
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Live source metadata yields original identifiers, not copies of display names.
def annotation_index(-Id: Data, +a: Metadata.Annotation<Id>, admitted: {Classification.annotated(Id,a) == True{} : Bool}) ->
    &i: Id -> {a == Metadata.Predefined{i} : Metadata.Annotation<Id>}:
  match a:
    case Metadata.NoPredefined{}:
      Logic.absurd(&i: Id -> {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Id>},Logic.false_true(admitted))
    case Metadata.Predefined{i}: (i,{==})

def predefined_finish(-Id: Data, -original: Metadata.Annotation<Id>, +observed: Metadata.Annotation<Id>,
    same: {observed == original : Metadata.Annotation<Id>}, admitted: {Classification.annotated(Id,original) == True{} : Bool}) ->
    &i: Id -> {original == Metadata.Predefined{i} : Metadata.Annotation<Id>}:
  match observed:
    case Metadata.NoPredefined{}:
      Logic.absurd(&i: Id -> {original == Metadata.Predefined{i} : Metadata.Annotation<Id>},Logic.false_true(Equal.trans(Bool,False{},Classification.annotated(Id,original),True{},Equal.cong(Metadata.Annotation<Id>,Bool,Classification.annotated(Id),Metadata.NoPredefined{},original,same),admitted)))
    case Metadata.Predefined{i}: (i,Equal.sym(Metadata.Annotation<Id>,Metadata.Predefined{i},original,same))

def predefined_at(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>, +v: V,
    admitted: Fn.At(V,Bool,Classification.predefined(V,E,Id,metadata),v,True{}),
    observation: Fn.RealizationAt(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata),v)) ->
    &i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,v,i):
  match metadata:
    case Metadata.Code{names,maps,Fn.Code{p},mode}:
      match observation:
        case (a,same):
          predefined_finish(Id,p(v),a,same,
            Equal.sym(Bool,True{},Classification.annotated(Id,p(v)),admitted))

# [proof->req~formalcd-metamodel-realization~1]
def predefined_member(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>, +v: V, +i: Id,
    member: Metadata.PredefinedAt(V,E,Id,metadata,v,i)) -> Subset.Carrier(V,Classification.predefined(V,E,Id,metadata)):
  match metadata:
    case Metadata.Code{names,maps,Fn.Code{p},mode}:
      Subset.make(V,Classification.predefined(V,E,Id,metadata),v,
        Equal.sym(Bool,Classification.annotated(Id,p(v)),True{},Equal.cong(Metadata.Annotation<Id>,Bool,Classification.annotated(Id),p(v),Metadata.Predefined{i},member)))

# [proof->req~formalcd-metamodel-realization~1]
def predefined_index(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>,
    live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))) ->
    &i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),i):
  predefined_at(V,E,Id,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),
    Subset.admitted(V,Classification.predefined(V,E,Id,metadata),x),live(Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x)))

# The two registry kinds give exactly the SING/Dom partition.
type Partition<-single: Bool, -domain: Bool> is Data:
  Single{+proof: {single == True{} : Bool}}
  Domain{+proof: {domain == True{} : Bool}}

def partition_kind(-kind: Metadata.PredefinedKind, +observed: Metadata.PredefinedKind, same: {observed == kind : Metadata.PredefinedKind}) ->
    Partition<Classification.singleton(kind),Classification.primitive(kind)>:
  match observed:
    case Metadata.Singleton{}:
      Single{Equal.sym(Bool,True{},Classification.singleton(kind),Equal.cong(Metadata.PredefinedKind,Bool,Classification.singleton,Metadata.Singleton{},kind,same))}
    case Metadata.Primitive{}:
      Domain{Equal.sym(Bool,True{},Classification.primitive(kind),Equal.cong(Metadata.PredefinedKind,Bool,Classification.primitive,Metadata.Primitive{},kind,same))}

def KindPartition(-Id: Data, kinds: Fn.Code<Id,Metadata.PredefinedKind>, -i: Id) -> Data:
  match kinds:
    case Fn.Code{k}: Partition<Classification.singleton(k(i)),Classification.primitive(k(i))>

def partition_observed(-Id: Data, +kinds: Fn.Code<Id,Metadata.PredefinedKind>, +i: Id,
    observed: Fn.RealizationAt(Id,Metadata.PredefinedKind,kinds,i)) ->
    KindPartition(Id,kinds,i):
  match kinds:
    case Fn.Code{k}:
      match observed:
        case (value,same): partition_kind(k(i),value,same)

# [proof->req~predicate-cover~1]
def predefined_partition(-Id: Data, +kinds: Fn.Code<Id,Metadata.PredefinedKind>,
    live: Fn.Realizes(Id,Metadata.PredefinedKind,kinds), +i: Id) ->
    KindPartition(Id,kinds,i):
  partition_observed(Id,kinds,i,live(i))

# [proof->req~predicate-disjointness~1]
def kinds_disjoint(+kind: Metadata.PredefinedKind,
    single: {Classification.singleton(kind) == True{} : Bool}, domain: {Classification.primitive(kind) == True{} : Bool}) -> Empty:
  match kind:
    case Metadata.Singleton{}: Logic.false_true(domain)
    case Metadata.Primitive{}: Logic.false_true(single)

# [proof->req~formalcd-metamodel-realization~1]
def inclusion_member(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>, +e: E,
    member: Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{})) -> Subset.Carrier(E,Classification.inclusions(V,E,Id,metadata)):
  match metadata:
    case Metadata.Code{names,maps,p,Fn.Code{mode}}:
      Subset.make(E,Classification.inclusions(V,E,Id,metadata),e,
        Equal.sym(Bool,Classification.inclusion(mode(e)),True{},Equal.cong(Metadata.Mode,Bool,Classification.inclusion,mode(e),Metadata.Inclusion{},member)))

def inclusion_observed(-original: Metadata.Mode, +observed: Metadata.Mode, same: {observed == original : Metadata.Mode},
    admitted: {Classification.inclusion(original) == True{} : Bool}) -> {original == Metadata.Inclusion{} : Metadata.Mode}:
  match observed:
    case Metadata.Inclusion{}: Equal.sym(Metadata.Mode,Metadata.Inclusion{},original,same)
    case Metadata.Ordinary{}:
      Logic.absurd({original == Metadata.Inclusion{} : Metadata.Mode},Logic.false_true(Equal.trans(Bool,False{},Classification.inclusion(original),True{},Equal.cong(Metadata.Mode,Bool,Classification.inclusion,Metadata.Ordinary{},original,same),admitted)))
    case Metadata.Bag{}:
      Logic.absurd({original == Metadata.Inclusion{} : Metadata.Mode},Logic.false_true(Equal.trans(Bool,False{},Classification.inclusion(original),True{},Equal.cong(Metadata.Mode,Bool,Classification.inclusion,Metadata.Bag{},original,same),admitted)))

def inclusion_at(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>, +e: E,
    member: Fn.At(E,Bool,Classification.inclusions(V,E,Id,metadata),e,True{}),
    observation: Fn.RealizationAt(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata),e)) -> Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{}):
  match metadata:
    case Metadata.Code{names,maps,p,Fn.Code{mode}}:
      match observation:
        case (value,same): inclusion_observed(mode(e),value,same,Equal.sym(Bool,True{},Classification.inclusion(mode(e)),member))

# [proof->req~formalcd-metamodel-realization~1]
def inclusion_exact(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>,
    live: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata)),
    +x: Subset.Carrier(E,Classification.inclusions(V,E,Id,metadata))) ->
    Metadata.ModeAt(V,E,Id,metadata,Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x),Metadata.Inclusion{}):
  inclusion_at(V,E,Id,metadata,Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x),Subset.admitted(E,Classification.inclusions(V,E,Id,metadata),x),live(Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x)))

def AnnotationPartition(-Id: Data, kinds: Fn.Code<Id,Metadata.PredefinedKind>, -a: Metadata.Annotation<Id>) -> Data:
  match kinds:
    case Fn.Code{k}:
      Partition<Classification.kind_at(Id,k,Classification.singleton,a),Classification.kind_at(Id,k,Classification.primitive,a)>

def annotation_partition(-Id: Data, +kinds: Fn.Code<Id,Metadata.PredefinedKind>,
    live: Fn.Realizes(Id,Metadata.PredefinedKind,kinds), +a: Metadata.Annotation<Id>,
    admitted: {Classification.annotated(Id,a) == True{} : Bool}) -> AnnotationPartition(Id,kinds,a):
  match kinds:
    case Fn.Code{k}:
      match a:
        case Metadata.NoPredefined{}:
          Logic.absurd(AnnotationPartition(Id,kinds,Metadata.NoPredefined{}),Logic.false_true(admitted))
        case Metadata.Predefined{i}: predefined_partition(Id,kinds,live,i)

def partition_transport(-Id: Data, +kinds: Fn.Code<Id,Metadata.PredefinedKind>, -a: Metadata.Annotation<Id>, -b: Metadata.Annotation<Id>,
    same: {a == b : Metadata.Annotation<Id>}, partition: AnnotationPartition(Id,kinds,a)) -> AnnotationPartition(Id,kinds,b):
  %same : AnnotationPartition(Id,kinds,_)
  partition

def partition_observation(-Id: Data, +kinds: Fn.Code<Id,Metadata.PredefinedKind>, -original: Metadata.Annotation<Id>,
    live: Fn.Realizes(Id,Metadata.PredefinedKind,kinds), +a: Metadata.Annotation<Id>, +same: {a == original : Metadata.Annotation<Id>},
    admitted: {Classification.annotated(Id,original) == True{} : Bool}) -> AnnotationPartition(Id,kinds,original):
  partition_transport(Id,kinds,a,original,same,annotation_partition(Id,kinds,live,a,
    Equal.trans(Bool,Classification.annotated(Id,a),Classification.annotated(Id,original),True{},
      Equal.cong(Metadata.Annotation<Id>,Bool,Classification.annotated(Id),a,original,same),admitted)))

def ClassPartition(-V: Data, -E: Data, -Id: Data, registry: Metadata.Registry<Id>, metadata: Metadata.Code<V,E,Id>, -v: V) -> Data:
  match registry metadata:
    case Metadata.Registry{names,kinds} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      AnnotationPartition(Id,kinds,p(v))

def class_partition_at(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +v: V,
    live: Metadata.RegistryLive(Id,registry), member: Fn.At(V,Bool,Classification.predefined(V,E,Id,metadata),v,True{}),
    observed: Fn.RealizationAt(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata),v)) -> ClassPartition(V,E,Id,registry,metadata,v):
  match registry metadata:
    case Metadata.Registry{names,kinds} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match live:
        case (live_names,live_kinds):
          match observed:
            case (a,same):
              partition_observation(Id,kinds,p(v),live_kinds,a,same,Equal.sym(Bool,True{},Classification.annotated(Id,p(v)),member))

# Every predefined class is in SING or Dom at the very same source vertex.
# [proof->req~predicate-cover~1]
def class_partition(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))) ->
    ClassPartition(V,E,Id,registry,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x)):
  class_partition_at(V,E,Id,registry,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),kinds,
    Subset.admitted(V,Classification.predefined(V,E,Id,metadata),x),annotations(Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x)))

# The partition produces actual subclass carriers without changing source identity.
def subclass_carriers(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +v: V,
    partition: ClassPartition(V,E,Id,registry,metadata,v)) ->
    Either<(&x: Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x) == v : V}),
           (&x: Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x) == v : V})>:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match partition:
        case Single{proof}: Inl{(Subset.Member{v,proof},{==})}
        case Domain{proof}: Inr{(Subset.Member{v,proof},{==})}

def disjoint_kind(-original: Metadata.PredefinedKind, +observed: Metadata.PredefinedKind, +same: {observed == original : Metadata.PredefinedKind},
    single: {Classification.singleton(original) == True{} : Bool}, domain: {Classification.primitive(original) == True{} : Bool}) -> Empty:
  kinds_disjoint(observed,
    Equal.trans(Bool,Classification.singleton(observed),Classification.singleton(original),True{},Equal.cong(Metadata.PredefinedKind,Bool,Classification.singleton,observed,original,same),single),
    Equal.trans(Bool,Classification.primitive(observed),Classification.primitive(original),True{},Equal.cong(Metadata.PredefinedKind,Bool,Classification.primitive,observed,original,same),domain))

def disjoint_kind_at(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, -i: Id,
    single: {Classification.singleton(kinds(i)) == True{} : Bool}, domain: {Classification.primitive(kinds(i)) == True{} : Bool},
    observed: Fn.RealizationAt(Id,Metadata.PredefinedKind,Fn.Code{kinds},i)) -> Empty:
  match observed:
    case (value,same): disjoint_kind(kinds(i),value,same,single,domain)

def annotation_disjoint(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, live: Fn.Realizes(Id,Metadata.PredefinedKind,Fn.Code{kinds}),
    +a: Metadata.Annotation<Id>,
    single: {Classification.kind_at(Id,kinds,Classification.singleton,a) == True{} : Bool},
    domain: {Classification.kind_at(Id,kinds,Classification.primitive,a) == True{} : Bool}) -> Empty:
  match a:
    case Metadata.NoPredefined{}: Logic.false_true(single)
    case Metadata.Predefined{i}: disjoint_kind_at(Id,kinds,i,single,domain,live(i))

def disjoint_annotation(-Id: Data, -kinds: Id -> Metadata.PredefinedKind, live: Fn.Realizes(Id,Metadata.PredefinedKind,Fn.Code{kinds}),
    -original: Metadata.Annotation<Id>, +observed: Metadata.Annotation<Id>, +same: {observed == original : Metadata.Annotation<Id>},
    single: {Classification.kind_at(Id,kinds,Classification.singleton,original) == True{} : Bool},
    domain: {Classification.kind_at(Id,kinds,Classification.primitive,original) == True{} : Bool}) -> Empty:
  annotation_disjoint(Id,kinds,live,observed,
    Equal.trans(Bool,Classification.kind_at(Id,kinds,Classification.singleton,observed),Classification.kind_at(Id,kinds,Classification.singleton,original),True{},
      Equal.cong(Metadata.Annotation<Id>,Bool,Classification.kind_at(Id,kinds,Classification.singleton),observed,original,same),single),
    Equal.trans(Bool,Classification.kind_at(Id,kinds,Classification.primitive,observed),Classification.kind_at(Id,kinds,Classification.primitive,original),True{},
      Equal.cong(Metadata.Annotation<Id>,Bool,Classification.kind_at(Id,kinds,Classification.primitive),observed,original,same),domain))

def class_disjoint_at(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, -v: V,
    live: Metadata.RegistryLive(Id,registry),
    single: Fn.At(V,Bool,Classification.singles(V,E,Id,registry,metadata),v,True{}),
    domain: Fn.At(V,Bool,Classification.domains(V,E,Id,registry,metadata),v,True{}),
    observed: Fn.RealizationAt(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata),v)) -> Empty:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match live:
        case (live_names,live_kinds):
          match observed:
            case (a,same): disjoint_annotation(Id,k,live_kinds,p(v),a,same,
              Equal.sym(Bool,True{},Classification.kind_at(Id,k,Classification.singleton,p(v)),single),
              Equal.sym(Bool,True{},Classification.kind_at(Id,k,Classification.primitive,p(v)),domain))

# [proof->req~predicate-disjointness~1]
def class_disjoint(-V: Data, -E: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +v: V,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    single: Fn.At(V,Bool,Classification.singles(V,E,Id,registry,metadata),v,True{}),
    domain: Fn.At(V,Bool,Classification.domains(V,E,Id,registry,metadata),v,True{})) -> Empty:
  class_disjoint_at(V,E,Id,registry,metadata,v,kinds,single,domain,annotations(v))
