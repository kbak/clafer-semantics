import Base
import ./PairIn.bend as Pair
import ./Subclass.bend as Subclass
import ../encoding/Actions.bend as Actions
import ../encoding/Spans.bend as Spans
import ../encoding/Live.bend as Live
import ../encoding/Construct.bend as Construct
import ../reification/Basic.bend as Basic
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../reification/Membership.bend as Membership
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../metamodel/Bindings.bend as Bindings
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM Section 6.1.3 / Figure 21c, with common-target disjointness.
# These are the actual ClassIn and MapIn function spans, including original keys.
# [impl->req~formalcd-metamodel-realization~1]
def classifiers_packet(-V: Data, -E: Data, -F: Data, -S: Data) -> Packet.FanIn<Tags.Object<V,E,F,S>,2n>:
  Pair.packet(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E))

def classifier_left(-V: Data, -E: Data, -F: Data, -S: Data, +x: Basic.Classifier<V,E>, +v: V,
    same: {Basic.classifier(V,E,F,S,x) == Tags.Vertex{v} : Tags.Object<V,E,F,S>}) ->
    (&y: Vertex.Box<V> -> {Actions.class_in(V,E,y) == Vertex.Box{x} : Vertex.Box<Basic.Classifier<V,E>>}):
  (Vertex.Box{v},Equal.cong(Basic.Classifier<V,E>,Vertex.Box<Basic.Classifier<V,E>>,x => Vertex.Box{x},Basic.Class{v},x,
    Equal.sym(Basic.Classifier<V,E>,x,Basic.Class{v},Basic.classifier_injective(V,E,F,S,x,Basic.Class{v},same))))

def classifier_right(-V: Data, -E: Data, -F: Data, -S: Data, +x: Basic.Classifier<V,E>, +e: E,
    same: {Basic.classifier(V,E,F,S,x) == Tags.Arrow{e} : Tags.Object<V,E,F,S>}) ->
    (&y: Vertex.Box<E> -> {Actions.map_in(V,E,y) == Vertex.Box{x} : Vertex.Box<Basic.Classifier<V,E>>}):
  (Vertex.Box{e},Equal.cong(Basic.Classifier<V,E>,Vertex.Box<Basic.Classifier<V,E>>,x => Vertex.Box{x},Basic.Map{e},x,
    Equal.sym(Basic.Classifier<V,E>,x,Basic.Map{e},Basic.classifier_injective(V,E,F,S,x,Basic.Map{e},same))))

def classifiers_preimages_result(-V: Data, -E: Data, -F: Data, -S: Data, +x: Basic.Classifier<V,E>,
    found: Either<(&v: V -> {Basic.classifier(V,E,F,S,x) == Tags.Vertex{v} : Tags.Object<V,E,F,S>}),
                  (&e: E -> {Basic.classifier(V,E,F,S,x) == Tags.Arrow{e} : Tags.Object<V,E,F,S>})>) ->
    Pair.Preimages(Vertex.Box<V>,Vertex.Box<E>,Vertex.Box<Basic.Classifier<V,E>>,Actions.class_in(V,E),Actions.map_in(V,E),Vertex.Box{x}):
  match found:
    case Inl{selected}:
      match selected:
        case (v,same): Inl{classifier_left(V,E,F,S,x,v,same)}
    case Inr{selected}:
      match selected:
        case (e,same): Inr{classifier_right(V,E,F,S,x,e,same)}

def classifiers_preimages(-V: Data, -E: Data, -F: Data, -S: Data, +c: Vertex.Box<Basic.Classifier<V,E>>) ->
    Pair.Preimages(Vertex.Box<V>,Vertex.Box<E>,Vertex.Box<Basic.Classifier<V,E>>,Actions.class_in(V,E),Actions.map_in(V,E),c):
  match c:
    case Vertex.Box{x}: classifiers_preimages_result(V,E,F,S,x,Basic.classifiers_cover(V,E,F,S,x))

# [proof->req~predicate-cover~1]
def classifiers_cover(-V: Data, -E: Data, -F: Data, -S: Data) -> Dispatch.cover(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S)):
  Pair.cover(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),classifiers_preimages(V,E,F,S))

def classifiers_apart(-V: Data, -E: Data, -F: Data, -S: Data, +v: Vertex.Box<V>, +e: Vertex.Box<E>,
    same: {Actions.class_in(V,E,v) == Actions.map_in(V,E,e) : Vertex.Box<Basic.Classifier<V,E>>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Vertex.Box<Basic.Classifier<V,E>>,Bool,
    x => Tags.is_vertex(V,E,F,S,Basic.classifier(V,E,F,S,Vertex.unbox(Basic.Classifier<V,E>,x))),
    Actions.class_in(V,E,v),Actions.map_in(V,E,e),same)))

# [proof->req~predicate-disjointness~1]
def classifiers_disjoint(-V: Data, -E: Data, -F: Data, -S: Data) -> Dispatch.disjoint(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S)):
  Pair.disjoint(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),classifiers_apart(V,E,F,S))

def classifiers_vertices(-V: Data, -E: Data, -F: Data, -S: Data, +v: Arity.Fan<Index.At(2n)>) ->
    Vertex.Valid(Tags.Object<V,E,F,S>,Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),Basic.classifiers(V,E,F,S),Pair.member(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S)),v)):
  match v:
    case Arity.Center{}: Basic.classifiers_valid(V,E,F,S)
    case Arity.Member{i}:
      match i:
        case Index.ZeroIndex{}: Basic.classes_valid(V,E,F,S)
        case Index.NextIndex{j}: Basic.maps_valid(V,E,F,S)

def classifiers_arrows(-V: Data, -E: Data, -F: Data, -S: Data, +i: Index.At(2n)) ->
    Arrow.Valid(Tags.Object<V,E,F,S>,Pair.arrow(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),i)):
  match i:
    case Index.ZeroIndex{}:
      Spans.function_valid(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.classifiers(V,E,F,S),Fn.Code{Actions.class_in(V,E)},Basic.classes_valid(V,E,F,S),Basic.classifiers_valid(V,E,F,S),Live.class_in(V,E))
    case Index.NextIndex{j}:
      Spans.function_valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Fn.Code{Actions.map_in(V,E)},Basic.maps_valid(V,E,F,S),Basic.classifiers_valid(V,E,F,S),Live.map_in(V,E))

# [proof->req~predicate-interpretation~1]
def classifiers_admitted(-V: Data, -E: Data, -F: Data, -S: Data) ->
    Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S))):
  Pair.admitted(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),classifiers_vertices(V,E,F,S),classifiers_arrows(V,E,F,S))

def predef(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Basic.subset(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)})

def single(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Basic.subset(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)})

def domain(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>) -> Vertex.Code<Tags.Object<V,E,F,S>>:
  Basic.subset(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)})

# [impl->req~formalcd-metamodel-realization~1]
def predefined_packet(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>) -> Packet.FanIn<Tags.Object<V,E,F,S>,2n>:
  Pair.packet_codes(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata))

# Independent live observations certify the same fixed annotation function.
# One classifies the source; one evaluates its chosen inclusion refinement.
# [proof->req~predicate-cover~1]
def predefined_cover(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Dispatch.cover(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Pair.cover(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),
        x => Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.singleton,Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x))},
        x => Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.primitive,Vertex.unbox(Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)),x))},
        x => Subclass.preimages(V,E,Id,registry,metadata,kinds,annotations,refinement,x))

# [proof->req~predicate-disjointness~1]
def predefined_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Dispatch.disjoint(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      Pair.disjoint(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),
        x => Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.singleton,Vertex.unbox(Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)),x))},
        x => Vertex.Box{Actions.refine_kind(V,Id,p,k,Classification.primitive,Vertex.unbox(Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)),x))},
        x => y => same => Subclass.apart(V,E,Id,registry,metadata,kinds,annotations,x,y,same))

def predefined_vertices(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +v: Arity.Fan<Index.At(2n)>) ->
    Vertex.Valid(Tags.Object<V,E,F,S>,Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),predef(V,E,F,S,Id,metadata),Pair.member(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata)),v)):
  match v:
    case Arity.Center{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
    case Arity.Member{i}:
      match i:
        case Index.ZeroIndex{}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))
        case Index.NextIndex{j}: Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S))

def predefined_arrows(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), +i: Index.At(2n)) ->
    Arrow.Valid(Tags.Object<V,E,F,S>,Pair.arrow_codes(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),i)):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match i:
        case Index.ZeroIndex{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),
            Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.singles(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S)),
            Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S)),Subclass.singles_live(V,E,Id,registry,metadata,annotations))
        case Index.NextIndex{j}:
          Spans.function_valid(Tags.Object<V,E,F,S>,domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.domains_in(V,E,Id,registry,metadata),
            Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.domains(V,E,Id,registry,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S)),
            Basic.subset_valid(V,Tags.Object<V,E,F,S>,Classification.predefined(V,E,Id,metadata),Fn.Code{Tags.vertex(V,E,F,S)},Tags.vertex_valid(V,E,F,S)),Subclass.domains_live(V,E,Id,registry,metadata,annotations))

# Admission includes the center and both member vertices, all arrows and endpoints.
# [proof->req~predicate-interpretation~1]
def predefined_admitted(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>,
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) ->
    Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata))):
  Pair.admitted_codes(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),predefined_vertices(V,E,F,S,Id,registry,metadata),i => predefined_arrows(V,E,F,S,Id,registry,metadata,annotations,i))

def classifiers_vertex_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +x: Arity.Fan<Index.At(2n)>) -> {Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),Basic.classifiers(V,E,F,S),Pair.member(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.classifiers_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match x:
    case Arity.Center{}: {==}
    case Arity.Member{i}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}: Index.absurd({Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),Basic.classifiers(V,E,F,S),Pair.member(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.classifiers_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>},Index.empty(k))

def classifiers_edge_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +i: Index.At(2n)) -> {Pair.arrow(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),i) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.classifiers_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Pair.arrow(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),i) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.classifiers_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>},Index.empty(k))

# Equality includes the center, both members and the original arrow values.
# [proof->req~formalcd-metamodel-realization~1]
def classifiers_binding(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  (x => classifiers_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x),i => classifiers_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i))

# [proof->req~predicate-cover~1]
def classifiers_cover_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Witness.transport(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Concrete.primitive(Tags.Object<V,E,F,S>),Builtin.Cover{2n},
    Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),classifiers_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    Concrete.introduce(Tags.Object<V,E,F,S>,Builtin.Cover{2n},classifiers_packet(V,E,F,S),classifiers_admitted(V,E,F,S),classifiers_cover(V,E,F,S)))

# [proof->req~predicate-disjointness~1]
def classifiers_disjoint_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Witness.transport(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Concrete.primitive(Tags.Object<V,E,F,S>),Builtin.Disjoint{2n},
    Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,classifiers_packet(V,E,F,S)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),classifiers_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    Concrete.introduce(Tags.Object<V,E,F,S>,Builtin.Disjoint{2n},classifiers_packet(V,E,F,S),classifiers_admitted(V,E,F,S),classifiers_disjoint(V,E,F,S)))

def predefined_vertex_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +x: Arity.Fan<Index.At(2n)>) -> {Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),predef(V,E,F,S,Id,metadata),Pair.member(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.predefined_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match x:
    case Arity.Center{}: {==}
    case Arity.Member{i}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}: Index.absurd({Packet.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),predef(V,E,F,S,Id,metadata),Pair.member(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.predefined_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>},Index.empty(k))

def predefined_edge_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +i: Index.At(2n)) -> {Pair.arrow_codes(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),i) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.predefined_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>}:
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{kinds}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}: Index.absurd({Pair.arrow_codes(Tags.Object<V,E,F,S>,single(V,E,F,S,Id,registry,metadata),domain(V,E,F,S,Id,registry,metadata),predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),i) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.predefined_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>},Index.empty(k))

# Equality includes the center, both members and the original arrow values.
# [proof->req~formalcd-metamodel-realization~1]
def predefined_binding(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{kinds}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      (x => predefined_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x),i => predefined_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i))

# [proof->req~predicate-cover~1]
def predefined_cover_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Witness.transport(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Concrete.primitive(Tags.Object<V,E,F,S>),Builtin.Cover{2n},
    Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),predefined_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    Concrete.introduce(Tags.Object<V,E,F,S>,Builtin.Cover{2n},predefined_packet(V,E,F,S,Id,registry,metadata),predefined_admitted(V,E,F,S,Id,registry,metadata,admission_annotations),predefined_cover(V,E,F,S,Id,registry,metadata,kinds,annotations,refinement)))

# [proof->req~predicate-disjointness~1]
def predefined_disjoint_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Witness.transport(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Concrete.primitive(Tags.Object<V,E,F,S>),Builtin.Disjoint{2n},
    Packet.fan_in_code(Tags.Object<V,E,F,S>,2n,predefined_packet(V,E,F,S,Id,registry,metadata)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),predefined_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    Concrete.introduce(Tags.Object<V,E,F,S>,Builtin.Disjoint{2n},predefined_packet(V,E,F,S,Id,registry,metadata),predefined_admitted(V,E,F,S,Id,registry,metadata,admission_annotations),predefined_disjoint(V,E,F,S,Id,registry,metadata,kinds,annotations)))
