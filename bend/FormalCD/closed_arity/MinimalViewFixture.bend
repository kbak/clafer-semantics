import Base
import ./MinimalFixture.bend as Mini
import ./ReferenceFixture.bend as Ref
import ./Context.bend as Context
import ./Meaning.bend as Meaning
import ./Projection.bend as Projection
import ../canonical_names/Context.bend as Names
import ../canonical_arities/Context.bend as Arities
import ../canonical_arities/Descriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as Packet
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../reification/Basic.bend as Basic
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/support/Fixture.bend as Support
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Original.bend as Original
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/semantic_views/Equality.bend as Equality

def metadata() -> Metadata.Code<Unit,Unit,Empty>:
  Metadata.Code{Fn.Code{v => Name.Name{"class",{==}}},Fn.Code{e => Name.Name{"map",{==}}},Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{e => Metadata.Bag{}}}

def reference() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Mini.Ambient()>,Arrow.Code<Mini.Ambient()>>:
  Ref.code(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate)

def context() -> Context.Code<Mini.Ambient(),Empty,Unit,Mini.vertices,Mini.edges,Unit,Unit>:
  Context.Code{Names.code(Unit,Unit,Empty,Unit,Empty,metadata()),Arities.code(Unit,Unit,Empty,Unit),Mini.canonical(),Descriptor.code(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate),reference()}

# [proof->req~formalcd-realization-boundaries~1]
def context_valid() -> Context.Valid(Mini.Ambient(),Empty,Unit,Mini.vertices,Mini.edges,Unit,Unit,context()):
  (Arities.valid(Unit,Unit,Empty,Unit),(Ref.valid(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Mini.endpoints(),Mini.formulas(),Mini.arguments()),Ref.projected(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate)))

def duplicate() -> Arrow.Code<Mini.Ambient()>:
  Original.code(Mini.Ambient(),Basic.maps(Unit,Unit,Empty,Unit),Basic.classes(Unit,Unit,Empty,Unit),Bool,Mini.span())

def edge(e: Shape.ArityEdge) -> Arrow.Code<Mini.Ambient()>:
  match e:
    case Shape.ASo{}: duplicate()
    case Shape.ATa{}: Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,e)
    case Shape.AArgs{}: Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,e)
    case Shape.APred{}: Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,e)

def binding() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Mini.Ambient()>,Arrow.Code<Mini.Ambient()>>:
  Graph.Code{Fn.Code{Packet.vertex(Mini.Ambient(),Mini.packet())},Fn.Code{edge}}

def edge_valid(+e: Shape.ArityEdge) -> Arrow.Valid(Mini.Ambient(),edge(e)):
  match e:
    case Shape.ASo{}: Original.valid(Mini.Ambient(),Basic.maps(Unit,Unit,Empty,Unit),Basic.classes(Unit,Unit,Empty,Unit),Bool,Mini.span(),Basic.maps_valid(Unit,Unit,Empty,Unit),Basic.classes_valid(Unit,Unit,Empty,Unit),(x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})))
    case Shape.ATa{}: Ref.edge_valid(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Mini.endpoints(),Mini.formulas(),Mini.arguments(),e)
    case Shape.AArgs{}: Ref.edge_valid(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Mini.endpoints(),Mini.formulas(),Mini.arguments(),e)
    case Shape.APred{}: Ref.edge_valid(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Mini.endpoints(),Mini.formulas(),Mini.arguments(),e)

def source_exact(+e: Shape.ArityEdge) -> {Arrow.source(Mini.Ambient(),edge(e)) == Packet.vertex(Mini.Ambient(),Mini.packet(),Shape.arity_source(e)) : Vertex.Code<Mini.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

def target_exact(+e: Shape.ArityEdge) -> {Arrow.target(Mini.Ambient(),edge(e)) == Packet.vertex(Mini.Ambient(),Mini.packet(),Shape.arity_target(e)) : Vertex.Code<Mini.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~setmap-semantic-graph~1]
def admitted() -> Binding.Valid(Mini.Ambient(),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding()):
  ((n => (Packet.vertex(Mini.Ambient(),Mini.packet(),n),{==}),e => (edge(e),({==},(source_exact(e),target_exact(e))))),
   (n => (Packet.vertex(Mini.Ambient(),Mini.packet(),n),({==},Mini.vertex_valid(n))),e => (edge(e),({==},edge_valid(e)))))

def projected_edge(+e: Shape.ArityEdge) -> {Arrow.raw(Mini.Ambient(),edge(e)) == Packet.edge(Mini.Ambient(),Mini.packet(),e) : RawArrow.Code<Mini.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

def projected() -> Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Mini.Ambient()>,RawArrow.Code<Mini.Ambient()>,Projection.binding(Mini.Ambient(),Shape.ArityNode,Shape.ArityEdge,binding()),Packet.binding(Mini.Ambient(),Mini.packet())):
  (n => {==},projected_edge)

# [proof->req~formalcd-metamodel-disciplines~1]
def meaning() -> Meaning.Meaning(Mini.Ambient(),Empty,Unit,Mini.vertices,Mini.edges,Unit,Unit,Mini.arity,Mini.shape(),context(),binding()):
  Meaning.missing(Mini.Ambient(),Empty,Unit,Mini.vertices,Mini.edges,Unit,Unit,Mini.arity,Mini.shape(),context(),binding(),Mini.packet(),context_valid(),admitted(),projected(),Mini.missing())

def Subsingleton(-H: Data) -> Type:
  @+x: H -> @+y: H -> {x == y : H}

def transfer(-H: Data,-K: Data,+path: {H == K : Data},proof: Subsingleton(H)) -> Subsingleton(K):
  %path : Subsingleton(_)
  proof

def unit_box(+x: Vertex.Box<Unit>,+y: Vertex.Box<Unit>) -> {x == y : Vertex.Box<Unit>}:
  Vertex.box_equal(Unit,x,y,Support.unit_equal(Vertex.unbox(Unit,x),Vertex.unbox(Unit,y)))

# This distinguishes the fixed original carriers for every equality path;
# no native universe UIP or arbitrary path normalization is required.
# [proof->req~span-representation~1]
def spans_differ(same: Span.Same(Mini.Ambient(),Arrow.span(Mini.Ambient(),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{})),Arrow.span(Mini.Ambient(),duplicate()))) -> Empty:
  match same:
    case (head,ends): Logic.false_true(transfer(Vertex.Box<Unit>,Bool,head,unit_box,False{},True{}))

def arrows_differ(same: Arrow.Same(Mini.Ambient(),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),duplicate())) -> Empty:
  match same:
    case (vertices,span): spans_differ(span)

def right_fixed(-right: Arrow.Code<Mini.Ambient()>,same: {right == duplicate() : Arrow.Code<Mini.Ambient()>},proof: Arrow.Same(Mini.Ambient(),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),right)) -> Arrow.Same(Mini.Ambient(),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),duplicate()):
  %same : Arrow.Same(Mini.Ambient(),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),_)
  proof

def mismatch_at(-X: Data,-first: X -> Arrow.Code<Mini.Ambient()>,-second: X -> Arrow.Code<Mini.Ambient()>,-x: X,
    first_fixed: {first(x) == Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}) : Arrow.Code<Mini.Ambient()>},second_fixed: {second(x) == duplicate() : Arrow.Code<Mini.Ambient()>},
    same: Equality.At<X,Arrow.Code<Mini.Ambient()>,Arrow.Same(Mini.Ambient()),first,second,x>) -> Empty:
  match same:
    case Equality.At{left,right,left_at,right_at,proof}:
      arrows_differ(right_fixed(right,Equal.trans(Arrow.Code<Mini.Ambient()>,right,second(x),duplicate(),right_at,second_fixed),
        Equality.replace_left(Arrow.Code<Mini.Ambient()>,Arrow.Same(Mini.Ambient()),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),left,right,
          Equal.sym(Arrow.Code<Mini.Ambient()>,left,Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),Equal.trans(Arrow.Code<Mini.Ambient()>,left,first(x),Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate,Shape.ASo{}),left_at,first_fixed)),proof)))

# [proof->req~formalcd-formula-identity~1]
def noncanonical(same: Binding.Same(Mini.Ambient(),Shape.ArityNode,Shape.ArityEdge,reference(),binding())) -> Empty:
  match same:
    case (vertices,arrows): mismatch_at(Shape.ArityEdge,Ref.edge(Unit,Unit,Empty,Unit,Mini.vertices,Mini.edges,Mini.shape(),Mini.decode,Mini.evaluate),edge,Shape.ASo{},{==},{==},arrows(Shape.ASo{}))
