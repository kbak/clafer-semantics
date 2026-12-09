import Base
import ./SupportFixture.bend as Support
import ./ReferenceFixture.bend as Ref
import ./Context.bend as Context
import ./Meaning.bend as Meaning
import ./Projection.bend as Projection
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_names/Context.bend as Names
import ../canonical_arities/Context.bend as Arities
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Construct.bend as Construct
import ../disciplines/ArityPacket.bend as Packet
import ../reification/Basic.bend as Basic
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/semantic_views/Realization.bend as Realization
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/semantic_views/Equality.bend as Equality

def reference() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Support.Ambient()>,Arrow.Code<Support.Ambient()>>:
  Ref.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

def context() -> Context.Code<Support.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Context.Code{Names.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Empty,Source.metadata()),Arities.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),Syntax.positive_packet(),Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate),reference()}

# [proof->req~formalcd-realization-boundaries~1]
def context_valid() -> Context.Valid(Support.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context()):
  (Arities.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol),(Ref.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments()),Ref.projected(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)))

def raw_so() -> RawArrow.Code<Support.Ambient()>:
  Packet.edge(Support.Ambient(),Support.packet(),Shape.ASo{})

def semantic_so() -> Span.Code<Support.Ambient()>:
  Arrow.span(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Shape.ASo{}))

# The reference's original semantic Head is retained verbatim. Only its raw
# support witnesses are duplicated; the realization is the original key.
def realize() -> Fn.Code<RawArrow.Head(Support.Ambient(),raw_so()),Span.Head(Support.Ambient(),semantic_so())>:
  RawArrow.key(Support.Ambient(),raw_so())

def duplicate() -> Arrow.Code<Support.Ambient()>:
  Arrow.Code{raw_so(),semantic_so(),realize()}

def cover(+h: Span.Head(Support.Ambient(),semantic_so())) -> (&x: RawArrow.Head(Support.Ambient(),raw_so()) -> Fn.At(RawArrow.Head(Support.Ambient(),raw_so()),Span.Head(Support.Ambient(),semantic_so()),realize(),x,h)):
  match h:
    case Vertex.Box{Vertex.Box{e}}: (Vertex.Box{Support.Duplicate{e,False{}}},{==})

# [proof->req~span-representation~1]
def realized() -> Realization.Valid<Support.Ambient(),raw_so(),semantic_so(),realize()>:
  Realization.Valid{x => (Vertex.Box{Support.source(Vertex.unbox(Support.Duplicate,x))},{==}),cover,x => y => same => same,x => y => same => same,x => {==}}

# [proof->req~setmap-semantic-graph~1]
def duplicate_valid() -> Arrow.Valid(Support.Ambient(),duplicate()):
  (Support.duplicate_valid(),realized())

def edge(e: Shape.ArityEdge) -> Arrow.Code<Support.Ambient()>:
  match e:
    case Shape.ASo{}: duplicate()
    case Shape.ATa{}: Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e)
    case Shape.AArgs{}: Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e)
    case Shape.APred{}: Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e)

def binding() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Support.Ambient()>,Arrow.Code<Support.Ambient()>>:
  Graph.Code{Fn.Code{Packet.vertex(Support.Ambient(),Support.packet())},Fn.Code{edge}}

def edge_valid(+e: Shape.ArityEdge) -> Arrow.Valid(Support.Ambient(),edge(e)):
  match e:
    case Shape.ASo{}: duplicate_valid()
    case Shape.ATa{}: Ref.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)
    case Shape.AArgs{}: Ref.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)
    case Shape.APred{}: Ref.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)

def source_exact(+e: Shape.ArityEdge) -> {Arrow.source(Support.Ambient(),edge(e)) == Packet.vertex(Support.Ambient(),Support.packet(),Shape.arity_source(e)) : Vertex.Code<Support.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

def target_exact(+e: Shape.ArityEdge) -> {Arrow.target(Support.Ambient(),edge(e)) == Packet.vertex(Support.Ambient(),Support.packet(),Shape.arity_target(e)) : Vertex.Code<Support.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~setmap-semantic-graph~1]
def admitted() -> Binding.Valid(Support.Ambient(),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),binding()):
  ((n => (Packet.vertex(Support.Ambient(),Support.packet(),n),{==}),e => (edge(e),({==},(source_exact(e),target_exact(e))))),
   (n => (Packet.vertex(Support.Ambient(),Support.packet(),n),({==},Support.vertex_valid(n))),e => (edge(e),({==},edge_valid(e)))))

def projected_edge(+e: Shape.ArityEdge) -> {Arrow.raw(Support.Ambient(),edge(e)) == Packet.edge(Support.Ambient(),Support.packet(),e) : RawArrow.Code<Support.Ambient()>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~formalcd-realization-boundaries~1]
def projected() -> Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Support.Ambient()>,RawArrow.Code<Support.Ambient()>,Projection.binding(Support.Ambient(),Shape.ArityNode,Shape.ArityEdge,binding()),Packet.binding(Support.Ambient(),Support.packet())):
  (n => {==},projected_edge)

def same_so() -> Arrow.Same(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Shape.ASo{}),duplicate()):
  ((Vertex.refl(Support.Ambient(),Basic.maps(Bool,Syntax.Edge,Unit,Syntax.Symbol)),Vertex.refl(Support.Ambient(),Basic.classes(Bool,Syntax.Edge,Unit,Syntax.Symbol))),Span.refl(Support.Ambient(),semantic_so()))

def same_edge(+e: Shape.ArityEdge) -> Arrow.Same(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e),edge(e)):
  match e:
    case Shape.ASo{}: same_so()
    case Shape.ATa{}: Arrow.refl(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e))
    case Shape.AArgs{}: Arrow.refl(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e))
    case Shape.APred{}: Arrow.refl(Support.Ambient(),Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e))

def same_vertex(+n: Shape.ArityNode) -> Vertex.SameExtent(Support.Ambient(),Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n),Packet.vertex(Support.Ambient(),Support.packet(),n)):
  match n:
    case Shape.AFormula{}: Vertex.refl(Support.Ambient(),Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n))
    case Shape.ASignature{}: Vertex.refl(Support.Ambient(),Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n))
    case Shape.AMap{}: Vertex.refl(Support.Ambient(),Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n))
    case Shape.AClass{}: Vertex.refl(Support.Ambient(),Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n))

# [proof->req~dpgraph-morphisms~1]
def same() -> Binding.Same(Support.Ambient(),Shape.ArityNode,Shape.ArityEdge,reference(),binding()):
  (n => Equality.At{Packet.vertex(Support.Ambient(),Syntax.positive_packet(),n),Packet.vertex(Support.Ambient(),Support.packet(),n),{==},{==},same_vertex(n)},
   e => Equality.At{Ref.edge(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,e),edge(e),{==},{==},same_edge(e)})

# The original selected full candidate remains fixed in the context. Recognition
# accepts duplicate supports through exact semantic full-binding equality.
# [proof->req~formalcd-metamodel-disciplines~1]
def meaning() -> Meaning.Meaning(Support.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),context(),binding()):
  Meaning.canonical(Support.Ambient(),Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),context(),binding(),context_valid(),admitted(),same(),
    Construct.discipline(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Resources.repeated_arities()))
