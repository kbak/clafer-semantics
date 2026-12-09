import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../structure/Arrow.bend as SchemaArrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../encoding/Construct.bend as Construct
import ../../DPGraph/referent/Image.bend as Image

# SoSyM Figure 21c/Table 3: both unary vertices and the original arrow survive.
# [impl->req~formalcd-metamodel-realization~1]
def packet(-U: Data, arrow: Arrow.Code<U>) -> Packet.Unary<U>:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}: Packet.Unary{s,t,Packet.Edge{H,I,q,k}}

def vertex_exact(-U: Data, +arrow: Arrow.Code<U>, +x: Arity.Unary) ->
    {Packet.unary_vertex(U,packet(U,arrow),x) == SchemaArrow.endpoint(Vertex.Code<U>,Arrow.Code<U>,Arrow.source(U),Arrow.target(U),arrow,x) : Vertex.Code<U>}:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}

def edge_exact(-U: Data, +arrow: Arrow.Code<U>, +x: Unit) -> {Packet.unary_edge(U,packet(U,arrow),x) == arrow : Arrow.Code<U>}:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}: {==}

# [proof->req~dpgraph-core~1]
def map_valid(-U: Data, +arrow: Arrow.Code<U>) ->
    Graph.Valid(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Arity.shape(Vocabulary.Total{}),Ambient.shape(U),Packet.unary_code(U,packet(U,arrow))):
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      (x => (Packet.unary_vertex(U,packet(U,Arrow.Code{s,t,H,I,q,k}),x),{==}),
       x => (Arrow.Code{s,t,H,I,q,k},({==},({==},{==}))))

def vertex_at(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +arrow: Packet.Edge<U,s,t>,
    valid: Vertex.Valid(U,s) & Vertex.Valid(U,t), +x: Arity.Unary) ->
    Ambient.VertexAt(U,Arity.Unary,Graph.vertex_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,Packet.Unary{s,t,arrow})),x):
  match valid:
    case (source,target):
      match x:
        case Arity.Source{}: (s,({==},source))
        case Arity.Target{}: (t,({==},target))

# Separate same-arrow certificates are ordinary admission resources, never
# assumptions of the unary predicate being proved.
# [proof->req~setmap-semantic-graph~1]
def admitted(-U: Data, +arrow: Arrow.Code<U>,
    vertices: Vertex.Valid(U,Arrow.source(U,arrow)) & Vertex.Valid(U,Arrow.target(U,arrow)), valid: Arrow.Valid(U,arrow)) ->
    Ambient.Valid(U,Arity.Unary,Unit,Arity.shape(Vocabulary.Total{}),Packet.unary_code(U,packet(U,arrow))):
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      (map_valid(U,Arrow.Code{s,t,H,I,q,k}),
       (x => vertex_at(U,s,t,Packet.Edge{H,I,q,k},vertices,x),x => (Arrow.Code{s,t,H,I,q,k},({==},valid))))

# The actual restriction, including both independently named endpoint vertices.
# [impl->req~formalcd-metamodel-realization~1]
def binding(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +edge: Shape.Edge) -> Graph.Code<Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>:
  Graph.compose(Arity.Unary,Unit,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,SchemaArrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

def binding_vertex(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +edge: Shape.Edge, +x: Arity.Unary) ->
    {Packet.unary_vertex(Tags.Object<V,E,F,S>,packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,SchemaArrow.endpoint(Shape.Node,Shape.Edge,Shape.source,Shape.target,edge,x)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match x:
    case Arity.Source{}: Equal.trans(Vertex.Code<Tags.Object<V,E,F,S>>,Packet.unary_vertex(Tags.Object<V,E,F,S>,packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),Arity.Source{}),Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.source(edge)),vertex_exact(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge),Arity.Source{}),Construct.source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge))
    case Arity.Target{}: Equal.trans(Vertex.Code<Tags.Object<V,E,F,S>>,Packet.unary_vertex(Tags.Object<V,E,F,S>,packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),Arity.Target{}),Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.target(edge)),vertex_exact(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge),Arity.Target{}),Construct.target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-formula-identity~1]
def binding_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +edge: Shape.Edge) -> Graph.Same(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.unary_code(Tags.Object<V,E,F,S>,packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge))),binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)):
  (x => binding_vertex(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge,x),x => edge_exact(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge),x))

# [proof->req~setmap-semantic-graph~1]
def vertices(-U: Data, +arrow: Arrow.Code<U>, valid: Arrow.Valid(U,arrow)) ->
    Vertex.Valid(U,Arrow.source(U,arrow)) & Vertex.Valid(U,Arrow.target(U,arrow)):
  match valid:
    case (endpoints,links): endpoints
