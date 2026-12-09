import Base
import ../disciplines/ArityPacket.bend as Packet
import ../encoding/Construct.bend as Construct
import ../encoding/Functions.bend as Functions
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/referent/Image.bend as Image

import ../encoding/Arguments.bend as Arguments
import ../../DPGraph/family/Dependent.bend as Dependent

# Same original-key function span, in the typed arity-packet container.
def function(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>,
    action: Fn.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target)>) -> Edge.Edge<U,source,target>:
  Edge.Edge{Vertex.Carrier(U,source),Vertex.Carrier(U,source),Raw.Code{Fn.identity(Vertex.Carrier(U,source)),action},Fn.identity(Vertex.Carrier(U,source))}

# The four arrows are restrictions of the actual full encoding, with original keys.
# [impl->req~formalcd-metamodel-realization~1]
def packet(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Packet.Code<Tags.Object<V,E,F,S>>:
  Packet.Code{Basic.formulas(V,E,F,S),
    Basic.symbols(V,E,F,S),
    Basic.maps(V,E,F,S),
    Basic.classes(V,E,F,S),
    function(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Functions.boxed(E,V,Functions.source(V,E,shape))),
    function(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Functions.boxed(E,V,Functions.target(V,E,shape))),
    Edge.Edge{Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>,Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>,Arguments.span(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate),Fn.identity(Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>)},
    function(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.symbols(V,E,F,S),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))}

# [proof->req~formalcd-metamodel-realization~1]
def vertex_exact(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +n: Shape.ArityNode) ->
    {Packet.vertex(Tags.Object<V,E,F,S>,packet(V,E,F,S,A,R,shape,decode,evaluate),n) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.arity_vertex(n)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match n:
    case Shape.AFormula{}: {==}
    case Shape.ASignature{}: {==}
    case Shape.AMap{}: {==}
    case Shape.AClass{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def edge_exact(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +e: Shape.ArityEdge) ->
    {Packet.edge(Tags.Object<V,E,F,S>,packet(V,E,F,S,A,R,shape,decode,evaluate),e) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.arity_edge(e)) : Arrow.Code<Tags.Object<V,E,F,S>>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def full_map_same(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.binding(Tags.Object<V,E,F,S>,packet(V,E,F,S,A,R,shape,decode,evaluate)),
      Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  (n => vertex_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,n),e => edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e))
