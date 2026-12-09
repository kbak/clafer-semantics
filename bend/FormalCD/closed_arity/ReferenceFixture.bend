import Base
import ./Projection.bend as Projection
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../disciplines/ArityPacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../encoding/Functions.bend as Functions
import ../encoding/Arguments.bend as Arguments
import ../realization/Arguments.bend as Exact
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Original.bend as Original
import ../../DPGraph/semantic_views/Binding.bend as Binding
import ../../DPGraph/family/Dependent.bend as Dependent

# These fixed fixture references designate the actual original native link
# carriers of the canonical spans, before any meaning is constructed.
def edge(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,e: Shape.ArityEdge) -> Arrow.Code<Tags.Object<V,E,F,S>>:
  match e:
    case Shape.ASo{}: Original.code(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Vertex.Box<E>,Raw.Code{Fn.identity(Vertex.Box<E>),Functions.boxed(E,V,Functions.source(V,E,shape))})
    case Shape.ATa{}: Original.code(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Vertex.Box<E>,Raw.Code{Fn.identity(Vertex.Box<E>),Functions.boxed(E,V,Functions.target(V,E,shape))})
    case Shape.AArgs{}: Original.code(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>,Arguments.span(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate))
    case Shape.APred{}: Original.code(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.symbols(V,E,F,S),Vertex.Box<F>,Raw.Code{Fn.identity(Vertex.Box<F>),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode))})

def code(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>:
  Graph.Code{Fn.Code{Packet.vertex(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))},Fn.Code{edge(V,E,F,S,A,R,shape,decode,evaluate)}}

def projected_edge(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,+e: Shape.ArityEdge) ->
    {Arrow.raw(Tags.Object<V,E,F,S>,edge(V,E,F,S,A,R,shape,decode,evaluate,e)) == Packet.edge(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),e) : RawArrow.Code<Tags.Object<V,E,F,S>>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~formalcd-realization-boundaries~1]
def projected(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,code(V,E,F,S,A,R,shape,decode,evaluate)),Packet.binding(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))):
  (n => {==},projected_edge(V,E,F,S,A,R,shape,decode,evaluate))

def original_valid(-U: Data,+s: Vertex.Code<U>,+t: Vertex.Code<U>,-H: Data,+q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H>,valid: RawArrow.Valid(U,Original.raw(U,s,t,H,q))) -> Arrow.Valid(U,Original.code(U,s,t,H,q)):
  match q:
    case Raw.Code{Fn.Code{sf},Fn.Code{tf}}:
      match valid:
        case ((sv,tv),((sl,tl),(keys,respect))):
          Original.valid(U,s,t,H,q,sv,tv,(x => sl(Vertex.Box{x}),x => tl(Vertex.Box{x})))

def edge_valid(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    endpoints: Graph.ShapeValid(V,E,shape),formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}),arguments: Exact.Exact<F,S,A,R,V,E,decode,evaluate>,+e: Shape.ArityEdge) -> Arrow.Valid(Tags.Object<V,E,F,S>,edge(V,E,F,S,A,R,shape,decode,evaluate,e)):
  match e:
    case Shape.ASo{}: original_valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Vertex.Box<E>,Raw.Code{Fn.identity(Vertex.Box<E>),Functions.boxed(E,V,Functions.source(V,E,shape))},Structural.edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e))
    case Shape.ATa{}: original_valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Vertex.Box<E>,Raw.Code{Fn.identity(Vertex.Box<E>),Functions.boxed(E,V,Functions.target(V,E,shape))},Structural.edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e))
    case Shape.AArgs{}: original_valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>,Arguments.span(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate),Structural.edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e))
    case Shape.APred{}: original_valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.symbols(V,E,F,S),Vertex.Box<F>,Raw.Code{Fn.identity(Vertex.Box<F>),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode))},Structural.edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e))

def source_exact(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,+e: Shape.ArityEdge) ->
    {Arrow.source(Tags.Object<V,E,F,S>,edge(V,E,F,S,A,R,shape,decode,evaluate,e)) == Packet.vertex(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.arity_source(e)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

def target_exact(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,+e: Shape.ArityEdge) ->
    {Arrow.target(Tags.Object<V,E,F,S>,edge(V,E,F,S,A,R,shape,decode,evaluate,e)) == Packet.vertex(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.arity_target(e)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match e:
    case Shape.ASo{}: {==}
    case Shape.ATa{}: {==}
    case Shape.AArgs{}: {==}
    case Shape.APred{}: {==}

# [proof->req~setmap-semantic-graph~1]
def valid(-V: Data,-E: Data,-F: Data,-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,+shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>,-evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    endpoints: Graph.ShapeValid(V,E,shape),formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}),arguments: Exact.Exact<F,S,A,R,V,E,decode,evaluate>) -> Binding.Valid(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),code(V,E,F,S,A,R,shape,decode,evaluate)):
  ((n => (Packet.vertex(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),n),{==}),
    e => (edge(V,E,F,S,A,R,shape,decode,evaluate,e),({==},(source_exact(V,E,F,S,A,R,shape,decode,evaluate,e),target_exact(V,E,F,S,A,R,shape,decode,evaluate,e))))),
   (n => (Packet.vertex(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),n),({==},Structural.vertex_valid(V,E,F,S,A,R,shape,decode,evaluate,n))),
    e => (edge(V,E,F,S,A,R,shape,decode,evaluate,e),({==},edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e)))))
