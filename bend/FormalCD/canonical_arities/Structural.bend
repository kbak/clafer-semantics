import Base
import ./Packet.bend as SourcePacket
import ./Context.bend as Source
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberArity.bend as Law
import ../disciplines/ArityContext.bend as Context
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../encoding/Spans.bend as Spans
import ../encoding/Functions.bend as Functions
import ../encoding/Live.bend as Live
import ../encoding/Arguments.bend as Arguments
import ../realization/Arguments.bend as Original
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# [proof->req~formalcd-metamodel-realization~1]
def classes(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.AClass{}),Context.vertex_extent(Tags.Object<V,E,F,S>,S,V,E,Source.code(V,E,F,S))):
  Vertex.refl(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S))

# [proof->req~formalcd-metamodel-realization~1]
def maps(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.AMap{}),Context.arrow_extent(Tags.Object<V,E,F,S>,S,V,E,Source.code(V,E,F,S))):
  Vertex.refl(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S))

# [proof->req~formalcd-metamodel-realization~1]
def symbols(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.ASignature{}),Context.symbol_extent(Tags.Object<V,E,F,S>,S,V,E,Source.code(V,E,F,S))):
  Vertex.refl(Tags.Object<V,E,F,S>,Basic.symbols(V,E,F,S))

# [proof->req~formalcd-metamodel-realization~1]
def sources(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Law.Sources(Tags.Object<V,E,F,S>,S,V,E,shape,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)):
  match shape:
    case Graph.Shape{Fn.Code{so},Fn.Code{ta}}:
      e => l => same => Equal.cong(E,Tags.Object<V,E,F,S>,x => Tags.Vertex{so(x)},Vertex.unbox(E,Vertex.unbox(Vertex.Box<E>,l)),e,
        Tags.arrow_injective(V,E,F,S,Vertex.unbox(E,Vertex.unbox(Vertex.Box<E>,l)),e,same))

# [proof->req~formalcd-metamodel-realization~1]
def targets(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Law.Targets(Tags.Object<V,E,F,S>,S,V,E,shape,Source.code(V,E,F,S),SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)):
  match shape:
    case Graph.Shape{Fn.Code{so},Fn.Code{ta}}:
      e => l => same => Equal.cong(E,Tags.Object<V,E,F,S>,x => Tags.Vertex{ta(x)},Vertex.unbox(E,Vertex.unbox(Vertex.Box<E>,l)),e,
        Tags.arrow_injective(V,E,F,S,Vertex.unbox(E,Vertex.unbox(Vertex.Box<E>,l)),e,same))

# Admission is derived from source observations, independently of the discipline.
# [proof->req~formalcd-metamodel-realization~1]
def edge_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, endpoints: Graph.ShapeValid(V,E,shape),
    formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}), arguments: Original.Exact<F,S,A,R,V,E,decode,evaluate>, +edge: Shape.ArityEdge) ->
    Arrow.Valid(Tags.Object<V,E,F,S>,Packet.edge(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),edge)):
  match edge:
    case Shape.ASo{}:
      Spans.function_valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Functions.boxed(E,V,Functions.source(V,E,shape)),
        Basic.maps_valid(V,E,F,S),Basic.classes_valid(V,E,F,S),Functions.boxed_live(E,V,Functions.source(V,E,shape),Live.source(V,E,shape,endpoints)))
    case Shape.ATa{}:
      Spans.function_valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classes(V,E,F,S),Functions.boxed(E,V,Functions.target(V,E,shape)),
        Basic.maps_valid(V,E,F,S),Basic.classes_valid(V,E,F,S),Functions.boxed_live(E,V,Functions.target(V,E,shape),Live.target(V,E,shape,endpoints)))
    case Shape.APred{}:
      Spans.function_valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.symbols(V,E,F,S),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)),
        Basic.formulas_valid(V,E,F,S),Basic.symbols_valid(V,E,F,S),Functions.boxed_live(F,S,Functions.predicate(F,S,A,R,V,E,decode),Functions.predicate_live(F,S,A,R,V,E,decode,formulas)))
    case Shape.AArgs{}: Arguments.exact_valid(V,E,F,S,A,R,decode,evaluate,arguments)

# [proof->req~formalcd-metamodel-realization~1]
def vertex_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +n: Shape.ArityNode) -> Vertex.Valid(Tags.Object<V,E,F,S>,Packet.vertex(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),n)):
  match n:
    case Shape.AFormula{}: Basic.formulas_valid(V,E,F,S)
    case Shape.ASignature{}: Basic.symbols_valid(V,E,F,S)
    case Shape.AMap{}: Basic.maps_valid(V,E,F,S)
    case Shape.AClass{}: Basic.classes_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def admitted(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, endpoints: Graph.ShapeValid(V,E,shape),
    formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}), arguments: Original.Exact<F,S,A,R,V,E,decode,evaluate>) -> Packet.Admitted(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)):
  (n => vertex_valid(V,E,F,S,A,R,shape,decode,evaluate,n),e => edge_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments,e))
