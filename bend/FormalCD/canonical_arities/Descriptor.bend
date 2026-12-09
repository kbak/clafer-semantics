import Base
import ./Packet.bend as SourcePacket
import ./Context.bend as Source
import ./Fiber.bend as Fiber
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/DescriptorIndex.bend as Index
import ../disciplines/Descriptor.bend as Old
import ../disciplines/ArityPacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family

def family(-F: Data, -S: Data, -A: @s: S -> Data, R: @s: S -> Data, -V: Data, -E: Data,
    decode: F -> Formula.Code<S,A,R,V,E>, f: F) -> Data:
  R(Formula.symbol(S,A,R,V,E,decode(f)))

# Keep this function named so the dependent callback retains its kernel type.
def candidate(-F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    decode: F -> Formula.Code<S,A,R,V,E>, f: Vertex.Box<F>) -> Maybe<&2,Formula.Code<S,A,R,V,E>>:
  Some{decode(Vertex.unbox(F,f))}

# The source bank fixes each full candidate. The index reads only its own fiber.
# [impl->req~formalcd-metamodel-realization~1]
def code(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>:
  Descriptor.Code{candidate(F,S,A,R,V,E,decode),f => l => Some{Fiber.index(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l)}}

# [proof->req~formalcd-formula-identity~1]
def selected(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -f: Vertex.Box<F>, -c: Formula.Code<S,A,R,V,E>, same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}) ->
    Descriptor.Selected(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),code(V,E,F,S,A,R,shape,decode,evaluate),f,c):
  Equal.cong(Formula.Code<S,A,R,V,E>,Maybe<&2,Formula.Code<S,A,R,V,E>>,x => Some{x},decode(Vertex.unbox(F,f)),c,
    Equal.sym(Formula.Code<S,A,R,V,E>,c,decode(Vertex.unbox(F,f)),same))

def index_key(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>, +l: Fiber.Fiber(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f), +e: Fiber.Indices(F,x => R(Formula.symbol(S,A,R,V,E,decode(x))),f),
    at: Descriptor.IndexAt(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),code(V,E,F,S,A,R,shape,decode,evaluate),f,l,e)) ->
    {Fiber.key(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l) == Dependent.Head{f,e} : Fiber.Output(F,x => R(Formula.symbol(S,A,R,V,E,decode(x))))}:
  match f:
    case Vertex.Box{x}:
      match e:
        case Vertex.Box{i}: Fiber.index_key(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l,e,at)

# [proof->req~formalcd-metamodel-realization~1]
def backward(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>) -> Descriptor.Backward(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),code(V,E,F,S,A,R,shape,decode,evaluate),f):
  Fiber.backward_all(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f)


def key_of_head(-X: Data, -a: Vertex.Box<X>, -b: Vertex.Box<X>, same: {a == b : Vertex.Box<X>}) -> {Vertex.Box{Vertex.unbox(X,a)} == Vertex.Box{Vertex.unbox(X,b)} : Vertex.Box<X>}:
  Equal.cong(Vertex.Box<X>,Vertex.Box<X>,x => Vertex.Box{Vertex.unbox(X,x)},a,b,same)

def head_of_key(-X: Data, +a: Vertex.Box<X>, +b: Vertex.Box<X>, same: {Vertex.Box{Vertex.unbox(X,a)} == Vertex.Box{Vertex.unbox(X,b)} : Vertex.Box<X>}) -> {a == b : Vertex.Box<X>}:
  Vertex.box_equal(X,a,b,Equal.cong(Vertex.Box<X>,X,Vertex.unbox(X),Vertex.Box{Vertex.unbox(X,a)},Vertex.Box{Vertex.unbox(X,b)},same))

# [proof->req~span-representation~1]
def injective(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>) -> Descriptor.Injective(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),code(V,E,F,S,A,R,shape,decode,evaluate),f):
  l => m => e => e2 => first => second => same =>
    key_of_head(Dependent.Head<F,x => R(Formula.symbol(S,A,R,V,E,decode(x)))>,Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l),Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,m),
      Fiber.indexed_injective(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l,m,e,e2,first,second,same))

# [proof->req~span-representation~1]
def coherent(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +f: Vertex.Box<F>) -> Descriptor.Coherent(Tags.Object<V,E,F,S>,S,A,R,V,E,SourcePacket.packet(V,E,F,S,A,R,shape,decode,evaluate),code(V,E,F,S,A,R,shape,decode,evaluate),f):
  l => m => e => e2 => first => second => same =>
    Fiber.indexed_coherent(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l,m,e,e2,first,second,
      head_of_key(Dependent.Head<F,x => R(Formula.symbol(S,A,R,V,E,decode(x)))>,Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,l),Fiber.head(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,m),same))
