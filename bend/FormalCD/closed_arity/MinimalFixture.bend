import Base
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../canonical_arities/Context.bend as Context
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberArity.bend as Arity
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../encoding/Functions.bend as Functions
import ../encoding/Arguments.bend as Arguments
import ../realization/Arguments.bend as Exact
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/family/Dependent.bend as Dependent

def vertices(s: Unit) -> Data:
  Unit

def edges(s: Unit) -> Data:
  Unit

def shape() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def arity(s: Unit) -> Graph.Shape<Unit,Unit>:
  shape()

def endpoints() -> Graph.ShapeValid(Unit,Unit,shape()):
  (x => (Unit{},{==}),x => (Unit{},{==}))

def decode(f: Empty) -> Formula.Code<Unit,vertices,edges,Unit,Unit>:
  Logic.absurd(Formula.Code<Unit,vertices,edges,Unit,Unit>,f)

def evaluate(f: Empty,i: Unit) -> Unit:
  Logic.absurd(Unit,f)

def formulas() -> Fn.Realizes(Empty,Formula.Code<Unit,vertices,edges,Unit,Unit>,Fn.Code{decode}):
  f => (decode(f),{==})

def argument_target(+f: Empty,+i: Unit) -> Fn.At(Unit,Unit,Graph.edge_code(Unit,Unit,Unit,Unit,Formula.binding(Unit,vertices,edges,Unit,Unit,decode(f))),i,evaluate(f,i)):
  match f:

def arguments() -> Exact.Exact<Empty,Unit,vertices,edges,Unit,Unit,decode,evaluate>:
  Exact.Exact{f => i => (evaluate(f,i),{==}),argument_target}

def Ambient() -> Data:
  Tags.Object<Unit,Unit,Empty,Unit>

# The sole original map has two distinct so link identities in this packet.
# Its formula extent is empty. No Total(args) or SingleValued(so) is assumed.
def span() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,Bool>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def canonical() -> Packet.Code<Ambient()>:
  Canonical.packet(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate)

def packet() -> Packet.Code<Ambient()>:
  Packet.Code{Basic.formulas(Unit,Unit,Empty,Unit),Basic.symbols(Unit,Unit,Empty,Unit),Basic.maps(Unit,Unit,Empty,Unit),Basic.classes(Unit,Unit,Empty,Unit),
    Edge.Edge{Bool,Bool,span(),Fn.identity(Bool)},
    Canonical.function(Ambient(),Basic.maps(Unit,Unit,Empty,Unit),Basic.classes(Unit,Unit,Empty,Unit),Functions.boxed(Unit,Unit,Functions.target(Unit,Unit,shape()))),
    Edge.Edge{Dependent.Head<Empty,f => Unit>,Dependent.Head<Empty,f => Unit>,Arguments.span(Empty,Unit,f => Unit,evaluate),Fn.identity(Dependent.Head<Empty,f => Unit>)},
    Canonical.function(Ambient(),Basic.formulas(Unit,Unit,Empty,Unit),Basic.symbols(Unit,Unit,Empty,Unit),Functions.boxed(Empty,Unit,Functions.predicate(Empty,Unit,vertices,edges,Unit,Unit,decode)))}

def duplicate_valid() -> Arrow.Valid(Ambient(),Packet.edge(Ambient(),packet(),Shape.ASo{})):
  Arrow.admit(Ambient(),Basic.maps(Unit,Unit,Empty,Unit),Basic.classes(Unit,Unit,Empty,Unit),Bool,Bool,span(),Fn.identity(Bool),Basic.maps_valid(Unit,Unit,Empty,Unit),Basic.classes_valid(Unit,Unit,Empty,Unit),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),(x => (x,{==}),x => y => same => Ends.Ends{{==},{==}})))

def edge_valid(+e: Shape.ArityEdge) -> Arrow.Valid(Ambient(),Packet.edge(Ambient(),packet(),e)):
  match e:
    case Shape.ASo{}: duplicate_valid()
    case Shape.ATa{}: Structural.edge_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,endpoints(),formulas(),arguments(),e)
    case Shape.AArgs{}: Structural.edge_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,endpoints(),formulas(),arguments(),e)
    case Shape.APred{}: Structural.edge_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,endpoints(),formulas(),arguments(),e)

def vertex_valid(+n: Shape.ArityNode) -> Vertex.Valid(Ambient(),Packet.vertex(Ambient(),packet(),n)):
  match n:
    case Shape.AFormula{}: Structural.vertex_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,n)
    case Shape.ASignature{}: Structural.vertex_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,n)
    case Shape.AMap{}: Structural.vertex_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,n)
    case Shape.AClass{}: Structural.vertex_valid(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate,n)

# [proof->req~setmap-semantic-graph~1]
def admitted() -> Packet.Admitted(Ambient(),packet()):
  (vertex_valid,edge_valid)

def unit_eq(+x: Unit) -> {Unit{} == x : Unit}:
  match x:
    case Unit{}: {==}

def sources() -> Arity.Sources(Ambient(),Unit,Unit,Unit,shape(),Context.code(Unit,Unit,Empty,Unit),packet()):
  e => l => same => {==}

def no_formula(f: Packet.Formulas(Ambient(),packet())) -> Empty:
  Vertex.unbox(Empty,f)

# This is the original full discipline at Missing; all remaining obligations
# are retained. Its empty formula extent discharges only the per-formula field.
# [proof->req~formalcd-metamodel-disciplines~1]
def missing() -> Arity.Meaning<Ambient(),Unit,vertices,edges,Unit,Unit,arity,shape(),Context.code(Unit,Unit,Empty,Unit),packet(),Descriptor.missing(Ambient(),Unit,vertices,edges,Unit,Unit,packet())>:
  Arity.Meaning{admitted(),Structural.classes(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate),Structural.maps(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate),Structural.symbols(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate),sources(),Structural.targets(Unit,Unit,Empty,Unit,vertices,edges,shape(),decode,evaluate),
    f => Logic.absurd(Descriptor.ValidAt<Ambient(),Unit,vertices,edges,Unit,Unit,arity,shape(),Context.code(Unit,Unit,Empty,Unit),packet(),Descriptor.missing(Ambient(),Unit,vertices,edges,Unit,Unit,packet()),f>,no_formula(f))}
