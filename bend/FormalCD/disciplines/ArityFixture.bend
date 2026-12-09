import Base
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ./Descriptor.bend as Descriptor
import ./DescriptorIndex.bend as Index
import ./Arity.bend as Meaning
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/interpretation/Packet.bend as PrimitivePacket
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/predicates/Unary.bend as Unary

# One full diagram family: all argument links may name the same target arrow.
# The arbitrary R carrier includes empty, repeated and infinite source examples.
# [impl->req~formalcd-metamodel-examples~1]
def vertex(text: String) -> Vertex.Code<String>:
  Vertex.Code{Unit,Fn.Code{x => text}}

def constant_span(-R: Data) -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,R>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def packet(-R: Data) -> Packet.Code<String>:
  Packet.Code{vertex("Formula"),vertex("Symbol"),vertex("Map"),vertex("Class"),
    PrimitivePacket.Edge{Unit,Unit,constant_span(Unit),Fn.identity(Unit)},
    PrimitivePacket.Edge{Unit,Unit,constant_span(Unit),Fn.identity(Unit)},
    PrimitivePacket.Edge{R,R,constant_span(R),Fn.identity(R)},
    PrimitivePacket.Edge{Unit,Unit,constant_span(Unit),Fn.identity(Unit)}}

def unit_equal(+a: Unit, +b: Unit) -> {a == b : Unit}:
  match a b:
    case Unit{} Unit{}: {==}

def vertex_valid(+text: String) -> Vertex.Valid(String,vertex(text)):
  Vertex.valid(Unit,String,Fn.Code{x => text},(x => (text,{==}),x => y => same => unit_equal(x,y)))

def span_valid(-R: Data) -> Key.Valid(Vertex.Box<Unit>,Vertex.Box<Unit>,R,R,constant_span(R),Fn.identity(R)):
  ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),
    (Fn.realize_identity(R),x => y => same => Ends.Ends{{==},{==}}))

def arrow_valid(-R: Data, +source: String, +target: String) ->
    Arrow.Valid(String,Arrow.Code{vertex(source),vertex(target),R,R,constant_span(R),Fn.identity(R)}):
  Arrow.admit(String,vertex(source),vertex(target),R,R,constant_span(R),Fn.identity(R),vertex_valid(source),vertex_valid(target),span_valid(R))

def vertex_case(-R: Data, +n: Shape.ArityNode) -> Vertex.Valid(String,Packet.vertex(String,packet(R),n)):
  match n:
    case Shape.AFormula{}: vertex_valid("Formula")
    case Shape.ASignature{}: vertex_valid("Symbol")
    case Shape.AMap{}: vertex_valid("Map")
    case Shape.AClass{}: vertex_valid("Class")

def arrow_case(-R: Data, +e: Shape.ArityEdge) -> Arrow.Valid(String,Packet.edge(String,packet(R),e)):
  match e:
    case Shape.ASo{}: arrow_valid(Unit,"Map","Class")
    case Shape.ATa{}: arrow_valid(Unit,"Map","Class")
    case Shape.AArgs{}: arrow_valid(R,"Formula","Map")
    case Shape.APred{}: arrow_valid(Unit,"Formula","Symbol")

# [proof->req~formalcd-metamodel-examples~1]
def admitted(-R: Data) -> Packet.Admitted(String,packet(R)):
  (n => vertex_case(R,n),e => arrow_case(R,e))

def context() -> Context.Code<String,Unit,Unit,Unit>:
  Context.Code{Fn.Code{x => "Symbol"},Fn.Code{x => "Class"},Fn.Code{x => "Map"}}

def context_valid() -> Context.Valid(String,Unit,Unit,Unit,context()):
  ((x => ("Symbol",{==}),x => y => eq => unit_equal(x,y)),
    ((x => ("Class",{==}),x => y => eq => unit_equal(x,y)),(x => ("Map",{==}),x => y => eq => unit_equal(x,y))))

def vertices(p: Unit) -> Data:
  Unit

def edges(R: Data, p: Unit) -> Data:
  R

def graph(-R: Data) -> Graph.Shape<Unit,R>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def arity(-R: Data, p: Unit) -> Graph.Shape<Unit,R>:
  graph(R)

def candidate(-R: Data) -> Formula.Code<Unit,vertices,edges(R),Unit,Unit>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}}

def candidate_valid(-R: Data) -> Formula.Valid(Unit,vertices,edges(R),arity(R),Unit,Unit,graph(Unit),candidate(R)):
  (x => (Unit{},{==}),e => (Unit{},({==},({==},{==}))))

def descriptor(-R: Data) -> Descriptor.Code<String,Unit,vertices,edges(R),Unit,Unit,packet(R)>:
  Descriptor.Code{Fn.Code{f => Some{candidate(R)}},f => c => i => Some{Vertex.unbox(R,i)}}

def unit_box_equal(+a: Vertex.Box<Unit>, +b: Vertex.Box<Unit>) -> {a == b : Vertex.Box<Unit>}:
  match a b:
    case Vertex.Box{x} Vertex.Box{y}: Equal.cong(Unit,Vertex.Box<Unit>,x => Vertex.Box{x},x,y,unit_equal(x,y))

def args_fiber(-R: Data, +f: Packet.Formulas(String,packet(R)), +r: R) -> Packet.args_Fiber(String,packet(R),f):
  Family.Fiber{Vertex.Box{r},unit_box_equal(Vertex.Box{Unit{}},f)}

def argument(-R: Data, -f: Packet.Formulas(String,packet(R)), l: Packet.args_Fiber(String,packet(R),f)) -> R:
  Vertex.unbox(R,Family.index(Packet.Formulas(String,packet(R)),Packet.Maps(String,packet(R)),Packet.args_Head(String,packet(R)),Packet.args_span(String,packet(R)),f,l))

def forward(-R: Data, -f: Packet.Formulas(String,packet(R)), +l: Packet.args_Fiber(String,packet(R),f)) ->
    &e: R -> (Descriptor.IndexAt(String,Unit,vertices,edges(R),Unit,Unit,packet(R),descriptor(R),f,candidate(R),l,e) & Descriptor.ArgumentValue(String,Unit,vertices,edges(R),Unit,Unit,context(),packet(R),f,candidate(R),l,e)):
  (argument(R,f,l),({==},{==}))

def backward(-R: Data, +f: Packet.Formulas(String,packet(R)), +r: R) ->
    &l: Packet.args_Fiber(String,packet(R),f) -> Descriptor.IndexAt(String,Unit,vertices,edges(R),Unit,Unit,packet(R),descriptor(R),f,candidate(R),l,r):
  (args_fiber(R,f,r),{==})

def injective(-R: Data, -f: Packet.Formulas(String,packet(R)), +l: Packet.args_Fiber(String,packet(R),f), +m: Packet.args_Fiber(String,packet(R),f), -e: R,
    first: Descriptor.IndexAt(String,Unit,vertices,edges(R),Unit,Unit,packet(R),descriptor(R),f,candidate(R),l,e),
    second: Descriptor.IndexAt(String,Unit,vertices,edges(R),Unit,Unit,packet(R),descriptor(R),f,candidate(R),m,e)) ->
    Key.Same(Packet.args_Head(String,packet(R)),Packet.args_Identity(String,packet(R)),Packet.args_key(String,packet(R)),
      Family.index(Packet.Formulas(String,packet(R)),Packet.Maps(String,packet(R)),Packet.args_Head(String,packet(R)),Packet.args_span(String,packet(R)),f,l),
      Family.index(Packet.Formulas(String,packet(R)),Packet.Maps(String,packet(R)),Packet.args_Head(String,packet(R)),Packet.args_span(String,packet(R)),f,m)):
  Equal.cong(R,Vertex.Box<R>,r => Vertex.Box{r},argument(R,f,l),argument(R,f,m),
    Equal.trans(R,argument(R,f,l),e,argument(R,f,m),Index.some_injective(R,argument(R,f,l),e,first),
      Equal.sym(R,argument(R,f,m),e,Index.some_injective(R,argument(R,f,m),e,second))))

# [proof->req~formalcd-metamodel-examples~1]
def at(-R: Data, +f: Packet.Formulas(String,packet(R))) -> Descriptor.ValidAt<String,Unit,vertices,edges(R),Unit,Unit,arity(R),graph(Unit),context(),packet(R),descriptor(R),f>:
  Descriptor.ValidAt{candidate(R),{==},candidate_valid(R),l => forward(R,f,l),e => backward(R,f,e),
    l => m => e => first => second => injective(R,f,l,m,e,first,second),
    Family.Fiber{Vertex.Box{Unit{}},unit_box_equal(Vertex.Box{Unit{}},f)},l => {==}}

# [proof->req~formalcd-metamodel-examples~1]
def meaning(-R: Data) -> Meaning.Meaning<String,Unit,vertices,edges(R),Unit,Unit,arity(R),graph(Unit),context(),packet(R),descriptor(R)>:
  Meaning.Meaning{admitted(R),Vertex.refl(String,vertex("Class")),Vertex.refl(String,vertex("Map")),Vertex.refl(String,vertex("Symbol")),
    e => l => source => {==},e => l => source => {==},f => at(R,f)}

# The explicit inhabitant is precisely what total args additionally needs.
# [proof->req~formalcd-metamodel-examples~1]
def total(-R: Data, +chosen: R) -> Unary.Total(Packet.Formulas(String,packet(R)),Packet.Maps(String,packet(R)),Packet.args_Head(String,packet(R)),Packet.args_span(String,packet(R))):
  f => (Vertex.Box{chosen},unit_box_equal(Vertex.Box{Unit{}},f))

# [proof->req~formalcd-metamodel-examples~1]
def zero_not_total(total: Unary.Total(Packet.Formulas(String,packet(Empty)),Packet.Maps(String,packet(Empty)),Packet.args_Head(String,packet(Empty)),Packet.args_span(String,packet(Empty)))) -> Empty:
  Descriptor.zero_arrow_not_total(String,Unit,vertices,edges(Empty),Unit,Unit,context(),packet(Empty),descriptor(Empty),Vertex.Box{Unit{}},candidate(Empty),e => e,l => forward(Empty,Vertex.Box{Unit{}},l),total)

# This global selector is data on every packet; it asserts no validity there.
def constant_descriptor(+p: Packet.Code<String>) -> Descriptor.Code<String,Unit,vertices,edges(Unit),Unit,Unit,p>:
  Descriptor.Code{Fn.Code{f => Some{candidate(Unit)}},f => c => i => Some{Unit{}}}

def unit_forward(-f: Packet.Formulas(String,packet(Unit)), +l: Packet.args_Fiber(String,packet(Unit),f)) ->
    &e: Unit -> (Descriptor.IndexAt(String,Unit,vertices,edges(Unit),Unit,Unit,packet(Unit),constant_descriptor(packet(Unit)),f,candidate(Unit),l,e) &
      Descriptor.ArgumentValue(String,Unit,vertices,edges(Unit),Unit,Unit,context(),packet(Unit),f,candidate(Unit),l,e)):
  (Unit{},({==},{==}))

def unit_backward(+f: Packet.Formulas(String,packet(Unit)), +e: Unit) ->
    &l: Packet.args_Fiber(String,packet(Unit),f) -> Descriptor.IndexAt(String,Unit,vertices,edges(Unit),Unit,Unit,packet(Unit),constant_descriptor(packet(Unit)),f,candidate(Unit),l,e):
  (args_fiber(Unit,f,Unit{}),Equal.cong(Unit,Maybe<&2,Unit>,x => Some{x},Unit{},e,unit_equal(Unit{},e)))

def unit_injective(-f: Packet.Formulas(String,packet(Unit)), +l: Packet.args_Fiber(String,packet(Unit),f), +m: Packet.args_Fiber(String,packet(Unit),f)) ->
    Key.Same(Packet.args_Head(String,packet(Unit)),Packet.args_Identity(String,packet(Unit)),Packet.args_key(String,packet(Unit)),
      Family.index(Packet.Formulas(String,packet(Unit)),Packet.Maps(String,packet(Unit)),Packet.args_Head(String,packet(Unit)),Packet.args_span(String,packet(Unit)),f,l),
      Family.index(Packet.Formulas(String,packet(Unit)),Packet.Maps(String,packet(Unit)),Packet.args_Head(String,packet(Unit)),Packet.args_span(String,packet(Unit)),f,m)):
  unit_box_equal(Vertex.Box{argument(Unit,f,l)},Vertex.Box{argument(Unit,f,m)})

# [proof->req~formalcd-metamodel-examples~1]
def unit_at(+f: Packet.Formulas(String,packet(Unit))) ->
    Descriptor.ValidAt<String,Unit,vertices,edges(Unit),Unit,Unit,arity(Unit),graph(Unit),context(),packet(Unit),constant_descriptor(packet(Unit)),f>:
  Descriptor.ValidAt{candidate(Unit),{==},candidate_valid(Unit),l => unit_forward(f,l),e => unit_backward(f,e),
    l => m => e => first => second => unit_injective(f,l,m),
    Family.Fiber{Vertex.Box{Unit{}},unit_box_equal(Vertex.Box{Unit{}},f)},l => {==}}

# Nonempty fragment witness for the fixed whole-diagram descriptor selector.
# [proof->req~formalcd-metamodel-examples~1]
def unit_meaning() -> Meaning.Meaning<String,Unit,vertices,edges(Unit),Unit,Unit,arity(Unit),graph(Unit),context(),packet(Unit),constant_descriptor(packet(Unit))>:
  Meaning.Meaning{admitted(Unit),Vertex.refl(String,vertex("Class")),Vertex.refl(String,vertex("Map")),Vertex.refl(String,vertex("Symbol")),
    e => l => source => {==},e => l => source => {==},f => unit_at(f)}
