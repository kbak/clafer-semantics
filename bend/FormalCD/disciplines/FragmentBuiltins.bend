import Base
import ./ArityFixture.bend as Fixture
import ./ArityPacket.bend as ArityPacket
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/bagkeys/Members.bend as Members
import ../../DPGraph/span/Span.bend as Raw

# Literal full bindings for Key(args,pred) and the separate Total(args) law.
def key_target(i: Index.At(2n)) -> Shape.ArityNode:
  match i:
    case Index.ZeroIndex{}: Shape.AMap{}
    case Index.NextIndex{j}: Shape.ASignature{}

def key_vertex(v: Arity.Fan<Index.At(2n)>) -> Shape.ArityNode:
  match v:
    case Arity.Center{}: Shape.AFormula{}
    case Arity.Member{i}: key_target(i)

def key_edge(i: Index.At(2n)) -> Shape.ArityEdge:
  match i:
    case Index.ZeroIndex{}: Shape.AArgs{}
    case Index.NextIndex{j}: Shape.APred{}

def key_binding() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge>:
  Graph.Code{Fn.Code{key_vertex},Fn.Code{key_edge}}

def key_edge_valid(+i: Index.At(2n)) -> Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Arity.fan_out(2n),Shape.arity_shape(),key_binding(),i):
  match i:
    case Index.ZeroIndex{}: (Shape.AArgs{},({==},({==},{==})))
    case Index.NextIndex{j}: (Shape.APred{},({==},({==},{==})))

# [proof->req~formalcd-metamodel-examples~1]
def key_binding_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Arity.fan_out(2n),Shape.arity_shape(),key_binding()):
  (v => (key_vertex(v),{==}),i => key_edge_valid(i))

def total_vertex(v: Arity.Unary) -> Shape.ArityNode:
  match v:
    case Arity.Source{}: Shape.AFormula{}
    case Arity.Target{}: Shape.AMap{}

def total_binding() -> Graph.Code<Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge>:
  Graph.Code{Fn.Code{total_vertex},Fn.Code{x => Shape.AArgs{}}}

def total_edge_valid(+u: Unit) -> Graph.EdgeAt(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Arity.unary(),Shape.arity_shape(),total_binding(),u):
  match u:
    case Unit{}: (Shape.AArgs{},({==},({==},{==})))

# [proof->req~formalcd-metamodel-examples~1]
def total_binding_valid() -> Graph.Valid(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Arity.unary(),Shape.arity_shape(),total_binding()):
  (v => (total_vertex(v),{==}),u => total_edge_valid(u))

def model_code() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>>:
  ArityPacket.binding(String,Fixture.packet(Unit))

def members(i: Index.At(2n)) -> Vertex.Code<String>:
  match i:
    case Index.ZeroIndex{}: Fixture.vertex("Map")
    case Index.NextIndex{j}: Fixture.vertex("Symbol")

def heads(i: Index.At(2n)) -> Data:
  Unit

def target(i: Index.At(2n), x: Unit) -> Vertex.Carrier(String,members(i)):
  match i:
    case Index.ZeroIndex{}: Vertex.Box{Unit{}}
    case Index.NextIndex{j}: Vertex.Box{Unit{}}

def family() -> Members.Code<Index.At(2n),Vertex.Box<Unit>,Packet.Carriers(String,Index.At(2n),members),heads,heads>:
  Members.Code{i => x => Vertex.Box{Unit{}},target,i => x => x}

def key_packet() -> Packet.FanOut<String,2n>:
  Packet.FanOut{Fixture.vertex("Formula"),members,heads,heads,family()}

def key_code() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<String>,Arrow.Code<String>>:
  Packet.fan_out_code(String,2n,key_packet())

def key_arrow(i: Index.At(2n)) -> Arrow.Code<String>:
  match i:
    case Index.ZeroIndex{}: Arrow.Code{Fixture.vertex("Formula"),Fixture.vertex("Map"),Unit,Unit,Fixture.constant_span(Unit),Fn.identity(Unit)}
    case Index.NextIndex{j}: Arrow.Code{Fixture.vertex("Formula"),Fixture.vertex("Symbol"),Unit,Unit,Fixture.constant_span(Unit),Fn.identity(Unit)}

def key_code_edge(+i: Index.At(2n)) -> Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<String>,Arrow.Code<String>,Arity.fan_out(2n),Ambient.shape(String),key_code(),i):
  match i:
    case Index.ZeroIndex{}: (key_arrow(i),({==},({==},{==})))
    case Index.NextIndex{j}: (key_arrow(i),({==},({==},{==})))

def member_admitted(+i: Index.At(2n)) -> Ambient.VertexAt(String,Arity.Fan<Index.At(2n)>,Fn.Code{Packet.fan_vertex(String,Index.At(2n),Fixture.vertex("Formula"),members)},Arity.Member{i}):
  match i:
    case Index.ZeroIndex{}: (Fixture.vertex("Map"),({==},Fixture.vertex_valid("Map")))
    case Index.NextIndex{j}: (Fixture.vertex("Symbol"),({==},Fixture.vertex_valid("Symbol")))

def key_vertex_admitted(+v: Arity.Fan<Index.At(2n)>) -> Ambient.VertexAt(String,Arity.Fan<Index.At(2n)>,Fn.Code{Packet.fan_vertex(String,Index.At(2n),Fixture.vertex("Formula"),members)},v):
  match v:
    case Arity.Center{}: (Fixture.vertex("Formula"),({==},Fixture.vertex_valid("Formula")))
    case Arity.Member{i}: member_admitted(i)

def key_arrow_admitted(+i: Index.At(2n)) -> Ambient.ArrowAt(String,Index.At(2n),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<String>,Arrow.Code<String>,key_code()),i):
  match i:
    case Index.ZeroIndex{}: (key_arrow(i),({==},Fixture.arrow_valid(Unit,"Formula","Map")))
    case Index.NextIndex{j}: (key_arrow(i),({==},Fixture.arrow_valid(Unit,"Formula","Symbol")))

def key_admitted() -> Ambient.Valid(String,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),key_code()):
  ((v => (Packet.fan_vertex(String,Index.At(2n),Fixture.vertex("Formula"),members,v),{==}),i => key_code_edge(i)),
    (v => key_vertex_admitted(v),i => key_arrow_admitted(i)))

# Literal bag equality suffices: there is only one formula object here. The
# two actual argument spans remain distinct family components with their keys.
def literal_key() -> Dispatch.key(String,2n,key_packet()):
  a => b => bags => Fixture.unit_box_equal(a,b)

def key_member_same(+i: Index.At(2n)) -> {members(i) == ArityPacket.vertex(String,Fixture.packet(Unit),key_target(i)) : Vertex.Code<String>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}: {==}

def key_vertex_same(+v: Arity.Fan<Index.At(2n)>) -> {Packet.fan_vertex(String,Index.At(2n),Fixture.vertex("Formula"),members,v) == ArityPacket.vertex(String,Fixture.packet(Unit),key_vertex(v)) : Vertex.Code<String>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{i}: key_member_same(i)

def actual_arrow(+i: Index.At(2n)) -> Arrow.Code<String>:
  Arrow.Code{Fixture.vertex("Formula"),members(i),Unit,Unit,
    Members.member(Index.At(2n),Vertex.Box<Unit>,Packet.Carriers(String,Index.At(2n),members),heads,heads,family(),i),
    Members.key(Index.At(2n),Vertex.Box<Unit>,Packet.Carriers(String,Index.At(2n),members),heads,heads,family(),i)}

def key_arrow_same(+i: Index.At(2n)) -> {actual_arrow(i) == ArityPacket.edge(String,Fixture.packet(Unit),key_edge(i)) : Arrow.Code<String>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}: {==}

# [proof->req~formalcd-metamodel-examples~1]
def key() -> Concrete.Meaning(String,Vocabulary.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,key_binding(),model_code())):
  Concrete.respects(String)(Vocabulary.KeyFamily{2n},key_code(),
    Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,key_binding(),model_code()),
    (v => key_vertex_same(v),i => key_arrow_same(i)),
    Concrete.introduce(String,Vocabulary.KeyFamily{2n},key_packet(),key_admitted(),literal_key()))

def total_packet() -> Packet.Unary<String>:
  Packet.Unary{Fixture.vertex("Formula"),Fixture.vertex("Map"),Packet.Edge{Unit,Unit,Fixture.constant_span(Unit),Fn.identity(Unit)}}

def total_code() -> Graph.Code<Arity.Unary,Unit,Vertex.Code<String>,Arrow.Code<String>>:
  Packet.unary_code(String,total_packet())

def total_vertex_admitted(+v: Arity.Unary) -> Ambient.VertexAt(String,Arity.Unary,Fn.Code{Packet.unary_vertex(String,total_packet())},v):
  match v:
    case Arity.Source{}: (Fixture.vertex("Formula"),({==},Fixture.vertex_valid("Formula")))
    case Arity.Target{}: (Fixture.vertex("Map"),({==},Fixture.vertex_valid("Map")))

def total_admitted() -> Ambient.Valid(String,Arity.Unary,Unit,Arity.unary(),total_code()):
  ((v => (Packet.unary_vertex(String,total_packet(),v),{==}),u => (Packet.unary_edge(String,total_packet(),u),({==},({==},{==})))),
    (v => total_vertex_admitted(v),u => (Packet.unary_edge(String,total_packet(),u),({==},Fixture.arrow_valid(Unit,"Formula","Map")))))

def total_vertex_same(+v: Arity.Unary) -> {Packet.unary_vertex(String,total_packet(),v) == ArityPacket.vertex(String,Fixture.packet(Unit),total_vertex(v)) : Vertex.Code<String>}:
  match v:
    case Arity.Source{}: {==}
    case Arity.Target{}: {==}

# [proof->req~formalcd-metamodel-examples~1]
def total() -> Concrete.Meaning(String,Vocabulary.Total{},Graph.compose(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,total_binding(),model_code())):
  Concrete.respects(String)(Vocabulary.Total{},total_code(),
    Graph.compose(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,total_binding(),model_code()),
    (v => total_vertex_same(v),u => {==}),
    Concrete.introduce(String,Vocabulary.Total{},total_packet(),total_admitted(),Fixture.total(Unit,Unit{})))
