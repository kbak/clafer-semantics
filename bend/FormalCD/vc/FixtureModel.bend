import Base
import ./Shape.bend as Shape
import ./Graph.bend as Carrier
import ./Packet.bend as Packet
import ./FixtureBase.bend as Fixture
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient

# The five-arrow target includes display; VC binds only its four actual arrows.
def edge(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, e: Carrier.Edge) -> Arrow.Code<Integer.Object>:
  match e:
    case Carrier.I1{}: Packet.edge(Integer.Object,Fixture.packet(served,display,ecu),Shape.I1{})
    case Carrier.I2{}: Packet.edge(Integer.Object,Fixture.packet(served,display,ecu),Shape.I2{})
    case Carrier.Server{}: Packet.edge(Integer.Object,Fixture.packet(served,display,ecu),Shape.Server{})
    case Carrier.Version{}: Packet.edge(Integer.Object,Fixture.packet(served,display,ecu),Shape.Version{})
    case Carrier.Display{}: Arrow.Code{Fixture.view(True{}),Fixture.view(False{}),Fixture.Server(served),Fixture.Server(served),Fixture.server(Fixture.Server(served)),Fn.identity(Fixture.Server(served))}

# [impl->req~formalcd-vc-semantics~1]
def model(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Code<Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>>:
  Graph.Code{Fn.Code{Packet.vertex(Integer.Object,Fixture.packet(served,display,ecu))},Fn.Code{edge(served,display,ecu)}}

def source_law(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) ->
    {Arrow.source(Integer.Object,edge(served,display,ecu,e)) == Packet.vertex(Integer.Object,Fixture.packet(served,display,ecu),Carrier.source(e)) : Vertex.Code<Integer.Object>}:
  match e:
    case Carrier.I1{}: {==}
    case Carrier.I2{}: {==}
    case Carrier.Server{}: {==}
    case Carrier.Version{}: {==}
    case Carrier.Display{}: {==}

def target_law(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) ->
    {Arrow.target(Integer.Object,edge(served,display,ecu,e)) == Packet.vertex(Integer.Object,Fixture.packet(served,display,ecu),Carrier.target(e)) : Vertex.Code<Integer.Object>}:
  match e:
    case Carrier.I1{}: {==}
    case Carrier.I2{}: {==}
    case Carrier.Server{}: {==}
    case Carrier.Version{}: {==}
    case Carrier.Display{}: {==}

# [proof->req~formalcd-vc-semantics~1]
def valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Valid(Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Ambient.shape(Integer.Object),model(served,display,ecu)):
  (n => (Packet.vertex(Integer.Object,Fixture.packet(served,display,ecu),n),{==}),
    e => (edge(served,display,ecu,e),({==},(source_law(served,display,ecu,e),target_law(served,display,ecu,e)))))

def reverse_valid(+served: Bool) -> Arrow.Valid(Integer.Object,Arrow.Code{Fixture.view(True{}),Fixture.view(False{}),Fixture.Server(served),Fixture.Server(served),Fixture.server(Fixture.Server(served)),Fn.identity(Fixture.Server(served))}):
  Arrow.admit(Integer.Object,Fixture.view(True{}),Fixture.view(False{}),Fixture.Server(served),Fixture.Server(served),Fixture.server(Fixture.Server(served)),Fn.identity(Fixture.Server(served)),Fixture.view_valid(True{}),Fixture.view_valid(False{}),
    Fixture.key_valid(Vertex.Box<Unit>,Vertex.Box<Unit>,Fixture.Server(served),Fixture.server(Fixture.Server(served)),(x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==}))))

def arrow_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) -> Arrow.Valid(Integer.Object,edge(served,display,ecu,e)):
  match e:
    case Carrier.I1{}: Fixture.inclusion_valid(True{})
    case Carrier.I2{}: Fixture.inclusion_valid(False{})
    case Carrier.Server{}: Fixture.server_valid(Fixture.Server(served))
    case Carrier.Version{}: Fixture.version_valid(display,ecu)
    case Carrier.Display{}: reverse_valid(served)

# [proof->req~formalcd-vc-semantics~1]
def admitted(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Ambient.Valid(Integer.Object,Shape.Node,Carrier.Edge,Carrier.shape(),model(served,display,ecu)):
  (valid(served,display,ecu),
    (n => (Packet.vertex(Integer.Object,Fixture.packet(served,display,ecu),n),({==},Fixture.vertex_valid(served,display,ecu,n))),
     e => (edge(served,display,ecu,e),({==},arrow_valid(served,display,ecu,e)))))

def bound_edge(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Shape.Edge) ->
    {edge(served,display,ecu,Carrier.binding_edge(e)) == Packet.edge(Integer.Object,Fixture.packet(served,display,ecu),e) : Arrow.Code<Integer.Object>}:
  match e:
    case Shape.Server{}: {==}
    case Shape.I1{}: {==}
    case Shape.I2{}: {==}
    case Shape.Version{}: {==}

# Every bound vertex and arrow agrees with the packet tested by Raw.Meaning.
# [proof->req~formalcd-vc-semantics~1]
def bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
    Graph.compose(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.binding(),model(served,display,ecu)),Packet.binding(Integer.Object,Fixture.packet(served,display,ecu))):
  (n => {==},e => bound_edge(served,display,ecu,e))
