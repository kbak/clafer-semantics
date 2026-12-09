import Base
import ./Bindings.bend as Bindings
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureModel.bend as Model
import ../vc/Packet.bend as VCPacket
import ../vc/Shape.bend as Shape
import ../vc/Graph.bend as Carrier
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/isomorphism/Iso.bend as Iso

# Server and display share the original link key, with their legs interchanged.
# [impl->req~formalcd-figure21-example~1]
def packet(+served: Bool) -> Packet.Opposite<Integer.Object>:
  Packet.Opposite{BaseFixture.view(False{}),BaseFixture.view(True{}),
    Packet.Edge{BaseFixture.Server(served),BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served)),Fn.identity(BaseFixture.Server(served))},
    Packet.Edge{BaseFixture.Server(served),BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served)),Fn.identity(BaseFixture.Server(served))}}

# [proof->req~formalcd-figure21-example~1]
def inverse(+served: Bool) -> Dispatch.inverse(Integer.Object,packet(served)):
  Iso.refl(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served))))

def source(+served: Bool, +e: Bool) ->
    {Arrow.source(Integer.Object,Packet.opposite_edge(Integer.Object,packet(served),e)) == Packet.opposite_vertex(Integer.Object,packet(served),Arity.opposite_source(e)) : Vertex.Code<Integer.Object>}:
  match e:
    case False{}: {==}
    case True{}: {==}

def target(+served: Bool, +e: Bool) ->
    {Arrow.target(Integer.Object,Packet.opposite_edge(Integer.Object,packet(served),e)) == Packet.opposite_vertex(Integer.Object,packet(served),Arity.opposite_target(e)) : Vertex.Code<Integer.Object>}:
  match e:
    case False{}: {==}
    case True{}: {==}

def vertex_valid(+served: Bool, +v: Arity.Opposite) -> Vertex.Valid(Integer.Object,Packet.opposite_vertex(Integer.Object,packet(served),v)):
  match v:
    case Arity.Left{}: BaseFixture.view_valid(False{})
    case Arity.Right{}: BaseFixture.view_valid(True{})

def edge_valid(+served: Bool, +e: Bool) -> Arrow.Valid(Integer.Object,Packet.opposite_edge(Integer.Object,packet(served),e)):
  match e:
    case False{}: BaseFixture.server_valid(BaseFixture.Server(served))
    case True{}: Model.reverse_valid(served)

# [proof->req~formalcd-figure21-example~1]
def admitted(+served: Bool) -> Ambient.Valid(Integer.Object,Arity.Opposite,Bool,Arity.opposite(),Packet.opposite_code(Integer.Object,packet(served))):
  ((x => (Packet.opposite_vertex(Integer.Object,packet(served),x),{==}),e => (Packet.opposite_edge(Integer.Object,packet(served),e),({==},(source(served,e),target(served,e))))),
   (x => (Packet.opposite_vertex(Integer.Object,packet(served),x),({==},vertex_valid(served,x))),e => (Packet.opposite_edge(Integer.Object,packet(served),e),({==},edge_valid(served,e)))))

def vertex_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +x: Arity.Opposite) ->
    {Packet.opposite_vertex(Integer.Object,packet(served),x) == VCPacket.vertex(Integer.Object,BaseFixture.packet(served,display,ecu),Bindings.opposite_vertex(x)) : Vertex.Code<Integer.Object>}:
  match x:
    case Arity.Left{}: {==}
    case Arity.Right{}: {==}

def edge_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Bool) ->
    {Packet.opposite_edge(Integer.Object,packet(served),e) == Model.edge(served,display,ecu,Bindings.opposite_edge(e)) : Arrow.Code<Integer.Object>}:
  match e:
    case False{}: {==}
    case True{}: {==}

# [proof->req~formalcd-figure21-example~1]
def bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Same(Arity.Opposite,Bool,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
    Packet.opposite_code(Integer.Object,packet(served)),Graph.compose(Arity.Opposite,Bool,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Bindings.opposite(),Model.model(served,display,ecu))):
  (x => vertex_bound(served,display,ecu,x),e => edge_bound(served,display,ecu,e))
