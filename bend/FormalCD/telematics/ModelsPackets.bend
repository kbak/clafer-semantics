import Base
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureModel.bend as Model
import ../vc/Shape.bend as Shape
import ../vc/Packet.bend as VCPacket
import ../vc/Graph.bend as Carrier
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../structure/Arrow.bend as Binding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Arity.bend as Arity

# Every unary packet retains the original arrow descriptor and both vertices.
# [impl->req~formalcd-figure21-example~1]
def from_arrow(-U: Data, e: Arrow.Code<U>) -> Packet.Unary<U>:
  match e:
    case Arrow.Code{s,t,H,I,q,key}: Packet.Unary{s,t,Packet.Edge{H,I,q,key}}

def unary(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) -> Packet.Unary<Integer.Object>:
  from_arrow(Integer.Object,Model.edge(served,display,ecu,e))

def map_valid(-U: Data, +e: Arrow.Code<U>) -> Graph.Valid(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Arity.unary(),Ambient.shape(U),Packet.unary_code(U,from_arrow(U,e))):
  match e:
    case Arrow.Code{s,t,H,I,q,key}:
      (x => (Packet.unary_vertex(U,from_arrow(U,Arrow.Code{s,t,H,I,q,key}),x),{==}),
       x => (Arrow.Code{s,t,H,I,q,key},({==},({==},{==}))))

def vertex_valid(-U: Data, +e: Arrow.Code<U>, +x: Arity.Unary, valid: Arrow.Valid(U,e)) -> Vertex.Valid(U,Packet.unary_vertex(U,from_arrow(U,e),x)):
  match e:
    case Arrow.Code{s,t,H,I,q,key}:
      match x:
        case Arity.Source{}:
          match valid:
            case ((sv,tv),rest): sv
        case Arity.Target{}:
          match valid:
            case ((sv,tv),rest): tv

def arrow_eq(-U: Data, +e: Arrow.Code<U>, +x: Unit) -> {e == Packet.unary_edge(U,from_arrow(U,e),x) : Arrow.Code<U>}:
  match e:
    case Arrow.Code{s,t,H,I,q,key}: {==}

def admitted(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) -> Ambient.Valid(Integer.Object,Arity.Unary,Unit,Arity.unary(),Packet.unary_code(Integer.Object,unary(served,display,ecu,e))):
  (map_valid(Integer.Object,Model.edge(served,display,ecu,e)),
   (x => (Packet.unary_vertex(Integer.Object,unary(served,display,ecu,e),x),({==},vertex_valid(Integer.Object,Model.edge(served,display,ecu,e),x,Model.arrow_valid(served,display,ecu,e)))),
    x => (Model.edge(served,display,ecu,e),(arrow_eq(Integer.Object,Model.edge(served,display,ecu,e),x),Model.arrow_valid(served,display,ecu,e)))))

def bound_vertex(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge, +x: Arity.Unary) ->
    {Packet.unary_vertex(Integer.Object,unary(served,display,ecu,e),x) ==
      VCPacket.vertex(Integer.Object,BaseFixture.packet(served,display,ecu),Binding.endpoint(Shape.Node,Carrier.Edge,Carrier.source,Carrier.target,e,x)) : Vertex.Code<Integer.Object>}:
  match e:
    case Carrier.I1{}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}
    case Carrier.I2{}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}
    case Carrier.Server{}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}
    case Carrier.Display{}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}
    case Carrier.Version{}:
      match x:
        case Arity.Source{}: {==}
        case Arity.Target{}: {==}

def bound_edge(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge, +x: Unit) ->
    {Packet.unary_edge(Integer.Object,unary(served,display,ecu,e),x) == Model.edge(served,display,ecu,e) : Arrow.Code<Integer.Object>}:
  match e:
    case Carrier.I1{}: {==}
    case Carrier.I2{}: {==}
    case Carrier.Server{}: {==}
    case Carrier.Display{}: {==}
    case Carrier.Version{}: {==}

# [proof->req~formalcd-figure21-example~1]
def bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Carrier.Edge) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.unary_code(Integer.Object,unary(served,display,ecu,e)),
      Graph.compose(Arity.Unary,Unit,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Binding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),e),Model.model(served,display,ecu))):
  (x => bound_vertex(served,display,ecu,e,x),x => bound_edge(served,display,ecu,e,x))
