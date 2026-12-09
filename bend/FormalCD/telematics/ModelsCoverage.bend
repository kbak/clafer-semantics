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
import ../../DPGraph/coverage/Family.bend as Family
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Arity.bend as Arity

def role(i: Index.At(2n)) -> Bool:
  match i:
    case Index.ZeroIndex{}: True{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: False{}
        case Index.NextIndex{k}: Index.absurd(Bool,Index.empty(k))

def position(b: Bool) -> Index.At(2n):
  match b:
    case False{}: Index.next(1n,Index.zero(0n))
    case True{}: Index.zero(1n)

def inverse(+i: Index.At(2n)) -> {position(role(i)) == i : Index.At(2n)}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({position(role(i)) == i : Index.At(2n)},Index.empty(k))

def position_role(+b: Bool) -> {role(position(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def injective(+i: Index.At(2n), +j: Index.At(2n), same: {role(i) == role(j) : Bool}) -> {i == j : Index.At(2n)}:
  Equal.trans(Index.At(2n),i,position(role(i)),j,Equal.sym(Index.At(2n),position(role(i)),i,inverse(i)),
    Equal.trans(Index.At(2n),position(role(i)),position(role(j)),j,Equal.cong(Bool,Index.At(2n),position,role(i),role(j),same),inverse(j)))

def member(i: Index.At(2n)) -> Vertex.Code<Integer.Object>:
  BaseFixture.view(role(i))

def family() -> Family.Code<Index.At(2n),Vertex.Box<Bool>,Packet.Carriers(Integer.Object,Index.At(2n),member),i => Unit,i => Unit>:
  Family.Code{i => h => Vertex.Box{Unit{}},i => h => Vertex.Box{role(i)},i => h => h}

# The two literal views partition Comp; their argument positions remain distinct.
# [impl->req~formalcd-figure21-example~1]
def packet() -> Packet.FanIn<Integer.Object,2n>:
  Packet.FanIn{BaseFixture.component(),member,i => Unit,i => Unit,family()}

def vertex(x: Arity.Fan<Index.At(2n)>) -> Vertex.Code<Integer.Object>:
  Packet.fan_vertex(Integer.Object,Index.At(2n),BaseFixture.component(),member,x)

def edge(+i: Index.At(2n)) -> Arrow.Code<Integer.Object>:
  Arrow.Code{member(i),BaseFixture.component(),Unit,Unit,BaseFixture.inclusion(role(i)),Fn.identity(Unit)}

def source(+i: Index.At(2n)) -> {member(i) == vertex(Arity.fan_in_source(2n,i)) : Vertex.Code<Integer.Object>}:
  {==}

def target(+i: Index.At(2n)) -> {BaseFixture.component() == vertex(Arity.fan_in_target(2n,i)) : Vertex.Code<Integer.Object>}:
  {==}

def vertex_valid(+x: Arity.Fan<Index.At(2n)>) -> Vertex.Valid(Integer.Object,vertex(x)):
  match x:
    case Arity.Center{}: BaseFixture.component_valid()
    case Arity.Member{i}: BaseFixture.view_valid(role(i))

# [proof->req~formalcd-figure21-example~1]
def admitted() -> Ambient.Valid(Integer.Object,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet.fan_in_code(Integer.Object,2n,packet())):
  ((x => (vertex(x),{==}),i => (edge(i),({==},(source(i),target(i))))),
   (x => (vertex(x),({==},vertex_valid(x))),i => (edge(i),({==},BaseFixture.inclusion_valid(role(i))))))

def cover_at(+x: Vertex.Box<Bool>) -> Coverage.At(Index.At(2n),Vertex.Box<Bool>,Packet.Carriers(Integer.Object,Index.At(2n),member),Packet.Boxes(Index.At(2n),i => Unit),Packet.Boxes(Index.At(2n),i => Unit),
    Packet.wrap_in(Index.At(2n),Vertex.Box<Bool>,Packet.Carriers(Integer.Object,Index.At(2n),member),i => Unit,i => Unit,family()),x):
  match x:
    case Vertex.Box{b}:
      (position(b),(Vertex.Box{Unit{}},Equal.cong(Bool,Vertex.Box<Bool>,x => Vertex.Box{x},role(position(b)),b,position_role(b))))

# [proof->req~formalcd-figure21-example~1]
def cover() -> Dispatch.cover(Integer.Object,2n,packet()):
  cover_at

# Accepted Q8: disjointness compares targets alone.
# [proof->req~formalcd-figure21-example~1]
def disjoint() -> Dispatch.disjoint(Integer.Object,2n,packet()):
  i => j => h => k => same => injective(i,j,Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{role(i)},Vertex.Box{role(j)},same))

def member_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +i: Index.At(2n)) ->
    {member(i) == VCPacket.vertex(Integer.Object,BaseFixture.packet(served,display,ecu),Bindings.inclusions_member(i)) : Vertex.Code<Integer.Object>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({member(i) == VCPacket.vertex(Integer.Object,BaseFixture.packet(served,display,ecu),Bindings.inclusions_member(i)) : Vertex.Code<Integer.Object>},Index.empty(k))

def vertex_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +x: Arity.Fan<Index.At(2n)>) ->
    {vertex(x) == VCPacket.vertex(Integer.Object,BaseFixture.packet(served,display,ecu),Bindings.inclusions_vertex(x)) : Vertex.Code<Integer.Object>}:
  match x:
    case Arity.Center{}: {==}
    case Arity.Member{i}: member_bound(served,display,ecu,i)

def edge_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +i: Index.At(2n)) ->
    {edge(i) == Model.edge(served,display,ecu,Bindings.inclusions_edge(i)) : Arrow.Code<Integer.Object>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({edge(i) == Model.edge(served,display,ecu,Bindings.inclusions_edge(i)) : Arrow.Code<Integer.Object>},Index.empty(k))

# [proof->req~formalcd-figure21-example~1]
def bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
    Packet.fan_in_code(Integer.Object,2n,packet()),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Bindings.inclusions(),Model.model(served,display,ecu))):
  (x => vertex_bound(served,display,ecu,x),i => edge_bound(served,display,ecu,i))
