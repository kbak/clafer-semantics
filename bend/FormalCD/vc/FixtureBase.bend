import Base
import ./Shape.bend as Shape
import ./Packet.bend as Packet
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../integer/Realization.bend as Realization
import ../integer/Singleton.bend as Singleton
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Fixture.bend as Logic

def object(b: Bool) -> Integer.Object:
  match b:
    case False{}: Integer.Other{0n}
    case True{}: Integer.Other{1n}

def is_ecu(x: Integer.Object) -> Bool:
  match x:
    case Integer.Number{n}: False{}
    case Integer.Other{k}: Nat.is_eq(k,1n)

def object_injective(+a: Bool, +b: Bool, same: {object(a) == object(b) : Integer.Object}) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: Logic.absurd({False{} == True{} : Bool},Logic.false_true(Equal.cong(Integer.Object,Bool,is_ecu,object(False{}),object(True{}),same)))
    case True{} False{}: Logic.absurd({True{} == False{} : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Integer.Object,Bool,is_ecu,object(True{}),object(False{}),same))))

def component() -> Vertex.Code<Integer.Object>:
  Vertex.Code{Bool,Fn.Code{object}}

def view(+b: Bool) -> Vertex.Code<Integer.Object>:
  Singleton.singleton(Integer.Object,object(b))

def component_valid() -> Vertex.Valid(Integer.Object,component()):
  Vertex.valid(Bool,Integer.Object,Fn.Code{object},(b => (object(b),{==}),object_injective))

def view_valid(+b: Bool) -> Vertex.Valid(Integer.Object,view(b)):
  Singleton.singleton_valid(Integer.Object,object(b))

def pick(+display: Z.Integer, +ecu: Z.Integer, b: Bool) -> Z.Integer:
  match b:
    case False{}: display
    case True{}: ecu

def Server(served: Bool) -> Data:
  match served:
    case False{}: Empty
    case True{}: Unit

def server(-H: Data) -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,H>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def inclusion(+b: Bool) -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Bool>,Unit>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{b}}}

def version(+display: Z.Integer, +ecu: Z.Integer) -> Raw.Code<Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool>:
  Raw.Code{Fn.Code{b => Vertex.Box{b}},Fn.Code{b => Vertex.Box{pick(display,ecu,b)}}}

def wide_version(+display: Z.Integer, +ecu: Z.Integer) -> Raw.Code<Vertex.Box<Bool>,Vertex.Box<Integer.Object>,Bool>:
  Raw.Code{Fn.Code{b => Vertex.Box{b}},Fn.Code{b => Vertex.Box{Integer.encode(pick(display,ecu,b))}}}

# The integer vertex contains every encoded integer, with no finite cut-off.
# [impl->req~formalcd-vc-semantics~1]
def packet(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Packet.Code<Integer.Object>:
  Packet.Code{component(),view(True{}),view(False{}),Realization.domain(Integer.Object,Integer.realization()),
    Edge.Edge{Server(served),Server(served),server(Server(served)),Fn.identity(Server(served))},
    Edge.Edge{Unit,Unit,inclusion(True{}),Fn.identity(Unit)},Edge.Edge{Unit,Unit,inclusion(False{}),Fn.identity(Unit)},
    Edge.Edge{Bool,Bool,version(display,ecu),Fn.identity(Bool)}}

# This otherwise admitted packet deliberately includes nonintegers in Int.
def wide_packet(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Packet.Code<Integer.Object>:
  Packet.Code{component(),view(True{}),view(False{}),Integer.all(),
    Edge.Edge{Server(served),Server(served),server(Server(served)),Fn.identity(Server(served))},
    Edge.Edge{Unit,Unit,inclusion(True{}),Fn.identity(Unit)},Edge.Edge{Unit,Unit,inclusion(False{}),Fn.identity(Unit)},
    Edge.Edge{Bool,Bool,wide_version(display,ecu),Fn.identity(Bool)}}

def respect(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, +x: H, +y: H, +same: {x == y : H}) -> Ends.Ends<A,B,H,H,q,q,x,y>:
  match q:
    case Raw.Code{Fn.Code{source},Fn.Code{target}}:
      Ends.Ends{Equal.cong(H,A,source,x,y,same),Equal.cong(H,B,target,x,y,same)}

def key_valid(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, valid: Raw.Valid(A,B,H,q)) -> Key.Valid(A,B,H,H,q,Fn.identity(H)):
  (valid,(Fn.realize_identity(H),x => y => same => respect(A,B,H,q,x,y,same)))

def server_valid(-H: Data) -> Arrow.Valid(Integer.Object,Arrow.Code{view(False{}),view(True{}),H,H,server(H),Fn.identity(H)}):
  Arrow.admit(Integer.Object,view(False{}),view(True{}),H,H,server(H),Fn.identity(H),view_valid(False{}),view_valid(True{}),
    key_valid(Vertex.Box<Unit>,Vertex.Box<Unit>,H,server(H),(x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==}))))

def inclusion_valid(+b: Bool) -> Arrow.Valid(Integer.Object,Arrow.Code{view(b),component(),Unit,Unit,inclusion(b),Fn.identity(Unit)}):
  Arrow.admit(Integer.Object,view(b),component(),Unit,Unit,inclusion(b),Fn.identity(Unit),view_valid(b),component_valid(),
    key_valid(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,inclusion(b),(x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{b},{==}))))

def version_valid(+display: Z.Integer, +ecu: Z.Integer) -> Arrow.Valid(Integer.Object,Arrow.Code{component(),Realization.domain(Integer.Object,Integer.realization()),Bool,Bool,version(display,ecu),Fn.identity(Bool)}):
  Arrow.admit(Integer.Object,component(),Realization.domain(Integer.Object,Integer.realization()),Bool,Bool,version(display,ecu),Fn.identity(Bool),component_valid(),Realization.domain_valid(Integer.Object,Integer.realization(),Integer.valid()),
    key_valid(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,version(display,ecu),(b => (Vertex.Box{b},{==}),b => (Vertex.Box{pick(display,ecu,b)},{==}))))

def wide_version_valid(+display: Z.Integer, +ecu: Z.Integer) -> Arrow.Valid(Integer.Object,Arrow.Code{component(),Integer.all(),Bool,Bool,wide_version(display,ecu),Fn.identity(Bool)}):
  Arrow.admit(Integer.Object,component(),Integer.all(),Bool,Bool,wide_version(display,ecu),Fn.identity(Bool),component_valid(),Integer.all_valid(),
    key_valid(Vertex.Box<Bool>,Vertex.Box<Integer.Object>,Bool,wide_version(display,ecu),(b => (Vertex.Box{b},{==}),b => (Vertex.Box{Integer.encode(pick(display,ecu,b))},{==}))))

def vertex_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +n: Shape.Node) -> Vertex.Valid(Integer.Object,Packet.vertex(Integer.Object,packet(served,display,ecu),n)):
  match n:
    case Shape.Comp{}: component_valid()
    case Shape.ECU{}: view_valid(True{})
    case Shape.Display{}: view_valid(False{})
    case Shape.Int{}: Realization.domain_valid(Integer.Object,Integer.realization(),Integer.valid())

def edge_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Shape.Edge) -> Arrow.Valid(Integer.Object,Packet.edge(Integer.Object,packet(served,display,ecu),e)):
  match e:
    case Shape.Server{}: server_valid(Server(served))
    case Shape.I1{}: inclusion_valid(True{})
    case Shape.I2{}: inclusion_valid(False{})
    case Shape.Version{}: version_valid(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def admitted(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Packet.Admitted(Integer.Object,packet(served,display,ecu)):
  (n => vertex_valid(served,display,ecu,n),e => edge_valid(served,display,ecu,e))

def wide_vertex_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +n: Shape.Node) -> Vertex.Valid(Integer.Object,Packet.vertex(Integer.Object,wide_packet(served,display,ecu),n)):
  match n:
    case Shape.Comp{}: component_valid()
    case Shape.ECU{}: view_valid(True{})
    case Shape.Display{}: view_valid(False{})
    case Shape.Int{}: Integer.all_valid()

def wide_edge_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +e: Shape.Edge) -> Arrow.Valid(Integer.Object,Packet.edge(Integer.Object,wide_packet(served,display,ecu),e)):
  match e:
    case Shape.Server{}: server_valid(Server(served))
    case Shape.I1{}: inclusion_valid(True{})
    case Shape.I2{}: inclusion_valid(False{})
    case Shape.Version{}: wide_version_valid(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def wide_admitted(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Packet.Admitted(Integer.Object,wide_packet(served,display,ecu)):
  (n => wide_vertex_valid(served,display,ecu,n),e => wide_edge_valid(served,display,ecu,e))
