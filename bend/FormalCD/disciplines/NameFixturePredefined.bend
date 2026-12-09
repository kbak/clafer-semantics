import Base
import ./NameFixtureBase.bend as F
import ./NameContext.bend as Context
import ./NamePacket.bend as Packet
import ./NameSquare.bend as Square
import ./Name.bend as Law
import ../structure/Name.bend as Text
import ../structure/Metadata.bend as Registry
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/isomorphism/Iso.bend as Iso

# A genuinely realized predefined singleton with canonical text and identity.
def context() -> Context.Code<F.Value,Unit>:
  Context.Code{Fn.Code{F.encode},Fn.Code{u => F.canonical()},Fn.Code{u => Registry.Predefined{Unit{}}}}

def context_valid() -> Context.Valid<F.Value,Unit,context()>:
  Context.Valid{n => (F.encode(n),{==}),u => (F.canonical(),{==}),u => (Registry.Predefined{Unit{}},{==}),
    a => b => same => Equal.cong(String,F.Value,s => F.TextValue{s},Text.text(a),Text.text(b),same),
    a => b => same => Equal.cong(F.Value,String,F.text_value,F.encode(a),F.encode(b),same)}

def registry() -> Registry.Registry<Unit>:
  Registry.Registry{Fn.Code{i => F.canonical()},Fn.Code{i => Registry.Singleton{}}}

def unit_eq(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}: {==}

def point(+u: F.Value) -> Vertex.Code<F.Value>:
  Vertex.Code{Unit,Fn.Code{x => u}}

def point_valid(+u: F.Value) -> Vertex.Valid(F.Value,point(u)):
  Vertex.valid(Unit,F.Value,Fn.Code{x => u},(x => (u,{==}),x => y => eq => unit_eq(x,y)))

def object() -> Vertex.Code<F.Value>:
  point(F.Object{0n})

def text() -> Vertex.Code<F.Value>:
  point(F.encode(F.canonical()))

def q() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,Unit>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def key() -> Fn.Code<Unit,Unit>:
  Fn.Code{x => Unit{}}

def edge(+s: F.Value, +t: F.Value) -> Edge.Edge<F.Value,point(s),point(t)>:
  Edge.Edge{Unit,Unit,q(),key()}

def edge_valid(+s: F.Value, +t: F.Value) -> Arrow.Valid(F.Value,Edge.edge(F.Value,point(s),point(t),edge(s,t))):
  Arrow.admit(F.Value,point(s),point(t),Unit,Unit,q(),key(),point_valid(s),point_valid(t),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),(x => (Unit{},{==}),x => y => same => Ends.Ends{{==},{==}})))

def packet() -> Packet.Code<F.Value>:
  Packet.Code{object(),object(),F.vacant(),F.vacant(),object(),object(),F.vacant(),text(),text(),
    edge(F.encode(F.canonical()),F.encode(F.canonical())),edge(F.Object{0n},F.Object{0n}),F.absent(F.vacant(),object()),edge(F.Object{0n},F.Object{0n}),
    edge(F.Object{0n},F.Object{0n}),F.absent(F.vacant(),object()),F.absent(F.vacant(),F.vacant()),edge(F.Object{0n},F.encode(F.canonical())),edge(F.Object{0n},F.encode(F.canonical()))}

def vertex_valid(v: Shape.NameNode) -> Vertex.Valid(F.Value,Packet.vertex(F.Value,packet(),v)):
  match v:
    case Shape.NClassifier{}: point_valid(F.Object{0n})
    case Shape.NClass{}: point_valid(F.Object{0n})
    case Shape.NMap{}: F.vacant_valid()
    case Shape.NIncl{}: F.vacant_valid()
    case Shape.NPredef{}: point_valid(F.Object{0n})
    case Shape.NSing{}: point_valid(F.Object{0n})
    case Shape.NDom{}: F.vacant_valid()
    case Shape.NStringClass{}: point_valid(F.encode(F.canonical()))
    case Shape.NPredefStr{}: point_valid(F.encode(F.canonical()))

def edge_valid_at(e: Shape.NameEdge) -> Arrow.Valid(F.Value,Packet.edge(F.Value,packet(),e)):
  match e:
    case Shape.NPredefStrIn{}: edge_valid(F.encode(F.canonical()),F.encode(F.canonical()))
    case Shape.NClassIn{}: edge_valid(F.Object{0n},F.Object{0n})
    case Shape.NMapIn{}: F.absent_valid(F.vacant(),object(),F.vacant_valid(),point_valid(F.Object{0n}))
    case Shape.NPredefIn{}: edge_valid(F.Object{0n},F.Object{0n})
    case Shape.NSingIn{}: edge_valid(F.Object{0n},F.Object{0n})
    case Shape.NDomIn{}: F.absent_valid(F.vacant(),object(),F.vacant_valid(),point_valid(F.Object{0n}))
    case Shape.NInclIn{}: F.absent_valid(F.vacant(),F.vacant(),F.vacant_valid(),F.vacant_valid())
    case Shape.NName{}: edge_valid(F.Object{0n},F.encode(F.canonical()))
    case Shape.NPredefName{}: edge_valid(F.Object{0n},F.encode(F.canonical()))

# [proof->req~formalcd-metamodel-examples~1]
def admitted() -> Ambient.Valid(F.Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(F.Value,packet())):
  (Packet.valid(F.Value,packet()),(v => (Packet.vertex(F.Value,packet(),v),({==},vertex_valid(v))),e => (Packet.edge(F.Value,packet(),e),({==},edge_valid_at(e)))))

def owned(+p: F.Value, -u: F.Value, member: Vertex.Contains(F.Value,point(p),u)) -> {p == u : F.Value}:
  match member:
    case (x,eq): eq

def unique(-u: F.Value, -v: F.Value, first: Vertex.Contains(F.Value,object(),u), second: Vertex.Contains(F.Value,object(),v)) -> {u == v : F.Value}:
  Equal.trans(F.Value,u,F.Object{0n},v,Equal.sym(F.Value,F.Object{0n},u,owned(F.Object{0n},u,first)),owned(F.Object{0n},v,second))

def HasIdentifier(a: Registry.Annotation<Unit>) -> Type:
  match a:
    case Registry.NoPredefined{}: Empty
    case Registry.Predefined{i}: Unit

def no_user(-u: F.Value, eq: Context.UserAt(F.Value,Unit,context(),u)) -> Empty:
  %eq : HasIdentifier(_)
  Unit{}

def IsSingleton(k: Registry.PredefinedKind) -> Type:
  match k:
    case Registry.Singleton{}: Unit
    case Registry.Primitive{}: Empty

def no_primitive(-i: Unit, eq: Context.KindAt(Unit,registry(),i,Registry.Primitive{})) -> Empty:
  %eq : IsSingleton(_)
  Unit{}

def H2() -> Data:
  Key.Pullback<Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Unit,Unit,q(),q()>

def q2() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,H2()>:
  Key.composition(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Unit,Unit,q(),q())

def k2() -> Fn.Code<H2(),Pair.LinkPair<Unit,Unit>>:
  Key.pullback_key(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Unit,Unit,Unit,Unit,q(),q(),key(),key())

def H3() -> Data:
  Key.Pullback<Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,q2(),q()>

def q3() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,H3()>:
  Key.composition(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,q2(),q())

def k3() -> Fn.Code<H3(),Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>>:
  Key.pullback_key(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,Pair.LinkPair<Unit,Unit>,Unit,q2(),q(),k2(),key())

def pair_link() -> H2():
  Key.Pullback{Unit{},Unit{},{==}}

def triple_link() -> H3():
  Key.Pullback{pair_link(),Unit{},{==}}

def pair_same(+x: H2(), +y: H2()) -> Key.Same(H2(),Pair.LinkPair<Unit,Unit>,k2(),x,y):
  Key.keys_backward(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Unit,Unit,Unit,Unit,q(),q(),key(),key(),x,y,{==},{==})

def triple_same(+x: H3(), +y: H3()) -> Key.Same(H3(),Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,k3(),x,y):
  Key.keys_backward(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,Pair.LinkPair<Unit,Unit>,Unit,q2(),q(),k2(),key(),x,y,
    pair_same(Key.first(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,q2(),q(),x),Key.first(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,H2(),Unit,q2(),q(),y)),{==})

def related(-x: H3(), -y: H2()) -> Iso.Rel<Vertex.Box<Unit>,Vertex.Box<Unit>,H3(),H2(),q3(),q2(),Iso.Code{x => y => Unit},x,y>:
  Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},{==}}}

# [proof->req~formalcd-metamodel-examples~1]
def raw_restriction() -> Iso.Iso<Vertex.Box<Unit>,Vertex.Box<Unit>,H3(),H2(),Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,Pair.LinkPair<Unit,Unit>,q3(),q2(),k3(),k2()>:
  Iso.Iso{Iso.Code{x => y => Unit},
    x => x2 => (pair_link(),(pair_link(),(related(x,pair_link()),related(x2,pair_link())))),
    y => y2 => (triple_link(),(triple_link(),(related(triple_link(),y),related(triple_link(),y2)))),
    x => x2 => y => y2 => same => first => second => pair_same(y,y2),
    x => x2 => y => y2 => same => first => second => triple_same(x,x2)}

def restriction() -> Square.Restriction(F.Value,packet()):
  raw_restriction()

# [proof->req~formalcd-metamodel-examples~1]
def discipline() -> Law.Discipline<F.Value,Unit,context(),registry(),packet()>:
  Law.Discipline{h => {==},u => member => i => eq => {==},
    u => member => eq => i => reserved => no_user(u,eq),
    u => member => v => other => i => first => second => unique(u,v,member,other),
    (u => member => (member,(Unit{},{==})),u => member => i => eq => member),
    (u => member => (Unit{},owned(F.encode(F.canonical()),u,member)),u => i => eq => (Vertex.Box{Unit{}},eq)),
    (u => member => (member,(Unit{},({==},{==}))),u => member => i => eq => kind => member),
    (u => member => F.eliminate(Vertex.Contains(F.Value,object(),u) & (&i: Unit -> (Context.IdentifierAt(F.Value,Unit,context(),u,i) & Context.KindAt(Unit,registry(),i,Registry.Primitive{}))),F.vacant_member(u,member)),
     u => member => i => eq => kind => F.eliminate(Vertex.Contains(F.Value,F.vacant(),u),no_primitive(i,kind))),
    u => member => F.eliminate(Context.NameAt(F.Value,Unit,context(),u,Text.inclusion()),F.vacant_member(u,member)),restriction()}
