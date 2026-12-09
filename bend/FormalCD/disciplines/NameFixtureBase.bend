import Base
import ../structure/Name.bend as Text
import ../structure/Metadata.bend as Registry
import ./NameContext.bend as Context
import ./NamePacket.bend as Packet
import ./NameSquare.bend as Square
import ./Name.bend as Law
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
import ../metamodel/Shape.bend as Shape

def eliminate(-T: Type, impossible: Empty) -> T:
  match impossible:

def empty_to(-A: Data, impossible: Empty) -> A:
  match impossible:

# An unbounded object component and the complete scalar-string text domain.
type Value is Data:
  Object{+index: Nat}
  TextValue{+text: String}

def object_index(v: Value) -> Nat:
  match v:
    case Object{n}: n
    case TextValue{s}: 0n

def text_value(v: Value) -> String:
  match v:
    case Object{n}: ""
    case TextValue{s}: s

def user() -> Text.Name:
  Text.Name{"User",{==}}

def canonical() -> Text.Name:
  Text.Name{"Single",{==}}

def encode(n: Text.Name) -> Value:
  TextValue{Text.text(n)}

def context() -> Context.Code<Value,Empty>:
  Context.Code{Fn.Code{encode},Fn.Code{u => user()},Fn.Code{u => Registry.NoPredefined{}}}

# [proof->req~formalcd-metamodel-examples~1]
def context_valid() -> Context.Valid<Value,Empty,context()>:
  Context.Valid{n => (encode(n),{==}),u => (user(),{==}),u => (Registry.NoPredefined{},{==}),
    a => b => same => Equal.cong(String,Value,s => TextValue{s},Text.text(a),Text.text(b),same),
    a => b => same => Equal.cong(Value,String,text_value,encode(a),encode(b),same)}

def registry() -> Registry.Registry<Empty>:
  Registry.Registry{Fn.Code{{empty_to(Text.Name) : Empty -> Text.Name}},Fn.Code{{empty_to(Registry.PredefinedKind) : Empty -> Registry.PredefinedKind}}}

def objects() -> Vertex.Code<Value>:
  Vertex.Code{Nat,Fn.Code{n => Object{n}}}

def strings() -> Vertex.Code<Value>:
  Vertex.Code{String,Fn.Code{s => TextValue{s}}}

def vacant() -> Vertex.Code<Value>:
  Vertex.Code{Empty,Fn.Code{{empty_to(Value) : Empty -> Value}}}

def objects_valid() -> Vertex.Valid(Value,objects()):
  Vertex.valid(Nat,Value,Fn.Code{n => Object{n}},(n => (Object{n},{==}),x => y => eq => Equal.cong(Value,Nat,object_index,Object{x},Object{y},eq)))

def strings_valid() -> Vertex.Valid(Value,strings()):
  Vertex.valid(String,Value,Fn.Code{s => TextValue{s}},(s => (TextValue{s},{==}),x => y => eq => Equal.cong(Value,String,text_value,TextValue{x},TextValue{y},eq)))

def vacant_valid() -> Vertex.Valid(Value,vacant()):
  Vertex.valid(Empty,Value,Fn.Code{{empty_to(Value) : Empty -> Value}},(x => eliminate(Fn.RealizationAt(Empty,Value,Fn.Code{{empty_to(Value) : Empty -> Value}},x),x),x => y => eq => eliminate({x == y : Empty},x)))

def absent(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>) -> Edge.Edge<Value,s,t>:
  match s t:
    case Vertex.Code{A,sa} Vertex.Code{B,tb}:
      Edge.Edge{Empty,Empty,Raw.Code{Fn.Code{empty_to(Vertex.Box<A>)},Fn.Code{empty_to(Vertex.Box<B>)}},Fn.identity(Empty)}

def absent_valid(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>, sv: Vertex.Valid(Value,s), tv: Vertex.Valid(Value,t)) -> Arrow.Valid(Value,Edge.edge(Value,s,t,absent(s,t))):
  match s t:
    case Vertex.Code{A,sa} Vertex.Code{B,tb}:
      Arrow.admit(Value,s,t,Empty,Empty,Raw.Code{Fn.Code{{empty_to(Vertex.Carrier(Value,s)) : Empty -> Vertex.Carrier(Value,s)}},Fn.Code{{empty_to(Vertex.Carrier(Value,t)) : Empty -> Vertex.Carrier(Value,t)}}},Fn.identity(Empty),sv,tv,
        ((x => eliminate(Fn.RealizationAt(Empty,Vertex.Carrier(Value,s),Fn.Code{{empty_to(Vertex.Carrier(Value,s)) : Empty -> Vertex.Carrier(Value,s)}},x),x),x => eliminate(Fn.RealizationAt(Empty,Vertex.Carrier(Value,t),Fn.Code{{empty_to(Vertex.Carrier(Value,t)) : Empty -> Vertex.Carrier(Value,t)}},x),x)),(Fn.realize_identity(Empty),x => y => same => eliminate(Ends.Ends<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),Empty,Empty,Raw.Code{Fn.Code{{empty_to(Vertex.Carrier(Value,s)) : Empty -> Vertex.Carrier(Value,s)}},Fn.Code{{empty_to(Vertex.Carrier(Value,t)) : Empty -> Vertex.Carrier(Value,t)}}},Raw.Code{Fn.Code{{empty_to(Vertex.Carrier(Value,s)) : Empty -> Vertex.Carrier(Value,s)}},Fn.Code{{empty_to(Vertex.Carrier(Value,t)) : Empty -> Vertex.Carrier(Value,t)}}},x,y>,x))))

def class_edge() -> Edge.Edge<Value,objects(),objects()>:
  Edge.Edge{Nat,Nat,Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{n}}},Fn.identity(Nat)}

def class_respect(+x: Nat, +y: Nat, +eq: {x == y : Nat}) -> Ends.Ends<Vertex.Box<Nat>,Vertex.Box<Nat>,Nat,Nat,Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{n}}},Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{n}}},x,y>:
  Ends.Ends{Equal.cong(Nat,Vertex.Box<Nat>,n => Vertex.Box{n},x,y,eq),Equal.cong(Nat,Vertex.Box<Nat>,n => Vertex.Box{n},x,y,eq)}

def class_edge_valid() -> Arrow.Valid(Value,Edge.edge(Value,objects(),objects(),class_edge())):
  Arrow.admit(Value,objects(),objects(),Nat,Nat,Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{n}}},Fn.identity(Nat),objects_valid(),objects_valid(),
    ((n => (Vertex.Box{n},{==}),n => (Vertex.Box{n},{==})),(Fn.realize_identity(Nat),x => y => eq => class_respect(x,y,eq))))

def name_edge(+name: Text.Name) -> Edge.Edge<Value,objects(),strings()>:
  Edge.Edge{Nat,Nat,Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{Text.text(name)}}},Fn.identity(Nat)}

def name_edge_valid(+name: Text.Name) -> Arrow.Valid(Value,Edge.edge(Value,objects(),strings(),name_edge(name))):
  Arrow.admit(Value,objects(),strings(),Nat,Nat,Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{Text.text(name)}}},Fn.identity(Nat),objects_valid(),strings_valid(),
    ((n => (Vertex.Box{n},{==}),n => (Vertex.Box{Text.text(name)},{==})),(Fn.realize_identity(Nat),x => y => eq => Ends.Ends{Equal.cong(Nat,Vertex.Box<Nat>,n => Vertex.Box{n},x,y,eq),{==}})))

def packet(+name: Text.Name) -> Packet.Code<Value>:
  Packet.Code{objects(),objects(),vacant(),vacant(),vacant(),vacant(),vacant(),strings(),vacant(),
    absent(vacant(),strings()),class_edge(),absent(vacant(),objects()),absent(vacant(),objects()),
    absent(vacant(),vacant()),absent(vacant(),vacant()),absent(vacant(),vacant()),name_edge(name),absent(vacant(),vacant())}

def vertex_valid(+name: Text.Name, v: Shape.NameNode) -> Vertex.Valid(Value,Packet.vertex(Value,packet(name),v)):
  match v:
    case Shape.NClassifier{}: objects_valid()
    case Shape.NClass{}: objects_valid()
    case Shape.NMap{}: vacant_valid()
    case Shape.NIncl{}: vacant_valid()
    case Shape.NPredef{}: vacant_valid()
    case Shape.NSing{}: vacant_valid()
    case Shape.NDom{}: vacant_valid()
    case Shape.NStringClass{}: strings_valid()
    case Shape.NPredefStr{}: vacant_valid()

def edge_valid(+name: Text.Name, e: Shape.NameEdge) -> Arrow.Valid(Value,Packet.edge(Value,packet(name),e)):
  match e:
    case Shape.NPredefStrIn{}: absent_valid(vacant(),strings(),vacant_valid(),strings_valid())
    case Shape.NClassIn{}: class_edge_valid()
    case Shape.NMapIn{}: absent_valid(vacant(),objects(),vacant_valid(),objects_valid())
    case Shape.NPredefIn{}: absent_valid(vacant(),objects(),vacant_valid(),objects_valid())
    case Shape.NSingIn{}: absent_valid(vacant(),vacant(),vacant_valid(),vacant_valid())
    case Shape.NDomIn{}: absent_valid(vacant(),vacant(),vacant_valid(),vacant_valid())
    case Shape.NInclIn{}: absent_valid(vacant(),vacant(),vacant_valid(),vacant_valid())
    case Shape.NName{}: name_edge_valid(name)
    case Shape.NPredefName{}: absent_valid(vacant(),vacant(),vacant_valid(),vacant_valid())

# Admission is independent of the candidate name's correctness.
# [proof->req~formalcd-metamodel-examples~1]
def admitted(+name: Text.Name) -> Ambient.Valid(Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(Value,packet(name))):
  (Packet.valid(Value,packet(name)),(v => (Packet.vertex(Value,packet(name),v),({==},vertex_valid(name,v))),e => (Packet.edge(Value,packet(name),e),({==},edge_valid(name,e)))))

# [proof->req~formalcd-metamodel-examples~1]
def repeated_names(+n: Nat) -> Law.LinkName(Value,Empty,context(),Packet.edge(Value,packet(user()),Shape.NName{}),Vertex.Box{n}):
  {==}

def NoHead(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>, e: Edge.Edge<Value,s,t>) -> Type:
  match e:
    case Edge.Edge{H,I,q,k}: @+x: H -> Empty

def absent_empty(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>) -> NoHead(s,t,absent(s,t)):
  match s t:
    case Vertex.Code{A,sa} Vertex.Code{B,tb}:
      x => x

def empty_composition(+s: Vertex.Code<Value>, +m: Vertex.Code<Value>, +t: Vertex.Code<Value>,
    e: Edge.Edge<Value,s,m>, f: Edge.Edge<Value,m,t>, empty: NoHead(s,m,e)) -> NoHead(s,t,Square.compose(Value,s,m,t,e,f)):
  match e f:
    case Edge.Edge{H,I,q,k} Edge.Edge{K,J,r,j}:
      p => empty(Key.first(Vertex.Carrier(Value,s),Vertex.Carrier(Value,m),Vertex.Carrier(Value,t),H,K,q,r,p))

def empty_rel_out(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>, -H: Data, -K: Data, -I: Data, -J: Data,
    -q: Raw.Code<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),H>, -r: Raw.Code<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),K>,
    +k: Fn.Code<H,I>, +j: Fn.Code<K,J>, -x: H, -x2: H, -y: K, -y2: K,
    rel: Iso.Rel<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),H,K,q,r,Iso.Code{x => y => Empty},x,y>) -> Key.Same(K,J,j,y,y2):
  match rel:
    case Iso.Rel{Iso.Witness{impossible},ends}: eliminate(Key.Same(K,J,j,y,y2),impossible)

def empty_rel_in(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>, -H: Data, -K: Data, -I: Data, -J: Data,
    -q: Raw.Code<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),H>, -r: Raw.Code<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),K>,
    +k: Fn.Code<H,I>, +j: Fn.Code<K,J>, -x: H, -x2: H, -y: K, -y2: K,
    rel: Iso.Rel<Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),H,K,q,r,Iso.Code{x => y => Empty},x,y>) -> Key.Same(H,I,k,x,x2):
  match rel:
    case Iso.Rel{Iso.Witness{impossible},ends}: eliminate(Key.Same(H,I,k,x,x2),impossible)

def raw_empty_out(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +k: Fn.Code<H,I>, +j: Fn.Code<K,J>, -x: H, -x2: H, -y: K, -y2: K,
    rel: Iso.Rel<A,B,H,K,q,r,Iso.Code{x => y => Empty},x,y>) -> Key.Same(K,J,j,y,y2):
  match rel:
    case Iso.Rel{Iso.Witness{impossible},ends}: eliminate(Key.Same(K,J,j,y,y2),impossible)

def raw_empty_in(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +k: Fn.Code<H,I>, +j: Fn.Code<K,J>, -x: H, -x2: H, -y: K, -y2: K,
    rel: Iso.Rel<A,B,H,K,q,r,Iso.Code{x => y => Empty},x,y>) -> Key.Same(H,I,k,x,x2):
  match rel:
    case Iso.Rel{Iso.Witness{impossible},ends}: eliminate(Key.Same(H,I,k,x,x2),impossible)

def empty_iso(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +k: Fn.Code<H,I>, +j: Fn.Code<K,J>,
    no_e: @+x: H -> Empty, no_f: @+y: K -> Empty) -> Iso.Iso<A,B,H,K,I,J,q,r,k,j>:
  Iso.Iso{Iso.Code{x => y => Empty},
    x => x2 => eliminate(Iso.PairAt(A,B,H,K,q,r,Iso.Code{x => y => Empty},x,x2),no_e(x)),
    y => y2 => eliminate(Iso.BackAt(A,B,H,K,q,r,Iso.Code{x => y => Empty},y,y2),no_f(y)),
    x => x2 => y => y2 => same => first => second => raw_empty_out(A,B,H,K,I,J,q,r,k,j,x,x2,y,y2,first),
    x => x2 => y => y2 => same => first => second => raw_empty_in(A,B,H,K,I,J,q,r,k,j,x,x2,y,y2,first)}

def empty_same(+s: Vertex.Code<Value>, +t: Vertex.Code<Value>, e: Edge.Edge<Value,s,t>, f: Edge.Edge<Value,s,t>,
    no_e: NoHead(s,t,e), no_f: NoHead(s,t,f)) -> Square.Same(Value,s,t,e,f):
  match e f:
    case Edge.Edge{H,I,q,k} Edge.Edge{K,J,r,j}:
      empty_iso(Vertex.Carrier(Value,s),Vertex.Carrier(Value,t),H,K,I,J,q,r,k,j,no_e,no_f)

def predef_span() -> Raw.Code<Vertex.Box<Empty>,Vertex.Box<Nat>,Empty>:
  Raw.Code{Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}},Fn.Code{{empty_to(Vertex.Box<Nat>) : Empty -> Vertex.Box<Nat>}}}

def class_span() -> Raw.Code<Vertex.Box<Nat>,Vertex.Box<Nat>,Nat>:
  Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{n}}}

def names_span() -> Raw.Code<Vertex.Box<Nat>,Vertex.Box<String>,Nat>:
  Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{Text.text(user())}}}

def intermediate() -> Data:
  Key.Pullback<Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span()>

def left_support() -> Data:
  Key.Pullback<Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<String>,intermediate(),Nat,
    Key.composition(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span()),names_span()>

def right_support() -> Data:
  Key.Pullback<Vertex.Box<Empty>,Vertex.Box<Empty>,Vertex.Box<String>,Empty,Empty,
    Raw.Code{Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}},Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}}},
    Raw.Code{Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}},Fn.Code{{empty_to(Vertex.Box<String>) : Empty -> Vertex.Box<String>}}}>

def left_edge() -> Edge.Edge<Value,vacant(),strings()>:
  Square.compose(Value,vacant(),objects(),strings(),Square.compose(Value,vacant(),objects(),objects(),absent(vacant(),objects()),class_edge()),name_edge(user()))

def right_edge() -> Edge.Edge<Value,vacant(),strings()>:
  Square.compose(Value,vacant(),vacant(),strings(),absent(vacant(),vacant()),absent(vacant(),strings()))

def left_empty(+p: left_support()) -> Empty:
  Key.first(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span(),
    Key.first(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<String>,intermediate(),Nat,
      Key.composition(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span()),names_span(),p))

def right_empty(+p: right_support()) -> Empty:
  Key.first(Vertex.Box<Empty>,Vertex.Box<Empty>,Vertex.Box<String>,Empty,Empty,
    Raw.Code{Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}},Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}}},
    Raw.Code{Fn.Code{{empty_to(Vertex.Box<Empty>) : Empty -> Vertex.Box<Empty>}},Fn.Code{{empty_to(Vertex.Box<String>) : Empty -> Vertex.Box<String>}}},p)

def restriction() -> Square.Restriction(Value,packet(user())):
  empty_iso(Vertex.Box<Empty>,Vertex.Box<String>,left_support(),right_support(),Pair.LinkPair<Pair.LinkPair<Empty,Nat>,Nat>,Pair.LinkPair<Empty,Empty>,
    Key.composition(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<String>,intermediate(),Nat,Key.composition(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span()),names_span()),
    Key.composition(Vertex.Box<Empty>,Vertex.Box<Empty>,Vertex.Box<String>,Empty,Empty,Raw.Code{Fn.Code{empty_to(Vertex.Box<Empty>)},Fn.Code{empty_to(Vertex.Box<Empty>)}},Raw.Code{Fn.Code{empty_to(Vertex.Box<Empty>)},Fn.Code{empty_to(Vertex.Box<String>)}}),
    Key.pullback_key(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<String>,intermediate(),Nat,Pair.LinkPair<Empty,Nat>,Nat,
      Key.composition(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,predef_span(),class_span()),names_span(),
      Key.pullback_key(Vertex.Box<Empty>,Vertex.Box<Nat>,Vertex.Box<Nat>,Empty,Nat,Empty,Nat,predef_span(),class_span(),Fn.identity(Empty),Fn.identity(Nat)),Fn.identity(Nat)),
    Key.pullback_key(Vertex.Box<Empty>,Vertex.Box<Empty>,Vertex.Box<String>,Empty,Empty,Empty,Empty,
      Raw.Code{Fn.Code{empty_to(Vertex.Box<Empty>)},Fn.Code{empty_to(Vertex.Box<Empty>)}},Raw.Code{Fn.Code{empty_to(Vertex.Box<Empty>)},Fn.Code{empty_to(Vertex.Box<String>)}},Fn.identity(Empty),Fn.identity(Empty)),left_empty,right_empty)

def vacant_member(-u: Value, member: Vertex.Contains(Value,vacant(),u)) -> Empty:
  match member:
    case (Vertex.Box{impossible},eq): impossible

# The whole unbounded object carrier consists of users, and any two objects may
# share the same name. This proves the complete ten-clause discipline.
# [proof->req~formalcd-metamodel-examples~1]
def discipline() -> Law.Discipline<Value,Empty,context(),registry(),packet(user())>:
  Law.Discipline{h => {==},
    u => member => i => eq => eliminate(Context.CanonicalAt(Value,Empty,context(),registry(),u,i),i),
    u => member => eq => i => reserved => i,
    u => member => v => other => i => first => second => eliminate({u == v : Value},i),
    (u => member => eliminate(Vertex.Contains(Value,objects(),u) & (&i: Empty -> Context.IdentifierAt(Value,Empty,context(),u,i)),vacant_member(u,member)),
     u => member => i => eq => eliminate(Vertex.Contains(Value,vacant(),u),i)),
    (u => member => eliminate(&i: Empty -> Context.RegistryTextAt(Value,Empty,context(),registry(),i,u),vacant_member(u,member)),
     u => i => eq => eliminate(Vertex.Contains(Value,vacant(),u),i)),
    (u => member => eliminate(Vertex.Contains(Value,objects(),u) & (&i: Empty -> (Context.IdentifierAt(Value,Empty,context(),u,i) & Context.KindAt(Empty,registry(),i,Registry.Singleton{}))),vacant_member(u,member)),
     u => member => i => eq => kind => eliminate(Vertex.Contains(Value,vacant(),u),i)),
    (u => member => eliminate(Vertex.Contains(Value,objects(),u) & (&i: Empty -> (Context.IdentifierAt(Value,Empty,context(),u,i) & Context.KindAt(Empty,registry(),i,Registry.Primitive{}))),vacant_member(u,member)),
     u => member => i => eq => kind => eliminate(Vertex.Contains(Value,vacant(),u),i)),
    u => member => eliminate(Context.NameAt(Value,Empty,context(),u,Text.inclusion()),vacant_member(u,member)),restriction()}
