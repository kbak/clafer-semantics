import Base
import ./NameFixtureBase.bend as F
import ./NameFixturePredefined.bend as P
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

def reserved_user() -> Context.Code<F.Value,Unit>:
  Context.Code{Fn.Code{F.encode},Fn.Code{u => F.canonical()},Fn.Code{u => Registry.NoPredefined{}}}

# [proof->req~formalcd-metamodel-examples~1]
def rejects_reserved_user(proof: Law.UserNames(F.Value,Unit,reserved_user(),P.registry(),P.packet())) -> Empty:
  proof(F.Object{0n},(Vertex.Box{Unit{}},{==}),{==},Unit{},{==})

def wrong_predefined() -> Context.Code<F.Value,Unit>:
  Context.Code{Fn.Code{F.encode},Fn.Code{u => F.user()},Fn.Code{u => Registry.Predefined{Unit{}}}}

# [proof->req~formalcd-metamodel-examples~1]
def rejects_wrong_predefined(proof: Law.PredefinedNames(F.Value,Unit,wrong_predefined(),P.registry(),P.packet())) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("User"),"User","Single",proof(F.Object{0n},(Vertex.Box{Unit{}},{==}),Unit{},{==}))))

# [proof->req~formalcd-metamodel-examples~1]
def rejects_duplicate_identifier(proof: Law.UniqueIdentifier(F.Value,Unit,P.context(),F.packet(F.canonical()))) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(F.Value,Bool,u => Nat.is_eq(F.object_index(u),0n),F.Object{0n},F.Object{1n},
    proof(F.Object{0n},(Vertex.Box{0n},{==}),F.Object{1n},(Vertex.Box{1n},{==}),Unit{},{==},{==}))))

def parallel_span() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,Bool>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

def bad_head() -> Data:
  Key.Pullback<Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Bool,Unit,parallel_span(),P.q()>

def bad_span() -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,bad_head()>:
  Key.composition(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Bool,Unit,parallel_span(),P.q())

def bad_key() -> Fn.Code<bad_head(),Pair.LinkPair<Bool,Unit>>:
  Key.pullback_key(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Bool,Unit,Bool,Unit,parallel_span(),P.q(),Fn.identity(Bool),P.key())

def bad_link(b: Bool) -> bad_head():
  Key.Pullback{b,Unit{},{==}}

def packet() -> Packet.Code<F.Value>:
  Packet.Code{P.object(),P.object(),F.vacant(),F.vacant(),P.object(),P.object(),F.vacant(),P.text(),P.text(),
    P.edge(F.encode(F.canonical()),F.encode(F.canonical())),P.edge(F.Object{0n},F.Object{0n}),F.absent(F.vacant(),P.object()),P.edge(F.Object{0n},F.Object{0n}),
    P.edge(F.Object{0n},F.Object{0n}),F.absent(F.vacant(),P.object()),F.absent(F.vacant(),F.vacant()),P.edge(F.Object{0n},F.encode(F.canonical())),
    Edge.Edge{Bool,Bool,parallel_span(),Fn.identity(Bool)}}

def no_square_result(+relation: Iso.Code<P.H3(),bad_head()>,
    out: Iso.Out(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),bad_head(),Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,Pair.LinkPair<Bool,Unit>,P.q3(),bad_span(),P.k3(),bad_key(),relation),
    result: Iso.BackAt(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),bad_head(),P.q3(),bad_span(),relation,bad_link(False{}),bad_link(True{}))) -> Empty:
  match result:
    case (+x,(+x2,(first,second))):
      Logic.false_true(Equal.cong(Pair.LinkPair<Bool,Unit>,Bool,Pair.left(Bool,Unit),Pair.LinkPair{False{},Unit{}},Pair.LinkPair{True{},Unit{}},
        out(x,x2,bad_link(False{}),bad_link(True{}),P.triple_same(x,x2),first,second)))

def no_raw_square(proof: Iso.Iso<Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),bad_head(),Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,Pair.LinkPair<Bool,Unit>,P.q3(),bad_span(),P.k3(),bad_key()>) -> Empty:
  match proof:
    case Iso.Iso{relation,forth,back,out,into}: no_square_result(relation,out,back(bad_link(False{}),bad_link(True{})))

# Same endpoint relation, different actual link multiplicity.
# [proof->req~formalcd-metamodel-examples~1]
def square_rejected(proof: Square.Restriction(F.Value,packet())) -> Empty:
  no_raw_square(proof)

# [proof->req~formalcd-metamodel-examples~1]
def reduction_forward(-a: Vertex.Box<Unit>, -b: Vertex.Box<Unit>, red: Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),P.q3(),a,b)) -> Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,bad_head(),bad_span(),a,b):
  match red:
    case (l,(s,t)): (bad_link(False{}),(s,t))

# [proof->req~formalcd-metamodel-examples~1]
def reduction_backward(-a: Vertex.Box<Unit>, -b: Vertex.Box<Unit>, red: Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,bad_head(),bad_span(),a,b)) -> Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),P.q3(),a,b):
  match red:
    case (l,(s,t)): (P.triple_link(),(s,t))

def parallel_valid() -> Arrow.Valid(F.Value,Packet.edge(F.Value,packet(),Shape.NPredefName{})):
  Arrow.admit(F.Value,P.object(),P.text(),Bool,Bool,parallel_span(),Fn.identity(Bool),P.point_valid(F.Object{0n}),P.point_valid(F.encode(F.canonical())),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),(Fn.realize_identity(Bool),x => y => same => Ends.Ends{{==},{==}})))

def admitted_edge(e: Shape.NameEdge) -> Arrow.Valid(F.Value,Packet.edge(F.Value,packet(),e)):
  match e:
    case Shape.NPredefStrIn{}: P.edge_valid_at(Shape.NPredefStrIn{})
    case Shape.NClassIn{}: P.edge_valid_at(Shape.NClassIn{})
    case Shape.NMapIn{}: P.edge_valid_at(Shape.NMapIn{})
    case Shape.NPredefIn{}: P.edge_valid_at(Shape.NPredefIn{})
    case Shape.NSingIn{}: P.edge_valid_at(Shape.NSingIn{})
    case Shape.NDomIn{}: P.edge_valid_at(Shape.NDomIn{})
    case Shape.NInclIn{}: P.edge_valid_at(Shape.NInclIn{})
    case Shape.NName{}: P.edge_valid_at(Shape.NName{})
    case Shape.NPredefName{}: parallel_valid()

def admitted_vertex(v: Shape.NameNode) -> Vertex.Valid(F.Value,Packet.vertex(F.Value,packet(),v)):
  match v:
    case Shape.NClassifier{}: P.vertex_valid(Shape.NClassifier{})
    case Shape.NClass{}: P.vertex_valid(Shape.NClass{})
    case Shape.NMap{}: P.vertex_valid(Shape.NMap{})
    case Shape.NIncl{}: P.vertex_valid(Shape.NIncl{})
    case Shape.NPredef{}: P.vertex_valid(Shape.NPredef{})
    case Shape.NSing{}: P.vertex_valid(Shape.NSing{})
    case Shape.NDom{}: P.vertex_valid(Shape.NDom{})
    case Shape.NStringClass{}: P.vertex_valid(Shape.NStringClass{})
    case Shape.NPredefStr{}: P.vertex_valid(Shape.NPredefStr{})

# [proof->req~formalcd-metamodel-examples~1]
def admitted() -> Ambient.Valid(F.Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(F.Value,packet())):
  (Packet.valid(F.Value,packet()),(v => (Packet.vertex(F.Value,packet(),v),({==},admitted_vertex(v))),e => (Packet.edge(F.Value,packet(),e),({==},admitted_edge(e)))))
