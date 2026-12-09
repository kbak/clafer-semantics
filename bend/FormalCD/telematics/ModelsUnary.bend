import Base
import ./ModelsPackets.bend as Packets
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureNavigation.bend as Navigation
import ../vc/FixtureDeclarations.bend as Declarations
import ../vc/Graph.bend as Carrier
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary

# Single-valuedness permits empty fibers and counts original link identities.
def zero_to_positive(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, +upper: Nat,
    single: Unary.SingleValued(A,B,H,I,q,key)) -> Multiplicity.TargetMultiplicity(A,B,H,I,q,key,Vocabulary.Range{0n,Vocabulary.Finite{1n+upper}}):
  a => (Embedding.empty(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a)),
    Embedding.trans(Family.Fiber<A,B,H,q,a>,Index.At(1n),Index.At(1n+upper),I,Index.At(1n),Index.At(1n+upper),
      Fiber.key(A,B,H,I,q,key,a),Fn.identity(Index.At(1n)),Fn.identity(Index.At(1n+upper)),
      One.upper(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,key,a),
        x => y => Fiber.same_backward(A,B,H,I,q,key,a,x,y,Unary.single_to_fibers(A,B,H,I,q,key,single)(a,x,y))),
      FiniteEmbedding.of_le(1n,1n+upper,Unit{})))

def server_same(+served: Bool, +x: Vertex.Box<BaseFixture.Server(served)>, +y: Vertex.Box<BaseFixture.Server(served)>) ->
    {Vertex.Box{Vertex.unbox(BaseFixture.Server(served),x)} == Vertex.Box{Vertex.unbox(BaseFixture.Server(served),y)} : Vertex.Box<BaseFixture.Server(served)>}:
  match served:
    case False{}:
      match x:
        case Vertex.Box{empty}:
          match empty:
    case True{}:
      Navigation.unit_equal(Vertex.Box{Vertex.unbox(Unit,x)},Vertex.Box{Vertex.unbox(Unit,y)})

def server_single(+served: Bool) -> Unary.SingleValued(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served)))):
  x => y => source => server_same(served,x,y)

# [proof->req~formalcd-figure21-example~1]
def server_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) ->
    Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{0n,Vocabulary.Finite{1n}},Packets.unary(served,display,ecu,Carrier.Server{})):
  zero_to_positive(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served))),0n,server_single(served))

# The display upper bound is five; this family has zero or one original link.
# [proof->req~formalcd-figure21-example~1]
def display_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) ->
    Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{0n,Vocabulary.Finite{5n}},Packets.unary(served,display,ecu,Carrier.Display{})):
  zero_to_positive(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served))),4n,server_single(served))

# [proof->req~formalcd-figure21-example~1]
def version_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) ->
    Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{1n,Vocabulary.Finite{1n}},Packets.unary(served,display,ecu,Carrier.Version{})):
  Declarations.version(display,ecu)

# [proof->req~formalcd-figure21-example~1]
def server_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Dispatch.set_valued(Integer.Object,Packets.unary(served,display,ecu,Carrier.Server{})):
  Unary.single_to_set(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served))),server_single(served))

# [proof->req~formalcd-figure21-example~1]
def display_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Dispatch.set_valued(Integer.Object,Packets.unary(served,display,ecu,Carrier.Display{})):
  Unary.single_to_set(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<BaseFixture.Server(served)>,Vertex.Box<BaseFixture.Server(served)>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Unit>,BaseFixture.Server(served),BaseFixture.server(BaseFixture.Server(served))),Arrow.wrap_key(BaseFixture.Server(served),BaseFixture.Server(served),Fn.identity(BaseFixture.Server(served))),server_single(served))

# Equal version values do not merge the two links with different sources.
# [proof->req~formalcd-figure21-example~1]
def version_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Dispatch.set_valued(Integer.Object,Packets.unary(served,display,ecu,Carrier.Version{})):
  Unary.single_to_set(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Bool>,Vertex.Box<Bool>,
    Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),x => y => same => same)

# [proof->req~formalcd-figure21-example~1]
def i1(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Dispatch.inclusion(Integer.Object,Packets.unary(served,display,ecu,Carrier.I1{})):
  Declarations.inclusion(True{})

# [proof->req~formalcd-figure21-example~1]
def i2(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Dispatch.inclusion(Integer.Object,Packets.unary(served,display,ecu,Carrier.I2{})):
  Declarations.inclusion(False{})
