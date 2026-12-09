import Base
import ./Fixture.bend as Fixture
import ./FixtureBase.bend as BaseFixture
import ./FixtureNavigation.bend as Navigation
import ./FixtureDeclarations.bend as Declarations
import ./Packet.bend as Packet
import ./Raw.bend as VC
import ./Shape.bend as Shape
import ./Equivalence.bend as Equivalence
import ./AmbientWitness.bend as Ambient
import ./ObservationMeaning.bend as Observation
import ./Extraction.bend as Extraction
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../integer/Fixture.bend as Integer
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

def component_injective(+x: Vertex.Box<Bool>, +y: Vertex.Box<Bool>, same: {BaseFixture.object(Vertex.unbox(Bool,x)) == BaseFixture.object(Vertex.unbox(Bool,y)) : Integer.Object}) -> {x == y : Vertex.Box<Bool>}:
  Vertex.box_equal(Bool,x,y,BaseFixture.object_injective(Vertex.unbox(Bool,x),Vertex.unbox(Bool,y),same))

def reflection_at(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) ->
    Ambient.Reflection<Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,
      Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,BaseFixture.inclusion(b)),Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),
      Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component())>:
  Ambient.Reflection{x => y => same => Navigation.unit_equal(x,y),component_injective,
    (h => (Vertex.Box{Unit{}},{==}),h => (Vertex.Box{b},{==})),h => (Vertex.Box{Vertex.unbox(Bool,h)},{==})}

def server_valid(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Raw.Valid(VC.Carrier(Integer.Object,BaseFixture.packet(served,display,ecu),Shape.Display{}),VC.Carrier(Integer.Object,BaseFixture.packet(served,display,ecu),Shape.ECU{}),VC.Head(Integer.Object,BaseFixture.packet(served,display,ecu),Shape.Server{}),VC.span(Integer.Object,BaseFixture.packet(served,display,ecu),Shape.Server{})):
  (h => (Vertex.Box{Unit{}},{==}),h => (Vertex.Box{Unit{}},{==}))

# Independently obtained live evidence certifies the same admitted data.
# [proof->req~formalcd-vc-semantics~1]
def reflection(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Observation.Reflection(Integer.Object,BaseFixture.packet(served,display,ecu)):
  (server_valid(served,display,ecu),(reflection_at(False{},display,ecu),reflection_at(True{},display,ecu)))

def inputs(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Equivalence.Inputs(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)):
  (Declarations.inputs(False{},display,ecu),Declarations.inputs(True{},display,ecu))

# [proof->req~formalcd-vc-semantics~1]
def certificate(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}) -> Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>:
  Extraction.fixed(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu),BaseFixture.admitted(served,display,ecu),reflection(served,display,ecu),Fixture.accepted_sound(served,display,ecu,yes))

# [proof->req~formalcd-vc-semantics~1]
def recovered(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>) -> VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)):
  Extraction.raw(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu),proof)

# [proof->req~formalcd-vc-semantics~1]
def guarded(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>) -> Equivalence.Guarded(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)):
  Extraction.guarded(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu),inputs(served,display,ecu),proof)

# [proof->req~formalcd-vc-witnesses~1]
def served() -> Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}))>:
  certificate(True{},Z.Nonnegative{9n},Z.Nonnegative{7n},{==})

# Absence retains exact integer-domain equality.
# [proof->req~formalcd-vc-witnesses~1]
def unserved(+display: Z.Integer, +ecu: Z.Integer) -> Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(False{},display,ecu))>:
  certificate(False{},display,ecu,{==})

# [proof->req~formalcd-vc-witnesses~1]
def lower_rejected(proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(True{},Z.Nonnegative{7n},Z.Nonnegative{9n}))>) -> Empty:
  Order.reject(Z.Nonnegative{9n},Z.Nonnegative{7n},{==},Fixture.served_value(Z.Nonnegative{7n},Z.Nonnegative{9n},recovered(True{},Z.Nonnegative{7n},Z.Nonnegative{9n},proof)))
