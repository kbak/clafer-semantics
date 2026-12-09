import Base
import ./FixtureBase.bend as BaseFixture
import ./FixtureNavigation.bend as Navigation
import ./FixtureDeclarations.bend as Declarations
import ./Packet.bend as Packet
import ./Raw.bend as Raw
import ./Inherited.bend as Inherited
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../integer/Fixture.bend as Integer
import ../integer/Realization.bend as Realization
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Fixture.bend as Logic

def left(-a: Z.Integer, -b: Z.Integer, -next: Z.Integer, same: {a == next : Z.Integer}, proof: Order.Leq(a,b)) -> Order.Leq(next,b):
  %same : Order.Leq(_,b)
  proof

def right(-a: Z.Integer, -b: Z.Integer, -next: Z.Integer, same: {b == next : Z.Integer}, proof: Order.Leq(a,b)) -> Order.Leq(a,next):
  %same : Order.Leq(a,_)
  proof

def transported(-display: Z.Integer, -ecu: Z.Integer, -nd: Z.Integer, -ne: Z.Integer,
    deq: {nd == display : Z.Integer}, eeq: {ne == ecu : Z.Integer}, proof: Order.Leq(ecu,display)) -> Order.Leq(ne,nd):
  right(ne,display,nd,Equal.sym(Z.Integer,nd,display,deq),left(ecu,display,ne,Equal.sym(Z.Integer,ne,ecu,eeq),proof))

# The implication consumes actual inclusion/version witnesses at every server link.
# [proof->req~formalcd-vc-semantics~1]
def comparison(+display: Z.Integer, +ecu: Z.Integer, proof: Order.Leq(ecu,display)) -> Raw.Comparison(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu)):
  s => nd => ne => wd => we => transported(display,ecu,nd,ne,
    Navigation.unique(False{},display,ecu,Vertex.Box{Unit{}},nd,wd),
    Navigation.unique(True{},display,ecu,Vertex.Box{Unit{}},ne,we),proof)

# [proof->req~formalcd-vc-semantics~1]
def served_meaning(+display: Z.Integer, +ecu: Z.Integer, proof: Order.Leq(ecu,display)) -> Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu)):
  (Vertex.refl(Integer.Object,Realization.domain(Integer.Object,Integer.realization())),comparison(display,ecu,proof))

# [proof->req~formalcd-vc-semantics~1]
def served_value(+display: Z.Integer, +ecu: Z.Integer, proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu))) -> Order.Leq(ecu,display):
  match proof:
    case (domain,comparison): comparison(Vertex.Box{Unit{}},display,ecu,
      Navigation.witness(False{},display,ecu,Vertex.Box{Unit{}}),Navigation.witness(True{},display,ecu,Vertex.Box{Unit{}}))

# [proof->req~formalcd-vc-semantics~1]
def unserved(+display: Z.Integer, +ecu: Z.Integer) -> Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(False{},display,ecu)):
  (Vertex.refl(Integer.Object,Realization.domain(Integer.Object,Integer.realization())),
    s => nd => ne => wd => we => Logic.absurd(Order.Leq(ne,nd),Vertex.unbox(Empty,s)))

def wide_lift(result: Vertex.LiftAt(Integer.Object,Integer.all(),Realization.domain(Integer.Object,Integer.realization()),Vertex.Box{Integer.Other{3n}})) -> Empty:
  match result:
    case (n,equal): Integer.absent(3n,(Vertex.unbox(Z.Integer,n),equal))

# [proof->req~formalcd-vc-semantics~1]
def wrong_domain(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.wide_packet(served,display,ecu))) -> Empty:
  match proof:
    case ((forth,back),comparison): wide_lift(forth(Vertex.Box{Integer.Other{3n}}))

# Fixed checker characterization, separate from the mutable implementation.
def accepted(served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Bool:
  match served:
    case False{}: True{}
    case True{}: Order.compare(Declarations.observed(True{},display,ecu),Declarations.observed(False{},display,ecu))

# [proof->req~formalcd-vc-semantics~1]
def accepted_sound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    yes: {accepted(served,display,ecu) == True{} : Bool}) -> Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)):
  match served:
    case False{}: unserved(display,ecu)
    case True{}: served_meaning(display,ecu,Order.sound(ecu,display,yes))

# [proof->req~formalcd-vc-semantics~1]
def accepted_complete(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu))) -> {accepted(served,display,ecu) == True{} : Bool}:
  match served:
    case False{}: {==}
    case True{}: Order.complete(ecu,display,served_value(display,ecu,proof))
