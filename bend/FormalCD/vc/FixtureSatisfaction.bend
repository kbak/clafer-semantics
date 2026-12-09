import Base
import ./Fixture.bend as Fixture
import ./FixtureBase.bend as BaseFixture
import ./FixtureModel.bend as Model
import ./Shape.bend as Shape
import ./Graph.bend as Carrier
import ./Packet.bend as Packet
import ./Raw.bend as Raw
import ./Meaning.bend as Meaning
import ./Vocabulary.bend as Vocabulary
import ./Interpretation.bend as Interpretation
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../integer/Fixture.bend as Integer
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Satisfaction of the actual VC symbol and its entire four-arrow binding.
def Satisfies(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Type:
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
    Interpretation.meaning(Integer.Object,Integer.realization()),Inr{Vocabulary.VC{}},Carrier.binding(),Model.model(served,display,ecu))

# [proof->req~formalcd-vc-semantics~1]
def satisfies(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu))) -> Satisfies(served,display,ecu):
  Interpretation.satisfies_backward(Integer.Object,Shape.Node,Carrier.Edge,Integer.realization(),Carrier.binding(),Model.model(served,display,ecu),
    Meaning.transport(Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),
      Graph.compose(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.binding(),Model.model(served,display,ecu)),
      Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
        Graph.compose(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.binding(),Model.model(served,display,ecu)),
        Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),Model.bound(served,display,ecu)),
      Meaning.introduce(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu),BaseFixture.admitted(served,display,ecu),proof)))

# [proof->req~formalcd-vc-semantics~1]
def checker_sound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}) -> Satisfies(served,display,ecu):
  satisfies(served,display,ecu,Fixture.accepted_sound(served,display,ecu,yes))

# [proof->req~formalcd-vc-witnesses~1]
def unserved(+display: Z.Integer, +ecu: Z.Integer) -> Satisfies(False{},display,ecu):
  satisfies(False{},display,ecu,Fixture.unserved(display,ecu))

# Native rejection here concerns the fixed admitted packet. The mathematical
# envelope correspondence separately identifies equal whole-binding witnesses.
# [proof->req~formalcd-vc-witnesses~1]
def lower_raw(proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},Z.Nonnegative{7n},Z.Nonnegative{9n}))) -> Empty:
  Order.reject(Z.Nonnegative{9n},Z.Nonnegative{7n},{==},Fixture.served_value(Z.Nonnegative{7n},Z.Nonnegative{9n},proof))

# [proof->req~formalcd-vc-witnesses~1]
def negative_lower_raw(proof: Raw.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},Z.Negative{4n},Z.Negative{1n}))) -> Empty:
  Order.reject(Z.Negative{1n},Z.Negative{4n},{==},Fixture.served_value(Z.Negative{4n},Z.Negative{1n},proof))

# [proof->req~formalcd-vc-semantics~1]
def interpretation() -> Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>>:
  Interpretation.interpretation(Integer.Object,Integer.realization(),Integer.valid())

# [proof->req~formalcd-vc-witnesses~1]
def greater() -> Satisfies(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}):
  checker_sound(True{},Z.Nonnegative{9n},Z.Nonnegative{7n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def equal() -> Satisfies(True{},Z.Nonnegative{7n},Z.Nonnegative{7n}):
  checker_sound(True{},Z.Nonnegative{7n},Z.Nonnegative{7n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def negative() -> Satisfies(True{},Z.Negative{1n},Z.Negative{4n}):
  checker_sound(True{},Z.Negative{1n},Z.Negative{4n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def crossing() -> Satisfies(True{},Z.Nonnegative{0n},Z.Negative{0n}):
  checker_sound(True{},Z.Nonnegative{0n},Z.Negative{0n},{==})
