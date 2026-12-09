import Base
import ./ModelsWhole.bend as Whole
import ../vc/Extraction.bend as Extraction
import ../vc/Observation.bend as Observation
import ../vc/Fixture.bend as Fixture
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureExtraction.bend as FixtureExtraction
import ../vc/FixtureModel.bend as ModelMap
import ../vc/FixtureSatisfaction.bend as Satisfaction
import ../vc/Packet.bend as Packet
import ../vc/Shape.bend as Shape
import ../vc/Graph.bend as Carrier
import ../vc/Vocabulary.bend as Meta
import ../vc/Interpretation.bend as Interpretation
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../integer/Order.bend as Order
import ../vocabulary/Extension.bend as Extension
import ./Declarations.bend as Declarations
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/restriction/Model.bend as Model

def binding(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>>:
  Graph.compose(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.binding(),ModelMap.model(served,display,ecu))

# The same full model and actual VC binding retain the extraction resources.
# This protocol has exactly whole-model existence in the mathematical correspondence.
# [impl->req~formalcd-vc-witnesses~1]
type Code<-served: Bool, -display: Z.Integer, -ecu: Z.Integer> is Type:
  Code{whole: Whole.IsModel(served,display,ecu), vc: Extraction.Certificate<Integer.Object,Integer.realization(),binding(served,display,ecu)>}

# [proof->req~formalcd-vc-witnesses~1]
def construct(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}) -> Code<served,display,ecu>:
  Code{Whole.checker_sound(served,display,ecu,yes),
    Extraction.Certificate{BaseFixture.packet(served,display,ecu),BaseFixture.admitted(served,display,ecu),FixtureExtraction.reflection(served,display,ecu),Fixture.accepted_sound(served,display,ecu,yes),
      Observation.Copies{Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),ModelMap.bound(served,display,ecu)),
        Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),ModelMap.bound(served,display,ecu)),
        Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),ModelMap.bound(served,display,ecu)),
        Graph.sym(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),ModelMap.bound(served,display,ecu))}}}

# Transport four independent equalities, keeping one retained witness packet.
def at_packet(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    certificate: Extraction.Certificate<Integer.Object,Integer.realization(),binding(served,display,ecu)>) -> Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>:
  match certificate:
    case Extraction.Certificate{p,admitted,reflection,proof,Observation.Copies{a,b,c,d}}:
      Extraction.Certificate{p,admitted,reflection,proof,Observation.Copies{Graph.trans(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.binding(Integer.Object,p),binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),a,ModelMap.bound(served,display,ecu)),
        Graph.trans(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.binding(Integer.Object,p),binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),b,ModelMap.bound(served,display,ecu)),
        Graph.trans(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.binding(Integer.Object,p),binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),c,ModelMap.bound(served,display,ecu)),
        Graph.trans(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.binding(Integer.Object,p),binding(served,display,ecu),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu)),d,ModelMap.bound(served,display,ecu))}}

# [proof->req~formalcd-vc-witnesses~1]
def complete(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Code<served,display,ecu>) -> {Fixture.accepted(served,display,ecu) == True{} : Bool}:
  match proof:
    case Code{whole,vc}:
      Fixture.accepted_complete(served,display,ecu,Extraction.raw(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu),at_packet(served,display,ecu,vc)))

# [proof->req~formalcd-figure21-example~1]
def whole(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Code<served,display,ecu>) -> Whole.IsModel(served,display,ecu):
  match proof:
    case Code{model,vc}: model

# [proof->req~formalcd-figure21-example~1]
def actual(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: Code<served,display,ecu>) ->
    Model.Model<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Ambient.shape(Integer.Object),Declarations.declarations,Interpretation.meaning(Integer.Object,Integer.realization())>:
  Model.Model{ModelMap.model(served,display,ecu),ModelMap.valid(served,display,ecu),whole(served,display,ecu,proof)}

# [proof->req~formalcd-vc-witnesses~1]
def greater() -> Code<True{},Z.Nonnegative{9n},Z.Nonnegative{7n}>:
  construct(True{},Z.Nonnegative{9n},Z.Nonnegative{7n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def equal() -> Code<True{},Z.Nonnegative{7n},Z.Nonnegative{7n}>:
  construct(True{},Z.Nonnegative{7n},Z.Nonnegative{7n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def negative() -> Code<True{},Z.Negative{1n},Z.Negative{4n}>:
  construct(True{},Z.Negative{1n},Z.Negative{4n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def crossing() -> Code<True{},Z.Nonnegative{0n},Z.Negative{0n}>:
  construct(True{},Z.Nonnegative{0n},Z.Negative{0n},{==})

# [proof->req~formalcd-vc-witnesses~1]
def unserved(+display: Z.Integer, +ecu: Z.Integer) -> Code<False{},display,ecu>:
  construct(False{},display,ecu,{==})

# [proof->req~formalcd-vc-witnesses~1]
def lower_rejected(proof: Code<True{},Z.Nonnegative{7n},Z.Nonnegative{9n}>) -> Empty:
  match proof:
    case Code{whole,vc}: FixtureExtraction.lower_rejected(at_packet(True{},Z.Nonnegative{7n},Z.Nonnegative{9n},vc))
