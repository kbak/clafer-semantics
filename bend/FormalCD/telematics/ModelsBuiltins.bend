import Base
import ./ModelsPackets.bend as Packets
import ./ModelsUnary.bend as Unary
import ./ModelsCoverage.bend as Coverage
import ./ModelsInverse.bend as Inverse
import ./Bindings.bend as Bindings
import ./Declarations.bend as Declarations
import ../vc/FixtureModel.bend as Model
import ../vc/Shape.bend as Shape
import ../vc/Graph.bend as Carrier
import ../vc/Vocabulary.bend as Meta
import ../vc/Interpretation.bend as Interpretation
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../structure/Arrow.bend as ArrowBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Satisfaction uses the authored symbol and the entire declaration binding.
def Holds(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge>) -> Type:
  match f:
    case Formula.Formula{p,b}:
      Semantics.CodeSatisfies(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,
        Interpretation.meaning(Integer.Object,Integer.realization()),p,b,Model.model(served,display,ecu))

def introduce(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Shape.Node,Carrier.Edge>, +packet: Dispatch.PacketFor(Integer.Object,p),
    admission: Ambient.Valid(Integer.Object,Arity.vertices(p),Arity.edges(p),Arity.shape(p),Dispatch.code(Integer.Object,p,packet)),
    equal: Graph.Same(Arity.vertices(p),Arity.edges(p),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Dispatch.code(Integer.Object,p,packet),
      Graph.compose(Arity.vertices(p),Arity.edges(p),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,b,Model.model(served,display,ecu))),
    proof: Dispatch.Meaning(Integer.Object,p,packet)) -> Holds(served,display,ecu,Formula.Formula{Inl{p},b}):
  Concrete.respects(Integer.Object)(p,Dispatch.code(Integer.Object,p,packet),
    Graph.compose(Arity.vertices(p),Arity.edges(p),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,b,Model.model(served,display,ecu)),
    equal,Concrete.introduce(Integer.Object,p,packet,admission,proof))

# [proof->req~formalcd-figure21-example~1]
def cover(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.Cover{})):
  introduce(served,display,ecu,Builtin.Cover{2n},Bindings.inclusions(),Coverage.packet(),Coverage.admitted(),Coverage.bound(served,display,ecu),Coverage.cover())

# [proof->req~formalcd-figure21-example~1]
def disjoint(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.Disjoint{})):
  introduce(served,display,ecu,Builtin.Disjoint{2n},Bindings.inclusions(),Coverage.packet(),Coverage.admitted(),Coverage.bound(served,display,ecu),Coverage.disjoint())

# [proof->req~formalcd-figure21-example~1]
def inverse(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.Inverse{})):
  introduce(served,display,ecu,Builtin.Inverse{},Bindings.opposite(),Inverse.packet(served),Inverse.admitted(served),Inverse.bound(served,display,ecu),Inverse.inverse(served))

# [proof->req~formalcd-figure21-example~1]
def i1(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.I1{})):
  introduce(served,display,ecu,Builtin.Inclusion{},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.I1{}),Packets.unary(served,display,ecu,Carrier.I1{}),Packets.admitted(served,display,ecu,Carrier.I1{}),Packets.bound(served,display,ecu,Carrier.I1{}),Unary.i1(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def i2(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.I2{})):
  introduce(served,display,ecu,Builtin.Inclusion{},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.I2{}),Packets.unary(served,display,ecu,Carrier.I2{}),Packets.admitted(served,display,ecu,Carrier.I2{}),Packets.bound(served,display,ecu,Carrier.I2{}),Unary.i2(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def server_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.ServerMult{})):
  introduce(served,display,ecu,Builtin.TargetMultiplicity{Builtin.Range{0n,Builtin.Finite{1n}}},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Server{}),Packets.unary(served,display,ecu,Carrier.Server{}),Packets.admitted(served,display,ecu,Carrier.Server{}),Packets.bound(served,display,ecu,Carrier.Server{}),Unary.server_bound(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def display_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.DisplayMult{})):
  introduce(served,display,ecu,Builtin.TargetMultiplicity{Builtin.Range{0n,Builtin.Finite{5n}}},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Display{}),Packets.unary(served,display,ecu,Carrier.Display{}),Packets.admitted(served,display,ecu,Carrier.Display{}),Packets.bound(served,display,ecu,Carrier.Display{}),Unary.display_bound(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def version_bound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.VersionMult{})):
  introduce(served,display,ecu,Builtin.TargetMultiplicity{Builtin.Range{1n,Builtin.Finite{1n}}},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Version{}),Packets.unary(served,display,ecu,Carrier.Version{}),Packets.admitted(served,display,ecu,Carrier.Version{}),Packets.bound(served,display,ecu,Carrier.Version{}),Unary.version_bound(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def server_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.ServerSet{})):
  introduce(served,display,ecu,Builtin.SetValued{},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Server{}),Packets.unary(served,display,ecu,Carrier.Server{}),Packets.admitted(served,display,ecu,Carrier.Server{}),Packets.bound(served,display,ecu,Carrier.Server{}),Unary.server_set(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def display_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.DisplaySet{})):
  introduce(served,display,ecu,Builtin.SetValued{},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Display{}),Packets.unary(served,display,ecu,Carrier.Display{}),Packets.admitted(served,display,ecu,Carrier.Display{}),Packets.bound(served,display,ecu,Carrier.Display{}),Unary.display_set(served,display,ecu))

# [proof->req~formalcd-figure21-example~1]
def version_set(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Holds(served,display,ecu,Declarations.declaration(Declarations.VersionSet{})):
  introduce(served,display,ecu,Builtin.SetValued{},ArrowBinding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),Carrier.Version{}),Packets.unary(served,display,ecu,Carrier.Version{}),Packets.admitted(served,display,ecu,Carrier.Version{}),Packets.bound(served,display,ecu,Carrier.Version{}),Unary.version_set(served,display,ecu))
