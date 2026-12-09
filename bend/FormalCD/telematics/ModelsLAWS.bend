import Base
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/coverage/Family.bend as Family2
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/restriction/Model.bend as Model2
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/span/Span.bend as Raw
import ../disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../integer/Fixture.bend as Integer
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../structure/Arrow.bend as Binding
import ../vc/Candidate.bend as Candidate
import ../vc/Extraction.bend as Extraction
import ../vc/Fixture.bend as Fixture
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureDeclarations.bend as Declarations
import ../vc/FixtureExtraction.bend as FixtureExtraction
import ../vc/FixtureModel.bend as Model
import ../vc/FixtureNavigation.bend as Navigation
import ../vc/FixtureSatisfaction.bend as VCSatisfaction
import ../vc/Graph.bend as Carrier
import ../vc/Interpretation.bend as Interpretation
import ../vc/Observation.bend as Observation
import ../vc/Packet.bend as VCPacket
import ../vc/Shape.bend as Shape
import ../vc/Vocabulary.bend as Meta
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Declarations.bend as Declarations2
import ./ModelsBuiltins.bend as ModelsBuiltins
import ./ModelsCoverage.bend as ModelsCoverage
import ./ModelsFixture.bend as ModelsFixture
import ./ModelsInverse.bend as ModelsInverse
import ./ModelsPackets.bend as ModelsPackets
import ./ModelsProtocol.bend as ModelsProtocol
import ./ModelsUnary.bend as ModelsUnary
import ./ModelsWhole.bend as ModelsWhole

law modelspackets_admitted:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +e: Carrier.Edge
  (Ambient.Valid(Integer.Object,Arity.Unary,Unit,Arity.unary(),Packet.unary_code(Integer.Object,ModelsPackets.unary(served,display,ecu,e))))

law modelspackets_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +e: Carrier.Edge
  (Graph.Same(Arity.Unary,Unit,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Packet.unary_code(Integer.Object,ModelsPackets.unary(served,display,ecu,e)), Graph.compose(Arity.Unary,Unit,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Binding.binding(Shape.Node,Carrier.Edge,Carrier.shape(),e),Model.model(served,display,ecu))))

law modelsunary_server_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{0n,Vocabulary.Finite{1n}},ModelsPackets.unary(served,display,ecu,Carrier.Server{})))

law modelsunary_display_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{0n,Vocabulary.Finite{5n}},ModelsPackets.unary(served,display,ecu,Carrier.Display{})))

law modelsunary_version_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.target_multiplicity(Integer.Object,Vocabulary.Range{1n,Vocabulary.Finite{1n}},ModelsPackets.unary(served,display,ecu,Carrier.Version{})))

law modelsunary_server_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.set_valued(Integer.Object,ModelsPackets.unary(served,display,ecu,Carrier.Server{})))

law modelsunary_display_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.set_valued(Integer.Object,ModelsPackets.unary(served,display,ecu,Carrier.Display{})))

law modelsunary_version_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.set_valued(Integer.Object,ModelsPackets.unary(served,display,ecu,Carrier.Version{})))

law modelsunary_i1:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.inclusion(Integer.Object,ModelsPackets.unary(served,display,ecu,Carrier.I1{})))

law modelsunary_i2:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Dispatch.inclusion(Integer.Object,ModelsPackets.unary(served,display,ecu,Carrier.I2{})))

law modelscoverage_admitted:
  (Ambient.Valid(Integer.Object,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet.fan_in_code(Integer.Object,2n,ModelsCoverage.packet())))

law modelscoverage_cover:
  (Dispatch.cover(Integer.Object,2n,ModelsCoverage.packet()))

law modelscoverage_disjoint:
  (Dispatch.disjoint(Integer.Object,2n,ModelsCoverage.packet()))

law modelscoverage_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>, Packet.fan_in_code(Integer.Object,2n,ModelsCoverage.packet()),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Bindings.inclusions(),Model.model(served,display,ecu))))

law modelsinverse_inverse:
  for +served: Bool
  (Dispatch.inverse(Integer.Object,ModelsInverse.packet(served)))

law modelsinverse_admitted:
  for +served: Bool
  (Ambient.Valid(Integer.Object,Arity.Opposite,Bool,Arity.opposite(),Packet.opposite_code(Integer.Object,ModelsInverse.packet(served))))

law modelsinverse_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Graph.Same(Arity.Opposite,Bool,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>, Packet.opposite_code(Integer.Object,ModelsInverse.packet(served)),Graph.compose(Arity.Opposite,Bool,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Bindings.opposite(),Model.model(served,display,ecu))))

law modelsbuiltins_cover:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.Cover{})))

law modelsbuiltins_disjoint:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.Disjoint{})))

law modelsbuiltins_inverse:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.Inverse{})))

law modelsbuiltins_i1:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.I1{})))

law modelsbuiltins_i2:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.I2{})))

law modelsbuiltins_server_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.ServerMult{})))

law modelsbuiltins_display_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.DisplayMult{})))

law modelsbuiltins_version_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.VersionMult{})))

law modelsbuiltins_server_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.ServerSet{})))

law modelsbuiltins_display_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.DisplaySet{})))

law modelsbuiltins_version_set:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(Declarations2.VersionSet{})))

law modelswhole_declaration:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  for +d: Declarations2.Declaration
  (ModelsBuiltins.Holds(served,display,ecu,Declarations2.declaration(d)))

law modelswhole_checker_sound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  (ModelsWhole.IsModel(served,display,ecu))

law modelswhole_model:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  (Model2.Model<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Ambient.shape(Integer.Object),Declarations2.declarations,Interpretation.meaning(Integer.Object,Integer.realization())>)

law modelswhole_vc:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: ModelsWhole.IsModel(served,display,ecu)
  (VCSatisfaction.Satisfies(served,display,ecu))

law modelsprotocol_construct:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  (ModelsProtocol.Code<served,display,ecu>)

law modelsprotocol_complete:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: ModelsProtocol.Code<served,display,ecu>
  ({Fixture.accepted(served,display,ecu) == True{} : Bool})

law modelsprotocol_whole:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: ModelsProtocol.Code<served,display,ecu>
  (ModelsWhole.IsModel(served,display,ecu))

law modelsprotocol_actual:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: ModelsProtocol.Code<served,display,ecu>
  (Model2.Model<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Ambient.shape(Integer.Object),Declarations2.declarations,Interpretation.meaning(Integer.Object,Integer.realization())>)

law modelsprotocol_greater:
  (ModelsProtocol.Code<True{},Z.Nonnegative{9n},Z.Nonnegative{7n}>)

law modelsprotocol_equal:
  (ModelsProtocol.Code<True{},Z.Nonnegative{7n},Z.Nonnegative{7n}>)

law modelsprotocol_negative:
  (ModelsProtocol.Code<True{},Z.Negative{1n},Z.Negative{4n}>)

law modelsprotocol_crossing:
  (ModelsProtocol.Code<True{},Z.Nonnegative{0n},Z.Negative{0n}>)

law modelsprotocol_unserved:
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ModelsProtocol.Code<False{},display,ecu>)

law modelsprotocol_lower_rejected:
  for proof: ModelsProtocol.Code<True{},Z.Nonnegative{7n},Z.Nonnegative{9n}>
  (Empty)

law modelsfixture_sound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +yes: {Candidate.check(served,display,ecu) == True{} : Bool}
  (ModelsProtocol.Code<served,display,ecu>)

law modelsfixture_complete:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: ModelsProtocol.Code<served,display,ecu>
  ({Candidate.check(served,display,ecu) == True{} : Bool})

law modelsfixture_no_link:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for h: Arrow.Head(Integer.Object,Model.edge(False{},display,ecu,Carrier.Server{}))
  (Empty)

law modelsfixture_sole_link:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +h: Arrow.Head(Integer.Object,Model.edge(True{},display,ecu,Carrier.Server{}))
  ({h == Vertex.Box{Unit{}} : Vertex.Box<Unit>})

law modelsfixture_unserved_not_total:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for total: Dispatch.total(Integer.Object,ModelsPackets.unary(False{},display,ecu,Carrier.Server{}))
  (Empty)

law modelsfixture_inhabited:
  (ModelsWhole.IsModel(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}))

law observations:
  ({ModelsFixture.main() == [1n,1n,0n,1n,0n,1n,0n,1n,0n,1n] : List<&2,Nat>})
