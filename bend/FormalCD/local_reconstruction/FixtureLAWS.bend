import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Packet.bend as Packet
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_names/Context.bend as NameContext
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ../closed_arity/Construct.bend as ViewConstruct
import ../closed_arity/Context.bend as Context
import ../closed_arity/Default.bend as Default
import ../closed_arity/Fixture.bend as ClosedFixture
import ../closed_arity/Model.bend as ClosedModel
import ../disciplines/ArityPacket.bend as Packet2
import ../disciplines/Descriptor.bend as Slots
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../encoding/Construct.bend as Encoding
import ../metamodel/Shape.bend as Shape
import ../reconstruction/Canonical.bend as Canonical2
import ../reconstruction/FixtureBank.bend as Bank
import ../reconstruction/Membership.bend as Membership
import ../reconstruction/Representation.bend as Modes
import ../reconstruction/Same.bend as Same
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ./BridgeFixture.bend as BridgeFixture
import ./Candidate.bend as Candidate
import ./Canonical.bend as Canonical
import ./Closed.bend as Closed
import ./Decode.bend as Decode
import ./Fixture.bend as Fixture
import ./Full.bend as Full
import ./Observation.bend as Observation
import ./Representation.bend as Representation

# Full raw equality includes both typed declaration directions, every endpoint
# and all metadata of the actual returned decoder value.
law candidate_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.candidate_raw(),Bank.raw(Unit,Syntax.positive_decode)))

law fixture_empty_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.empty_code()))

law fixture_empty_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.empty_raw(),Bank.raw(Empty,Syntax.empty_decode)))

law fixture_repeated_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.repeated_code()))

law fixture_repeated_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.repeated_raw(),Bank.raw(Unit,Syntax.positive_decode)))

law fixture_zero_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.zero_code()))

law fixture_zero_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.zero_raw(),Bank.raw(Unit,Syntax.zero_decode)))

law fixture_collision_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code()))

law fixture_collision_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.collision_raw(),Bank.raw(Bool,Syntax.collision_decode)))

law fixture_candidate_valid_at:
  for +flag: Bool
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code_at(flag)))

law fixture_candidate_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code()))

law fixture_missing_member:
  for +query: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>
  for member: Membership.Member<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Candidate.descriptor_at(False{}),query>
  (Empty)

law fixture_missing_roundtrip_rejected:
  for proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.candidate_raw_at(False{}),Bank.raw(Unit,Syntax.positive_decode))
  (Empty)

law fixture_zero_not_model:
  for model: ClosedModel.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,ClosedFixture.zero_binding())
  (Empty)

law fixture_collision_not_model:
  for model: ClosedModel.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,ClosedFixture.collision_binding())
  (Empty)

law observation_local_candidate:
  for +f:Bool
  (FiberDescriptor.Selected(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_packet(),Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code()),Vertex.Box{f},Syntax.collision_decode(f)))

law observation_chosen:
  for +f:Bool
  (Observation.Chosen<f>)

law observation_isolated_exact:
  for +f:Bool
  ({Observation.isolated(f) == f : Bool})

law observation_duplicate_class_names:
  ({String.eq(Name.text(Observation.class_name(False{})),Name.text(Observation.class_name(True{}))) == True{} : Bool})

law observation_duplicate_map_names:
  ({String.eq(Name.text(Observation.map_name(Syntax.Edge{False{},False{},False{}})),Name.text(Observation.map_name(Syntax.Edge{False{},False{},True{}}))) == True{} : Bool})

law observation_retained_mode:
  for +e:Syntax.Edge
  ({Observation.mode(e) == Metadata.Bag{} : Metadata.Mode})

law candidate_selected_at:
  for +flag: Bool
  for +f: Vertex.Box<Unit>
  (Fn.RealizationAt(Vertex.Box<Unit>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,FiberDescriptor.candidates(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Candidate.descriptor_at(flag)),f))

law bridgefixture_valid:
  (Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.code()))

law bridgefixture_roundtrip:
  (Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,BridgeFixture.raw(),Bank.raw(Unit,Syntax.positive_decode)))

law bridgefixture_descriptor_exact:
  ({Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.code()) == Context.descriptor(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.context()) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Context.packet(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,BridgeFixture.context())>})
