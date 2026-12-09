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
import ./FixtureLAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_roundtrip():
  Fixture.repeated_roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_valid():
  Fixture.empty_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_roundtrip():
  Fixture.empty_roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_valid():
  Fixture.repeated_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_roundtrip():
  Fixture.repeated_roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_valid():
  Fixture.zero_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_roundtrip():
  Fixture.zero_roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_valid():
  Fixture.collision_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_roundtrip():
  Fixture.collision_roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_candidate_valid_at(flag):
  Fixture.candidate_valid_at(flag)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_candidate_valid():
  Fixture.candidate_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_missing_member(query,member):
  Fixture.missing_member(query,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_missing_roundtrip_rejected(proof):
  Fixture.missing_roundtrip_rejected(proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_not_model(model):
  Fixture.zero_not_model(model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_not_model(model):
  Fixture.collision_not_model(model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_local_candidate(f):
  Observation.local_candidate(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_chosen(f):
  Observation.chosen(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_isolated_exact(f):
  Observation.isolated_exact(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_duplicate_class_names():
  Observation.duplicate_class_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_duplicate_map_names():
  Observation.duplicate_map_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_retained_mode(e):
  Observation.retained_mode(e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_selected_at(flag,f):
  Candidate.selected_at(flag,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bridgefixture_valid():
  BridgeFixture.valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bridgefixture_roundtrip():
  BridgeFixture.roundtrip()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bridgefixture_descriptor_exact():
  BridgeFixture.descriptor_exact()
