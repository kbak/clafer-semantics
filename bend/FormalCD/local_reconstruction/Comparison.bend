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

# Each status consumes complete equality of the actual reconstructed raw value.

def empty_status(proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.empty_raw(),Bank.raw(Empty,Syntax.empty_decode))) -> Nat:
  1n

def repeated_status(proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.repeated_raw(),Bank.raw(Unit,Syntax.positive_decode))) -> Nat:
  1n

def zero_status(proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.zero_raw(),Bank.raw(Unit,Syntax.zero_decode))) -> Nat:
  1n

def collision_status(proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.collision_raw(),Bank.raw(Bool,Syntax.collision_decode))) -> Nat:
  1n

def number(value:Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def mode_code(value:Metadata.Mode) -> Nat:
  match value:
    case Metadata.Inclusion{}: 0n
    case Metadata.Ordinary{}: 1n
    case Metadata.Bag{}: 2n

def presence(value:Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>) -> Nat:
  match value:
    case None{}: 0n
    case Some{formula}: 1n

# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [empty_status(Fixture.empty_roundtrip()),repeated_status(Fixture.repeated_roundtrip()),
   zero_status(Fixture.zero_roundtrip()),collision_status(Fixture.collision_roundtrip()),
   number(String.eq(Name.text(Observation.class_name(False{})),Name.text(Observation.class_name(True{})))),
   number(String.eq(Name.text(Observation.map_name(Syntax.Edge{False{},False{},False{}})),Name.text(Observation.map_name(Syntax.Edge{False{},False{},True{}})))),
   Prior.occurrence_count(),number(Observation.isolated(False{})),number(Observation.isolated(True{})),
   mode_code(Observation.mode(Syntax.Edge{False{},False{},False{}})),presence(Observation.selected())]
