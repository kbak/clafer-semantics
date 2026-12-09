import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Packet.bend as Packet
import ../canonical_model/Fixture.bend as Models
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/Source.bend as ModelSource
import ../canonical_names/Context.bend as NameContext
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../encoding/Construct.bend as Encoding
import ../realization/Bank.bend as ExactBank
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ./Candidate.bend as Candidate
import ./Canonical.bend as Canonical
import ./Decode.bend as Decode
import ./Fixture.bend as Fixture
import ./FixtureBank.bend as Bank
import ./Full.bend as Full
import ./Observation.bend as Observation
import ./Representation.bend as Representation
import ./Same.bend as Same

# Reconstruction statuses retain their explicit selector-alignment parameter.

def empty_status(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: ({Descriptor.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)>}) -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.empty_raw(describe,selected),Bank.raw(Empty,Syntax.empty_decode))) -> Nat:
  1n

def repeated_status(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: ({Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}) -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.repeated_raw(describe,selected),Bank.raw(Unit,Syntax.positive_decode))) -> Nat:
  1n

def zero_status(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: ({Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)>}) -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.zero_raw(describe,selected),Bank.raw(Unit,Syntax.zero_decode))) -> Nat:
  1n

def collision_status(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: ({Descriptor.code(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)>}) -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,Fixture.collision_raw(describe,selected),Bank.raw(Bool,Syntax.collision_decode))) -> Nat:
  1n

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def mode_number(mode: Metadata.Mode) -> Nat:
  match mode:
    case Metadata.Ordinary{}: 0n
    case Metadata.Inclusion{}: 1n
    case Metadata.Bag{}: 2n

# [itest->req~formalcd-metamodel-realization~1]
def main() -> List<&2,Nat>:
  [empty_status(describe => selected => Fixture.empty_roundtrip(describe,selected)),
   repeated_status(describe => selected => Fixture.repeated_roundtrip(describe,selected)),
   zero_status(describe => selected => Fixture.zero_roundtrip(describe,selected)),
   collision_status(describe => selected => Fixture.collision_roundtrip(describe,selected)),
   number(String.eq(Name.text(Observation.class_name(False{})),Name.text(Observation.class_name(True{})))),
   number(String.eq(Name.text(Observation.map_name(Syntax.Edge{False{},False{},False{}})),Name.text(Observation.map_name(Syntax.Edge{False{},False{},True{}})))),
   Prior.occurrence_count(),number(Observation.chosen_isolated(False{})),number(Observation.chosen_isolated(True{})),
   mode_number(Observation.mode(Syntax.Edge{False{},False{},False{}}))]
