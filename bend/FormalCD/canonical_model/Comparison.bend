import Base
import ./Source.bend as Source
import ./FixtureSource.bend as Context
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../reification/Tags.bend as Tags
import ./Fixture.bend as Fixture
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_reflection/KeyFixture.bend as Prior

# The positive observations carry conditional full-model constructors: selector
# alignment is explicit, rather than claiming a synthesized global selector.
def empty_accepted(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: {Descriptor.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)>} -> Source.IsModel(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,describe)) -> Nat:
  1n

def repeated_accepted(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> @+selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>} -> Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,describe)) -> Nat:
  1n

def zero_rejected(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,describe) -> Empty) -> Nat:
  0n

def collision_rejected(proof: @-describe: (@p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> Source.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,describe) -> Empty) -> Nat:
  0n

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

# [itest->req~formalcd-metamodel-realization~1]
def main() -> List<&2,Nat>:
  [empty_accepted(describe => selected => Fixture.empty_model(describe,selected)),repeated_accepted(describe => selected => Fixture.repeated_model(describe,selected)),
   zero_rejected(describe => model => Fixture.zero_rejected(describe,model)),collision_rejected(describe => model => Fixture.collision_rejected(describe,model)),
   Prior.occurrence_count(),number(Fixture.repeated_targets()),Fixture.candidate_count()]
