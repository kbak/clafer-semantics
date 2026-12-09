import Base
import ../closed_arity/Fixture.bend as ClosedFixture
import ../closed_arity/Model.bend as ClosedModel
import ./Representation.bend as Representation
import ./Canonical.bend as Canonical
import ./Decode.bend as Decode
import ./Full.bend as Full
import ./Candidate.bend as Candidate
import ../reconstruction/Same.bend as Same
import ../reconstruction/FixtureBank.bend as Bank
import ../reconstruction/Representation.bend as Modes
import ../reconstruction/Membership.bend as Membership
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_names/Context.bend as NameContext
import ../canonical_arities/Context.bend as ArityContext
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/Descriptor.bend as Slots
import ../reification/Tags.bend as Tags
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../encoding/Construct.bend as Encoding
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

def empty_code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Canonical.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)

# Validity records endpoints and complete packet restriction, without a selector.
# [proof->req~formalcd-realization-boundaries~1]
def empty_valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,empty_code()):
  Canonical.valid(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.endpoint_live())

def empty_raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,empty_code(),empty_valid())

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def empty_roundtrip() -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,empty_raw(),Bank.raw(Empty,Syntax.empty_decode)):
  Full.roundtrip(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,Bank.member(Empty,Syntax.empty_decode),Syntax.endpoint_live(),Bank.respects(Empty,Syntax.empty_decode),Bank.empty_exact())

def repeated_code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Canonical.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

# Validity records endpoints and complete packet restriction, without a selector.
# [proof->req~formalcd-realization-boundaries~1]
def repeated_valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,repeated_code()):
  Canonical.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live())

def repeated_raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,repeated_code(),repeated_valid())

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def repeated_roundtrip() -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,repeated_raw(),Bank.raw(Unit,Syntax.positive_decode)):
  Full.roundtrip(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Bank.member(Unit,Syntax.positive_decode),Syntax.endpoint_live(),Bank.respects(Unit,Syntax.positive_decode),Bank.repeated_exact())

def zero_code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Canonical.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)

# Validity records endpoints and complete packet restriction, without a selector.
# [proof->req~formalcd-realization-boundaries~1]
def zero_valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,zero_code()):
  Canonical.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.endpoint_live())

def zero_raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,zero_code(),zero_valid())

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def zero_roundtrip() -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,zero_raw(),Bank.raw(Unit,Syntax.zero_decode)):
  Full.roundtrip(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,Bank.member(Unit,Syntax.zero_decode),Syntax.endpoint_live(),Bank.respects(Unit,Syntax.zero_decode),Bank.zero_exact())

def collision_code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Canonical.code(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)

# Validity records endpoints and complete packet restriction, without a selector.
# [proof->req~formalcd-realization-boundaries~1]
def collision_valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,collision_code()):
  Canonical.valid(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.endpoint_live())

def collision_raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,collision_code(),collision_valid())

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def collision_roundtrip() -> Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,collision_raw(),Bank.raw(Bool,Syntax.collision_decode)):
  Full.roundtrip(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,Bank.member(Bool,Syntax.collision_decode),Syntax.endpoint_live(),Bank.respects(Bool,Syntax.collision_decode),Bank.collision_exact())

def candidate_code_at(+flag: Bool) -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Representation.Code{Syntax.shape(),Encoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate),NameContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Empty,Source.metadata()),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),Syntax.positive_packet(),Candidate.descriptor_at(flag),Modes.Modes{Metadata.modes(Bool,Syntax.Edge,Empty,Source.metadata())}}

def candidate_code() -> Representation.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  candidate_code_at(Candidate.canonical())

# Representation validity and complete packet/restriction agreement survive
# mutation. Neither descriptor validity nor model satisfaction is a premise.
# [proof->req~formalcd-realization-boundaries~1]
def candidate_valid_at(+flag: Bool) -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,candidate_code_at(flag)):
  (Syntax.endpoint_live(),Packet.full_map_same(Bool,Syntax.Edge,Unit,Syntax.Symbol,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate))

# [proof->req~formalcd-realization-boundaries~1]
def candidate_valid() -> Representation.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,candidate_code()):
  candidate_valid_at(Candidate.canonical())

def candidate_raw_at(+flag: Bool) -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  Decode.raw(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,candidate_code_at(flag),candidate_valid_at(flag))

def candidate_raw() -> Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>:
  candidate_raw_at(Candidate.canonical())

# An absent local candidate removes the actual declaration, even when all
# represented graph and metadata fields remain valid and unchanged.
# [proof->req~formalcd-declarations~1]
def missing_member(+query: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,member: Membership.Member<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Candidate.descriptor_at(False{}),query>) -> Empty:
  match member:
    case Membership.Member{object,candidate,selected,same}:
      Logic.false_true(Equal.cong(Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,Bool,Slots.is_some(Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>),None{},Some{candidate},selected))

# [proof->req~formalcd-realization-boundaries~1]
def missing_roundtrip_rejected(proof: Same.Same(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Empty,candidate_raw_at(False{}),Bank.raw(Unit,Syntax.positive_decode))) -> Empty:
  match proof:
    case (endpoints,(metadata,(forward,backward))):
      missing_member(Syntax.full(True{}),backward(Syntax.Repeated{},Graph.Code{Fn.Code{Syntax.vertex_image(True{})},Fn.Code{Syntax.repeated_edge}},Bank.repeated_registered(Unit{})))

# [proof->req~formalcd-realization-boundaries~1]
def zero_not_model(model: ClosedModel.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,ClosedFixture.zero_binding())) -> Empty:
  ClosedFixture.zero_rejected(model)

# [proof->req~formalcd-realization-boundaries~1]
def collision_not_model(model: ClosedModel.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,ClosedFixture.collision_binding())) -> Empty:
  ClosedFixture.collision_rejected(model)
