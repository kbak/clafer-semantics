import Base
import ../realization/Conditions.bend as Conditions
import ./Source.bend as Source
import ./Whole.bend as Whole
import ./FixtureSource.bend as Context
import ./FixtureResources.bend as Resources
import ./Candidate.bend as Candidate
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../canonical_restrictions/LiteralKey.bend as Key
import ../canonical_restrictions/Choice.bend as Choice
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Fiber.bend as Fiber
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/signature/Index.bend as Index

# Positivity is explicitly parameterized by the supplied selector and its
# equality to the canonical descriptor. No closed selector is synthesized.
def Selector(-F: Data) -> Type:
  @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>

def Selected(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    -evaluate: @f: F -> Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode(f))) -> Syntax.Edge,
    -describe: Selector(F)) -> Data:
  {Descriptor.code(Bool,Syntax.Edge,F,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),decode,evaluate) == describe(Packet.packet(Bool,Syntax.Edge,F,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),decode,evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,F,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),decode,evaluate)>}

def IsModel(-F: Data,-decode: F -> Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    -evaluate: @f: F -> Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,decode(f))) -> Syntax.Edge,-describe: Selector(F)) -> Type:
  Source.IsModel(Bool,Syntax.Edge,F,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),decode,evaluate,Syntax.arity,describe)

# [proof->req~formalcd-realization-boundaries~1]
def empty_conditions() -> Source.SourceConditions(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.empty_decode,Syntax.empty_evaluate):
  Choice.of_pair(Conditions.Supported(Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode),Key.Separated(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.empty_decode,Syntax.empty_evaluate),Support.empty_supported(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode),Prior.empty_separated())

# [proof->req~formalcd-realization-boundaries~1]
def repeated_conditions() -> Source.SourceConditions(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.positive_decode,Syntax.positive_evaluate):
  Choice.of_pair(Conditions.Supported(Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode),Key.Separated(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.positive_decode,Syntax.positive_evaluate),f => (False{},Unit{}),Prior.repeated_separated())

# [proof->req~formalcd-metamodel-realization~1]
def empty_model(-describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>,+selected: {Descriptor.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)>}) -> Source.IsModel(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,describe):
  Whole.of_conditions(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,describe,selected,Resources.empty_inputs(),empty_conditions())

# [proof->req~formalcd-metamodel-realization~1]
def repeated_model(-describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>,+selected: {Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Packet.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}) -> Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,describe):
  Whole.of_conditions(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,describe,selected,Resources.repeated_inputs(),repeated_conditions())

# Both whole-model obstructions eliminate the actual satisfaction witness;
# neither requires selector alignment or an assumed primitive conclusion.
# [proof->req~formalcd-realization-boundaries~1]
def zero_rejected(-describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>,model: Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,describe)) -> Empty:
  Support.empty_result(Empty,Logic.absurd(Empty),Whole.supported(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,describe,model)(Unit{}))

# [proof->req~formalcd-realization-boundaries~1]
def collision_rejected(-describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>,model: Source.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,describe)) -> Empty:
  Syntax.collision_not_key(Key.of_separated(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,
    Whole.separated(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,describe,model)))

# Unit formula identity is unaffected by the arity-selection mutation.
# [proof->req~predicate-key~1]
def candidate_separated() -> Key.Separated(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Candidate.decode(),Candidate.evaluate()):
  f => g => bags => Prior.unit_same(f,g)

def candidate_indices(f: Unit) -> Data:
  Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.decode()(f)))

def candidate_link(+i: candidate_indices(Unit{})) -> Vertex.Box<Dependent.Head<Unit,candidate_indices>>:
  Fiber.head(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Fiber.backward(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Vertex.Box{i}))

def candidate_links_at(xs: List<&2,candidate_indices(Unit{})>) -> List<&2,Vertex.Box<Dependent.Head<Unit,candidate_indices>>>:
  match xs:
    case []: []
    case x <> rest: candidate_link(x) <> candidate_links_at(rest)

def candidate_links() -> List<&2,Vertex.Box<Dependent.Head<Unit,candidate_indices>>>:
  candidate_links_at(Candidate.occurrences())

def candidate_count() -> Nat:
  Syntax.count(Vertex.Box<Dependent.Head<Unit,candidate_indices>>,candidate_links())

# [proof->req~span-representation~1]
def repeated_count() -> {Prior.occurrence_count() == 2n : Nat}:
  {==}

def repeated_targets() -> Bool:
  Syntax.edge_eq(Vertex.Box{Syntax.positive_evaluate(Unit{},False{})},Vertex.Box{Syntax.positive_evaluate(Unit{},True{})})

# [proof->req~span-representation~1]
def repeated_targets_equal() -> {repeated_targets() == True{} : Bool}:
  {==}

# The list entries carry the original formula/occurrence identity through the
# actual encoded fiber, independently of the candidate's chosen arity.
# [proof->req~span-family-correspondence~1]
def candidate_link_original(+i: candidate_indices(Unit{})) -> {candidate_link(i) == Vertex.Box{Dependent.Head{Unit{},i}} : Vertex.Box<Dependent.Head<Unit,candidate_indices>>}:
  {==}

# [proof->req~span-family-correspondence~1]
def candidate_roundtrip(+fiber: Fiber.Fiber(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}})) ->
    {Fiber.head(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Fiber.backward(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Fiber.index(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},fiber))) == Fiber.head(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},fiber) : Vertex.Box<Dependent.Head<Unit,candidate_indices>>}:
  Fiber.roundtrip(Unit,Syntax.Edge,candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},fiber)
