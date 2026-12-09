import Base
import ./KeySatisfaction.bend as Key
import ../canonical_arities/Fiber.bend as Fiber
import ./TotalFixture.bend as Context
import ../canonical_restrictions/Fixture.bend as Source
import ../canonical_restrictions/LiteralKey.bend as Literal
import ../disciplines/ArityPacket.bend as ArityPacket
import ../vocabulary/Formula.bend as Formula
import ../realization/Arguments.bend as Exact
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Fixture.bend as Logic

def Meaning(-F: Data, -decode: F -> Formula.Code<Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge>,
    -evaluate: @f: F -> Source.edges(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,decode(f))) -> Source.Edge) -> Type:
  Key.Satisfies(Bool,Source.Edge,F,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),decode,evaluate)

# A full formula's isolated vertex remains part of its identity. The two
# formulas have equal argument bags and symbols, but distinct full bindings.
# [proof->req~formalcd-formula-identity~1]
# [proof->req~formalcd-realization-boundaries~1]
def collision_rejected(evidence: Meaning(Bool,Source.collision_decode,Source.collision_evaluate)) -> Empty:
  Source.collision_not_key(Key.primitive(Bool,Source.Edge,Bool,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),Source.collision_decode,Source.collision_evaluate,evidence))

def empty_separated_at(+f: Empty, +g: Empty, bags: Literal.Antecedent(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Source.empty_decode,Source.empty_evaluate,f,g)) -> {f == g : Empty}:
  match f:

def empty_separated() -> Literal.Separated(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Source.empty_decode,Source.empty_evaluate):
  empty_separated_at

def unit_same(+f: Unit, +g: Unit) -> {f == g : Unit}:
  match f g:
    case Unit{} Unit{}: {==}

def repeated_separated() -> Literal.Separated(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Source.positive_decode,Source.positive_evaluate):
  f => g => bags => unit_same(f,g)

# Two different original occurrences with equal endpoint values are a bag.
def RepeatedSet() -> Type:
  Unary.SetValued(ArityPacket.Formulas(Source.ambient(Unit),Source.positive_packet()),ArityPacket.Maps(Source.ambient(Unit),Source.positive_packet()),ArityPacket.args_Head(Source.ambient(Unit),Source.positive_packet()),ArityPacket.args_Identity(Source.ambient(Unit),Source.positive_packet()),ArityPacket.args_span(Source.ambient(Unit),Source.positive_packet()),ArityPacket.args_key(Source.ambient(Unit),Source.positive_packet()))

def position(h: Vertex.Box<Dependent.Head<Unit,u => Bool>>) -> Bool:
  match h:
    case Vertex.Box{head}:
      match head:
        case Dependent.Head{u,i}: i

# [proof->req~span-representation~1]
def repeated_not_set(proof: RepeatedSet()) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Dependent.Head<Unit,u => Bool>>,Bool,position,Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},
    proof(Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},Ends.Ends{{==},{==}})))

# Enumerate both original arity positions through the certified canonical fiber.
def original_link(+i: Bool) -> Vertex.Box<Dependent.Head<Unit,u => Bool>>:
  Fiber.head(Unit,Source.Edge,u => Bool,Source.positive_evaluate,Vertex.Box{Unit{}},Fiber.backward(Unit,Source.Edge,u => Bool,Source.positive_evaluate,Vertex.Box{Unit{}},Vertex.Box{i}))

def original_links() -> List<&2,Vertex.Box<Dependent.Head<Unit,u => Bool>>>:
  [original_link(False{}),original_link(True{})]

def occurrence_count() -> Nat:
  Source.count(Vertex.Box<Dependent.Head<Unit,u => Bool>>,original_links())

# [proof->req~span-representation~1]
def occurrence_count_exact() -> {occurrence_count() == 2n : Nat}:
  {==}

# [proof->req~span-family-correspondence~1]
def original_index(+i: Bool) -> {position(original_link(i)) == i : Bool}:
  {==}

def empty_target(+f: Empty, +i: Source.edges(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode(f)))) ->
    Fn.At(Source.edges(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode(f))),Source.Edge,
      Graph.edge_code(Source.vertices(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode(f))),Source.edges(Formula.symbol(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode(f))),Bool,Source.Edge,Formula.binding(Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode(f))),i,Source.empty_evaluate(f,i)):
  match f:

def empty_arguments() -> Exact.Exact<Empty,Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode,Source.empty_evaluate>:
  Exact.Exact{f => i => (Source.empty_evaluate(f,i),{==}),empty_target}

# [proof->req~predicate-key~1]
# [proof->req~formalcd-realization-boundaries~1]
def empty_meaning() -> Meaning(Empty,Source.empty_decode,Source.empty_evaluate):
  Key.from_inputs(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),Source.empty_decode,Source.empty_evaluate,
    Source.endpoint_live(),f => (Source.empty_decode(f),{==}),empty_arguments(),empty_separated())

# [proof->req~predicate-key~1]
# [proof->req~formalcd-realization-boundaries~1]
def repeated_meaning() -> Meaning(Unit,Source.positive_decode,Source.positive_evaluate):
  Key.from_inputs(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),Source.positive_decode,Source.positive_evaluate,
    Source.endpoint_live(),f => (Source.positive_decode(f),{==}),Source.positive_arguments(),repeated_separated())

def empty_key() -> Source.LiteralKey(Empty,Source.empty_packet()):
  Key.primitive(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),Source.empty_decode,Source.empty_evaluate,empty_meaning())

def repeated_key() -> Source.LiteralKey(Unit,Source.positive_packet()):
  Key.primitive(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Source.shape(),Source.positive_decode,Source.positive_evaluate,repeated_meaning())

def empty_observation(proof: Source.LiteralKey(Empty,Source.empty_packet())) -> Nat:
  1n

def repeated_observation(proof: Source.LiteralKey(Unit,Source.positive_packet())) -> Nat:
  1n

# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [empty_observation(empty_key()),repeated_observation(repeated_key()),
   occurrence_count()]
