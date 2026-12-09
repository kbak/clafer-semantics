import Base
import ./NameFixtureBase.bend as F
import ./NameFixturePredefined.bend as P
import ./NameFixtureNegative.bend as Negative
import ./NameCandidate.bend as Candidate
import ./NamePacket.bend as Packet
import ../structure/Name.bend as Text
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# [proof->req~formalcd-metamodel-examples~1]
def candidate_admitted() -> Ambient.Valid(F.Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(F.Value,F.packet(Candidate.chosen_name()))):
  F.admitted(Candidate.chosen_name())

def read_target(+name: Text.Name, result: Fn.RealizationAt(Vertex.Box<Nat>,Vertex.Box<String>,Raw.target(Vertex.Box<Nat>,Vertex.Box<String>,Vertex.Box<Nat>,Arrow.wrap_span(Vertex.Box<Nat>,Vertex.Box<String>,Nat,
    Raw.Code{Fn.Code{n => Vertex.Box{n}},Fn.Code{n => Vertex.Box{Text.text(name)}}})),Vertex.Box{5n})) -> Nat:
  match result:
    case (actual,eq): String.length(Vertex.unbox(String,actual))

def observe_name(+name: Text.Name, valid: Arrow.Valid(F.Value,Packet.edge(F.Value,F.packet(name),Shape.NName{}))) -> Nat:
  match valid:
    case ((sv,tv),((source,target),(identity,respect))): read_target(name,target(Vertex.Box{5n}))

def read_source(result: Fn.RealizationAt(Vertex.Box<Nat>,Vertex.Box<Nat>,Fn.Code{x => Vertex.Box{Vertex.unbox(Nat,x)}},Vertex.Box{5n})) -> Nat:
  match result:
    case (actual,eq): Vertex.unbox(Nat,actual)

def observe_source(+name: Text.Name, valid: Arrow.Valid(F.Value,Packet.edge(F.Value,F.packet(name),Shape.NName{}))) -> Nat:
  match valid:
    case ((sv,tv),((source,target),(identity,respect))):
      read_source(source(Vertex.Box{5n}))

def bit(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def observed_parallel(b: Bool) -> Nat:
  bit(Key.first(Vertex.Box<Unit>,Vertex.Box<Unit>,Vertex.Box<Unit>,Bool,Unit,Negative.parallel_span(),P.q(),Negative.bad_link(b)))

# Actual interpreted target and original support observations, independently run.
# [impl->req~formalcd-metamodel-examples~1]
def observations() -> List<Nat>:
  [observe_name(Candidate.chosen_name(),F.name_edge_valid(Candidate.chosen_name())),
   observe_source(Candidate.chosen_name(),F.name_edge_valid(Candidate.chosen_name())),
   String.length(Text.text(F.canonical())),observed_parallel(False{}),observed_parallel(True{})]

def main() -> List<Nat>:
  observations()
