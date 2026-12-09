import Base
import ../admitted/Span.bend as Ends
import ../ambient/Arrow.bend as RawArrow
import ../ambient/Vertex.bend as Vertex
import ../semantic/Fixture.bend as Logic
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../span/Fixture.bend as Old
import ../span/Iso.bend as Iso
import ../span/Span.bend as Raw
import ../support/Fixture.bend as Support
import ./Arrow.bend as Arrow
import ./Binding.bend as Binding
import ./Candidate.bend as Candidate
import ./Equality.bend as Equality
import ./Fixture.bend as Fixture
import ./IsolatedFixture.bend as Isolated
import ./Observation.bend as Observation
import ./Original.bend as Original
import ./Realization.bend as Realization
import ./Span.bend as Span

def parallel_status(proof: Span.Same(Bool,Fixture.constant(Unit,False{}),Fixture.constant(Bool,False{})) -> Empty) -> Nat:
  0n

def relabel_status(proof: Iso.Iso<Bool,Bool,Bool,Bool,Fixture.original_span(),Fixture.renamed_span()>) -> Nat:
  1n

def fixed_status(proof: Fixture.FixedOriginalEndpoints() -> Empty) -> Nat:
  0n

def endpoint_status(proof: Span.Same(Bool,Fixture.constant(Unit,False{}),Fixture.constant(Unit,True{})) -> Empty) -> Nat:
  0n

def isolated_status(proof: Binding.Same(Bool,Bool,Unit,Isolated.code(False{}),Isolated.code(True{})) -> Empty) -> Nat:
  0n

def duplicate_status(first: Binding.Valid(Bool,Bool,Unit,Isolated.shape(),Isolated.duplicate(Unit)),second: Binding.Valid(Bool,Bool,Unit,Isolated.shape(),Isolated.duplicate(Bool)),same: Binding.Same(Bool,Bool,Unit,Isolated.duplicate(Unit),Isolated.duplicate(Bool)),different: Graph.Same(Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,Isolated.duplicate(Unit),Isolated.duplicate(Bool)) -> Empty) -> Nat:
  1n

def number(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# [itest->req~span-examples~1]
# [itest->req~setmap-semantic-graph~1]
def main() -> List<&2,Nat>:
  [duplicate_status(Isolated.duplicate_admitted(Unit,Unit{}),Isolated.duplicate_admitted(Bool,False{}),Isolated.duplicate_equal(),Isolated.duplicate_raw_different),
   parallel_status(Fixture.parallel_distinct),relabel_status(Fixture.relabeling()),
   fixed_status(Fixture.relabeled_original_ids),endpoint_status(Fixture.endpoint_changed),
   isolated_status(Isolated.isolated_rejected),number(Candidate.observe(False{})),number(Candidate.observe(True{}))]
