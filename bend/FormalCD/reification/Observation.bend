import Base
import ./Candidate.bend as Candidate
import ./Tags.bend as Tags
import ./Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def observe(-U: Data, +vertex: Vertex.Code<U>, +x: Vertex.Carrier(U,vertex), valid: Vertex.Valid(U,vertex)) -> U:
  match valid:
    case (live,injective): Fn.observe(Vertex.Carrier(U,vertex),U,Vertex.embedding(U,vertex),x,live)

def extent(+node: Shape.Node, +x: Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(node))) -> Tags.Object<Bool,Bool,Empty,Symbol.Symbol>:
  observe(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(node),x,Candidate.admitted(node))

def name_of(x: Tags.Object<Bool,Bool,Empty,Symbol.Symbol>) -> String:
  Name.text(Tags.read_text(Bool,Bool,Empty,Symbol.Symbol,Name.Name{"",{==}},x))

def arity(s: Symbol.Symbol) -> Nat:
  match s:
    case Symbol.Cover{n}: n
    case Symbol.Disjoint{n}: n
    case Symbol.KeyFamily{n}: n
    case Symbol.Inverse{}: 0n
    case Symbol.Commutation{}: 0n
    case Symbol.SetValued{}: 0n
    case Symbol.Total{}: 0n
    case Symbol.SingleValued{}: 0n
    case Symbol.Inclusion{}: 0n
    case Symbol.TargetMultiplicity{r}: 0n
    case Symbol.SourceMultiplicity{r}: 0n

# These values are read through the actual admitted vertex family.
def main() -> List<&2,Nat>:
  [number(String.eq(name_of(extent(Shape.PredefStr{},Vertex.Box{Unit{}})),"Reserved")),
   number(Tags.read_vertex(Bool,Bool,Empty,Symbol.Symbol,False{},extent(Shape.Class{},Vertex.Box{True{}}))),
   number(Tags.read_arrow(Bool,Bool,Empty,Symbol.Symbol,False{},extent(Shape.Map{},Vertex.Box{True{}}))),
   number(Classification.annotated(Bool,Metadata.NoPredefined{})),
   arity(Tags.read_symbol(Bool,Bool,Empty,Symbol.Symbol,Symbol.Total{},extent(Shape.Signature{},Vertex.Box{Symbol.Cover{42n}}))),
   number(String.eq(name_of(extent(Shape.StringClass{},Vertex.Box{Name.Name{"π🚀",{==}}})),"π🚀"))]
