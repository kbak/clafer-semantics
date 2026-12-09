import Base
import ./Candidate.bend as Candidate
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/family/Dependent.bend as Dependent

def embed(-U: Data, +vertex: Vertex.Code<U>, +x: Vertex.Carrier(U,vertex), valid: Vertex.Valid(U,vertex)) -> U:
  match valid:
    case (live,injective): Fn.observe(Vertex.Carrier(U,vertex),U,Vertex.embedding(U,vertex),x,live)

def target(-U: Data, +arrow: Arrow.Code<U>, +h: Arrow.Head(U,arrow), valid: Arrow.Valid(U,arrow)) -> U:
  match arrow:
    case Arrow.Code{s,t,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},key}:
      match valid:
        case ((source_valid,target_valid),((source,target),(keys,respect))):
          embed(U,t,Fn.observe(Vertex.Box<H>,Vertex.Carrier(U,t),Raw.target(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}})),h,target),target_valid)

def endpoint(+e: Shape.Edge, +h: Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(e))) -> Tags.Object<Unit,Bool,Unit,Symbol.Symbol>:
  target(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(e),h,Candidate.arrow_valid(e))

def number(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def arg(i: Bool) -> Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})):
  Vertex.Box{Dependent.Head{Unit{},i}}

def position(h: Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{}))) -> Bool:
  match h:
    case Vertex.Box{Dependent.Head{f,i}}: i

def arrow_value(x: Tags.Object<Unit,Bool,Unit,Symbol.Symbol>) -> Nat:
  number(Tags.read_arrow(Unit,Bool,Unit,Symbol.Symbol,False{},x))

def name_value(x: Tags.Object<Unit,Bool,Unit,Symbol.Symbol>) -> String:
  Name.text(Tags.read_text(Unit,Bool,Unit,Symbol.Symbol,Name.Name{"",{==}},x))

def inverse(s: Symbol.Symbol) -> Nat:
  match s:
    case Symbol.Inverse{}: 1n
    case Symbol.Commutation{}: 0n
    case Symbol.KeyFamily{n}: 0n
    case Symbol.Cover{n}: 0n
    case Symbol.Disjoint{n}: 0n
    case Symbol.SetValued{}: 0n
    case Symbol.Total{}: 0n
    case Symbol.SingleValued{}: 0n
    case Symbol.Inclusion{}: 0n
    case Symbol.TargetMultiplicity{r}: 0n
    case Symbol.SourceMultiplicity{r}: 0n

# Endpoints are evaluated through the actual admitted arrow presentations.
def main() -> List<&2,Nat>:
  [number(position(arg(False{}))),number(position(arg(True{}))),
   arrow_value(endpoint(Shape.Args{},arg(False{}))),arrow_value(endpoint(Shape.Args{},arg(True{}))),
   arrow_value(endpoint(Shape.MapIn{},Vertex.Box{Vertex.Box{True{}}})),
   number(String.eq(name_value(endpoint(Shape.Name{},Vertex.Box{Vertex.Box{Basic.Map{False{}}}})),"edge")),
   number(String.eq(name_value(endpoint(Shape.PredefStrIn{},Vertex.Box{Vertex.Box{Unit{}}})),"Reserved")),
   inverse(Tags.read_symbol(Unit,Bool,Unit,Symbol.Symbol,Symbol.Total{},endpoint(Shape.Pred{},Vertex.Box{Vertex.Box{Unit{}}})))]
