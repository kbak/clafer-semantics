import Base
import ./SourceFixture.bend as Source
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

type Vertex is Data:
  SourceNode{}
  TargetNode{}
  IsolatedNode{}

def vertices(p: Unit) -> Data:
  Vertex

def arrows(p: Unit) -> Data:
  Bool

def arity(p: Unit) -> Graph.Shape<Vertex,Bool>:
  Graph.Shape{Fn.Code{x => SourceNode{}},Fn.Code{x => TargetNode{}}}

def signature() -> Diagram.Signature<Unit,vertices,arrows,arity>:
  Diagram.Signature{p => (arity(p),({==},(x => (SourceNode{},{==}),x => (TargetNode{},{==}))))}

def owner(e: Source.Maps()) -> Source.Owner:
  Occurrence.owner(Source.Owner,Source.family(),e)

def vertex(+e: Source.Maps(),v: Vertex) -> Source.Owner:
  match v:
    case SourceNode{}: Source.source(e)
    case TargetNode{}: Source.target(e)
    case IsolatedNode{}: owner(e)

def binding(+e: Source.Maps()) -> Graph.Code<Vertex,Bool,Source.Owner,Source.Maps()>:
  Graph.Code{Fn.Code{v => vertex(e,v)},Fn.Code{index => e}}

# [proof->req~clafer-gluing-examples~1]
def binding_valid(+e: Source.Maps()) -> Graph.Valid(Vertex,Bool,Source.Owner,Source.Maps(),arity(Unit{}),Source.graph(),binding(e)):
  (v => (vertex(e,v),{==}),index => (e,({==},({==},{==}))))

def formula(+e: Source.Maps()) -> Formula.Code<Unit,vertices,arrows,Source.Owner,Source.Maps()>:
  Formula.Formula{Unit{},binding(e)}

# [proof->req~clafer-gluing-examples~1]
def formula_valid(+e: Source.Maps()) -> Formula.Valid(Unit,vertices,arrows,arity,Source.Owner,Source.Maps(),Source.graph(),formula(e)):
  binding_valid(e)

# IDs are the original actual role maps. Every formula has two distinct
# argument occurrences, repeated at that same map, and one isolated vertex.
# [impl->req~clafer-gluing-examples~1]
def code() -> Bank.Code<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows>:
  Bank.Code{Fn.Code{owner},e => formula(e)}

def live() -> Fn.Realizes(Source.Maps(),Formula.Code<Unit,vertices,arrows,Source.Owner,Source.Maps()>,Bank.formulas(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows,code())):
  e => (formula(e),{==})

# [proof->req~clafer-gluing-examples~1]
def admission() -> Admission.Admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows,arity,Source.graph(),code()):
  Admission.admit(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows,arity,Source.graph(),code(),live(),formula_valid)

def reflected(-i: Source.Maps(),-j: Source.Maps(),+relation: Relation.Code<Box.Box<Bool>,Box.Box<Bool>>,
    preserves: Bag.Preserves(Box.Box<Bool>,Box.Box<Bool>,Source.Maps(),Fn.Code{x => i},Fn.Code{x => j},relation),
    result: &y: Box.Box<Bool> -> Relation.Core(Box.Box<Bool>,Box.Box<Bool>,relation,Box.Box{False{}},y)) -> {i == j : Source.Maps()}:
  match result:
    case (y,related): Equal.sym(Source.Maps(),j,i,preserves(Box.Box{False{}},y,related))

# [proof->req~clafer-gluing-examples~1]
def key(+i: Source.Maps(),+j: Source.Maps(),symbols: {Unit{} == Unit{} : Unit},bag: Arguments.SameBag(Unit,vertices,arrows,Source.Owner,Source.Maps(),formula(i),formula(j))) -> {i == j : Source.Maps()}:
  match bag:
    case Bag.Bijection{relation,forth,back,out,into,preserves}: reflected(i,j,relation,preserves,forth(Box.Box{False{}}))

# [proof->req~clafer-gluing-examples~1]
def total() -> WF.TotalArgs(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows,code()):
  e => Box.Box{False{}}

# [proof->req~clafer-gluing-examples~1]
def valid() -> WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,vertices,arrows,code()>:
  WF.WellFormed{total(),key}

def occurrences() -> List<&2,Box.Box<Bool>>:
  [Box.Box{False{}},Box.Box{True{}}]

# [proof->req~clafer-gluing-examples~1]
def complete(arg: Box.Box<Bool>) -> Either<&2,&2,{arg == Box.Box{False{}} : Box.Box<Bool>},{arg == Box.Box{True{}} : Box.Box<Bool>}>:
  match arg:
    case Box.Box{False{}}: Inl{{==}}
    case Box.Box{True{}}: Inr{{==}}

def occurrences_at(+id: Source.Maps()) -> List<&2,Arguments.Args(Unit,vertices,arrows,Source.Owner,Source.Maps(),formula(id))>:
  occurrences()

