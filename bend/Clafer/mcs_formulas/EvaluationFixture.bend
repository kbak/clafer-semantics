import Base
import ./SourceFixture.bend as Source
import ./Candidate.bend as Candidate
import ./Arguments.bend as Arguments
import ./Bank.bend as Bank
import ./Code.bend as Code
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn

# The occurrence list exhausts the original arity carrier of the actual formula.
# Its repeated mapped values never remove occurrences.
def occurrences(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>) -> List<&2,Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula)>:
  match formula:
    case Formula.Formula{p,b}: [Box.Box{False{}},Box.Box{True{}}]

def occurrence(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,index: Bool) -> Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula):
  match formula:
    case Formula.Formula{p,b}: Box.Box{index}

# [proof->req~clafer-mcs-formulas~1]
def occurrences_complete(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,+arg: Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula)) -> Either<&2,&2,{arg == occurrence(formula,False{}) : Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula)},{arg == occurrence(formula,True{}) : Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula)}>:
  match formula:
    case Formula.Formula{p,b}:
      match arg:
        case Box.Box{False{}}: Inl{{==}}
        case Box.Box{True{}}: Inr{{==}}

def evaluate(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,valid: Formula.Valid(Unit,Source.vertices,Source.arrows,Source.arity,Host.Owner,Host.Maps(),Source.graph(),formula),+occurrence: Bool) -> Host.Maps():
  match formula:
    case Formula.Formula{p,b}:
      Fn.observe(Box.Box<Bool>,Host.Maps(),Arguments.evaluation(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Formula.Formula{p,b}),Box.Box{occurrence},Arguments.realizes(Unit,Source.vertices,Source.arrows,Source.arity,Host.Owner,Host.Maps(),Source.graph(),Formula.Formula{p,b},valid))

def isolated(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,valid: Formula.Valid(Unit,Source.vertices,Source.arrows,Source.arity,Host.Owner,Host.Maps(),Source.graph(),formula)) -> Host.Owner:
  match formula:
    case Formula.Formula{p,b}:
      match b:
        case Graph.Code{vc,ec}:
          match valid:
            case (vertices,edges): Fn.observe(Source.Vertex,Host.Owner,vc,Source.IsolatedNode{},vertices)

def evaluate_observed(-id: Bool,+occurrence: Bool,observed: Bank.At(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),Candidate.code(),id)) -> Host.Maps():
  match observed:
    case (formula,(same,valid)): evaluate(formula,valid,occurrence)

def isolated_observed(-id: Bool,observed: Bank.At(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),Candidate.code(),id)) -> Host.Owner:
  match observed:
    case (formula,(same,valid)): isolated(formula,valid)

def count_observed(-id: Bool,observed: Bank.At(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),Candidate.code(),id)) -> Nat:
  match observed:
    case (formula,(same,valid)): List.length(&2,Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula),occurrences(formula))

def argument(+id: Bool,+occurrence: Bool) -> Host.Maps():
  evaluate_observed(id,occurrence,Candidate.admission()(id))

def isolated_value(+id: Bool) -> Host.Owner:
  isolated_observed(id,Candidate.admission()(id))

def count(+id: Bool) -> Nat:
  count_observed(id,Candidate.admission()(id))
