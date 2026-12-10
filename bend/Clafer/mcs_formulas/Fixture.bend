import Base
import ./SourceFixture.bend as Source
import ./BankFixture.bend as Original
import ./MovedFixture.bend as Moved
import ./EvaluationFixture.bend as Evaluation
import ./PositiveFixture.bend as Positive
import ./IsolatedFixture.bend as Isolated
import ./PermutationFixture.bend as Permutation
import ./Arguments.bend as Arguments
import ./Bag.bend as Bag
import ./Code.bend as Code
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# [proof->req~clafer-mcs-formulas~1]
def repeated_images() -> {Evaluation.evaluate(Original.formula(False{}),Source.formula_valid(False{},False{}),False{}) == Evaluation.evaluate(Original.formula(False{}),Source.formula_valid(False{},False{}),True{}) : Host.Maps()}:
  {==}

# [proof->req~clafer-mcs-formulas~1]
def occurrences_distinct(+formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,same: {Evaluation.occurrence(formula,False{}) == Evaluation.occurrence(formula,True{}) : Arguments.Args(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula)}) -> Empty:
  match formula:
    case Formula.Formula{p,b}: Logic.false_true(Equal.cong(Box.Box<Bool>,Bool,Box.unbox(Bool),Box.Box{False{}},Box.Box{True{}},same))

def image_value(-code: Relation.Code<Box.Box<Bool>,Box.Box<Bool>>,result: &y: Box.Box<Bool> -> Relation.Core(Box.Box<Bool>,Box.Box<Bool>,code,Box.Box{False{}},y)) -> Bool:
  match result:
    case (y,proof): Box.unbox(Bool,y)

def image(bag: Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Permutation.formula(),Permutation.swapped_formula())) -> Bool:
  match bag:
    case Bag.Bijection{code,forth,back,out,into,preserves}: image_value(code,forth(Box.Box{False{}}))

# [proof->req~clafer-mcs-formulas~1]
def permutation_image() -> {image(Permutation.same_bag()) == True{} : Bool}:
  {==}

# Actual declaration membership retains the full binding, not just its bag.
# [proof->req~clafer-mcs-formulas~1]
def declared(+id: Bool) -> Diagram.Declared(Unit,Source.vertices,Source.arrows,Source.arity,Host.Owner,Host.Maps(),Source.graph(),Code.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code()),Unit{},Source.binding(id,id)):
  (Source.binding_valid(id,id),Code.contains(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code(),id,Original.formula(id),{==}))

def wrong_bag_result(proof: ({Unit{} == Unit{} : Unit} & Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(True{}),Moved.formula(True{})))) -> Empty:
  match proof:
    case (symbol,bag): Positive.different_backward(bag)

def wrong_formula(+id: Bool,proof: Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(id),Moved.formula(True{}))) -> Empty:
  match id:
    case False{}: Isolated.different(proof)
    case True{}: wrong_bag_result(Arguments.of_formula_same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(True{}),Moved.formula(True{}),proof))

def move_same(-id: Bool,-f: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,same: {f == Original.formula(id) : Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>},full: Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),f,Moved.formula(True{}))) -> Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(id),Moved.formula(True{})):
  %same : Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),_,Moved.formula(True{}))
  full

# The bank with [A,A] at the Basic isolated vertex does not thereby declare
# the same arrows at the different isolated Set vertex.
# [proof->req~clafer-mcs-formulas~1]
def wrong_isolated_not_declared(member: Code.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code(),Unit{},Source.binding(False{},True{}))) -> Empty:
  match member:
    case (id,(f,(observed,full))): wrong_formula(id,move_same(id,f,observed,full))
