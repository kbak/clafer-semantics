import Base
import ./Bag.bend as Bag
import ./WellFormed.bend as WF
import ./Arguments.bend as Arguments
import ./BankFixture.bend as Original
import ./SourceFixture.bend as Source
import ../mcs_labels/SourceFixture.bend as Host
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# A single live image from the bag bijection already distinguishes the two
# constant bags of different original role-arrow identities.
def forward_conflict(-code: Relation.Code<Box.Box<Bool>,Box.Box<Bool>>,preserves: Bag.Preserves(Box.Box<Bool>,Box.Box<Bool>,Host.Maps(),Arguments.evaluation(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(False{})),Arguments.evaluation(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(True{})),code),image: &y: Box.Box<Bool> -> Relation.Core(Box.Box<Bool>,Box.Box<Bool>,code,Box.Box{False{}},y)) -> Empty:
  match image:
    case (y,related): Source.arrows_distinct(Equal.sym(Host.Maps(),Source.second(),Source.first(),preserves(Box.Box{False{}},y,related)))

# [proof->req~clafer-mcs-formulas~1]
def different_forward(bag: Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(False{}),Original.formula(True{}))) -> Empty:
  match bag:
    case Bag.Bijection{code,forth,back,out,into,preserves}: forward_conflict(code,preserves,forth(Box.Box{False{}}))

def backward_conflict(-code: Relation.Code<Box.Box<Bool>,Box.Box<Bool>>,preserves: Bag.Preserves(Box.Box<Bool>,Box.Box<Bool>,Host.Maps(),Arguments.evaluation(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(True{})),Arguments.evaluation(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(False{})),code),image: &y: Box.Box<Bool> -> Relation.Core(Box.Box<Bool>,Box.Box<Bool>,code,Box.Box{False{}},y)) -> Empty:
  match image:
    case (y,related): Source.arrows_distinct(preserves(Box.Box{False{}},y,related))

# [proof->req~clafer-mcs-formulas~1]
def different_backward(bag: Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(True{}),Original.formula(False{}))) -> Empty:
  match bag:
    case Bag.Bijection{code,forth,back,out,into,preserves}: backward_conflict(code,preserves,forth(Box.Box{False{}}))

# [proof->req~clafer-mcs-formulas~1]
def key(+i: Bool,+j: Bool,symbols: {Unit{} == Unit{} : Unit},bag: Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Original.formula(i),Original.formula(j))) -> {i == j : Bool}:
  match i j:
    case False{} False{}: {==}
    case False{} True{}: Index.absurd({False{} == True{} : Bool},different_forward(bag))
    case True{} False{}: Index.absurd({True{} == False{} : Bool},different_backward(bag))
    case True{} True{}: {==}

# [proof->req~clafer-mcs-formulas~1]
def total() -> WF.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code()):
  id => Box.Box{False{}}

# [proof->req~clafer-mcs-formulas~1]
def valid() -> WF.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code()>:
  WF.WellFormed{total(),key}
