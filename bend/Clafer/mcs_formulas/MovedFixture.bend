import Base
import ./Code.bend as Bank
import ./Bag.bend as Bag
import ./Arguments.bend as Arguments
import ./WellFormed.bend as WF
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/semantic/Fixture.bend as Logic
import ./Bank.bend as Admission
import ./SourceFixture.bend as Source
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn

# Both formulas now have the same literal argument bag. The second retains
# its isolated SetOwner vertex, so the two complete formulas still differ.
def formula(id: Bool) -> Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>:
  Source.formula(False{},id)

def code() -> Bank.Code<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows>:
  Bank.Code{Fn.Code{Source.owner},formula}

# [proof->req~clafer-mcs-formulas~1]
def live() -> Fn.Realizes(Bool,Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,Bank.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code())):
  i => (formula(i),{==})

# [proof->req~clafer-mcs-formulas~1]
def bindings() -> Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  i => Source.formula_valid(False{},i)

# [proof->req~clafer-mcs-formulas~1]
def admission() -> Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  Admission.admit(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code(),live(),bindings())

# Literal bags coincide even though the isolated vertices remain different.
# [proof->req~clafer-mcs-formulas~1]
def same_bag() -> Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula(False{}),formula(True{})):
  Bag.refl(Box.Box<Bool>,Host.Maps(),Fn.Code{x => Source.first()})

# [proof->req~clafer-mcs-formulas~1]
def rejected(key: WF.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code())) -> Empty:
  Logic.false_true(key(False{},True{},{==},same_bag()))
