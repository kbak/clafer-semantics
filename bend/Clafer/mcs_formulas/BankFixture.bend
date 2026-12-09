import Base
import ./Code.bend as Bank
import ./Bank.bend as Admission
import ./SourceFixture.bend as Source
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn

def formula(id: Bool) -> Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>:
  +which: Bool = id
  Source.formula(which,which)

def code() -> Bank.Code<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows>:
  Bank.Code{Fn.Code{Source.owner},formula}

# [proof->req~clafer-mcs-formulas~1]
def live() -> Fn.Realizes(Bool,Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,Bank.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code())):
  i => (formula(i),{==})

# [proof->req~clafer-mcs-formulas~1]
def bindings() -> Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  i => Source.formula_valid(i,i)

# [proof->req~clafer-mcs-formulas~1]
def admission() -> Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  Admission.admit(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code(),live(),bindings())
