import Base
import ./Code.bend as Bank
import ./Bank.bend as Admission
import ./BankFixture.bend as Original
import ./MovedFixture.bend as Moved
import ./SourceFixture.bend as Source
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn

# [impl->req~clafer-mcs-formulas~1]
def separated_arguments() -> Bool:
  True{}

def code_at(choice: Bool) -> Bank.Code<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows>:
  match choice:
    case True{}: Original.code()
    case False{}: Moved.code()

def code() -> Bank.Code<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows>:
  code_at(separated_arguments())

# [proof->req~clafer-mcs-formulas~1]
def bindings_at(+choice: Bool) -> Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code_at(choice)):
  match choice:
    case True{}: Original.bindings()
    case False{}: Moved.bindings()

def live_at(+choice: Bool) -> Fn.Realizes(Bool,Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,Bank.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code_at(choice))):
  match choice:
    case True{}: Original.live()
    case False{}: Moved.live()

# [proof->req~clafer-mcs-formulas~1]
def owners_retained(+choice: Bool) -> Fn.Same(Bool,Host.Owner,Bank.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code_at(choice)),Bank.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Original.code())):
  match choice:
    case True{}: Fn.refl(Bool,Host.Owner,Fn.Code{Source.owner})
    case False{}: Fn.refl(Bool,Host.Owner,Fn.Code{Source.owner})

# [proof->req~clafer-mcs-formulas~1]
def admission_at(+choice: Bool) -> Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code_at(choice)):
  match choice:
    case True{}: Original.admission()
    case False{}: Moved.admission()

def admission() -> Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  admission_at(separated_arguments())
