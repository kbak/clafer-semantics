import Base
import ./Code.bend as Code
import ./WellFormed.bend as WF
import ./Bank.bend as Bank
import ./SourceFixture.bend as Source
import ./Arguments.bend as Arguments
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/signature/Index.bend as Index

def vertices(symbol: Unit) -> Data:
  Unit

def arrows(symbol: Unit) -> Data:
  Empty

def arity(symbol: Unit) -> Graph.Shape<Unit,Empty>:
  Graph.Shape{Fn.Code{x => Index.absurd(Unit,x)},Fn.Code{x => Index.absurd(Unit,x)}}

def binding() -> Graph.Code<Unit,Empty,Host.Owner,Host.Maps()>:
  Graph.Code{Fn.Code{u => Host.Root{}},Fn.Code{x => Index.absurd(Host.Maps(),x)}}

def formula() -> Formula.Code<Unit,vertices,arrows,Host.Owner,Host.Maps()>:
  Formula.Formula{Unit{},binding()}

# Empty arities retain their full isolated-vertex binding and are well typed.
# [proof->req~clafer-mcs-formulas~1]
def valid() -> Formula.Valid(Unit,vertices,arrows,arity,Host.Owner,Host.Maps(),Source.graph(),formula()):
  (u => (Host.Root{},{==}),e => Index.absurd(Graph.EdgeAt(Unit,Empty,Host.Owner,Host.Maps(),arity(Unit{}),Source.graph(),binding(),e),e))

def code() -> Code.Code<Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows>:
  Code.Code{Fn.Code{u => Host.BasicOwner{}},u => formula()}

# [proof->req~clafer-mcs-formulas~1]
def admission() -> Bank.Admission(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows,arity,Source.graph(),code()):
  u => (formula(),({==},valid()))

# [proof->req~clafer-mcs-formulas~1]
def no_argument(arg: Arguments.Args(Unit,vertices,arrows,Host.Owner,Host.Maps(),formula())) -> Empty:
  match arg:
    case Box.Box{absent}: absent

def unit_equal(+i: Unit,+j: Unit) -> {i == j : Unit}:
  match i j:
    case Unit{} Unit{}: {==}

# [proof->req~clafer-mcs-formulas~1]
def literal_key() -> WF.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows,code()):
  i => j => symbols => bags => unit_equal(i,j)

# [proof->req~clafer-mcs-formulas~1]
def rejected(valid: WF.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows,code()>) -> Empty:
  WF.no_zero_arrow(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows,code(),valid,Unit{},no_argument)

# [proof->req~clafer-mcs-formulas~1]
def total_rejected(total: WF.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,vertices,arrows,code())) -> Empty:
  no_argument(total(Unit{}))
