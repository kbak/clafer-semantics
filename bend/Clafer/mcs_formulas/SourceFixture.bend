import Base
import ../mcs_labels/SourceFixture.bend as Host
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Slots.bend as Slots
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

# Two distinct original arrows have the same role-graph endpoints.
def first() -> Host.Maps():
  Occurrence.Ordinary{Host.BasicOwner{},Family.MapBox{Slots.HeadMap{Unit{}}}}

def second() -> Host.Maps():
  Occurrence.Ordinary{Host.SetOwner{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def graph() -> Graph.Shape<Host.Owner,Host.Maps()>:
  Roles.graph(Host.Owner,Host.Owner,Host.family(),Host.roles())

def endpoints() -> Graph.ShapeValid(Host.Owner,Host.Maps(),graph()):
  Canonical.endpoints(Host.Owner,Host.family(),Host.live(),Host.live(),Host.live(),Host.live())

type Vertex is Data:
  SourceNode{}
  TargetNode{}
  IsolatedNode{}

def vertices(symbol: Unit) -> Data:
  Vertex

def arrows(symbol: Unit) -> Data:
  Bool

def arity(symbol: Unit) -> Graph.Shape<vertices(symbol),arrows(symbol)>:
  Graph.Shape{Fn.Code{e => SourceNode{}},Fn.Code{e => TargetNode{}}}

def signature() -> Diagram.Signature<Unit,vertices,arrows,arity>:
  Diagram.Signature{p => (arity(p),({==},(e => (SourceNode{},{==}),e => (TargetNode{},{==}))))}

def isolated(choice: Bool) -> Host.Owner:
  match choice:
    case False{}: Host.BasicOwner{}
    case True{}: Host.SetOwner{}

def vertex(choice: Bool,node: Vertex) -> Host.Owner:
  match node:
    case SourceNode{}: Host.Root{}
    case TargetNode{}: Host.BasicOwner{}
    case IsolatedNode{}: isolated(choice)

def edge(choice: Bool) -> Host.Maps():
  match choice:
    case False{}: first()
    case True{}: second()

def binding(repeated: Bool,isolated: Bool) -> Graph.Code<Vertex,Bool,Host.Owner,Host.Maps()>:
  Graph.Code{Fn.Code{vertex(isolated)},Fn.Code{e => edge(repeated)}}

def edge_valid(+repeated: Bool,+isolated: Bool,+occurrence: Bool) -> Graph.EdgeAt(Vertex,Bool,Host.Owner,Host.Maps(),arity(Unit{}),graph(),binding(repeated,isolated),occurrence):
  match repeated:
    case False{}: (first(),({==},({==},{==})))
    case True{}: (second(),({==},({==},{==})))

# [proof->req~clafer-mcs-formulas~1]
def binding_valid(+repeated: Bool,+isolated: Bool) -> Graph.Valid(Vertex,Bool,Host.Owner,Host.Maps(),arity(Unit{}),graph(),binding(repeated,isolated)):
  (v => (vertex(isolated,v),{==}),e => edge_valid(repeated,isolated,e))

def formula(+repeated: Bool,+isolated: Bool) -> Formula.Code<Unit,vertices,arrows,Host.Owner,Host.Maps()>:
  Formula.Formula{Unit{},binding(repeated,isolated)}

# [proof->req~clafer-mcs-formulas~1]
def formula_valid(+repeated: Bool,+isolated: Bool) -> Formula.Valid(Unit,vertices,arrows,arity,Host.Owner,Host.Maps(),graph(),formula(repeated,isolated)):
  binding_valid(repeated,isolated)

def owner(id: Bool) -> Host.Owner:
  match id:
    case False{}: Host.BasicOwner{}
    case True{}: Host.SetOwner{}

def is_basic(owner: Host.Owner) -> Bool:
  match owner:
    case Host.Root{}: False{}
    case Host.IntOwner{}: False{}
    case Host.StringOwner{}: False{}
    case Host.BoolOwner{}: False{}
    case Host.BasicOwner{}: True{}
    case Host.SetOwner{}: False{}
    case Host.BagOwner{}: False{}
    case Host.DerivedOwner{}: False{}

# [proof->req~clafer-mcs-formulas~1]
def arrows_distinct(same: {first() == second() : Host.Maps()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Host.Owner,Bool,is_basic,Host.BasicOwner{},Host.SetOwner{},Occurrence.owner_unique(Host.Owner,Host.family(),first(),second(),same))))
