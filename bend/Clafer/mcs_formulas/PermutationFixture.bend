import Base
import ./Bag.bend as Bag
import ./WellFormed.bend as WF
import ../../DPGraph/semantic/Fixture.bend as Logic
import ./Code.bend as Code
import ./Bank.bend as Bank
import ./BagFixture.bend as BoxBag
import ./Arguments.bend as Arguments
import ./SourceFixture.bend as Source
import ../mcs_labels/SourceFixture.bend as Host
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Fixture.bend as Old
import ../../FormalCD/vocabulary/Formula.bend as Formula

# These two full bindings list the same distinct original role arrows in
# opposite occurrence order. Their source/target incidence is unchanged.
def binding() -> Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()>:
  Graph.Code{Fn.Code{Source.vertex(False{})},Fn.Code{Source.edge}}

def swapped() -> Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()>:
  Graph.Code{Fn.Code{Source.vertex(True{})},Fn.Code{x => Source.edge(Bool.not(x))}}

# [proof->req~clafer-mcs-formulas~1]
def valid() -> Graph.Valid(Source.Vertex,Bool,Host.Owner,Host.Maps(),Source.arity(Unit{}),Source.graph(),binding()):
  (v => (Source.vertex(False{},v),{==}),e => Source.edge_valid(e,False{},e))

# [proof->req~clafer-mcs-formulas~1]
def swapped_valid() -> Graph.Valid(Source.Vertex,Bool,Host.Owner,Host.Maps(),Source.arity(Unit{}),Source.graph(),swapped()):
  (v => (Source.vertex(True{},v),{==}),e => Source.edge_valid(Bool.not(e),True{},e))

def relation() -> Relation.Code<Bool,Bool>:
  Relation.Code{x => y => {y == Bool.not(x) : Bool}}

def out(+x: Bool,+y: Bool,+z: Bool,first: Relation.Core(Bool,Bool,relation(),x,y),second: Relation.Core(Bool,Bool,relation(),x,z)) -> {y == z : Bool}:
  match first second:
    case Relation.Witness{same} Relation.Witness{other}: Equal.trans(Bool,y,Bool.not(x),z,same,Equal.sym(Bool,z,Bool.not(x),other))

def not_injective(+x: Bool,+y: Bool,same: {Bool.not(x) == Bool.not(y) : Bool}) -> {x == y : Bool}:
  Equal.trans(Bool,x,Bool.not(Bool.not(x)),y,Equal.sym(Bool,Bool.not(Bool.not(x)),x,Old.bool_involution(x)),Equal.trans(Bool,Bool.not(Bool.not(x)),Bool.not(Bool.not(y)),y,Equal.cong(Bool,Bool,Bool.not,Bool.not(x),Bool.not(y),same),Old.bool_involution(y)))

def into(+x: Bool,+y: Bool,+z: Bool,first: Relation.Core(Bool,Bool,relation(),x,z),second: Relation.Core(Bool,Bool,relation(),y,z)) -> {x == y : Bool}:
  match first second:
    case Relation.Witness{same} Relation.Witness{other}: not_injective(x,y,Equal.trans(Bool,Bool.not(x),z,Bool.not(y),Equal.sym(Bool,z,Bool.not(x),same),other))

def preserves(+x: Bool,+y: Bool,proof: Relation.Core(Bool,Bool,relation(),x,y)) -> {Source.edge(Bool.not(y)) == Source.edge(x) : Host.Maps()}:
  match proof:
    case Relation.Witness{same}: Equal.trans(Host.Maps(),Source.edge(Bool.not(y)),Source.edge(Bool.not(Bool.not(x))),Source.edge(x),Equal.cong(Bool,Host.Maps(),v => Source.edge(Bool.not(v)),y,Bool.not(x),same),Equal.cong(Bool,Host.Maps(),Source.edge,Bool.not(Bool.not(x)),x,Old.bool_involution(x)))

# [proof->req~clafer-mcs-formulas~1]
def bag() -> Bag.Bijection<Bool,Bool,Host.Maps(),Fn.Code{Source.edge},Fn.Code{x => Source.edge(Bool.not(x))}>:
  Bag.Bijection{relation(),x => (Bool.not(x),Relation.Witness{{==}}),y => (Bool.not(y),Relation.Witness{Equal.sym(Bool,Bool.not(Bool.not(y)),y,Old.bool_involution(y))}),out,into,preserves}

# [proof->req~clafer-mcs-formulas~1]
def not_indexed(same: Fn.Same(Bool,Host.Maps(),Fn.Code{Source.edge},Fn.Code{x => Source.edge(Bool.not(x))})) -> Empty:
  Source.arrows_distinct(same(False{}))

def formula() -> Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>:
  Formula.Formula{Unit{},binding()}

def swapped_formula() -> Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>:
  Formula.Formula{Unit{},swapped()}

# [proof->req~clafer-mcs-formulas~1]
def same_bag() -> Arguments.SameBag(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),formula(),swapped_formula()):
  BoxBag.box(Bool,Bool,Host.Maps(),Fn.Code{Source.edge},Fn.Code{x => Source.edge(Bool.not(x))},bag())

def formula_at(choice: Bool) -> Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>:
  match choice:
    case False{}: formula()
    case True{}: swapped_formula()

def formula_valid(+choice: Bool) -> Formula.Valid(Unit,Source.vertices,Source.arrows,Source.arity,Host.Owner,Host.Maps(),Source.graph(),formula_at(choice)):
  match choice:
    case False{}: valid()
    case True{}: swapped_valid()

def code() -> Code.Code<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows>:
  Code.Code{Fn.Code{Source.owner},formula_at}

# [proof->req~clafer-mcs-formulas~1]
def admission() -> Bank.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,Source.arity,Source.graph(),code()):
  i => (formula_at(i),({==},formula_valid(i)))

# [proof->req~clafer-mcs-formulas~1]
def rejected(key: WF.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,Source.vertices,Source.arrows,code())) -> Empty:
  Logic.false_true(key(False{},True{},{==},same_bag()))
