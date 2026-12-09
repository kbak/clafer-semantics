import Base
import ./SourceFixture.bend as Source
import ./MovedFixture.bend as Moved
import ../mcs_labels/SourceFixture.bend as Host
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

# Observe the complete binding, including the vertex unused by every arrow.
def observation(formula: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>) -> Fn.Code<Unit,Host.Owner>:
  match formula:
    case Formula.Formula{p,Graph.Code{Fn.Code{vertex},edges}}: Fn.Code{u => vertex(Source.IsolatedNode{})}

def same_binding(+p: Unit,+first: Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()>,+second: Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()>,same: Graph.Same(Source.Vertex,Bool,Host.Owner,Host.Maps(),first,second)) -> Fn.Same(Unit,Host.Owner,observation(Formula.Formula{p,first}),observation(Formula.Formula{p,second})):
  match first second:
    case Graph.Code{Fn.Code{fv},fe} Graph.Code{Fn.Code{sv},se}:
      match same:
        case (vertices,edges): u => vertices(Source.IsolatedNode{})

# The supplied symbol path is retained under equality elimination; no UIP or
# equality of unrelated certificate values is assumed.
def along(+p: Unit,-q: Unit,+path: {p == q : Unit},+first: Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()>) -> @+second: Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()> -> Graph.Same(Source.Vertex,Bool,Host.Owner,Host.Maps(),Formula.cast(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),p,q,path,first),second) -> Fn.Same(Unit,Host.Owner,observation(Formula.Formula{p,first}),observation(Formula.Formula{q,second})):
  %h@path : @+second: Graph.Code<Source.Vertex,Bool,Host.Owner,Host.Maps()> -> Graph.Same(Source.Vertex,Bool,Host.Owner,Host.Maps(),Formula.cast(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),p,_,h,first),second) -> Fn.Same(Unit,Host.Owner,observation(Formula.Formula{p,first}),observation(Formula.Formula{_,second}))
  second => same => same_binding(p,first,second,same)

# [proof->req~clafer-mcs-formulas~1]
def respects(+first: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,+second: Formula.Code<Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps()>,same: Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),first,second)) -> Fn.Same(Unit,Host.Owner,observation(first),observation(second)):
  match first second:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,maps): along(p,q,path,b,c,maps)

# Equal literal bags do not erase the different isolated vertices. The bank
# mutation violates its literal key despite retaining distinct full formulas.
# [proof->req~clafer-mcs-formulas~1]
def different(same: Formula.Same(Unit,Source.vertices,Source.arrows,Host.Owner,Host.Maps(),Moved.formula(False{}),Moved.formula(True{}))) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Host.Owner,Bool,Source.is_basic,Host.BasicOwner{},Host.SetOwner{},respects(Moved.formula(False{}),Moved.formula(True{}),same)(Unit{}))))
