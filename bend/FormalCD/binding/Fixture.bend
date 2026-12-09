import Base
import ./Candidate.bend as Candidate
import ./Identity.bend as Identity
import ./Admission.bend as Admission
import ./Transport.bend as Transport
import ./Incidence.bend as Incidence
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/span/Fixture.bend as Old

# Two indexed occurrences are retained even when their images agree.
def Vertices(p: Bool) -> Data:
  Unit

def Edges(p: Bool) -> Data:
  Bool

def loops() -> Graph.Shape<Unit,Bool>:
  Graph.Shape{Fn.Code{e => Unit{}},Fn.Code{e => Unit{}}}

def arity(p: Bool) -> Graph.Shape<Unit,Bool>:
  loops()

def signature() -> Diagram.Signature<Bool,Vertices,Edges,arity>:
  Diagram.Signature{p => (loops(),({==},(e => (Unit{},{==}),e => (Unit{},{==}))))}

def ordered_value(+move: Bool, x: Bool) -> Bool:
  match move:
    case False{}: x
    case True{}: Bool.not(x)

def ordered_map(+move: Bool) -> Graph.Code<Unit,Bool,Unit,Bool>:
  Graph.Code{Fn.identity(Unit),Fn.Code{ordered_value(move)}}

def ordered(+symbol: Bool, +move: Bool) -> Formula.Code<Bool,Vertices,Edges,Unit,Bool>:
  Formula.Formula{symbol,ordered_map(move)}

# [proof->req~formalcd-formula-identity~1]
def ordered_valid(+move: Bool) -> Graph.Valid(Unit,Bool,Unit,Bool,loops(),loops(),ordered_map(move)):
  (u => (u,{==}),x => (ordered_value(move,x),({==},({==},{==}))))

def admitted_ordered(+symbol: Bool, +move: Bool) -> Formula.Certified<Bool,Vertices,Edges,arity,Unit,Bool,loops()>:
  Identity.reconstruct(Bool,Vertices,Edges,arity,Unit,Bool,loops(),ordered(symbol,move),ordered_valid(move))

def repeated_map() -> Graph.Code<Unit,Bool,Unit,Bool>:
  Graph.Code{Fn.identity(Unit),Fn.Code{x => True{}}}

def repeated() -> Formula.Code<Bool,Vertices,Edges,Unit,Bool>:
  Formula.Formula{False{},repeated_map()}

# [proof->req~formalcd-formula-identity~1]
def repeated_valid() -> Formula.Valid(Bool,Vertices,Edges,arity,Unit,Bool,loops(),repeated()):
  (u => (u,{==}),x => (True{},({==},({==},{==}))))

def loop_cast(-p: Bool, -q: Bool, +path: {p == q : Bool}, +b: Graph.Code<Unit,Bool,Unit,Bool>) ->
    Graph.Same(Unit,Bool,Unit,Bool,Formula.cast(Bool,Vertices,Edges,Unit,Bool,p,q,path,b),b):
  %h@path : Graph.Same(Unit,Bool,Unit,Bool,Formula.cast(Bool,Vertices,Edges,Unit,Bool,p,_,h,b),b)
  Graph.refl(Unit,Bool,Unit,Bool,b)

def loop_same(-p: Bool, -q: Bool, +b: Graph.Code<Unit,Bool,Unit,Bool>, +c: Graph.Code<Unit,Bool,Unit,Bool>,
              same: Formula.Same(Bool,Vertices,Edges,Unit,Bool,Formula.Formula{p,b},Formula.Formula{q,c})) ->
    Graph.Same(Unit,Bool,Unit,Bool,b,c):
  match same:
    case (path,maps):
      +path: {p == q : Bool} = path
      Graph.trans(Unit,Bool,Unit,Bool,b,Formula.cast(Bool,Vertices,Edges,Unit,Bool,p,q,path,b),c,
        Graph.sym(Unit,Bool,Unit,Bool,Formula.cast(Bool,Vertices,Edges,Unit,Bool,p,q,path,b),b,loop_cast(p,q,path,b)),maps)

def position_maps(maps: Graph.Same(Unit,Bool,Unit,Bool,ordered_map(False{}),ordered_map(True{}))) -> Empty:
  match maps:
    case (vertices,edges): Logic.false_true(edges(False{}))

# [proof->req~formalcd-formula-identity~1]
def changed_position(same: Formula.Same(Bool,Vertices,Edges,Unit,Bool,ordered(False{},False{}),ordered(False{},True{}))) -> Empty:
  position_maps(loop_same(False{},False{},ordered_map(False{}),ordered_map(True{}),same))

# [proof->req~formalcd-formula-identity~1]
def changed_symbol(same: Formula.Same(Bool,Vertices,Edges,Unit,Bool,ordered(False{},False{}),ordered(True{},False{}))) -> Empty:
  Logic.false_true(Identity.symbol(Bool,Vertices,Edges,Unit,Bool,ordered(False{},False{}),ordered(True{},False{}),same))

def double_map() -> Graph.Code<Unit,Bool,Unit,Bool>:
  Graph.Code{Fn.identity(Unit),Fn.Code{x => Bool.not(Bool.not(x))}}

def double_description() -> Formula.Code<Bool,Vertices,Edges,Unit,Bool>:
  Formula.Formula{False{},double_map()}

def double_same() -> Graph.Same(Unit,Bool,Unit,Bool,ordered_map(False{}),double_map()):
  (u => {==},x => Equal.sym(Bool,Bool.not(Bool.not(x)),x,Old.bool_involution(x)))

# A genuinely different description is admitted via a certified equal formula.
# [proof->req~formalcd-metamodel-disciplines~1]
def semantic_representation() -> Admission.Represents<Bool,Vertices,Edges,arity,Unit,Bool,loops(),double_description()>:
  Admission.Represents{ordered(False{},False{}),ordered_valid(False{}),({==},(double_same(),(double_same(),double_same())))}

# [proof->req~formalcd-metamodel-disciplines~1]
def semantic_admission() -> Formula.Valid(Bool,Vertices,Edges,arity,Unit,Bool,loops(),double_description()):
  Admission.admitted(Bool,Vertices,Edges,arity,Unit,Bool,loops(),double_description(),signature(),semantic_representation())

def unary() -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => True{}}}

def malformed(+vertex: Bool) -> Graph.Code<Bool,Unit,Bool,Unit>:
  Graph.Code{Fn.Code{x => vertex},Fn.identity(Unit)}

# Both raw action descriptions are total; each endpoint is checked independently.
def malformed_actions(+vertex: Bool) -> Incidence.Actions(Bool,Unit,Bool,Unit,malformed(vertex)):
  (x => (vertex,{==}),x => (x,{==}))

def reject_source(eqs: {False{} == True{} : Bool} & {True{} == True{} : Bool}) -> Empty:
  match eqs:
    case (source,target): Logic.false_true(source)

def reject_target(eqs: {False{} == False{} : Bool} & {True{} == False{} : Bool}) -> Empty:
  match eqs:
    case (source,target): Logic.false_true(Equal.sym(Bool,True{},False{},target))

# [proof->req~formalcd-metamodel-disciplines~1]
def bad_source(valid: Graph.Valid(Bool,Unit,Bool,Unit,unary(),unary(),malformed(True{}))) -> Empty:
  reject_source(Incidence.incidence(Bool,Unit,Bool,Unit,unary(),unary(),malformed(True{}),valid)(Unit{}))

# [proof->req~formalcd-metamodel-disciplines~1]
def bad_target(valid: Graph.Valid(Bool,Unit,Bool,Unit,unary(),unary(),malformed(False{}))) -> Empty:
  reject_target(Incidence.incidence(Bool,Unit,Bool,Unit,unary(),unary(),malformed(False{}),valid)(Unit{}))

def UnaryVertices(p: Unit) -> Data:
  Bool

def UnaryEdges(p: Unit) -> Data:
  Unit

def unary_arity(p: Unit) -> Graph.Shape<Bool,Unit>:
  unary()

def unary_signature() -> Diagram.Signature<Unit,UnaryVertices,UnaryEdges,unary_arity>:
  Diagram.Signature{p => (unary(),({==},(e => (False{},{==}),e => (True{},{==}))))}

def bad_candidate(+vertex: Bool) -> Formula.Code<Unit,UnaryVertices,UnaryEdges,Bool,Unit>:
  Formula.Formula{Unit{},malformed(vertex)}

# [proof->req~formalcd-metamodel-disciplines~1]
def source_has_no_formula(represented: Admission.Represents<Unit,UnaryVertices,UnaryEdges,unary_arity,Bool,Unit,unary(),bad_candidate(True{})>) -> Empty:
  bad_source(Admission.admitted(Unit,UnaryVertices,UnaryEdges,unary_arity,Bool,Unit,unary(),bad_candidate(True{}),unary_signature(),represented))

# [proof->req~formalcd-metamodel-disciplines~1]
def target_has_no_formula(represented: Admission.Represents<Unit,UnaryVertices,UnaryEdges,unary_arity,Bool,Unit,unary(),bad_candidate(False{})>) -> Empty:
  bad_target(Admission.admitted(Unit,UnaryVertices,UnaryEdges,unary_arity,Bool,Unit,unary(),bad_candidate(False{}),unary_signature(),represented))

def Centers(p: Unit) -> Data:
  Unit

def NoEdges(p: Unit) -> Data:
  Empty

def center_shape() -> Graph.Shape<Unit,Empty>:
  Graph.Shape{Fn.Code{Logic.absurd(Unit)},Fn.Code{Logic.absurd(Unit)}}

def center_arity(p: Unit) -> Graph.Shape<Unit,Empty>:
  center_shape()

def no_edges() -> Graph.Shape<Nat,Empty>:
  Graph.Shape{Fn.Code{Logic.absurd(Nat)},Fn.Code{Logic.absurd(Nat)}}

def isolated(+value: Nat) -> Formula.Code<Unit,Centers,NoEdges,Nat,Empty>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => value},Fn.identity(Empty)}}

# [proof->req~formalcd-formula-identity~1]
def isolated_valid(+value: Nat) -> Formula.Valid(Unit,Centers,NoEdges,center_arity,Nat,Empty,no_edges(),isolated(value)):
  (x => (value,{==}),x => Logic.absurd(Graph.EdgeAt(Unit,Empty,Nat,Empty,center_shape(),no_edges(),Graph.Code{Fn.Code{u => value},Fn.identity(Empty)},x),x))

# This reconstructs a real certified formula; the mutation changes its center.
def reconstructed_center(+value: Nat) -> Formula.Certified<Unit,Centers,NoEdges,center_arity,Nat,Empty,no_edges()>:
  Identity.reconstruct(Unit,Centers,NoEdges,center_arity,Nat,Empty,no_edges(),isolated(Candidate.center(value)),isolated_valid(Candidate.center(value)))

def center_value(formula: Formula.Certified<Unit,Centers,NoEdges,center_arity,Nat,Empty,no_edges()>) -> Nat:
  match formula:
    case Formula.Certified{Formula.Formula{p,Graph.Code{v,e}},valid}:
      match valid:
        case (vertices,edges): Fn.observe(Unit,Nat,v,Unit{},vertices)

def isolated_cast(-p: Unit, -q: Unit, +path: {p == q : Unit}, +b: Graph.Code<Unit,Empty,Nat,Empty>) ->
    Graph.Same(Unit,Empty,Nat,Empty,Formula.cast(Unit,Centers,NoEdges,Nat,Empty,p,q,path,b),b):
  %h@path : Graph.Same(Unit,Empty,Nat,Empty,Formula.cast(Unit,Centers,NoEdges,Nat,Empty,p,_,h,b),b)
  Graph.refl(Unit,Empty,Nat,Empty,b)

def positive(value: Nat) -> Bool:
  match value:
    case 0n: False{}
    case 1n+p: True{}

def isolated_maps(maps: Graph.Same(Unit,Empty,Nat,Empty,
    Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)},Graph.Code{Fn.Code{x => 1n},Fn.identity(Empty)})) -> Empty:
  match maps:
    case (vertices,edges): Logic.false_true(Equal.cong(Nat,Bool,positive,0n,1n,vertices(Unit{})))

# [proof->req~formalcd-formula-identity~1]
def changed_isolated(same: Formula.Same(Unit,Centers,NoEdges,Nat,Empty,isolated(0n),isolated(1n))) -> Empty:
  match same:
    case (path,maps):
      +path: {Unit{} == Unit{} : Unit} = path
      isolated_maps(Graph.trans(Unit,Empty,Nat,Empty,
        Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)},
        Formula.cast(Unit,Centers,NoEdges,Nat,Empty,Unit{},Unit{},path,Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)}),
        Graph.Code{Fn.Code{x => 1n},Fn.identity(Empty)},
        Graph.sym(Unit,Empty,Nat,Empty,
          Formula.cast(Unit,Centers,NoEdges,Nat,Empty,Unit{},Unit{},path,Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)}),
          Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)},isolated_cast(Unit{},Unit{},path,Graph.Code{Fn.Code{x => 0n},Fn.identity(Empty)})),maps))

# [proof->req~formalcd-formula-identity~1]
def isolated_arrow_equal(+a: Nat, +b: Nat) ->
    Fn.Same(Empty,Empty,
      Graph.edge_code(Unit,Empty,Nat,Empty,Formula.binding(Unit,Centers,NoEdges,Nat,Empty,isolated(a))),
      Graph.edge_code(Unit,Empty,Nat,Empty,Formula.binding(Unit,Centers,NoEdges,Nat,Empty,isolated(b)))):
  x => Logic.absurd({x == x : Empty},x)

def infinite_shape() -> Graph.Shape<Nat,Nat>:
  Graph.Shape{Fn.identity(Nat),Fn.identity(Nat)}

def Nats(p: Unit) -> Data:
  Nat

def infinite_arity(p: Unit) -> Graph.Shape<Nat,Nat>:
  infinite_shape()

def infinite_code(+offset: Nat) -> Formula.Code<Unit,Nats,Nats,Nat,Nat>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => Nat.add(x,offset)},Fn.Code{x => Nat.add(x,offset)}}}

# The arity and target carriers both range over all natural numbers.
# [proof->req~formalcd-formula-identity~1]
def infinite_valid(+offset: Nat) -> Formula.Valid(Unit,Nats,Nats,infinite_arity,Nat,Nat,infinite_shape(),infinite_code(offset)):
  (x => (Nat.add(x,offset),{==}),x => (Nat.add(x,offset),({==},({==},{==}))))

def infinite(+offset: Nat) -> Formula.Certified<Unit,Nats,Nats,infinite_arity,Nat,Nat,infinite_shape()>:
  Identity.reconstruct(Unit,Nats,Nats,infinite_arity,Nat,Nat,infinite_shape(),infinite_code(offset),infinite_valid(offset))

def infinite_value(+index: Nat, formula: Formula.Certified<Unit,Nats,Nats,infinite_arity,Nat,Nat,infinite_shape()>) -> Nat:
  match formula:
    case Formula.Certified{Formula.Formula{p,Graph.Code{v,e}},valid}:
      match valid:
        case (vertices,edges): Fn.observe(Nat,Nat,v,index,vertices)

def read_edge(-b: Graph.Code<Unit,Bool,Unit,Bool>, -index: Bool,
              observed: Graph.EdgeAt(Unit,Bool,Unit,Bool,loops(),loops(),b,index)) -> Bool:
  match observed:
    case (value,evidence): value

def edge_value(+index: Bool, formula: Formula.Certified<Bool,Vertices,Edges,arity,Unit,Bool,loops()>) -> Bool:
  match formula:
    case Formula.Certified{Formula.Formula{p,b},valid}:
      match valid:
        case (vertices,edges): read_edge(b,index,edges(index))

# [proof->req~formalcd-formula-identity~1]
def infinite_observation(+offset: Nat, +index: Nat) ->
    {infinite_value(index,infinite(offset)) == Nat.add(index,offset) : Nat}:
  {==}

# [proof->req~formalcd-formula-identity~1]
def repeated_occurrences() ->
    {edge_value(False{},Identity.reconstruct(Bool,Vertices,Edges,arity,Unit,Bool,loops(),repeated(),repeated_valid())) ==
     edge_value(True{},Identity.reconstruct(Bool,Vertices,Edges,arity,Unit,Bool,loops(),repeated(),repeated_valid())) : Bool}:
  {==}

def main() -> List<&2,Nat>:
  [Logic.bool_tag(edge_value(False{},admitted_ordered(False{},False{}))),
   Logic.bool_tag(edge_value(False{},admitted_ordered(False{},True{}))),
   Logic.bool_tag(edge_value(False{},Identity.reconstruct(Bool,Vertices,Edges,arity,Unit,Bool,loops(),repeated(),repeated_valid()))),
   center_value(reconstructed_center(7n)),infinite_value(12n,infinite(25n))]
